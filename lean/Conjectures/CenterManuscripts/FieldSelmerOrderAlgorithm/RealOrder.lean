import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final

noncomputable section
open WeierstrassCurve NumberField PRank PRank.Witness
open scoped Classical
namespace RealSel

variable {F : Type} [Field F]

private theorem maxP (h : ¬ IsSumSq (-1 : F)) : ∃ P : RingPreordering F, IsMax P := by
  letI : Nonempty (RingPreordering F) :=
    ⟨RingPreordering.mk' {x | IsSumSq x} (fun a b => IsSumSq.add a b)
      (fun a b => IsSumSq.mul a b) IsSumSq.mul_self h⟩
  apply zorn_le_nonempty
  intro C hc hn
  let S : Set F := {x | ∃ P ∈ C, x ∈ P}
  obtain ⟨U, hU⟩ := hn
  have cl {x y : F} (hx : x ∈ S) (hy : y ∈ S) :
      ∃ P ∈ C, x ∈ P ∧ y ∈ P := by
    obtain ⟨A, ha, hax⟩ := hx
    obtain ⟨B, hb, hby⟩ := hy
    obtain ⟨D, hd, hda, hdb⟩ := hc.directedOn A ha B hb
    exact ⟨D, hd, hda hax, hdb hby⟩
  refine ⟨RingPreordering.mk' S ?_ ?_ (fun x => ⟨U, hU, U.mul_self_mem x⟩) ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨P,hP,hx,hy⟩ := cl hx hy
    exact ⟨P,hP,add_mem hx hy⟩
  · intro x y hx hy
    obtain ⟨P,hP,hx,hy⟩ := cl hx hy
    exact ⟨P,hP,mul_mem hx hy⟩
  · rintro ⟨P, -, hp⟩
    exact P.neg_one_notMem hp
  · intro P hP x hx
    exact ⟨P, hP, hx⟩

private theorem spanning {P : RingPreordering F} (hp : IsMax P) (x : F) :
    x ∈ P ∨ -x ∈ P := by
  by_cases h : -x ∈ P
  · exact Or.inr h
  left
  let S : Set F := {z | ∃ a ∈ P, ∃ b ∈ P, z = a + x*b}
  have hs {a : F} (ha : a ∈ P) : a ∈ S := ⟨a,ha,0,zero_mem P,by ring⟩
  have hadd {a b : F} (ha : a ∈ S) (hb : b ∈ S) : a+b ∈ S := by
    obtain ⟨a,ha,b,hbb,rfl⟩ := ha
    obtain ⟨c,hc,d,hd,rfl⟩ := ‹_ ∈ S›
    exact ⟨_,add_mem ha hc,_,add_mem hbb hd,by ring⟩
  have hmul {a b : F} (ha : a ∈ S) (hb : b ∈ S) : a*b ∈ S := by
    obtain ⟨a,ha,b,hbb,rfl⟩ := ha
    obtain ⟨c,hc,d,hd,rfl⟩ := hb
    exact ⟨_,add_mem (mul_mem ha hc) (mul_mem (P.mul_self_mem x) (mul_mem hbb hd)),
      _,add_mem (mul_mem ha hd) (mul_mem hbb hc),by ring⟩
  have hn : -1 ∉ S := by
    rintro ⟨a,ha,b,hb,e⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp only [mul_zero,add_zero] at e
      exact P.neg_one_notMem (e.symm ▸ ha)
    apply h
    have k : -x = (1+a)*b⁻¹ := by
      rw [← div_eq_mul_inv, eq_div_iff hb0]
      linear_combination e
    rw [k]
    exact mul_mem (add_mem (one_mem P) ha) (RingPreordering.inv_mem hb)
  let Q := RingPreordering.mk' S hadd hmul (fun z => hs (P.mul_self_mem z)) hn
  have hq : P ≤ Q := fun _ ha => hs ha
  exact hp hq (show x ∈ Q from ⟨0,zero_mem P,1,one_mem P,by ring⟩)

private theorem order_exists (h : ¬ IsSumSq (-1 : F)) :
    ∃ _ : LinearOrder F, IsStrictOrderedRing F := by
  obtain ⟨P,hP⟩ := maxP h
  letI : LinearOrder F :=
    { le := fun a b => b-a ∈ P
      le_refl := fun a => by simp only [sub_self]; exact zero_mem P
      le_trans := fun a b c hab hbc => by
        simpa only [sub_add_sub_cancel] using add_mem hbc hab
      le_antisymm := fun a b hab hba => by
        by_contra hne
        have e : (a-b)*(b-a)⁻¹ = -1 := by
          rw [← neg_sub b a, neg_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm hne))]
        exact P.neg_one_notMem (e ▸ mul_mem hba (RingPreordering.inv_mem hab))
      le_total := fun a b => by simpa only [neg_sub] using spanning hP (b-a)
      toDecidableLE := Classical.decRel _ }
  have hpos (x : F) : 0 ≤ x ↔ x ∈ P := by
    change x-0 ∈ P ↔ _
    rw [sub_zero]
  letI : ZeroLEOneClass F := ⟨(hpos _).mpr (one_mem P)⟩
  letI : IsOrderedAddMonoid F := ⟨
    fun a b hab c => by
      change b + c - (a+c) ∈ P
      rwa [add_sub_add_right_eq_sub],
    fun a b hab c => by
      change c + b - (c+a) ∈ P
      rwa [add_sub_add_left_eq_sub]⟩
  exact ⟨inferInstance, IsStrictOrderedRing.of_mul_pos fun a b ha hb =>
    lt_of_le_of_ne ((hpos _).mpr (mul_mem ((hpos _).mp ha.le) ((hpos _).mp hb.le)))
      (Ne.symm (mul_ne_zero ha.ne' hb.ne'))⟩

open Polynomial
private theorem arch [NumberField F] [LinearOrder F] [IsStrictOrderedRing F] : Archimedean F := by
  rw [archimedean_iff_nat_lt]
  intro x
  by_cases h : 1 ≤ x
  · let p := minpoly ℚ x
    have hi := Algebra.IsIntegral.isIntegral (R := ℚ) x
    have hp : p.Monic := minpoly.monic hi
    have hd : 0 < p.natDegree := minpoly.natDegree_pos hi
    have he : aeval x p = 0 := minpoly.aeval ℚ x
    rw [aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul] at he
    let s := ∑ i ∈ Finset.range p.natDegree, |p.coeff i|
    obtain ⟨n, hn⟩ := exists_nat_gt s
    refine ⟨n, lt_of_le_of_lt ?_ (show (s:F) < (n:F) by exact_mod_cast hn)⟩
    have hx : 0 < x := lt_of_lt_of_le zero_lt_one h
    apply le_of_mul_le_mul_right _ (pow_pos hx (p.natDegree-1))
    calc
      _ = |∑ i ∈ Finset.range p.natDegree, p.coeff i • x^i| := by
        rw [eq_neg_of_add_eq_zero_left he, abs_neg, abs_of_pos (pow_pos hx _),
          ← pow_succ', Nat.sub_add_cancel hd]
      _ ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i • x^i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        unfold s
        rw [Rat.cast_sum, Finset.sum_mul]
        refine Finset.sum_le_sum (fun i hi => ?_)
        rw [Algebra.smul_def, abs_mul, abs_of_pos (pow_pos hx _), Rat.cast_abs,
          eq_ratCast]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h
          (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))) (abs_nonneg _)
  · exact ⟨1, by simpa using lt_of_not_ge h⟩

theorem realhom [NumberField F] (h : ¬ IsSumSq (-1 : F)) : Nonempty (F →+* ℝ) := by
  obtain ⟨l, hl⟩ := order_exists h
  letI : Archimedean F := arch
  obtain ⟨f⟩ := Real.nonemptyOrderRingHom F
  exact ⟨f.toRingHom⟩

end RealSel
end
