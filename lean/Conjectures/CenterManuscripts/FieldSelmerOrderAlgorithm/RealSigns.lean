import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealFixed

noncomputable section
open WeierstrassCurve NumberField PRank PRank.Witness
open scoped Classical
namespace RealSel

open Polynomial Topology
private theorem signs {p : ℚ[X]} (hs : p.Separable) {x : ℝ} (hx : aeval x p = 0) :
    ∃ a b : ℚ, eval a p < 0 ∧ 0 < eval b p := by
  let q := p.map (algebraMap ℚ ℝ)
  have hq : q.IsRoot x := by
    unfold IsRoot q
    rw [eval_map]
    exact hx
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr hq
  have hsep : q.Separable := hs.map
  rw [hg] at hsep
  have hn : eval x g ≠ 0 := by
    have cp := hsep.isCoprime.map (evalRingHom x)
    intro h
    simp [h] at cp
  have hu : {t : ℝ | 0 < eval t g * eval x g} ∈ 𝓝 x :=
    (g.continuous.mul continuous_const).continuousAt.preimage_mem_nhds
      (lt_mem_nhds (mul_self_pos.mpr hn))
  obtain ⟨l,u,⟨hl,hu⟩,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨a,hla,hax⟩ := exists_rat_btwn hl
  obtain ⟨b,hxb,hbu⟩ := exists_rat_btwn hu
  have ha : 0 < eval (a:ℝ) g * eval x g := hlu ⟨hla,hax.trans hu⟩
  have hb : 0 < eval (b:ℝ) g * eval x g := hlu ⟨hl.trans hxb,hbu⟩
  have e (z : ℚ) : ((eval z p : ℚ) : ℝ) = (z-x) * eval (z:ℝ) g := by
    have t : eval ((algebraMap ℚ ℝ) z) q = (algebraMap ℚ ℝ) (eval z p) := by
      unfold q
      rw [eval_map,eval₂_at_apply]
    rw [hg] at t
    simpa using t.symm
  have hprod : eval a p * eval b p < 0 := by
    have hab : 0 < eval (a:ℝ) g * eval (b:ℝ) g := by
      apply pos_of_mul_pos_left _ (sq_nonneg (eval x g))
      convert mul_pos ha hb using 1
      ring
    have hreal : ((eval a p : ℚ) : ℝ) * ((eval b p : ℚ) : ℝ) < 0 := by
      rw [e,e,mul_mul_mul_comm]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (sub_neg.mpr hax) (sub_pos.mpr hxb)) hab
    exact_mod_cast hreal
  rcases mul_neg_iff.mp hprod with h|h
  · exact ⟨b,a,h.2,h.1⟩
  · exact ⟨a,b,h.1,h.2⟩

private theorem ivt {p : ℚ[X]} {a b : ℚ} (ha : eval a p < 0) (hb : 0 < eval b p) :
    ∃ x : ℝ, aeval x p = 0 := by
  let f := algebraMap ℚ ℝ
  have e (x : ℝ) : eval x (p.map f) = aeval x p := eval_map f x
  have t (z : ℚ) : eval (f z) (p.map f) = ((eval z p : ℚ) : ℝ) := by
    rw [eval_map,eval₂_at_apply]
    simp [f]
  obtain ⟨x,hx⟩ := intermediate_value_univ (f a) (f b) (p.map f).continuous
    (show (0:ℝ) ∈ Set.Icc (eval (f a) (p.map f)) (eval (f b) (p.map f)) from by
      rw [t,t]
      exact ⟨by exact_mod_cast ha.le,by exact_mod_cast hb.le⟩)
  exact ⟨x,(e x).symm.trans hx⟩

variable {K : Type} [Field K] [NumberField K] {H M : IntermediateField K (L K)}
  [NumberField H] [NumberField M] [Normal K H] {m : ℕ}
  {E : WeierstrassCurve K} [E.IsElliptic]

open IntermediateField

private theorem primitive {F : Type} [Field F] [NumberField F] (z : F) :
    ℚ⟮z⟯ = ⊤ ↔ (minpoly ℚ z).natDegree = Module.finrank ℚ F := by
  have hi := Algebra.IsIntegral.isIntegral (R := ℚ) z
  rw [← IntermediateField.adjoin.finrank hi, ← (topEquiv (F:=ℚ) (E:=F)).toLinearEquiv.finrank_eq]
  exact ⟨fun h => by rw [h],eq_of_le_of_finrank_eq le_top⟩

private theorem emb_sign {F : Type} [Field F] [NumberField F] (z : F)
    (h : (minpoly ℚ z).natDegree = Module.finrank ℚ F)
    {a b : ℚ} (ha : eval a (minpoly ℚ z) < 0) (hb : 0 < eval b (minpoly ℚ z)) :
    Nonempty (F →+* ℝ) := by
  obtain ⟨x,hx⟩ := ivt ha hb
  let pb := adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R:=ℚ) z)
  let ι := (ℚ⟮z⟯).val
  have he : minpoly ℚ pb.gen = minpoly ℚ z :=
    (minpoly.algHom_eq ι ι.injective pb.gen).symm
  have h1 : Nonempty (ℚ⟮z⟯ →ₐ[ℚ] ℝ) := ⟨pb.lift x (he.symm ▸ hx)⟩
  rw [(primitive z).mpr h] at h1
  exact ⟨(h1.some.comp topEquiv.symm.toAlgHom).toRingHom⟩

private theorem degree {A B : Type} [Field A] [Field B] [NumberField A] [NumberField B]
    [Algebra A B] : Module.finrank ℚ A * Module.finrank A B = Module.finrank ℚ B :=
  Module.finrank_mul_finrank ℚ A B

theorem test_signs (d : SplitData E (4*m) M H) (σ : GalH K H) (hs : σ*σ=1) :
    ¬ Neg σ ↔ Pos σ := by
  letI : NumberField (Fix σ) := fix_num σ
  have hd (hn : σ ≠ 1) : Module.finrank ℚ H = 2 * Module.finrank ℚ (Fix σ) := by
    rw [← degree (A:=Fix σ) (B:=H), fix_degree hs hn, mul_comm]
  let f := (Fix σ).val.toRingHom.toRatAlgHom
  constructor
  · intro hn
    obtain ⟨ι⟩ := real_neg hn
    obtain ⟨z,hz⟩ := Field.exists_primitive_element ℚ (Fix σ)
    refine ⟨f z,fix_mem.mp z.property,?_,nontriv d hn,?_⟩
    · rw [minpoly.algHom_eq f f.injective, (primitive z).mp hz, hd (nontriv d hn)]
    rw [minpoly.algHom_eq f f.injective]
    exact signs (Algebra.IsSeparable.isSeparable ℚ z) (x:=ι.toRatAlgHom z)
      (by rw [aeval_algHom_apply, minpoly.aeval, map_zero])
  · rintro ⟨z,hz,h,hn,a,b,ha,hb⟩
    let u : Fix σ := ⟨z,fix_mem.mpr hz⟩
    have e : minpoly ℚ z = minpoly ℚ u := minpoly.algHom_eq f f.injective u
    rw [e, hd hn] at h
    rw [e] at ha hb
    exact neg_real (emb_sign u (by omega) ha hb).some

end RealSel
end
