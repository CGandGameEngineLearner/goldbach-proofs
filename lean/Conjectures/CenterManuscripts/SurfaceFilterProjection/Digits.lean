import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Lift
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxConclude

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)
variable (P : S.Rows)

lemma exact_raw (e : ℕ) (w : Word) (h : S.Exact P e w) :
    ∃ f : Fin 3 → ℤ[X], ∀ t : ℤ, (S.R P).raw t e w (fun i => (f i).eval t) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := h
  refine ⟨![x,y,z],fun t => (S.raw_iff P t e w _).mpr ?_⟩
  rw [hx,hy,hz,eval_mul,eval_mul,eval_mul,eval_pow,eval_pow]
  exact ⟨rfl,rfl,rfl⟩

lemma complete : (S.R P).Complete W := by
  intro e he n
  obtain ⟨w,hr,hn,hw⟩ := (S.iff_exact P e).mp he n
  obtain ⟨f,hf⟩ := S.exact_raw P e w hw
  exact ⟨w,f,hr,hn,hf⟩

lemma raw_exact : ∃ c : ℕ, ∀ (e : ℕ) (w : Word) (t : ℤ) (p : SFB.Pt),
    (c:ℤ)*(1+e+(w.length:ℤ))^(S.G.m+1) < t → (S.R P).raw t e w p → S.Exact P e w := by
  let L := liftHyp S.ok
  obtain ⟨a,ha⟩ := lift_row L 0 0 0 (-1) 0 _ L.FX_monic L.FX_dvd
  obtain ⟨b,hb⟩ := lift_row L 0 0 0 S.L (-1) _ L.FY_monic L.FY_dvd
  obtain ⟨c,hc⟩ := lift_row L (S.R P).M (S.R P).g0 (S.R P).ge (S.R P).gx (S.R P).gy _
    L.H_monic L.H_dvd
  refine ⟨a+b+c,fun e w t p ht h => ?_⟩
  obtain ⟨hx,hy,hz⟩ := (S.raw_iff P t e w p).mp h
  have hh (i : ℕ) (hi : i ≤ a+b+c) : (i:ℤ)*(1+e+(w.length:ℤ))^(L.m+1) < t :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hi) (by positivity)) ht
  have he1 : (0:ℤ[X]) - 0 - C (e:ℤ)*0 - S.L*L.ν w 0 - -1*L.ν w 1 = S.V w := by
    change _ = L.ν w 1 - S.L*L.ν w 0
    ring
  have h1 := ha e w t (hh a (by omega))
  have h2 := hb e w t (hh b (by omega))
  simp only [Nat.cast_zero,map_zero,zero_mul,mul_zero,sub_zero,neg_one_mul,zero_sub,neg_neg] at h1
  simp only [Nat.cast_zero,map_zero,zero_mul,he1] at h2
  refine ⟨h1 ?_,h2 ?_,hc e w t (hh c (by omega)) ⟨p 2,hz⟩⟩
  · change (S.G.F^S.G.k).eval t ∣ (S.G.nu w 0).eval t
    rw [eval_pow,hx]; exact dvd_mul_right _ _
  · change (S.G.F^(S.G.k+1)).eval t ∣ (S.V w).eval t
    rw [eval_pow,hy];exact dvd_mul_right _ _

theorem lifts : ∃ c r : ℕ, (S.R P).Sound W c r ∧ (S.R P).Lifts c r := by
  obtain ⟨c,hc⟩ := S.raw_exact P
  refine ⟨c,S.G.m+1,?_,fun {e w t p} _ ht h => S.exact_raw P e w (hc e w t p ht h)⟩
  intro e w t p hr ht h
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,hq⟩ := hc e w t p ht h
  have hxy : S.XY w x y := ⟨hx,by unfold V at hy;linear_combination hy⟩
  obtain ⟨p,q,hp,hq1,e1,e2⟩ := refl_forward S.G.d w
  obtain ⟨p',q',_,hq2,e3,e4⟩ := other_forward S.G.d w
  have hw := S.sign_of_carry P e w x y hxy hq
  have hh : (sharp S.η q q').IsHomogeneous (S.G.d+2) := by
    rw [show S.G.d+2=1+(S.G.d+1) by omega,homog_mem]
    refine Submodule.sub_mem _ (homog_mem.mp ((MvPolynomial.isHomogeneous_X _ _).mul hq1)) ?_
    rw [← mul_assoc]
    exact homog_mem.mp ((MvPolynomial.isHomogeneous_C_mul_X _ _).mul hq2)
  exact S.read e p (sharp S.η q q') hp hh
    ((S.compareQ P e w x y hxy hw p p' q q' ⟨e1,e3,e2,e4⟩).mp hq)

end Chart

end
end SFP
