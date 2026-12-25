import Mathlib
import Conjectures.CenterManuscripts.ModelNodalSectionDescent.Affine
import Conjectures.CenterManuscripts.ModelNodalSectionDescent.Geometry
import Conjectures.CenterManuscripts.ModelNodalSectionDescent.Jet
import Conjectures.CenterManuscripts.ModelNodalSectionDescent.Order
import Conjectures.CenterManuscripts.ModelNodalSectionDescent.Projection

/- Work with the full fibre divisor of the first projection coordinate.
The comparison of the two lifts is needed only over repeated second
coordinates in a fibre. It applies there by uniqueness at smooth points. -/

open MvPolynomial Curve ChartRanks IntermediateField NodalCollision
open Conjectures.CenterManuscripts.ModelProjectionEquation
open Conjectures.CenterManuscripts.ModelGenericSingularLifts
open Conjectures.CenterManuscripts.ModelPaddedExistenceCore
noncomputable section

namespace NodalPlaces
local instance primeLift (cd : CurveData) :
    (Ideal.span {fE cd.L cd.l}).IsPrime := planeCoord_isPrime cd.fL_irred

variable {cd : CurveData}

lemma regular {k : ℕ} {P : Place cd.L (PF cd)} (hy : P.1 cd.genYL ≤ 1)
    {H : PF cd} (hh : H ∈ cd.W cd.L cd.fL_irred k) : P.1 H ≤ 1 := by
  have reg := place_regular_on_sig cd P hy
  unfold CurveData.W at hh
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨j,rfl⟩
    change (∏ i, cd.sig cd.L cd.fL_irred (j i)) ∈ P.ring
    exact prod_mem fun i _ => reg (j i)
  · simp
  · exact fun x y _ _ hx hy' => (P.1.map_add x y).trans (max_le hx hy')
  · intro c x _ hx
    rw [Algebra.smul_def,map_mul]
    exact mul_le_one' (P.algebraMap_mem_ring c) hx

lemma regular_z {P : Place cd.L (PF cd)} (hy : P.1 cd.genYL ≤ 1) :
    P.1 cd.genZL ≤ 1 := by
  rw [genZL_sum_eq]
  apply regular (k:=1) hy
  apply Submodule.sum_mem
  intro i _
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (cd.sig_mem_W1 cd.L cd.fL_irred i)

lemma immersion (hl : one cd.l) (a b : cd.L)
    (P : Place cd.L (PF cd)) (hy : P ∈ fibre cd.L cd.genYL a)
    (hz : P ∈ fibre cd.L cd.genZL b)
    (ny : P.ord (cd.genYL - algebraMap cd.L (PF cd) a) ≠ 1) :
    P.ord (cd.genZL - algebraMap cd.L (PF cd) b) = 1 := by
  have py := (P.valuation_lt_one_iff (nonconstant_y cd a)).mp (mem_fibre.mp hy)
  have pz := (P.valuation_lt_one_iff (nonconstant_z cd b)).mp (mem_fibre.mp hz)
  by_contra nz
  have ey : 2 ≤ P.ord (cd.genYL - algebraMap cd.L (PF cd) a) := by omega
  have ez : 2 ≤ P.ord (cd.genZL - algebraMap cd.L (PF cd) b) := by omega
  exact elim_ramified_case cd (linearSysK_separates cd hl).2 P hy hz ey ez

def Singular (cd : CurveData) (g : MvPolynomial (Fin 2) cd.R) (a b : cd.L) : Prop :=
  ∀ q ∈ insert g (Finset.univ.image (fun i : Fin 2 => pderiv i g)),
    aeval ![a,b] (MvPolynomial.map (algebraMap cd.R cd.F) q) = 0

lemma singular_of_pair {g : MvPolynomial (Fin 2) cd.R}
    (he : aeval ![cd.genYL, cd.genZL] (eqL cd g) = 0)
    {a b : cd.L} {P Q : Place cd.L (PF cd)} (hne : P ≠ Q)
    (hy : P ∈ fibre cd.L cd.genYL a) (hz : P ∈ fibre cd.L cd.genZL b)
    (hy' : Q ∈ fibre cd.L cd.genYL a) (hz' : Q ∈ fibre cd.L cd.genZL b) :
    Singular cd g a b := by
  let _ : IsFunctionField cd.L (PF cd) := planeFunc_isFunctionField cd cd.fL_irred
  have h := aeval_mem_fibre_two hy hz (eqL cd g)
  rw [he] at h
  have hg := fibre.unique h (show P ∈ fibre cd.L (0 : PF cd) 0 by simp [mem_fibre])
  have dh (i : Fin 2) : aeval ![a,b] (pderiv i (eqL cd g)) = 0 := by
    by_contra hn
    apply hne
    apply unique_place_of_smooth_point he (projection_degree cd).2 hg _ hy hz hy' hz'
    fin_cases i
    · exact Or.inl hn
    · exact Or.inr hn
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · simpa only [eqL,aeval_map_algebraMap] using hg
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    simpa only [eqL,pderiv_map,aeval_map_algebraMap] using dh i

lemma no_third (hl : one cd.l) (a b : cd.L) (P Q R : Place cd.L (PF cd))
    (hne : P ≠ Q)
    (hy : P ∈ fibre cd.L cd.genYL a) (hz : P ∈ fibre cd.L cd.genZL b)
    (hy' : Q ∈ fibre cd.L cd.genYL a) (hz' : Q ∈ fibre cd.L cd.genZL b)
    (hy'' : R ∈ fibre cd.L cd.genYL a) (hz'' : R ∈ fibre cd.L cd.genZL b) :
    R = P ∨ R = Q := by
  by_cases e : R = P
  · exact Or.inl e
  obtain ⟨u,su,xu,yu,au,bu⟩ := lift_smooth hl hne hy hz hy' hz'
  obtain ⟨v,sv,xv,yv,av,bv⟩ := lift_smooth hl hne.symm hy' hz' hy hz
  obtain ⟨w,sw,xw,yw,aw,bw⟩ := lift_smooth hl e hy'' hz'' hy hz
  have uv : u ≠ v := by
    rintro rfl
    exact hne (lift_unique su xu yu xv yv)
  rcases only_two uv (au.trans av.symm) (bu.trans bv.symm) su sv
    (au.trans aw.symm) (bu.trans bw.symm) sw with rfl | rfl
  · exact Or.inl (lift_unique sw xw yw xu yu)
  · exact Or.inr (lift_unique sw xw yw xv yv)

lemma order_at_double (hl : one cd.l) {a b : cd.L} {P Q : Place cd.L (PF cd)}
    (hne : P ≠ Q)
    (hy : P ∈ fibre cd.L cd.genYL a) (hz : P ∈ fibre cd.L cd.genZL b)
    (hy' : Q ∈ fibre cd.L cd.genYL a) (hz' : Q ∈ fibre cd.L cd.genZL b) :
    P.ord (cd.genYL - algebraMap cd.L (PF cd) a) = 1 := by
  obtain ⟨u,su,xu,yu,au,bu⟩ := lift_smooth hl hne hy hz hy' hz'
  obtain ⟨v,sv,xv,yv,av,bv⟩ := lift_smooth hl hne.symm hy' hz' hy hz
  have uv : u ≠ v := by
    rintro rfl
    exact hne (lift_unique su xu yu xv yv)
  rw [← au]
  exact order_one xu yu su (velY_ne uv (au.trans av.symm) (bu.trans bv.symm) su sv)

theorem affine_descent (hl : one cd.l) {g : MvPolynomial (Fin 2) cd.R}
    (he : aeval ![cd.genYL,cd.genZL] (eqL cd g) = 0)
    {k : ℕ} {H : PF cd} {h : Y cd → cd.L}
    (hw : H ∈ cd.W cd.L cd.fL_irred k) (hh : Agrees cd H h)
    (hm : ∀ a b, Singular cd g a b → ∃ u v : Y cd, u ≠ v ∧
      xy cd 0 u = a ∧ xy cd 1 u = b ∧ xy cd 0 v = a ∧ xy cd 1 v = b ∧ h u = h v) :
    ∃ p : ChartRanks.Poly cd.L, p.degreeOf 1 < cd.n ∧ aeval ![cd.genYL,cd.genZL] p = H := by
  let _ : IsFunctionField cd.L (PF cd) := planeFunc_isFunctionField cd cd.fL_irred
  obtain ⟨hn,ht⟩ := projection_degree cd
  refine Nodal.affine cd.genYL_transcendental hn ht
    (fun _ hy => ⟨regular_z hy,regular hy hw⟩) (immersion hl) ?_ (no_third hl)
  intro a b P Q hne hy hz hy' hz' p d hd hp
  obtain ⟨u,v,uv,au,bu,av,bv,eq⟩ := hm a b (singular_of_pair he hne hy hz hy' hz')
  exact ⟨order_at_double hl hne hy hz hy' hz',
    NodalJet.derivative cd hh hp hd uv au bu av bv eq⟩

end NodalPlaces
