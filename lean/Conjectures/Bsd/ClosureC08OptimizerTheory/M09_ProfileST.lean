import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureC08OptimizerTheory.M01_Foundation
import Conjectures.Bsd.ClosureC08OptimizerTheory.M03_SlopePure
import Conjectures.Bsd.ClosureC08OptimizerTheory.M07a_PressureCore

/-!
Auto-ported bundle `M09_ProfileST` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

section SeedC07ExtraInsts
open MeasureTheory Filter Topology Set
open scoped Quaternion
namespace Conjectures.Bsd.SeedC07
variable {G : QGroup}
instance : IsIsometricSMul G G := ⟨fun g => Isometry.of_dist_eq fun x y => by
  change dist ((g : ℍ[ℝ]) * x) ((g : ℍ[ℝ]) * y) = dist (x : ℍ[ℝ]) y
  simp [dist_eq_norm, ← mul_sub]⟩
instance : IsIsometricSMul Gᵐᵒᵖ G := ⟨fun g => Isometry.of_dist_eq fun x y => by
  change dist ((x : ℍ[ℝ]) * g.unop) ((y : ℍ[ℝ]) * g.unop) = dist (x : ℍ[ℝ]) y
  simp [dist_eq_norm, ← sub_mul]⟩
namespace Z
instance : ProperSpace (Z G) :=
  LipschitzWith.properSpace (f := equivProd) equivProd.toHomeomorph.isProperMap equivProd.isometry.lipschitzWith
instance : IsIsometricSMul (Z G) (Z G) := by
  refine ⟨fun a => isometry_iff_dist_eq.mpr fun x y => ?_⟩
  change max (dist (a.t + x.t) (a.t + y.t)) (dist (a.g * x.g) (a.g * y.g)) = max (dist x.t y.t) (dist x.g y.g)
  simp only [dist_add_left, dist_mul_left]
instance : IsIsometricSMul (Z G)ᵐᵒᵖ (Z G) := by
  refine ⟨fun a => isometry_iff_dist_eq.mpr fun x y => ?_⟩
  change max (dist (x.t + a.unop.t) (y.t + a.unop.t)) (dist (x.g * a.unop.g) (y.g * a.unop.g)) = max (dist x.t y.t) (dist x.g y.g)
  simp only [dist_add_right, dist_mul_right]
lemma isProperMap_t : IsProperMap (t : Z G → ℝ) :=
  isProperMap_fst_of_compactSpace.comp equivProd.toHomeomorph.isProperMap
lemma isCompact_t {S : Set ℝ} (h : IsCompact S) : IsCompact ({z | z.t ∈ S} : Set (Z G)) :=
  isProperMap_t.isCompact_preimage h
lemma isOpenMap_t : IsOpenMap (t : Z G → ℝ) :=
  isOpenMap_fst.comp equivProd.toHomeomorph.isOpenMap
lemma isometry_tau : Isometry (tau : ℝ → Z G) :=
  Isometry.of_dist_eq fun x y => by
    change max (dist x y) (dist (1 : G) 1) = dist x y
    simp [dist_nonneg]
lemma tau_comm (r : ℝ) (z : Z G) : tau r * z = z * tau r := by
  cases z with
  | mk t g =>
    change mk (r + t) (1 * g) = mk (t + r) (g * 1)
    simp [add_comm]
@[simp] lemma tau_add (r s : ℝ) : (tau (r + s) : Z G) = tau r * tau s := by
  change mk (r + s) 1 = mk (r + s) (1 * 1); simp
@[simp] lemma tau_zero : (tau 0 : Z G) = 1 := rfl
@[simp] lemma tau_neg (r : ℝ) : (tau (-r) : Z G) = (tau r)⁻¹ := by
  change mk (-r) 1 = mk (-r) (1 : G)⁻¹; simp
@[simp] lemma log_R (z : Z G) : Real.log z.R = z.t := Real.log_exp _
@[simp] lemma R_one : (1 : Z G).R = 1 := Real.exp_zero
@[simp] lemma R_mul (z w : Z G) : (z * w).R = z.R * w.R := Real.exp_add ..
@[simp] lemma R_inv (z : Z G) : z⁻¹.R = z.R⁻¹ := Real.exp_neg ..
@[simp] lemma R_div (z w : Z G) : (z / w).R = z.R / w.R := Real.exp_sub ..
lemma R_tau (r : ℝ) : (tau r : Z G).R = Real.exp r := rfl
def s (z : Z G) : ℍ[ℝ] := Real.exp (z.t / 2) • (z.g : ℍ[ℝ])
lemma continuous_s : Continuous (s : Z G → ℍ[ℝ]) :=
  (continuous_t.div_const 2).rexp.smul (continuous_subtype_val.comp continuous_g)
instance : IsTopologicalGroup (Z G) where
  continuous_mul := equivProd.symm.continuous.comp
    (((continuous_t.comp continuous_fst).add (continuous_t.comp continuous_snd)).prodMk
     ((continuous_g.comp continuous_fst).mul (continuous_g.comp continuous_snd)))
  continuous_inv := equivProd.symm.continuous.comp (continuous_t.neg.prodMk continuous_g.inv)
end Z
instance : (QGroup.haar G).IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  let μ := QGroup.haar G
  let ν := μ.map (· * g)
  have : ν.IsMulLeftInvariant := ⟨fun h => by
    change (μ.map (· * g)).map (h * ·) = μ.map (· * g)
    rw [Measure.map_map (measurable_const_mul h) (measurable_mul_const g)]
    have hc : ((h * ·) ∘ (· * g)) = (· * g) ∘ (h * ·) := funext fun x => (mul_assoc h x g).symm
    rw [hc, ← Measure.map_map (measurable_mul_const g) (measurable_const_mul h),
      (measurePreserving_mul_left μ h).map_eq]⟩
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ _
  let c := ν.haarScalarFactor μ
  have h : ν = c • μ := Measure.isMulLeftInvariant_eq_smul ν μ
  have hc : (1 : NNReal) = c := by
    have hu := congrArg (fun ρ : Measure G => ρ univ) h
    simp only [ν, Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, preimage_univ,
      measure_univ, smul_apply] at hu
    simpa [NNReal.smul_def] using hu
  exact h.trans (by rw [← hc, one_smul])
instance : (QGroup.haar G).IsInvInvariant := by
  refine ⟨?_⟩
  let μ := QGroup.haar G
  let ν := μ.inv
  have : ν.IsMulLeftInvariant := ⟨fun h => by
    change (μ.map Inv.inv).map (h * ·) = μ.map Inv.inv
    rw [Measure.map_map (measurable_const_mul h) measurable_inv]
    have hc : ((h * ·) ∘ Inv.inv) = Inv.inv ∘ (· * h⁻¹) := funext fun x => by simp [mul_inv_rev]
    rw [hc, ← Measure.map_map measurable_inv (measurable_mul_const h⁻¹),
      (measurePreserving_mul_right μ h⁻¹).map_eq]⟩
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ _
  let c := ν.haarScalarFactor μ
  have h : ν = c • μ := Measure.isMulLeftInvariant_eq_smul ν μ
  have hc : (1 : NNReal) = c := by
    have hu := congrArg (fun ρ : Measure G => ρ univ) h
    simp only [ν, Measure.inv_apply, inv_univ, measure_univ, smul_apply] at hu
    simpa [NNReal.smul_def] using hu
  exact h.trans (by rw [← hc, one_smul])
instance : (kappa G).IsHaarMeasure where
  toIsOpenPosMeasure := Z.equivProd.symm.continuous.isOpenPosMeasure_map Z.equivProd.symm.surjective
  lt_top_of_isCompact K hK := by
    rw [kappa, Measure.map_apply Z.equivProd.symm.continuous.measurable hK.measurableSet]
    exact (Z.equivProd.symm.toHomeomorph.isCompact_preimage.2 hK).measure_lt_top
  map_mul_left_eq_self z :=
    ((kappa_fromProd G).comp (((measurePreserving_add_left volume z.t).prod
      (measurePreserving_mul_left (QGroup.haar G) z.g)).comp (kappa_toProd G))).map_eq
instance : (kappa G).IsMulRightInvariant where
  map_mul_right_eq_self z :=
    ((kappa_fromProd G).comp (((measurePreserving_add_right volume z.t).prod
      (measurePreserving_mul_right (QGroup.haar G) z.g)).comp (kappa_toProd G))).map_eq
instance : (kappa G).IsInvInvariant where
  inv_eq_self :=
    ((kappa_fromProd G).comp (((volume : Measure ℝ).measurePreserving_neg.prod
      (QGroup.haar G).measurePreserving_inv).comp (kappa_toProd G))).map_eq
end Conjectures.Bsd.SeedC07
end SeedC07ExtraInsts

namespace Conjectures.Bsd.SeedC08.Intensity
open MeasureTheory Set Conjectures.Bsd.SeedC07
variable {G : QGroup} (i : Intensity G) (P Q : Profile G)
lemma ext {i j : Intensity G} (h : i.μ = j.μ) : i = j := by cases i; cases j; simp_all
lemma δ_eq : i.δ P Q = i.m (P ⊔ Q) - i.m (P ⊓ Q) := by
  rw [δ, symmDiff_eq_sup_sdiff_inf]
  change i.μ.real ((P.hypo ∪ Q.hypo) \ (P.hypo ∩ Q.hypo)) = _
  rw [← Profile.hypo_sup, ← Profile.hypo_inf,
    measureReal_sdiff (Profile.hypo_mono (inf_le_left.trans le_sup_left)) (Profile.measurableSet_hypo _) (i.finite _)]
  rfl
lemma δ_of_le {P Q : Profile G} (h : P ≤ Q) : i.δ P Q = i.m Q - i.m P := by
  rw [δ_eq, sup_eq_right.mpr h, inf_eq_left.mpr h]
lemma integral_haar_hypo {f : Z G → ℝ} (hf : Continuous f) :
    ∫ x in P.hypo, f x.1 ∂(haar G).μ = ∫ z, f z * P z ∂kappa G := by
  classical
  have hi : Integrable (P.hypo.indicator (fun x => f x.1)) ((kappa G).prod (volume.restrict (Ici 0))) :=
    ((haar G).integrableOn_hypo P (hf.comp continuous_fst)).integrable_indicator P.measurableSet_hypo
  rw [← integral_indicator P.measurableSet_hypo, μ_haar, integral_prod _ hi]
  apply integral_congr_ae; refine .of_forall fun z => ?_
  have he : (fun u => P.hypo.indicator (fun x => f x.1) (z, u)) = (Ico 0 (P z)).indicator (fun _ => f z) := by
    funext u; simp [indicator]
  dsimp only
  rw [he, integral_indicator_const _ measurableSet_Ico, smul_eq_mul, Measure.real,
    Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr Ico_subset_Ici_self,
    ← Measure.real_def, Real.volume_real_Ico, sub_zero, max_eq_left (P.nonneg z), mul_comm]
@[simp] lemma m_haar : (haar G).m P = P.mass := by
  simpa only [m, Profile.mass, setIntegral_const, smul_eq_mul, mul_one, one_mul] using
    (integral_haar_hypo P (f := fun _ => 1) continuous_const)
@[simp] lemma δ_haar : (haar G).δ P Q = dist P Q := by
  rw [δ_eq, m_haar, m_haar, dist_comm, Profile.dist_eq, Profile.mass, Profile.mass,
    ← integral_sub (P ⊔ Q).integrable (P ⊓ Q).integrable]
  simp only [Profile.sup_apply, Profile.inf_apply, max_sub_min_eq_abs]
end Conjectures.Bsd.SeedC08.Intensity

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic --- -/
open Set Function MeasureTheory Filter Topology
namespace Conjectures.Bsd.SeedC08.Profile
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
variable {G : QGroup}

variable {ι : Type*} (P Q : Profile G)
variable {S : Set (Z G)} {a b : ℝ} {z : Z G}

 

@[simp] lemma sum_apply (s : Finset ι) (f : ι → Profile G) (x : Z G) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (⟨⟨fun P => P x, rfl⟩, fun _ _ => rfl⟩ : Profile G →+ ℝ) f s

lemma finset_sup'_apply {s : Finset ι} (hs : s.Nonempty) (f : ι → Profile G) (x : Z G) :
    (s.sup' hs f) x = s.sup' hs (fun i => f i x) :=
  map_finset_sup' (⟨fun P => P x, fun _ _ => rfl⟩ : SupHom (Profile G) ℝ) hs f

lemma finset_sup_apply {s : Finset ι} (hs : s.Nonempty) (f : ι → Profile G) (x : Z G) :
    (s.sup f) x = s.sup' hs (fun i => f i x) := by
  rw [← Finset.sup'_eq_sup hs, finset_sup'_apply]

lemma lt_finset_sup_apply {s : Finset ι} {f : ι → Profile G} (ha : 0 ≤ a) :
    a < (s.sup f) z ↔ ∃ i ∈ s, a < f i z := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp [bot_eq_zero, ha]
  · rw [finset_sup_apply hs, Finset.lt_sup'_iff]

 

lemma measurableSet_support : MeasurableSet P.support := by
  rw [support]; exact P.measurable (measurableSet_singleton 0).compl

lemma isBounded_support : Bornology.IsBounded P.support :=
  P.isCompact_closure_support.isBounded.subset subset_closure

lemma support_mono {P Q : Profile G} (h : P ≤ Q) : P.support ⊆ Q.support :=
  fun z hz => Q.mem_support.mpr ((P.mem_support.mp hz).trans_le (h z))

lemma eq_zero_of_notMem_support (hz : z ∉ P.support) : P z = 0 := not_not.mp hz

@[simp] lemma support_zero : (0 : Profile G).support = ∅ := Function.support_zero

lemma support_add : (P + Q).support = P.support ∪ Q.support := by
  ext z; rcases (P.nonneg z).eq_or_lt with h | h
  · simp [← h]
  · simp [h, add_pos_of_pos_of_nonneg h (Q.nonneg z)]

lemma support_sup : (P ⊔ Q).support = P.support ∪ Q.support := by ext; simp

lemma support_inf : (P ⊓ Q).support = P.support ∩ Q.support := by ext; simp

lemma support_sub : (P - Q).support = {z | Q z < P z} := by
  ext; simp [sub_apply]

lemma disjoint_iff_support_disjoint : Disjoint P Q ↔ Disjoint P.support Q.support := by
  rw [disjoint_iff_inf_le, le_def, Set.disjoint_left]
  simp [← not_lt, not_and, bot_eq_zero]

lemma height_le_iff : P.height ≤ b ↔ ∀ z, P z ≤ b :=
  ciSup_le_iff P.bddAbove

lemma height_mono {P Q : Profile G} (h : P ≤ Q) : P.height ≤ Q.height :=
  P.height_le_iff.mpr fun z => (h z).trans (Q.le_height z)

@[simp] lemma height_zero : (0 : Profile G).height = 0 := by simp [height]

@[simp] lemma height_eq_zero : P.height = 0 ↔ P = 0 := by
  rw [← P.height_nonneg.ge_iff_eq', P.height_le_iff]
  exact nonpos_iff_eq_zero (a := P)

 

lemma scale_mono {P Q : Profile G} (h : P ≤ Q) (c : ℝ) : P.scale c ≤ Q.scale c :=
  fun z => mul_le_mul_of_nonneg_left (h z) (le_max_left ..)

lemma scale_mono_right (h : a ≤ b) : P.scale a ≤ P.scale b :=
  fun z => mul_le_mul_of_nonneg_right (max_le_max_left _ h) (P.nonneg z)

@[simp] lemma zero_scale (c : ℝ) : (0 : Profile G).scale c = 0 :=
  ext fun _ => mul_zero _

@[simp] lemma scale_one : P.scale 1 = P := Profile.ext fun _ => by simp [scale_apply]

@[simp] lemma scale_zero : P.scale 0 = 0 := Profile.ext fun _ => by simp [scale_apply]

lemma add_scale (c : ℝ) : (P + Q).scale c = P.scale c + Q.scale c :=
  ext fun _ => mul_add ..

lemma scale_add (ha : 0 ≤ a) (hb : 0 ≤ b) :
    P.scale (a + b) = P.scale a + P.scale b := by
  apply Profile.ext; intro z
  rw [scale_apply_of_nonneg _ (add_nonneg ha hb), add_apply,
    scale_apply_of_nonneg _ ha, scale_apply_of_nonneg _ hb, add_mul]

lemma scale_scale (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (P.scale a).scale b = P.scale (b * a) := by
  apply Profile.ext; intro z
  rw [scale_apply_of_nonneg _ hb, scale_apply_of_nonneg _ ha,
    scale_apply_of_nonneg _ (mul_nonneg hb ha), mul_assoc]

lemma support_scale (ha : 0 < a) : (P.scale a).support = P.support := by
  ext; simp [scale_apply_of_nonneg _ ha.le, mul_pos_iff_of_pos_left ha]

lemma scale_sup (c : ℝ) : (P ⊔ Q).scale c = P.scale c ⊔ Q.scale c :=
  ext fun _ => mul_max_of_nonneg _ _ (le_max_left ..)

lemma scale_inf (c : ℝ) : (P ⊓ Q).scale c = P.scale c ⊓ Q.scale c :=
  ext fun _ => mul_min_of_nonneg _ _ (le_max_left ..)

 

lemma rt_mono {P Q : Profile G} (h : P ≤ Q) (x : Z G) : P.rt x ≤ Q.rt x :=
  fun _ => h _

@[simp] lemma rt_one : P.rt 1 = P := Profile.ext fun _ => by simp

lemma rt_rt (x y : Z G) : (P.rt x).rt y = P.rt (x * y) := by
  apply Profile.ext; intro z; simp [mul_assoc]

@[simp] lemma rt_inv_cancel (x : Z G) : (P.rt x).rt x⁻¹ = P := by simp [rt_rt]

@[simp] lemma rt_inv_cancel' (x : Z G) : (P.rt x⁻¹).rt x = P := by simp [rt_rt]

@[simp] lemma rt_le_rt (x : Z G) : P.rt x ≤ Q.rt x ↔ P ≤ Q :=
  ⟨fun h => by simpa using rt_mono h x⁻¹, (fun h => rt_mono h x)⟩

@[simp] lemma rt_zero (x : Z G) : (0 : Profile G).rt x = 0 := rfl

lemma rt_add (x : Z G) : (P + Q).rt x = P.rt x + Q.rt x := rfl

lemma rt_sub (x : Z G) : (P - Q).rt x = P.rt x - Q.rt x := rfl

lemma rt_sup (x : Z G) : (P ⊔ Q).rt x = P.rt x ⊔ Q.rt x := rfl

lemma rt_inf (x : Z G) : (P ⊓ Q).rt x = P.rt x ⊓ Q.rt x := rfl

lemma ltv_mono {P Q : Profile G} (h : P ≤ Q) (x : Z G) : P.ltv x ≤ Q.ltv x :=
  fun _ => h _

@[simp] lemma ltv_one : P.ltv 1 = P := Profile.ext fun _ => by simp

lemma ltv_ltv (x y : Z G) : (P.ltv x).ltv y = P.ltv (y * x) := by
  apply Profile.ext; intro z; simp [mul_assoc]

@[simp] lemma ltv_inv_cancel (x : Z G) : (P.ltv x).ltv x⁻¹ = P := by simp [ltv_ltv]

@[simp] lemma ltv_inv_cancel' (x : Z G) : (P.ltv x⁻¹).ltv x = P := by simp [ltv_ltv]

@[simp] lemma ltv_le_ltv (x : Z G) : P.ltv x ≤ Q.ltv x ↔ P ≤ Q :=
  ⟨fun h => by simpa using ltv_mono h x⁻¹, (fun h => ltv_mono h x)⟩

@[simp] lemma ltv_zero (x : Z G) : (0 : Profile G).ltv x = 0 := rfl

lemma ltv_add (x : Z G) : (P + Q).ltv x = P.ltv x + Q.ltv x := rfl

lemma ltv_sub (x : Z G) : (P - Q).ltv x = P.ltv x - Q.ltv x := rfl

lemma ltv_sup (x : Z G) : (P ⊔ Q).ltv x = P.ltv x ⊔ Q.ltv x := rfl

lemma ltv_inf (x : Z G) : (P ⊓ Q).ltv x = P.ltv x ⊓ Q.ltv x := rfl

lemma rev_mono {P Q : Profile G} (h : P ≤ Q) : P.rev ≤ Q.rev :=
  fun z => mul_le_mul_of_nonneg_left (h _) z⁻¹.R_pos.le

@[simp] lemma rev_le_rev : P.rev ≤ Q.rev ↔ P ≤ Q :=
  ⟨fun h => by simpa using rev_mono h, rev_mono⟩

 
def revOrderIso : Profile G ≃o Profile G where
  toFun := rev
  invFun := rev
  left_inv := rev_rev
  right_inv := rev_rev
  map_rel_iff' := rev_le_rev _ _

lemma rev_sup : (P ⊔ Q).rev = P.rev ⊔ Q.rev := map_sup revOrderIso _ _

lemma rev_inf : (P ⊓ Q).rev = P.rev ⊓ Q.rev := map_inf revOrderIso _ _

lemma rev_sub : (P - Q).rev = P.rev - Q.rev := by
  apply Profile.ext; intro z
  rw [rev_apply, sub_apply, sub_apply, rev_apply, rev_apply,
    mul_max_of_nonneg _ _ z⁻¹.R_pos.le, mul_sub, mul_zero]

@[simp] lemma rev_inv (x : Z G) : P.rev x⁻¹ = x.R * P x := by
  rw [rev_apply, inv_inv]

lemma rev_pos : 0 < P.rev z ↔ 0 < P z⁻¹ :=
  mul_pos_iff_of_pos_left z⁻¹.R_pos

lemma rev_scale (c : ℝ) : (P.scale c).rev = P.rev.scale c :=
  ext fun _ => mul_left_comm ..

lemma rt_scale (c : ℝ) (x : Z G) : (P.scale c).rt x = (P.rt x).scale c := rfl

lemma ltv_scale (c : ℝ) (x : Z G) : (P.scale c).ltv x = (P.ltv x).scale c := rfl

lemma rt_ltv (x y : Z G) : (P.ltv x).rt y = (P.rt y).ltv x := Profile.ext fun _ => by simp [mul_assoc]

lemma rev_rt (x : Z G) : (P.rt x).rev = (P.rev.ltv x⁻¹).scale x.R := by
  apply Profile.ext; intro z
  rw [rev_apply, rt_apply, scale_apply_of_nonneg _ x.R_pos.le,
    ltv_apply, rev_apply, inv_inv, mul_inv_rev, Z.R_mul, Z.R_inv x,
    ← mul_assoc, mul_left_comm x.R, mul_inv_cancel₀ x.R_ne_zero, mul_one]

lemma rev_ltv (x : Z G) : (P.ltv x).rev = (P.rev.rt x⁻¹).scale x.R := by
  apply Profile.ext; intro z
  rw [rev_apply, ltv_apply, scale_apply_of_nonneg _ x.R_pos.le,
    rt_apply, rev_apply, inv_inv, mul_inv_rev, Z.R_mul, Z.R_inv x,
    ← mul_assoc, mul_inv_cancel_left₀ x.R_ne_zero]

 

lemma piece_le : P.piece S ≤ P := by
  by_cases h : MeasurableSet S
  · intro x
    rw [piece_apply _ h]
    exact indicator_le_self' (fun y _ => P.nonneg y) x
  · rw [piece, dite_eq_right h]; exact zero_le

lemma piece_apply_of_mem (h : MeasurableSet S) (hz : z ∈ S) : P.piece S z = P z := by
  rw [piece_apply _ h, indicator_of_mem hz]

lemma piece_apply_of_notMem (hz : z ∉ S) : P.piece S z = 0 := by
  by_cases h : MeasurableSet S
  · rw [piece_apply _ h, indicator_of_notMem hz]
  · rw [piece, dite_eq_right h, zero_apply]

lemma support_piece (h : MeasurableSet S) : (P.piece S).support = S ∩ P.support := by
  ext x; by_cases hx : x ∈ S <;> simp [piece_apply _ h, hx]

lemma piece_add_piece_compl (h : MeasurableSet S) : P.piece S + P.piece Sᶜ = P := Profile.ext fun x => by by_cases hx : x ∈ S <;> simp [piece_apply _ h, piece_apply _ h.compl, hx]

lemma step_apply_of_mem (hm : MeasurableSet S) (hs : Bornology.IsBounded S)
    (hb : 0 ≤ b) (hz : z ∈ S) : step S b z = b := by
  rw [step_apply_of_nonneg hm hs hb, indicator_of_mem hz]

lemma step_apply_of_notMem (hz : z ∉ S) (b : ℝ) : step S b z = 0 := by
  by_cases h : MeasurableSet S ∧ Bornology.IsBounded S
  · rw [step_apply h.1 h.2, indicator_of_notMem hz]
  · rw [step, dite_eq_right h, zero_apply]

lemma step_apply_le (hb : 0 ≤ b) (S : Set (Z G)) (z : Z G) : step S b z ≤ b := by
  by_cases h : MeasurableSet S ∧ Bornology.IsBounded S
  · rw [step_apply_of_nonneg h.1 h.2 hb]
    exact indicator_le_self' (fun _ _ => hb) z
  · rw [step, dite_eq_right h, zero_apply]; exact hb

lemma support_step_subset : (step S b).support ⊆ S :=
  fun _ hz => by_contra fun hz' => hz (step_apply_of_notMem hz' _)

lemma support_step (hm : MeasurableSet S) (hs : Bornology.IsBounded S)
    (hb : 0 < b) : (step S b).support = S :=
  support_step_subset.antisymm fun z hz => by rw [mem_support, step_apply_of_mem hm hs hb.le hz]; exact hb

@[simp] lemma step_zero : step S 0 = 0 :=
  le_antisymm (step_apply_le le_rfl _) zero_le

lemma le_step (hm : MeasurableSet S) (hs : Bornology.IsBounded S) (hsupp : P.support ⊆ S)
    (hb : ∀ z, P z ≤ b) : P ≤ step S b := by
  intro z
  by_cases hz : z ∈ P.support
  · rw [step_apply_of_mem hm hs ((P.nonneg z).trans (hb z)) (hsupp hz)]
    exact hb z
  · rw [P.eq_zero_of_notMem_support hz]
    exact (step S b).nonneg z

lemma step_le (h : ∀ z ∈ S, b ≤ P z) : step S b ≤ P := by
  by_cases hs : MeasurableSet S ∧ Bornology.IsBounded S
  · intro z
    rw [step_apply hs.1 hs.2]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]; exact max_le (P.nonneg z) (h z hz)
    · rw [indicator_of_notMem hz]; exact P.nonneg z
  · rw [step, dite_eq_right hs]; exact zero_le

 

namespace ThinAt
variable {P Q : Profile G}

lemma height_le (h : P.ThinAt z b) : P.height ≤ b := P.height_le_iff.mpr h.le

lemma nonneg (h : P.ThinAt z b) : 0 ≤ b := P.height_nonneg.trans h.height_le

lemma support_subset (h : P.ThinAt z b) :
    P.support ⊆ Metric.closedBall z b := fun _ hx => h.dist_le (P.mem_support.mp hx)

lemma of_le (h : P.ThinAt z b) (hle : Q ≤ P) : Q.ThinAt z b :=
  ⟨fun x => (hle x).trans (h.le x), fun {_} hx => h.dist_le (hx.trans_le (hle _))⟩

lemma mono (h : P.ThinAt z a) (hle : a ≤ b) : P.ThinAt z b :=
  ⟨fun x => (h.le x).trans hle, fun hx => (h.dist_le hx).trans hle⟩

lemma rt (h : P.ThinAt z b) (x : Z G) : (P.rt x).ThinAt (z * x) b := by
  refine ⟨fun _ => h.le _, ?_⟩
  intro y hy
  rw [rt_apply] at hy
  rw [← dist_mul_right _ _ x⁻¹, mul_inv_cancel_right]
  exact h.dist_le hy

end ThinAt

 

@[simp] lemma lsc_zero : (0 : Profile G).Lsc := lowerSemicontinuous_const

lemma lsc_step (ho : IsOpen S) (b : ℝ) : (step S b).Lsc := by
  by_cases hs : Bornology.IsBounded S
  · rw [step, dite_eq_left (And.intro ho.measurableSet hs)]
    exact ho.lowerSemicontinuous_indicator (le_max_left ..)
  · rw [step, dite_eq_right (fun h => hs h.2)]
    exact lsc_zero

namespace Lsc
variable {P Q : Profile G}

lemma lowerSemicontinuous (h : P.Lsc) : LowerSemicontinuous P := h

lemma isOpen_support (h : P.Lsc) : IsOpen P.support := by
  have hS : P.support = P.toFun ⁻¹' Ioi 0 := Set.ext fun _ => P.mem_support
  rw [hS]
  exact h.lowerSemicontinuous.isOpen_preimage _

lemma add (h : P.Lsc) (g : Q.Lsc) : (P + Q).Lsc := h.lowerSemicontinuous.add g
lemma sup (h : P.Lsc) (g : Q.Lsc) : (P ⊔ Q).Lsc := h.lowerSemicontinuous.sup g
lemma inf (h : P.Lsc) (g : Q.Lsc) : (P ⊓ Q).Lsc := h.lowerSemicontinuous.inf g

lemma pull (h : P.Lsc) (e : Z G ≃ₜ Z G) : (P.pull e).Lsc :=
  h.lowerSemicontinuous.comp e.continuous

lemma weight (h : P.Lsc) {w : Z G → ℝ} (hw : Continuous w) (h0 : ∀ x, 0 ≤ w x) :
    (P.weight w hw h0).Lsc := by
  intro x b hb
  change b < w x * P x at hb
  rcases (h0 x).eq_or_lt with he | he
  · rw [← he, zero_mul] at hb
    exact Eventually.of_forall fun y => hb.trans_le ((P.weight w hw h0).nonneg y)
  obtain ⟨c, hbc, hc⟩ := exists_between ((div_lt_iff₀' he).mpr hb)
  have he' : ∀ᶠ y in 𝓝 x, b < w y * c :=
    (hw.mul continuous_const).continuousAt.eventually
      (lt_mem_nhds ((div_lt_iff₀' he).mp hbc))
  filter_upwards [h x c hc, he'] with y hy hy'
  exact hy'.trans_le (mul_le_mul_of_nonneg_left (le_of_lt hy) (h0 y))

lemma scale (h : P.Lsc) (c : ℝ) : (P.scale c).Lsc := h.weight _ _
lemma rt (h : P.Lsc) (x : Z G) : (P.rt x).Lsc := h.pull _
lemma ltv (h : P.Lsc) (x : Z G) : (P.ltv x).Lsc := h.pull _
lemma rev (h : P.Lsc) : P.rev.Lsc := (h.weight _ _).pull _

end Lsc

lemma lsc_finset_sup {s : Finset ι} {f : ι → Profile G} (h : ∀ i ∈ s, (f i).Lsc) :
    (s.sup f).Lsc :=
  Finset.sup_induction (p := Lsc) lsc_zero (fun _ h _ => h.sup) h

end Conjectures.Bsd.SeedC08.Profile

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass --- -/
open Set Function MeasureTheory Filter Topology
namespace Conjectures.Bsd.SeedC08.Profile
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
variable {G : QGroup}

variable {ι : Type*} (P Q T : Profile G)
variable {S : Set (Z G)} {a b : ℝ}

 



lemma mass_eq_zero_iff : P.mass = 0 ↔ P.toFun =ᵐ[kappa G] 0 :=
  integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall P.nonneg) P.integrable

@[simp] lemma mass_zero : (0 : Profile G).mass = 0 := integral_zero _ _

lemma Lsc.mass_pos {P : Profile G} (h : P.Lsc) (hne : P ≠ 0) : 0 < P.mass := by
  apply (integral_pos_iff_support_of_nonneg P.nonneg P.integrable).mpr
  apply h.isOpen_support.measure_pos (kappa G)
  by_contra h'
  exact hne (ext fun z => P.eq_zero_of_notMem_support (fun hz => h' ⟨z, hz⟩))

@[simp] lemma mass_add : (P + Q).mass = P.mass + Q.mass :=
  integral_add P.integrable Q.integrable

lemma mass_sum (s : Finset ι) (f : ι → Profile G) :
    (∑ i ∈ s, f i).mass = ∑ i ∈ s, (f i).mass :=
  map_sum (⟨⟨mass, mass_zero⟩, mass_add⟩ : Profile G →+ ℝ) f s

lemma mass_sub {P Q : Profile G} (h : Q ≤ P) :
    (P - Q).mass = P.mass - Q.mass :=
  eq_sub_of_add_eq (by rw [← mass_add, tsub_add_cancel_of_le h])

lemma mass_scale (c : ℝ) : (P.scale c).mass = max 0 c * P.mass :=
  integral_const_mul _ P

lemma mass_scale_of_nonneg (ha : 0 ≤ a) : (P.scale a).mass = a * P.mass := by
  rw [mass_scale, max_eq_right ha]

lemma mass_piece (h : MeasurableSet S) :
    (P.piece S).mass = ∫ z in S, P z ∂kappa G := by
  simp only [mass, piece_apply _ h, integral_indicator h]

lemma mass_step (hm : MeasurableSet S) (hs : Bornology.IsBounded S) (b : ℝ) :
    (step S b).mass = (kappa G).real S * max 0 b := by
  simp only [mass, step_apply hm hs, integral_indicator hm, setIntegral_const, smul_eq_mul]

lemma mass_step_of_nonneg (hm : MeasurableSet S) (hs : Bornology.IsBounded S) (hb : 0 ≤ b) :
    (step S b).mass = (kappa G).real S * b := by
  rw [mass_step hm hs, max_eq_right hb]

@[simp] lemma mass_rt (x : Z G) : (P.rt x).mass = P.mass :=
  integral_mul_right_eq_self P x⁻¹

@[simp] lemma mass_ltv (x : Z G) : (P.ltv x).mass = P.mass :=
  integral_mul_left_eq_self P x⁻¹

lemma mass_sub_eq_zero_iff :
    (P - Q).mass = 0 ↔ P.toFun ≤ᵐ[kappa G] Q := by
  rw [mass_eq_zero_iff]
  unfold EventuallyLE EventuallyEq
  simp [sub_apply]

 

@[simp] lemma mass_rev : P.rev.mass = P.comass :=
  integral_inv_eq_self (fun z => z.R * P z) _

@[simp] lemma comass_rev : P.rev.comass = P.mass := by rw [← mass_rev, rev_rev]



@[simp] lemma comass_zero : (0 : Profile G).comass = 0 := by rw [← mass_rev, rev_zero, mass_zero]

@[simp] lemma comass_add : (P + Q).comass = P.comass + Q.comass := by
  rw [← mass_rev, rev_add, mass_add, mass_rev, mass_rev]

lemma comass_sum (s : Finset ι) (f : ι → Profile G) :
    (∑ i ∈ s, f i).comass = ∑ i ∈ s, (f i).comass :=
  map_sum (⟨⟨comass, comass_zero⟩, comass_add⟩ : Profile G →+ ℝ) f s

lemma comass_sub {P Q : Profile G} (h : Q ≤ P) :
    (P - Q).comass = P.comass - Q.comass :=
  eq_sub_of_add_eq (by rw [← comass_add, tsub_add_cancel_of_le h])

lemma comass_scale (c : ℝ) : (P.scale c).comass = max 0 c * P.comass := by
  rw [← mass_rev, rev_scale, mass_scale, mass_rev]

lemma comass_scale_of_nonneg (ha : 0 ≤ a) : (P.scale a).comass = a * P.comass := by
  rw [comass_scale, max_eq_right ha]

@[simp] lemma comass_rt (x : Z G) : (P.rt x).comass = x.R * P.comass := by
  rw [← mass_rev, rev_rt, mass_scale_of_nonneg _ x.R_pos.le, mass_ltv, mass_rev]

@[simp] lemma comass_ltv (x : Z G) : (P.ltv x).comass = x.R * P.comass := by
  rw [← mass_rev, rev_ltv, mass_scale_of_nonneg _ x.R_pos.le, mass_rt, mass_rev]

lemma comass_le (h : ∀ z ∈ P.support, z.R ≤ b) : P.comass ≤ b * P.mass := by
  rw [mass, ← integral_const_mul]
  refine integral_mono P.integrable_R (P.integrable.const_mul _) (fun z => ?_)
  by_cases hz : P z = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_right (h z hz) (P.nonneg z)

lemma le_comass (h : ∀ z ∈ P.support, a ≤ z.R) : a * P.mass ≤ P.comass := by
  rw [mass, ← integral_const_mul]
  refine integral_mono (P.integrable.const_mul _) P.integrable_R (fun z => ?_)
  by_cases hz : P z = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_right (h z hz) (P.nonneg z)

 

lemma dist_eq_mass_sub_add_mass_sub : dist P Q = (P - Q).mass + (Q - P).mass := by
  rw [dist_eq, ← mass_add]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [add_apply, sub_apply, sub_apply, ← posPart_add_negPart, ← neg_sub (P z)]
  rfl

lemma dist_eq_mass_sub_of_le {P Q : Profile G} (h : Q ≤ P) :
    dist P Q = P.mass - Q.mass := by
  rw [dist_eq_mass_sub_add_mass_sub, tsub_eq_zero_of_le h, mass_zero, add_zero, mass_sub h]

@[simp] lemma dist_zero : dist P 0 = P.mass := by
  rw [dist_eq_mass_sub_of_le zero_le, mass_zero, sub_zero]

@[simp] lemma zero_dist : dist 0 P = P.mass := by rw [dist_comm, dist_zero]

lemma dist_eq_zero_iff : dist P Q = 0 ↔ P.toFun =ᵐ[kappa G] Q := by
  rw [dist_eq_mass_sub_add_mass_sub, add_eq_zero_iff_of_nonneg (mass_nonneg _) (mass_nonneg _), mass_sub_eq_zero_iff, mass_sub_eq_zero_iff]
  exact ⟨fun h => h.1.antisymm h.2, fun h => ⟨h.le, h.symm.le⟩⟩

lemma abs_mass_sub_le_dist : |P.mass - Q.mass| ≤ dist P Q := by
  simpa only [dist_zero] using abs_dist_sub_le P Q 0

lemma continuous_mass : Continuous (mass (G := G)) := by
  simpa only [dist_zero, id_eq] using
    (continuous_id.dist (continuous_const (y := (0 : Profile G))))

@[simp] lemma dist_rt (x : Z G) : dist (P.rt x) (Q.rt x) = dist P Q := by
  rw [dist_eq_mass_sub_add_mass_sub, ← rt_sub, ← rt_sub, mass_rt, mass_rt,
    dist_eq_mass_sub_add_mass_sub]

@[simp] lemma dist_ltv (x : Z G) : dist (P.ltv x) (Q.ltv x) = dist P Q := by
  rw [dist_eq_mass_sub_add_mass_sub, ← ltv_sub, ← ltv_sub, mass_ltv, mass_ltv,
    dist_eq_mass_sub_add_mass_sub]

lemma dist_rev_le (hp : ∀ z ∈ P.support, z.R ≤ b) (hq : ∀ z ∈ Q.support, z.R ≤ b) :
    dist P.rev Q.rev ≤ b * dist P Q := by
  rw [dist_eq_mass_sub_add_mass_sub, ← rev_sub, ← rev_sub, mass_rev, mass_rev,
    dist_eq_mass_sub_add_mass_sub P Q, mul_add]
  exact add_le_add (comass_le _ <| fun z h => hp z (support_mono tsub_le_self h))
    (comass_le _ <| fun z h => hq z (support_mono tsub_le_self h))

lemma continuousOn_rev (h : Bornology.IsBounded S) :
    ContinuousOn rev {P | P.support ⊆ S} := by
  obtain ⟨b, hb⟩ := h.isCompact_closure.bddAbove_image Z.continuous_R.continuousOn
  apply LipschitzOnWith.continuousOn (K := b.toNNReal)
  refine LipschitzOnWith.of_dist_le_mul fun P hp Q hq =>
    dist_rev_le _ _ (fun z h => ?_) (fun z h => ?_)
  · exact le_trans (hb ⟨z, subset_closure (hp h), rfl⟩) (le_max_left ..)
  · exact le_trans (hb ⟨z, subset_closure (hq h), rfl⟩) (le_max_left ..)

lemma continuousOn_comass (h : Bornology.IsBounded S) :
    ContinuousOn comass {P | P.support ⊆ S} :=
  (continuous_mass.comp_continuousOn (continuousOn_rev h)).congr fun _ _ => (mass_rev _).symm

lemma dist_scale (c : ℝ) : dist (P.scale c) (Q.scale c) = max 0 c * dist P Q := by
  rw [dist_eq, dist_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [scale_apply, scale_apply, ← mul_sub, abs_mul, abs_of_nonneg (le_max_left _ _)]

lemma dist_scale_left_le (a b : ℝ) :
    dist (P.scale a) (P.scale b) ≤ |a - b| * P.mass := by
  rw [dist_eq, mass, ← integral_const_mul]
  refine integral_mono (((P.scale a).integrable.sub (P.scale b).integrable).abs)
    (P.integrable.const_mul _) (fun z => ?_)
  rw [scale_apply, scale_apply, ← sub_mul, abs_mul, abs_of_nonneg (P.nonneg z)]
  apply mul_le_mul_of_nonneg_right _ (P.nonneg z)
  rw [max_comm _ a, max_comm _ b]
  exact abs_max_sub_max_le_abs a b 0

lemma dist_scale_le (a b : ℝ) :
    dist (P.scale a) (Q.scale b) ≤ |a - b| * P.mass + max 0 b * dist P Q :=
  (dist_triangle _ (P.scale b) _).trans
    (add_le_add (dist_scale_left_le ..) (dist_scale ..).le)

lemma continuous_scale {X : Type*} [TopologicalSpace X] {p : X → Profile G} {c : X → ℝ}
    (hp : Continuous p) (hc : Continuous c) :
    Continuous fun x => (p x).scale (c x) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_scale_le ..) ?_
  have : Continuous (fun y => |c y - c x| * (p y).mass + max 0 (c x) * dist (p y) (p x)) := ((hc.sub continuous_const).abs.mul (continuous_mass.comp hp)).add (continuous_const.mul (hp.dist continuous_const))
  simpa using this.tendsto x

lemma dist_mono {P Q T U : Profile G}
    (h : ∀ z, |P z - Q z| ≤ |T z - U z|) : dist P Q ≤ dist T U := by
  rw [dist_eq, dist_eq]
  exact integral_mono (P.integrable.sub Q.integrable).abs
    (T.integrable.sub U.integrable).abs h

lemma dist_piece_le : dist (P.piece S) (Q.piece S) ≤ dist P Q := by
  by_cases hs : MeasurableSet S
  · apply dist_mono
    intro z
    rw [piece_apply _ hs, piece_apply _ hs]
    by_cases hz : z ∈ S <;> simp [hz]
  · simp [piece, hs]

instance : IsIsometricVAdd (Profile G) (Profile G) where
  isometry_vadd p :=
    Isometry.of_dist_eq fun x y => by
      change dist (p + x) (p + y) = _
      rw [dist_eq, dist_eq]
      simp

private lemma continuous_bin (op : Profile G → Profile G → Profile G)
    (hl : ∀ x y z, dist (op x z) (op y z) ≤ dist x y)
    (hr : ∀ x y z, dist (op z x) (op z y) ≤ dist x y) :
    Continuous fun p : Profile G × Profile G => op p.1 p.2 :=
  continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun z => LipschitzWith.of_dist_le_mul fun x y => by simpa using hr x y z)
    (fun z => (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using hl x y z).continuous)

instance : ContinuousAdd (Profile G) :=
  ⟨continuous_bin _ (fun _ _ _ => (dist_add_right ..).le) (fun _ _ _ => (dist_add_left ..).le)⟩

lemma dist_sup_right_le : dist (P ⊔ T) (Q ⊔ T) ≤ dist P Q :=
  dist_mono fun _ => abs_sup_sub_sup_le_abs ..

lemma dist_sup_left_le : dist (T ⊔ P) (T ⊔ Q) ≤ dist P Q := by
  rw [sup_comm T P, sup_comm T Q]; exact dist_sup_right_le ..

instance : ContinuousSup (Profile G) :=
  ⟨continuous_bin _ dist_sup_right_le dist_sup_left_le⟩

lemma dist_inf_right_le : dist (P ⊓ T) (Q ⊓ T) ≤ dist P Q :=
  dist_mono fun _ => abs_inf_sub_inf_le_abs ..

lemma dist_inf_left_le : dist (T ⊓ P) (T ⊓ Q) ≤ dist P Q := by
  rw [inf_comm T P, inf_comm T Q]; exact dist_inf_right_le ..

instance : ContinuousInf (Profile G) :=
  ⟨continuous_bin _ dist_inf_right_le dist_inf_left_le⟩

lemma dist_sub_right_le : dist (P - T) (Q - T) ≤ dist P Q := by
  refine dist_mono fun z => ?_
  rw [sub_apply, sub_apply]
  simpa using abs_max_sub_max_le_abs (P z - T z) (Q z - T z) 0

lemma dist_sub_left_le : dist (T - P) (T - Q) ≤ dist P Q := by
  refine dist_mono fun z => ?_
  rw [sub_apply, sub_apply, abs_sub_comm (P z)]
  simpa using abs_max_sub_max_le_abs (T z - P z) (T z - Q z) 0

instance : ContinuousSub (Profile G) :=
  ⟨continuous_bin _ dist_sub_right_le dist_sub_left_le⟩

lemma tendsto_of_dominated {s : ℕ → Profile G} (B : Profile G)
    (h : ∀ n, s n ≤ B) (ht : ∀ z, Tendsto (fun n => s n z) atTop (𝓝 (P z))) :
    Tendsto s atTop (𝓝 P) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq]
  rw [← integral_zero (Z G) ℝ (μ := kappa G)]
  refine tendsto_integral_of_dominated_convergence (B + P)
    (fun n => ((s n).integrable.sub P.integrable).abs.aestronglyMeasurable)
    (B + P).integrable
    (fun n => Eventually.of_forall fun z => ?_)
    (Eventually.of_forall fun z => ?_)
  · rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans <| add_le_add
      ((abs_of_nonneg ((s n).nonneg z)).le.trans (h n z)) (abs_of_nonneg (P.nonneg z)).le
  · simpa using ((ht z).sub_const (P z)).abs

end Conjectures.Bsd.SeedC08.Profile

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Profile.Below --- -/
open Set Filter
open scoped Topology

namespace Conjectures.Bsd.SeedC08.Profile
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
variable {G : QGroup} {P Q R S : Profile G}

 
lemma Lsc.isOpen_under (h : P.Lsc) :
    IsOpen {p : Z G × ℝ | p.2 < P p.1} := by
  rw [isOpen_iff_mem_nhds]
  rintro p (hp : p.2 < P p.1)
  obtain ⟨t, hp, hq⟩ := exists_between hp
  filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hp),
    continuous_fst.continuousAt.eventually (h p.1 t hq)]
    with q h₁ h₂
  exact h₁.trans h₂

lemma mk_mem_closure_hypo {x : Z G} (h : 0 < P x) :
    (x, P x) ∈ closure P.hypo := by
  have H : MapsTo (Prod.mk x) (Ico (0 : ℝ) (P x)) P.hypo := fun _ hp => hp
  apply H.closure (by fun_prop)
  rw [closure_Ico h.ne]
  exact ⟨h.le, le_rfl⟩

lemma nonneg_of_mem_closure_hypo {p : Z G × ℝ} (hp : p ∈ closure P.hypo) :
    0 ≤ p.2 :=
  (isClosed_le continuous_const continuous_snd).closure_subset
    (closure_mono (s := P.hypo) (t := {q | 0 ≤ q.2}) (fun _ h => And.left h) hp)

lemma hypo_subset_iff : P.hypo ⊆ Q.hypo ↔ P ≤ Q := by
  refine ⟨fun h x => le_of_not_gt fun hlt => ?_, fun h => hypo_mono h⟩
  exact lt_irrefl (Q x) (h (a := (x, Q x)) ⟨Q.nonneg x, hlt⟩).2

@[simp] lemma zero_compactlyBelow (P : Profile G) : (Profile.CompactlyBelow (0) (P)) := by
  simp [CompactlyBelow]

namespace CompactlyBelow

lemma le (h : (Profile.CompactlyBelow (P) (Q))) : P ≤ Q := hypo_subset_iff.mp (subset_closure.trans h)

lemma eval_lt (h : (Profile.CompactlyBelow (P) (Q))) {x : Z G} (hx : 0 < P x) : P x < Q x :=
  (h (mk_mem_closure_hypo hx)).2

lemma of_le_left (h : (Profile.CompactlyBelow (P) (Q))) (hle : R ≤ P) : (Profile.CompactlyBelow (R) (Q)) :=
  (closure_mono (hypo_mono hle)).trans h

lemma trans_le (h : (Profile.CompactlyBelow (P) (Q))) (hle : Q ≤ R) : (Profile.CompactlyBelow (P) (R)) :=
  Set.Subset.trans h (hypo_mono hle)

lemma trans (h : (Profile.CompactlyBelow (P) (Q))) (h' : (Profile.CompactlyBelow (Q) (R))) : (Profile.CompactlyBelow (P) (R)) := h.trans_le h'.le

lemma sup_left (h : (Profile.CompactlyBelow (P) (R))) (h' : (Profile.CompactlyBelow (Q) (R))) : Profile.CompactlyBelow (P ⊔ Q) R := by
  rw [CompactlyBelow, hypo_sup, closure_union]
  exact union_subset h h'

lemma inf_right (h : (Profile.CompactlyBelow (P) (Q))) (h' : (Profile.CompactlyBelow (P) (R))) : Profile.CompactlyBelow P (Q ⊓ R) := by
  rw [CompactlyBelow, hypo_inf]
  exact subset_inter h h'

lemma sup (h : (Profile.CompactlyBelow (P) (Q))) (h' : (Profile.CompactlyBelow (R) (S))) : Profile.CompactlyBelow (P ⊔ R) (Q ⊔ S) :=
  (h.trans_le le_sup_left).sup_left (h'.trans_le le_sup_right)

lemma inf (h : (Profile.CompactlyBelow (P) (Q))) (h' : (Profile.CompactlyBelow (R) (S))) : Profile.CompactlyBelow (P ⊓ R) (Q ⊓ S) :=
  (h.of_le_left inf_le_left).inf_right (h'.of_le_left inf_le_right)

lemma slack (h : (Profile.CompactlyBelow (P) (Q))) (hl : Q.Lsc) :
    ∃ δ > 0, ∀ ⦃x y⦄, 0 < P x → dist x y ≤ δ → P x + δ ≤ Q y := by
  obtain ⟨δ, hd, hd'⟩ :=
    P.isCompact_closure_hypo.exists_cthickening_subset_open hl.isOpen_under (fun _ hp => (h hp).2)
  refine ⟨δ, hd, fun x y hx hxy => le_of_lt ?_⟩
  have he : dist (y, P x + δ) (x, P x) ≤ δ := by
    simpa only [Prod.dist_eq, dist_comm y x, max_le_iff, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd] using And.intro hxy (le_refl δ)
  exact hd' (Metric.mem_cthickening_of_dist_le _ _ _ _ (mk_mem_closure_hypo hx) he)

lemma of_slack {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ ⦃x y⦄, 0 < P x → dist x y ≤ δ → P x + δ ≤ Q y) :
    (Profile.CompactlyBelow (P) (Q)) := by
  intro p hp
  refine ⟨nonneg_of_mem_closure_hypo hp, ?_⟩
  obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.mp hp δ hδ
  rw [Prod.dist_eq, max_lt_iff] at hpq
  have hi := h (x := q.1) (y := p.1) (hq.1.trans_lt hq.2) (by rw [dist_comm]; exact hpq.1.le)
  have hj := hq.2
  have hk := (Real.dist_eq _ _ ▸ hpq.2 : |p.2 - q.2| < δ)
  linarith [le_abs_self (p.2 - q.2)]

lemma pull (h : (Profile.CompactlyBelow (P) (Q))) (e : Z G ≃ₜ Z G) : (Profile.CompactlyBelow (P.pull e) (Q.pull e)) := by
  let f (p : Z G × ℝ) := (e p.1, p.2)
  have hf : MapsTo f (P.pull e).hypo P.hypo := fun _ hp => hp
  intro _ hp
  exact h (hf.closure ((e.continuous.comp continuous_fst).prodMk continuous_snd) hp)

lemma rt (h : (Profile.CompactlyBelow (P) (Q))) (x : Z G) : (Profile.CompactlyBelow (P.rt x) (Q.rt x)) := h.pull _

lemma ltv (h : (Profile.CompactlyBelow (P) (Q))) (x : Z G) : (Profile.CompactlyBelow (P.ltv x) (Q.ltv x)) := h.pull _

lemma weight (h : (Profile.CompactlyBelow (P) (Q))) (w : Z G → ℝ) (hw : Continuous w) (h0 : ∀ x, 0 < w x) :
    (Profile.CompactlyBelow (P.weight w hw (fun x => (h0 x).le)) (Q.weight w hw (fun x => (h0 x).le))) := by
  let f (p : Z G × ℝ) := (p.1, p.2 / w p.1)
  have hc : Continuous f :=
    continuous_fst.prodMk (continuous_snd.div (hw.comp continuous_fst) (fun _ => (h0 _).ne'))
  have he (P : Profile G) (p : Z G × ℝ) :
      p ∈ (P.weight w hw (fun x => (h0 x).le)).hypo ↔ f p ∈ P.hypo := by
    change 0 ≤ _ ∧ _ < w p.1 * P p.1 ↔ 0 ≤ _ / _ ∧ _ / _ < _
    rw [le_div_iff₀ (h0 _), zero_mul, div_lt_iff₀' (h0 _)]
  have hf : MapsTo f (P.weight w hw (fun x => (h0 x).le)).hypo P.hypo := fun _ => (he _ _).mp
  intro _ hp
  exact (he _ _).mpr (h (hf.closure hc hp))

lemma rev (h : (Profile.CompactlyBelow (P) (Q))) : (Profile.CompactlyBelow (P.rev) (Q.rev)) :=
  (h.weight _ Z.continuous_R (fun x => x.R_pos)).pull _

lemma scale (h : (Profile.CompactlyBelow (P) (Q))) (c : ℝ) : (Profile.CompactlyBelow (P.scale c) (Q.scale c)) := by
  by_cases hc : 0 < c
  · exact h.weight _ continuous_const (fun _ => hc.trans_le (le_max_right ..))
  · have he : P.scale c = 0 := Profile.ext fun _ => by simp [scale_apply, max_eq_left (not_lt.mp hc)]
    simp [he]

lemma finset_sup_left {ι : Type*} {s : Finset ι} {f : ι → Profile G}
    (h : ∀ i ∈ s, (Profile.CompactlyBelow (f i) (P))) : (Profile.CompactlyBelow (s.sup f) (P)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact zero_compactlyBelow _
  | @insert a s ha ih =>
    rw [Finset.sup_insert]
    exact (h a (by simp)).sup_left (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

 
lemma freq_slack (h : (Profile.CompactlyBelow (P) (Q))) (hl : Q.Lsc) :
    ∃ δ > 0, ∀ ⦃x y⦄, 0 < P x → dist x y ≤ δ →
      x.R * P x + δ ≤ x.R * Q y ∧ y.R * P x + δ ≤ y.R * Q y := by
  obtain ⟨r, hr, hr'⟩ := Q.isCompact_closure_support.exists_forall_le'
    Z.continuous_R.continuousOn (fun z _ => z.R_pos)
  obtain ⟨δ, hd, hd'⟩ := h.slack hl
  refine ⟨min δ (r * δ), lt_min hd (mul_pos hr hd), fun x y hx hxy => ?_⟩
  have hi := hd' hx (hxy.trans (min_le_left ..))
  have hx' := hx.trans_le (h.le x)
  have hy' : 0 < Q y := (add_pos hx hd).trans_le hi
  have aux (z : Z G) (hz : 0 < Q z) :
      z.R * P x + min δ (r*δ) ≤ z.R * Q y := by
    calc
      _ ≤ z.R * P x + z.R * δ := by
        gcongr
        exact (min_le_right ..).trans (mul_le_mul_of_nonneg_right
          (hr' z (subset_closure (Q.mem_support.mpr hz))) hd.le)
      _ = z.R * (P x + δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi z.R_pos.le
  exact ⟨aux _ hx', aux _ hy'⟩

end CompactlyBelow

namespace Rect

lemma rev (h : P.Rect R S) : P.rev.Rect S R := by
  intro x y hx hy
  have hxy := h hy hx
  rw [add_comm, show y * x⁻¹ = (x * y⁻¹)⁻¹ by simp, rev_inv,
    ← mul_assoc, Z.R_mul, Z.R_inv]
  rwa [show y.R * (x.R * y.R⁻¹) = x.R by rw [mul_left_comm,
    mul_inv_cancel₀ y.R_ne_zero, mul_one]]

lemma rt (h : P.Rect R S) (z : Z G) : P.Rect (R.rt z) (S.rt z) := by
  intro x y hx hy
  suffices x.R * z⁻¹.R * R.rt z x + y.R * z⁻¹.R * S.rt z y
      ≤ y.R * z⁻¹.R * P (y * x⁻¹) by
    apply le_of_mul_le_mul_left _ z⁻¹.R_pos
    convert this using 1 <;> first | rfl | ring
  rw [← Z.R_mul, ← Z.R_mul, show y * x⁻¹ = (y*z⁻¹) * (x*z⁻¹)⁻¹ by group]
  exact h hx hy

lemma mono (h : P.Rect R S) (hle : P ≤ Q) : Q.Rect R S :=
  fun {_ y} hx hy => (h hx hy).trans (mul_le_mul_of_nonneg_left (hle _) y.R_pos.le)

end Rect

lemma CompactlyBelow.thin_rect (h : (Profile.CompactlyBelow (Q) (P))) (hl : P.Lsc) :
    ∃ δ > 0, ∀ ⦃z : Z G⦄ ⦃F : Profile G⦄, F.ThinAt z δ → P.Rect F (Q.rt z) := by
  obtain ⟨δ, hd, hd'⟩ := h.freq_slack hl
  refine ⟨δ, hd, fun z F hF x y hx hy => ?_⟩
  have hdxy : dist (y*z⁻¹) (y*x⁻¹) ≤ δ := by
    rw [dist_mul_left, dist_inv_inv, dist_comm]
    exact hF.dist_le hx
  have hi :=
    (hd' (x := y*z⁻¹) (y := y*x⁻¹) hy hdxy).2
  have he : x.R * (y*x⁻¹).R = y.R := by
    rw [Z.R_mul, Z.R_inv, mul_left_comm, mul_inv_cancel₀ x.R_ne_zero, mul_one]
  have hh := mul_le_mul_of_nonneg_left hi x.R_pos.le
  rw [mul_add, ← mul_assoc, he, ← mul_assoc, he] at hh
  rw [rt_apply, add_comm]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hF.le _) x.R_pos.le)) hh

end Conjectures.Bsd.SeedC08.Profile

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Profile.Dense --- -/
open Set Function MeasureTheory Filter Topology
namespace Conjectures.Bsd.SeedC08.Profile
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
variable {G : QGroup}

variable {X : Type*} [TopologicalSpace X]

 
theorem dense_continuous : Dense {P : Profile G | Continuous P} := by
  rw [Metric.dense_iff]
  intro P ε hε
  obtain ⟨f, hf, hPf, hc, hi⟩ :=
    P.integrable.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  let Q : Profile G :=
    ⟨fun z => |f z|, fun _ => abs_nonneg _, hc.abs.measurable,
      hc.abs.bddAbove_range_of_hasCompactSupport hf.abs, hf.abs⟩
  refine ⟨Q, ?_, hc.abs⟩
  rw [Metric.mem_ball, dist_comm, dist_eq]
  refine lt_of_le_of_lt (le_trans ?_ hPf) (half_lt_self hε)
  refine integral_mono (P.integrable.sub Q.integrable).abs (P.integrable.sub hi).norm (fun z => ?_)
  simpa only [abs_of_nonneg (P.nonneg z), Real.norm_eq_abs] using
    abs_abs_sub_abs_le_abs_sub (P z) (f z)

theorem isometry_toL1 : Isometry (toL1 (G := G)) := fun _ _ => rfl

theorem toL1_pull (P : Profile G) (e : Z G ≃ₜ Z G)
    (he : MeasurePreserving e (kappa G) (kappa G)) :
    (P.pull e).toL1 = Lp.compMeasurePreserving e he P.toL1 :=
  Lp.ext <| (P.pull e).coeFn_toL1.trans <| EventuallyEq.symm <|
    (Lp.coeFn_compMeasurePreserving P.toL1 he).trans <|
      P.coeFn_toL1.comp_tendsto he.quasiMeasurePreserving.tendsto_ae

theorem continuous_pull {P : X → Profile G} (hP : Continuous P) (e : X → (Z G ≃ₜ Z G))
    (hc : Continuous fun x : X × Z G => e x.1 x.2)
    (he : ∀ x, MeasurePreserving (e x) (kappa G) (kappa G)) :
    Continuous fun x => (P x).pull (e x) := by
  have hc' : Continuous fun x => (⟨e x, (e x).continuous⟩ : C(Z G, Z G)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ hc
  apply isometry_toL1.isUniformInducing.isInducing.continuous_iff.mpr
  exact ((isometry_toL1.continuous.comp hP).compMeasurePreservingLp hc' he
    ENNReal.one_ne_top).congr fun x => ((P x).toL1_pull (e x) (he x)).symm

theorem continuous_rt {P : X → Profile G} {y : X → Z G}
    (hP : Continuous P) (hy : Continuous y) :
    Continuous fun x => (P x).rt (y x) :=
  continuous_pull hP (fun x => Homeomorph.mulRight (y x)⁻¹)
    (continuous_snd.mul (hy.inv.comp continuous_fst))
    (fun _ => measurePreserving_mul_right _ _)

theorem continuous_ltv {P : X → Profile G} {y : X → Z G}
    (hP : Continuous P) (hy : Continuous y) :
    Continuous fun x => (P x).ltv (y x) :=
  continuous_pull hP (fun x => Homeomorph.mulLeft (y x)⁻¹)
    ((hy.inv.comp continuous_fst).mul continuous_snd)
    (fun _ => measurePreserving_mul_left _ _)

end Conjectures.Bsd.SeedC08.Profile

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C09.Energy.Chain --- -/
open Set Filter
open scoped Topology

namespace Conjectures.Bsd.SeedC08.Profile
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
variable {G : QGroup}

 
structure Layerable (test : Profile G → Prop) : Prop where
  sup ⦃P Q⦄ : test P → test Q → test (P ⊔ Q)
  inf ⦃P Q⦄ : test P → test Q → test (P ⊓ Q)
  bump (z : Z G) {U : Set (Z G)} (hU : U ∈ 𝓝 z) {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) :
    ∃ P, test P ∧ P.Lsc ∧ P.support ⊆ U ∧ P.height ≤ h + δ ∧ h < P z

namespace Layerable

variable (test : Profile G → Prop) (P Q : Profile G) (ε : ℝ)

private def Small (S : Profile G) : Prop :=
  ∃ z ∈ Q.support, S.ThinAt z ε ∧ ∀ x ∈ S.support, dist x.s z.s ≤ ε

private def Reaches (S : Profile G) : Prop :=
  ∃ n, ∃ g : ℕ → Profile G, g 0 = P ∧ g n = S ∧ Monotone g ∧
    (∀ i, g i ≤ Q) ∧ (∀ i, test (g i)) ∧
    ∀ i < n, Small Q ε (g (i+1) - g i)

variable {test P Q ε}

private lemma Reaches.endpoints {S} (h : Reaches test P Q ε S) : S ≤ Q ∧ test S := by
  obtain ⟨n, _, _, rfl, _, hle, ht, _⟩ := h
  exact ⟨hle n, ht n⟩

private lemma Reaches.step {S T} (h : Reaches test P Q ε S)
    (hle : S ≤ T) (hT : T ≤ Q) (ht : test T) (hs : Small Q ε (T - S)) :
    Reaches test P Q ε T := by
  obtain ⟨n,g,h0,rfl,hm,hg,hg',hsmall⟩ := h
  refine ⟨n+1, fun i => if i ≤ n then g i else T, by simpa, by simp, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp
    by_cases hj : j ≤ n
    · rw [ite_eq_left hj, ite_eq_left (hij.trans hj)]
      exact hm hij
    rw [ite_eq_right hj]
    split
    · exact (hm ‹_›).trans hle
    · exact le_rfl
  · intro i; dsimp; split <;> [exact hg i; exact hT]
  · intro i; dsimp; split <;> [exact hg' i; exact ht]
  · intro i hi; dsimp
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi
    · simpa
    · rw [ite_eq_left hi.le, ite_eq_left (Nat.succ_le_of_lt hi)]
      exact hsmall i hi

private lemma layer (ht : Layerable test) (hQ : test Q) (hε : 0 < ε)
    {h : ℝ} (hh : 0 ≤ h) :
    ∀ S : Profile G, Reaches test P Q ε S → (∀ x, min (Q x) h ≤ S x) →
      ∃ T : Profile G, Reaches test P Q ε T ∧ S ≤ T ∧
        ∀ x ∈ closure Q.support, min (Q x) (h + ε/2) ≤ T x := by
  have e := half_pos hε
  refine Q.isCompact_closure_support.induction_on
    (p := fun X => ∀ S, Reaches test P Q ε S → (∀ x, min (Q x) h ≤ S x) →
      ∃ T : Profile G, Reaches test P Q ε T ∧ S ≤ T ∧ ∀ x ∈ X, min (Q x) (h + ε/2) ≤ T x)
    ?_ ?_ ?_ ?_
  · exact fun S hS _ => ⟨S,hS,le_rfl,by simp⟩
  · intro X Y hXY hY S hS hl
    obtain ⟨T,hT,hST,hTY⟩ := hY S hS hl
    exact ⟨T,hT,hST, fun x hx => hTY x (hXY hx)⟩
  · intro X Y hX hY S hS hl
    obtain ⟨T,hT,hST,hTX⟩ := hX S hS hl
    obtain ⟨V,hV,hTV,hVY⟩ := hY T hT fun x => (hl x).trans (hST x)
    exact ⟨V,hV,hST.trans hTV, fun x hx => hx.elim
      (fun hx => (hTX x hx).trans (hTV x)) (hVY x)⟩
  intro z hz
  have hnh : {x | dist x z < ε/2 ∧ dist x.s z.s < ε/2} ∈ 𝓝 z :=
    inter_mem (Metric.ball_mem_nhds _ e)
      (Z.continuous_s.continuousAt (Metric.ball_mem_nhds _ e))
  obtain ⟨y, ⟨hy,hy'⟩, hyQ⟩ := mem_closure_iff_nhds.mp hz _ hnh
  obtain ⟨B,hB,hBl,hBU,hBh,hBz⟩ :=
    ht.bump z hnh (add_pos_of_nonneg_of_pos hh e) e
  refine ⟨{x | h+ε/2 < B x}, mem_nhdsWithin_of_mem_nhds (hBl z _ hBz), ?_⟩
  intro S hS hl
  let T := S ⊔ (Q ⊓ B)
  have hST : S ≤ T := le_sup_left
  obtain ⟨hSQ,hSt⟩ := hS.endpoints
  refine ⟨T,hS.step hST (sup_le hSQ inf_le_left) (ht.sup hSt (ht.inf hQ hB)) ?_, hST, ?_⟩
  · have hs {x} (hx : x ∈ (T - S).support) : x ∈ B.support := by
      rw [support_sub] at hx
      change S x < max (S x) (min (Q x) (B x)) at hx
      have := (lt_max_iff.mp hx).resolve_left (lt_irrefl _)
      exact B.mem_support.mpr ((S.nonneg x).trans_lt (lt_min_iff.mp this).2)
    refine ⟨y,hyQ, ⟨?_, ?_⟩, ?_⟩
    · intro x
      rw [sub_apply]
      refine max_le ?_ hε.le
      rw [sub_le_iff_le_add]
      refine max_le (le_add_of_nonneg_left hε.le) ?_
      rcases min_le_iff.mp (hl x) with hx | hx
      · exact min_le_of_left_le (hx.trans (le_add_of_nonneg_left hε.le))
      · exact min_le_of_right_le (by linarith [(B.le_height x).trans hBh])
    · intro x hx
      have := (hBU (hs ((T-S).mem_support.mpr hx))).1
      linarith [dist_triangle_right x y z]
    · intro x hx
      have := (hBU (hs hx)).2
      linarith [dist_triangle_right x.s y.s z.s]
  · intro x hx
    exact le_sup_of_le_right (min_le_min_left _ (le_of_lt hx))

 
theorem chain (ht : Layerable test) (hP : test P) (hQ : test Q)
    (hle : P ≤ Q) (hε : 0 < ε) :
    ∃ n, ∃ g : ℕ → Profile G, g 0 = P ∧ g n = Q ∧ Monotone g ∧
      (∀ i, g i ≤ Q) ∧ (∀ i, test (g i)) ∧
      ∀ i < n, ∃ z ∈ Q.support, (g (i+1) - g i).ThinAt z ε ∧
        ∀ x ∈ (g (i+1) - g i).support, dist x.s z.s ≤ ε := by
  change Reaches test P Q ε Q
  have h (k : ℕ) :
      ∃ S, Reaches test P Q ε S ∧ ∀ x, min (Q x) (k * (ε/2)) ≤ S x := by
    induction k with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact ⟨P, ⟨0, fun _ => P, rfl,rfl, monotone_const,
        fun _ => hle, fun _ => hP, by simp⟩, fun x => min_le_of_right_le (P.nonneg x)⟩
    | succ k ih =>
      obtain ⟨S,hS,hl⟩ := ih
      obtain ⟨T,hT,_,hl⟩ := layer ht hQ hε (by positivity) S hS hl
      rw [Nat.cast_succ, add_mul, one_mul]
      refine ⟨T,hT, fun x => ?_⟩
      by_cases hx : x ∈ Q.support
      · exact hl x (subset_closure hx)
      · rw [Q.eq_zero_of_notMem_support hx]
        exact min_le_of_left_le (T.nonneg x)
  obtain ⟨k,hk⟩ := exists_nat_gt (Q.height / (ε/2))
  rw [div_lt_iff₀ (half_pos hε)] at hk
  obtain ⟨S,hS,hl⟩ := h k
  have hQS : Q ≤ S := fun x =>
    (le_min le_rfl ((Q.le_height x).trans hk.le)).trans (hl x)
  rwa [hS.endpoints.1.antisymm hQS] at hS

end Layerable

lemma layerable_lsc : Layerable (Lsc (G := G)) where
  sup _ _ := Lsc.sup
  inf _ _ := Lsc.inf
  bump z U hU h δ hh hδ := by
    obtain ⟨r,rpos,hr⟩ := Metric.mem_nhds_iff.mp hU
    have hl := lsc_step (G := G) (S := Metric.ball z r) Metric.isOpen_ball (h+δ)
    refine ⟨_,hl,hl,support_step_subset.trans hr,height_le_iff _ |>.mpr ?_, ?_⟩
    · exact step_apply_le (add_pos hh hδ).le _
    · rw [step_apply_of_mem measurableSet_ball Metric.isBounded_ball
        (add_pos hh hδ).le (Metric.mem_ball_self rpos)]
      exact lt_add_of_pos_right h hδ

end Conjectures.Bsd.SeedC08.Profile

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Profile.Exhaust --- -/
open Set Filter
open scoped Topology

namespace Conjectures.Bsd.SeedC08.Profile
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
variable {G : QGroup}

 
structure Exhausts (s : ℕ → Profile G) (P : Profile G) : Prop where
  lsc (n : ℕ) : (s n).Lsc
  below (n : ℕ) : (Profile.CompactlyBelow (s n) (P))
  mono : Monotone s
  pointwise (z) : Tendsto (fun n => s n z) atTop (𝓝 (P z))

variable {P Q : Profile G}

lemma Exhausts.tendsto {s : ℕ → Profile G} (h : Exhausts s P) : Tendsto s atTop (𝓝 P) :=
  tendsto_of_dominated P P (fun n => (h.below n).le) h.pointwise

lemma CompactlyBelow.eventually {s : ℕ → Profile G} (h : (Profile.CompactlyBelow (Q) (P))) (hl : ∀ n, (s n).Lsc)
    (hm : Monotone s) (ht : ∀ z, Tendsto (fun n => s n z) atTop (𝓝 (P z))) :
    ∀ᶠ n in atTop, (Profile.CompactlyBelow (Q) (s n)) := by
  let U (n : ℕ) := {p : Z G × ℝ | p.2 < s n p.1}
  have hm' : Monotone U := by
    intro i j hij p hp
    exact lt_of_lt_of_le hp (hm hij p.1)
  have hc : closure Q.hypo ⊆ ⋃ n, U n := by
    intro p hp
    obtain ⟨n, hn⟩ := ((ht p.1).eventually (lt_mem_nhds (h hp).2)).exists
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨n, hn⟩ := Q.isCompact_closure_hypo.elim_directed_cover U
    (fun n => (hl n).isOpen_under) hc hm'.directed_le
  filter_upwards [eventually_ge_atTop n] with m hnm p hp
  exact ⟨(h hp).1, hm' hnm (hn hp)⟩

lemma Exhausts.cofinal {s : ℕ → Profile G} (h : Exhausts s P) (hq : (Profile.CompactlyBelow (Q) (P))) :
    ∀ᶠ n in atTop, (Profile.CompactlyBelow (Q) (s n)) := hq.eventually h.lsc h.mono h.pointwise

namespace Layerable
variable {test : Profile G → Prop}

lemma zero (ht : Layerable test) : test 0 := by
  obtain ⟨u, v, hu, hv, h₁, h₂, hd⟩ :=
    t2_separation (Z.isometry_tau (G := G) |>.injective.ne (zero_ne_one (α := ℝ)))
  obtain ⟨A, hA, -, hAu, -, -⟩ := ht.bump _ (hu.mem_nhds h₁) one_pos one_pos
  obtain ⟨B, hB, -, hBv, -, -⟩ := ht.bump _ (hv.mem_nhds h₂) one_pos one_pos
  have hd' : Disjoint A B := by
    rw [disjoint_iff_support_disjoint]
    exact hd.mono hAu hBv
  rw [show 0 = A ⊓ B from hd'.eq_bot.symm]
  exact ht.inf hA hB

lemma bump_below (ht : Layerable test) (hl : P.Lsc) {x : Z G} {t : ℝ}
    (hx : t < P x) (hx₀ : 0 ≤ t) :
    ∃ Q, test Q ∧ Q.Lsc ∧ (Profile.CompactlyBelow (Q) (P)) ∧ t < Q x := by
  obtain ⟨b, hb₁, hb₂⟩ := exists_between hx
  obtain ⟨U, hU, hU', hU''⟩ := exists_mem_nhds_isClosed_subset (hl x b hb₂)
  obtain ⟨a, ha₁, ha₂⟩ := exists_between hb₁
  obtain ⟨Q, hQ, hlQ, hsub, hht, hx⟩ :=
    ht.bump x hU (hx₀.trans_lt ha₁) (sub_pos.mpr ha₂)
  refine ⟨Q, hQ, hlQ, ?_, ha₁.trans hx⟩
  rw [add_sub_cancel] at hht
  have hi : Q.hypo ⊆ U ×ˢ Iic b := by
    intro p hp
    exact ⟨hsub (Q.mem_support.mpr (hp.1.trans_lt hp.2)),
      hp.2.le.trans ((Q.le_height _).trans hht)⟩
  intro p hp
  obtain ⟨hp₁, hp₂⟩ := closure_minimal hi (hU'.prod isClosed_Iic) hp
  exact ⟨nonneg_of_mem_closure_hypo hp, lt_of_le_of_lt hp₂ (hU'' hp₁)⟩

lemma exhaust (ht : Layerable test) (hl : P.Lsc) :
    ∃ s, Exhausts s P ∧ ∀ n, test (s n) := by
  classical
  let T := {Q // test Q ∧ Q.Lsc ∧ (Profile.CompactlyBelow (Q) (P))}
  let U (Q : T) := {p : Z G × ℝ | p.2 < Q.val p.1}
  have ho (Q : T) : IsOpen (U Q) := Q.property.2.1.isOpen_under
  let Z₀ : T := ⟨0, ht.zero, lsc_zero, zero_compactlyBelow _⟩
  obtain ⟨S, hS, he⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  obtain ⟨f, he'⟩ := (hS.insert Z₀).exists_eq_range (insert_nonempty Z₀ S)
  let s n := (Finset.range n).sup fun i => (f i).val
  have hs (n) : test (s n) ∧ (s n).Lsc ∧ (Profile.CompactlyBelow (s n) (P)) := by
    induction n with
    | zero =>
      dsimp only [s]
      rw [Finset.range_zero, Finset.sup_empty]
      exact Z₀.property
    | succ n ih =>
      dsimp only [s]
      rw [Finset.range_add_one, Finset.sup_insert]
      have hi := (f n).property
      exact ⟨ht.sup hi.1 ih.1, hi.2.1.sup ih.2.1, hi.2.2.sup_left ih.2.2⟩
  refine ⟨s, ⟨fun n => (hs n).2.1, fun n => (hs n).2.2, ?_, ?_⟩, fun n => (hs n).1⟩
  · exact fun i j hij => Finset.sup_mono (Finset.range_mono hij)
  intro z
  refine tendsto_order.mpr ⟨fun t hx => ?_, fun _ hx => .of_forall
    fun n => ((hs n).2.2.le z).trans_lt hx⟩
  rcases lt_or_ge t 0 with h | h
  · exact .of_forall (fun n => h.trans_le ((s n).nonneg _))
  obtain ⟨Q, hQ₁, hQ₂, hQ₃, hQ⟩ := ht.bump_below hl hx h
  have hi : (z,t) ∈ ⋃ q, U q :=
    mem_iUnion.mpr ⟨⟨Q, hQ₁, hQ₂, hQ₃⟩, hQ⟩
  rw [← he] at hi
  obtain ⟨q, hq, hq'⟩ := mem_iUnion₂.mp hi
  obtain ⟨i, rfl⟩ : q ∈ range f := he' ▸ mem_insert_of_mem _ hq
  filter_upwards [eventually_gt_atTop i] with n hn
  have hle : (f i).val ≤ s n := Finset.le_sup (f := fun j => (f j).val)
    (Finset.mem_range.mpr hn)
  exact lt_of_lt_of_le hq' (hle z)

lemma dense (ht : Layerable test) : Dense {P | test P ∧ P.Lsc} := by
  intro P
  have hi : {Q : Profile G | Continuous Q} ⊆ closure {Q | test Q ∧ Q.Lsc} := by
    rintro Q (hQ : Continuous Q)
    obtain ⟨s, he, hs⟩ := ht.exhaust hQ.lowerSemicontinuous
    exact mem_closure_of_tendsto he.tendsto (.of_forall fun n => ⟨hs n, he.lsc n⟩)
  exact closure_minimal hi isClosed_closure (dense_continuous P)

end Layerable

lemma Lsc.exhaust (h : P.Lsc) : ∃ s, Exhausts s P :=
  (layerable_lsc.exhaust h).imp (fun _ => And.left)

end Conjectures.Bsd.SeedC08.Profile

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.ST.ExcessDefs --- -/
open MeasureTheory Function Filter Topology Set

namespace Conjectures.Bsd.SeedC07.Rotation
open Conjectures.Bsd.SeedC08

variable {B : EvalBase.{1}} {G : QGroup} (R : Rotation B G)

open Classical in
 
def σ (U : Ultrafilter ℝ) : Measure (Z G) :=
  if h : ∃ μ, IsFiniteMeasureOnCompacts μ ∧ VagueTendsto R.window U μ then h.choose else 0

instance (U : Ultrafilter ℝ) : IsFiniteMeasureOnCompacts (R.σ U) := by
  unfold σ
  split
  · next h => exact h.choose_spec.1
  · infer_instance

 
def Excess (U : Ultrafilter ℝ) (w : ℝ) (P : Profile G) : Set (Z G) :=
  {z | w < ∫ y, P (z / y) ∂(R.σ U)}

lemma mem_excess {U : Ultrafilter ℝ} {w : ℝ} {P : Profile G} {z : Z G} :
    z ∈ R.Excess U w P ↔ w < ∫ y, P (z / y) ∂(R.σ U) := Iff.rfl

 
def Cheap (U : Ultrafilter ℝ) (w : ℝ) (r : Profile G → ℝ) : Prop :=
  ∀ (P : Profile G), Continuous P →
    ∀ (b : Profile G), (∀ z, b z ≤ 1) → closure b.support ⊆ R.Excess U w P →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in U.toFilter,
      r P - r (P ⊔ (b.rt (Z.tau n)).scale h) ≤ ε * h

 
def BandKill (U : Ultrafilter ℝ) (w : ℝ) (r : Profile G → ℝ) : Prop :=
  ∀ (P : Profile G), Continuous P → Z.t ⁻¹' Icc 0 1 ⊆ R.Excess U w P → r P = 0

 
def ExcessKill (U : Ultrafilter ℝ) (w : ℝ) (r : Profile G → ℝ) : Prop :=
  ∀ (P : Profile G), Continuous P → (R.Excess U w P).Nonempty → r P = 0

 
def Generates : Prop :=
  ∀ (U : Ultrafilter ℝ), U.toFilter ≤ atTop →
  ∀ (H : Subgroup (Z G)), IsClosed (H : Set (Z G)) → (R.σ U).support ⊆ (H : Set _) → H = ⊤

end Conjectures.Bsd.SeedC07.Rotation

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.ST.Haar --- -/
open Filter Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology

namespace Conjectures.Bsd.SeedC03.ST
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ ν : Measure α} {ρ : Measure β}
  {f : α → β}

theorem eq_of_le_of_marginal [SigmaFinite ρ] (hm : MeasurePreserving f μ ρ)
    (hn : MeasurePreserving f ν ρ) (h : μ ≤ ν) : μ = ν := by
  let s i := f ⁻¹' spanningSets ρ i
  have hs : ⋃ i, s i = univ := by simp [s, ← preimage_iUnion]
  rw [← restrict_univ (μ := μ), ← restrict_univ (μ := ν), ← hs, restrict_iUnion_congr]
  intro i
  have ht := (measurableSet_spanningSets ρ i).nullMeasurableSet (μ := ρ)
  have : IsFiniteMeasure (μ.restrict (s i)) := ⟨by
    rw [restrict_apply_univ, hm.measure_preimage ht]; exact measure_spanningSets_lt_top ..⟩
  exact Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono (Subset.refl _) h)
    (by rw [restrict_apply_univ, restrict_apply_univ, hm.measure_preimage ht, hn.measure_preimage ht])

theorem locallyFinite_of_marginal [TopologicalSpace α] [TopologicalSpace β]
    [IsLocallyFiniteMeasure ρ] (hf : Continuous f) (hm : MeasurePreserving f μ ρ) :
    IsLocallyFiniteMeasure μ := by
  constructor; intro x
  obtain ⟨s, hs, hs'⟩ := ρ.finiteAt_nhds (f x)
  exact ⟨_, hf.continuousAt hs, lt_of_le_of_lt (hm.measure_preimage_le s) hs'⟩

section graph

variable {G : QGroup}

private abbrev age : Measure ℝ := volume.restrict (Ici 0)

private theorem age_Iio (a : ℝ) : age (Iio a) = ENNReal.ofReal a := by
  rw [age, Measure.restrict_apply measurableSet_Iio, Iio_inter_Ici, Real.volume_Ico, sub_zero]

variable {θ : Measure (Z G)} {L : Measure (Z G × ℝ)}

private def under (L : Measure (Z G × ℝ)) (a : ℝ) : Measure (Z G) :=
  (L.restrict (Prod.snd ⁻¹' Iio a)).map Prod.fst

private theorem under_apply (a : ℝ) {s : Set (Z G)} (hs : MeasurableSet s) :
    under L a s = L (s ×ˢ Iio a) := by
  rw [under, map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
  rfl

private theorem under_marginal
    (hL : MeasurePreserving (fun p : Z G × ℝ => (p.1.t, p.2)) L (volume.prod age)) (a : ℝ) :
    MeasurePreserving Z.t (under L a) (ENNReal.ofReal a • volume) := by
  refine ⟨Z.measurable_t, ?_⟩
  ext s hs
  rw [map_apply Z.measurable_t hs, under_apply _ (Z.measurable_t hs)]
  change L ((fun p : Z G × ℝ => (p.1.t, p.2)) ⁻¹' (s ×ˢ Iio a)) = _
  rw [hL.measure_preimage (hs.prod measurableSet_Iio).nullMeasurableSet, prod_prod,
    age_Iio, smul_apply, smul_eq_mul, mul_comm]

private theorem under_eq
    (hL : MeasurePreserving (fun p : Z G × ℝ => (p.1.t, p.2)) L (volume.prod age))
    (hθ : MeasurePreserving Z.t θ volume)
    (hdom : ∀ f : Z G → ℝ, Continuous f → HasCompactSupport f → (∀ z, 0 ≤ f z) →
      (∫⁻ z, ENNReal.ofReal (f z) ∂θ) ≤ L {p | p.2 ∈ Ico 0 (f p.1)})
    (a : ℝ) : ENNReal.ofReal a • θ = under L a := by
  let b := Real.toNNReal a
  have hL' : MeasurePreserving Z.t (under L a) (b • volume) := under_marginal hL a
  have hθ' := hθ.smul_measure b
  let := locallyFinite_of_marginal Z.continuous_t hL'
  let := locallyFinite_of_marginal Z.continuous_t hθ'
  apply eq_of_le_of_marginal hθ' hL'
  intro s
  rw [s.measure_eq_iInf_isOpen (under L a)]
  refine le_iInf fun U => le_iInf fun hs => le_iInf fun hU => (measure_mono hs).trans ?_
  rcases le_or_gt a 0 with ha|ha
  · have : b = 0 := Real.toNNReal_of_nonpos ha
    simp [this]
  rw [under_apply _ hU.measurableSet, hU.measure_eq_iSup_isCompact (b • θ)]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  obtain ⟨p, hpK, hpU, hpC, hp⟩ :=
    exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
      (disjoint_compl_right.mono_left hKU)

  let f z := a * p z
  calc
    (b • θ) K = ENNReal.ofReal a * θ K := rfl
    _ ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂θ := by
      rw [← lintegral_indicator_const hK.measurableSet]
      apply lintegral_mono; intro z
      by_cases hz : z ∈ K
      · simp [f, hz, show p z = 1 from hpK hz]
      · simp [hz]
    _ ≤ L {w | w.2 ∈ Ico 0 (f w.1)} :=
      hdom f (continuous_const.mul p.continuous) hpC.mul_left
        (fun z => mul_nonneg ha.le (hp z).1)
    _ ≤ _ := by
      apply measure_mono
      rintro ⟨z,u⟩ ⟨hu, hlt⟩
      change u < a * p z at hlt
      refine ⟨?_, hlt.trans_le (mul_le_of_le_one_right ha.le (hp z).2)⟩
      by_contra hn
      rw [show p z = 0 from hpU hn, mul_zero] at hlt
      exact hlt.not_ge hu

private theorem joint_eq
    (hθ : MeasurePreserving Z.t θ volume)
    (h : ∀ a : ℝ, ENNReal.ofReal a • θ = under L a) :
    L = θ.prod age := by
  let := hθ.sigmaFinite
  let s : age.FiniteSpanningSetsIn (range Iio) := {
    set := fun n => Iio (n : ℝ)
    set_mem := fun _ => mem_range_self _
    finite := fun _ => by rw [age_Iio]; finiteness
    spanning := eq_univ_of_forall fun x => by
      obtain ⟨n,hn⟩ := exists_nat_gt x
      exact mem_iUnion.mpr ⟨n, hn⟩
  }
  symm
  refine Measure.prod_eq_generateFrom MeasurableSpace.generateFrom_measurableSet
    (borel_eq_generateFrom_Iio ℝ).symm MeasurableSpace.isPiSystem_measurableSet isPiSystem_Iio
    θ.toFiniteSpanningSetsIn s ?_
  rintro U hU _ ⟨a,rfl⟩
  rw [← under_apply a hU, ← h, age_Iio, mul_comm]
  rfl

theorem kappa_unique [θ.IsMulLeftInvariant] (hθ : MeasurePreserving Z.t θ volume) :
    θ = kappa G := by
  let := locallyFinite_of_marginal Z.continuous_t hθ
  let c := θ.haarScalarFactor (kappa G)
  have h : θ = c • kappa G := Measure.isMulLeftInvariant_eq_smul θ _
  have hscale : (volume : Measure ℝ) = c • volume := by
    calc
      _ = θ.map Z.t := hθ.map_eq.symm
      _ = (c • kappa G).map Z.t := by rw [← h]
      _ = _ := by rw [Measure.map_smul _ Z.measurable_t.aemeasurable, (kappa_time G).map_eq]
  have hc : (1 : ℝ≥0∞) = c := by
    simpa using congrArg (fun μ : Measure ℝ => μ (Ico 0 1)) hscale
  have hc' : 1 = c := by exact_mod_cast hc
  exact h.trans (by rw [← hc', one_smul])

 
theorem haar_laws
    (hL : MeasurePreserving (fun p : Z G × ℝ => (p.1.t, p.2))
      L (volume.prod (volume.restrict (Ici 0))))
    {σ : Measure (Z G)} (hm : MeasurePreserving Z.t σ volume)
    (hdom : ∀ f : Z G → ℝ, Continuous f → HasCompactSupport f → (∀ z, 0 ≤ f z) →
      ∀ z : Z G, (∫⁻ y, ENNReal.ofReal (f (z*y⁻¹)) ∂σ) ≤ L {p | p.2 ∈ Ico 0 (f p.1)}) :
    L = (kappa G).prod (volume.restrict (Ici 0)) ∧ σ = kappa G := by

  let Θ (z : Z G) := σ.map fun y => z * y⁻¹
  have htime (z) : MeasurePreserving Z.t (Θ z) volume := by
    refine ⟨Z.measurable_t, ?_⟩
    unfold Θ; rw [map_map Z.measurable_t (by fun_prop)]
    exact ((measurePreserving_add_left volume z.t).comp (volume.measurePreserving_neg.comp hm)).map_eq
  have hslice (z) (a : ℝ) : ENNReal.ofReal a • Θ z = under L a := by
    apply under_eq hL (htime z)
    intro f hf hfc hfn
    unfold Θ; rw [lintegral_map (by fun_prop) (by fun_prop)]
    exact hdom f hf hfc hfn z
  have hone (z) : Θ z = under L 1 := by simpa using hslice z 1
  have : (Θ 1).IsMulLeftInvariant := by
    constructor; intro z
    calc
      _ = Θ z := by simp [Θ, map_map (measurable_const_mul z) measurable_inv, Function.comp_def]
      _ = Θ 1 := (hone z).trans (hone 1).symm
  have k := kappa_unique (htime 1)
  refine ⟨k ▸ joint_eq (htime 1) (hslice 1), ?_⟩
  calc
    σ = (Θ 1).map (·⁻¹) := by simp [Θ, map_map measurable_inv measurable_inv]
    _ = kappa G := by rw [k, (kappa G).measurePreserving_inv.map_eq]

end graph

end Conjectures.Bsd.SeedC03.ST

namespace Conjectures.Bsd.SeedC03.ST
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Profile

variable {G : QGroup}

lemma exists_profile_mass (G : QGroup) {a : ℝ} (ha : 0 ≤ a) :
    ∃ P : Profile G, Continuous P ∧ P.mass = a := by
  obtain ⟨p, h1, _, hc, hb⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : Z G)))
      isClosed_empty (by simp)
  let P : Profile G := ⟨p, fun z => (hb z).1, p.continuous.measurable,
    bddAbove_of_le _ (fun z => (hb z).2), hc⟩
  have hp : Continuous P := p.continuous
  have hne : P ≠ 0 := by
    have : P 1 = 1 := h1 rfl
    intro h
    simp [h] at this
  have hm : 0 < P.mass := Profile.Lsc.mass_pos hp.lowerSemicontinuous hne
  exact ⟨P.scale (a/P.mass), continuous_const.mul hp, by
    rw [mass_scale_of_nonneg _ (div_nonneg ha hm.le), div_mul_cancel₀ _ hm.ne']⟩

variable {B : EvalBase.{1}} {R : Rotation B G} {u : Ultrafilter ℝ}
  {i : Intensity G} {r : ℝ → Profile G → ℝ}

 
theorem haar_interpolation
    (marginal : MeasurePreserving Z.t (R.σ u) volume)
    (zero : ∀ w > 0, r w 0 = w)
    (nonneg : ∀ w > 0, ∀ P, 0 ≤ r w P)
    (lip : ∀ w > 0, ∀ P Q, |r w P - r w Q| ≤ i.δ P Q)
    (kill : ∀ w > 0, R.ExcessKill u w (r w)) :
    i = Intensity.haar G ∧ R.σ u = kappa G ∧
    ∀ w > 0, ∀ P, r w P = max (w - P.mass) 0 := by
  have lower (w : ℝ) (hw : 0 < w) (P) : w - i.m P ≤ r w P := by
    have hl := lip w hw 0 P
    rw [i.δ_of_le zero_le, i.m_zero, zero w hw, abs_le] at hl
    linarith
  have bound (P : Profile G) (hp : Continuous P) (z : Z G) :
      (∫ y, P (z / y) ∂(R.σ u)) ≤ i.m P := by
    by_contra! h
    obtain ⟨w, hw, hw'⟩ := exists_between h
    have hw0 := (i.m_nonneg _).trans_lt hw
    exact (kill w hw0 P hp ⟨z, hw'⟩).not_gt
      ((sub_pos.mpr hw).trans_le (lower w hw0 P))
  have laws : i = Intensity.haar G ∧ R.σ u = kappa G := by
    refine And.imp (fun h => Intensity.ext h) id
      (haar_laws i.marginal_preserving marginal ?_)
    intro f hf hc hn z
    let P : Profile G := ⟨f, hn, hf.measurable, (hc.isCompact_range hf).bddAbove, hc⟩
    simp_rw [← div_eq_mul_inv]
    change (∫⁻ y, ENNReal.ofReal (P (z / y)) ∂(R.σ u)) ≤ i.μ P.hypo
    have hInt : Integrable (fun y => P (z / y)) (R.σ u) :=
      (P.pull (Homeomorph.divLeft z)).integrable' _
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (.of_forall (fun y => P.nonneg _))]
    exact (ENNReal.ofReal_le_ofReal (bound P hf z)).trans ENNReal.ofReal_toReal_le

  obtain ⟨rfl, hσ⟩ := laws
  refine ⟨rfl, hσ, ?_⟩
  simp only [Intensity.δ_haar] at lip
  simp only [Intensity.m_haar] at lower
  intro w hw
  have hcont : Continuous (r w) :=
    (LipschitzWith.of_dist_le_mul (K := 1) (fun P Q => by
      simpa [Real.dist_eq] using lip w hw P Q)).continuous
  change ∀ P, P ∈ {P | r w P = max (w - P.mass) 0}
  suffices {P : Profile G | Continuous P} ⊆ {P | r w P = max (w - P.mass) 0} from
    fun P => closure_minimal this (isClosed_eq hcont
      ((continuous_const.sub continuous_mass).max continuous_const))
      (dense_continuous P)
  intro P hP
  change Continuous P at hP
  refine le_antisymm ?_ (max_le (lower w hw P) (nonneg w hw P))
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  obtain ⟨ham, ha0⟩ := max_lt_iff.mp ha
  obtain ⟨Q, hQ, hm⟩ := exists_profile_mass G ha0.le
  have hexcess : 1 ∈ R.Excess u w (P + Q) := by
    rw [R.mem_excess, hσ, integral_div_left_eq_self]
    change w < (P + Q).mass
    rw [mass_add, hm]
    linarith
  have hl := lip w hw (P+Q) P
  rw [kill w hw (P+Q) (hP.add hQ) ⟨1, hexcess⟩,
    dist_eq_mass_sub_of_le le_self_add, mass_add, hm, abs_le] at hl
  linarith

end Conjectures.Bsd.SeedC03.ST

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.ST.Germ --- -/
open MeasureTheory Function Filter Topology Set
open scoped ENNReal

namespace Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine

namespace EvalBase

 
def full (B : EvalBase.{1}) (U : Ultrafilter ℝ) : Filter (ℝ × B.Site) where
  sets := {s | Tendsto (fun n ↦ B.β {x | (n,x) ∉ s}) U (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs hst
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ ↦ zero_le) (fun _ ↦ measure_mono fun _ ↦ mt (@hst _))
  inter_sets := by
    rintro s t (hs : Tendsto _ _ _) (ht : Tendsto _ _ _)
    have h := hs.add ht
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ zero_le) fun n ↦ le_trans (measure_mono ?_) (measure_union_le ..)
    exact fun _ hx ↦ not_and_or.mp hx

lemma full_time (B : EvalBase.{1}) (U : Ultrafilter ℝ) :
    Tendsto Prod.fst (B.full U) U := by
  intro s hs
  change Tendsto (fun n ↦ B.β {x : B.Site | n ∉ s}) U (𝓝 0)
  exact tendsto_const_nhds.congr' (mem_of_superset hs fun n hn ↦ by simp [hn])

end EvalBase

namespace Rotation
variable {B : EvalBase.{1}} {G : QGroup} {R : Rotation B G}
variable {U : Ultrafilter ℝ}

lemma realize (hU : U.toFilter ≤ atTop)
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
    {F : ℝ → B.Site → X}
    (hm : ∀ᶠ n in U.toFilter, AEMeasurable (F n) B.β)
    {ν : Measure X} [IsFiniteMeasureOnCompacts ν]
    (hv : VagueTendsto (fun n ↦ Measure.map (F n) B.β) U ν)
    {x} (hx : x ∈ ν.support)
    {proj : X → Z G} (hc : Continuous proj) (hp : ∀ n i, proj (F n i) = R.θ n i) :
    ∃ g : Germ R, g.U = U ∧ g.z = proj x ∧ Tendsto (uncurry F) g.u.toFilter (𝓝 x) := by
  let l := B.full U ⊓ comap (uncurry F) (𝓝 x)
  have : l.NeBot := by
    refine inf_neBot_iff.mpr ?_
    rintro s (hs : Tendsto _ _ _) t ⟨w,hw,ht⟩
    obtain ⟨c,hc',hc⟩ := hv.near_support hx (interior_mem_nhds.mpr hw)
    obtain ⟨n,⟨hnm,hnc⟩,hns⟩ := ((hm.and hc).and (hs.eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hc')))).exists
    rw [Measure.map_apply_of_aemeasurable hnm isOpen_interior.measurableSet] at hnc
    by_contra hf
    apply hns.not_ge (hnc.trans (measure_mono ?_))
    exact fun i hi his ↦ hf ⟨(n,i), his, ht (show F n i ∈ w from interior_subset hi)⟩
  let u := Ultrafilter.of l
  have hf : u.toFilter ≤ B.full U := (Ultrafilter.of_le l).trans inf_le_left
  have ht := (B.full_time U).mono_left hf
  have he : u.map Prod.fst = U := Ultrafilter.eq_of_le ht
  have hF : Tendsto (uncurry F) u.toFilter (𝓝 x) :=
    tendsto_iff_comap.mpr ((Ultrafilter.of_le l).trans inf_le_right)
  refine ⟨⟨u, proj x, ht.mono_right hU, ?_, ?_⟩, he, rfl, hF⟩
  · exact ((hc.tendsto x).comp hF).congr fun i ↦ hp i.1 i.2
  · intro A hA
    rw [he] at hA
    apply hf
    change Tendsto (fun n ↦ B.β {i | ¬ i ∉ A n}) _ _
    simpa using hA

theorem Germ.tendsto_limUnder (g : Germ R) {a b : ℝ}
    (hz : g.z.t ∈ Ioo a b) {obs : ℝ → B.Site → ℝ} {C : ℝ}
    (hb : ∀ᶠ n in g.U.toFilter, ∀ x ∈ B.band n a b, |obs n x| ≤ C) :
    Tendsto (uncurry obs) g.u.toFilter (𝓝 (limUnder g.u.toFilter (uncurry obs))) := by
  have bd : ∀ᶠ i in g.u.toFilter, uncurry obs i ∈ Icc (-C) C := by
    filter_upwards [g.eventually_band hz, g.tendsto_U.eventually hb]
      with i hi hn using abs_le.mp (hn _ hi)
  obtain ⟨_,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds (g.u.map (uncurry obs))
    (le_principal_iff.mpr bd)
  rw [Tendsto.limUnder_eq (show Tendsto (uncurry obs) g.u.toFilter _ from ht)]
  exact ht

namespace Haar
variable (H : R.Haar)
include H

 
theorem exists_germ (hU : U.toFilter ≤ atTop) (z : Z G) :
    ∃ g : Germ R, g.U = U ∧ g.z = z := by
  obtain ⟨g,he,hz,-⟩ := realize hU (.of_forall fun n ↦ (R.measurable_θ n).aemeasurable)
    (VagueTendsto.mono H hU)
    (show z ∈ (kappa G).support by rw [Measure.support_eq_univ]; trivial)
    continuous_id (R := R) (fun _ _ ↦ rfl)
  exact ⟨g, he, hz⟩

section Joint
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
    {F : ℝ → B.Site → X}

lemma joint_limit (hU : U.toFilter ≤ atTop)
    (hm : ∀ n, AEMeasurable (F n) B.β)
    {proj : X → Z G} (hp : IsProperMap proj) (eq : ∀ n i, proj (F n i) = R.θ n i) :
    (∀ n, IsFiniteMeasureOnCompacts (Measure.map (F n) B.β)) ∧
    ∃ ν : Measure X, IsFiniteMeasureOnCompacts ν ∧
      VagueTendsto (fun n ↦ Measure.map (F n) B.β) U ν ∧
      MeasurePreserving proj ν (kappa G) := by
  let μ (n) := Measure.map (F n) B.β
  have push (n) (meas : AEMeasurable (F n) B.β) : Measure.map proj (μ n) = R.window n := by
    dsimp only [μ]
    rw [AEMeasurable.map_map_of_aemeasurable hp.continuous.measurable.aemeasurable meas,
      show proj ∘ F n = R.θ n from funext (eq n)]
    rfl
  have bd (n K) (hK : IsCompact K) : μ n K ≤ R.window n (proj '' K) := by
    rw [← push n (hm n), Measure.map_apply hp.continuous.measurable
        (hK.image hp.continuous).measurableSet]
    exact measure_mono (subset_preimage_image ..)
  have fin (n) : IsFiniteMeasureOnCompacts (μ n) :=
    ⟨fun K hK ↦ lt_of_le_of_lt (bd n K hK) (hK.image hp.continuous).measure_lt_top⟩
  have hv := VagueTendsto.mono H hU
  have bdd (K) (hK : IsCompact K) : ∃ C, ∀ᶠ n in U.toFilter, (μ n).real K ≤ C := by
    have hc := hK.image hp.continuous
    obtain ⟨c,hc',hc''⟩ := exists_between (hc.measure_lt_top (μ := kappa G))
    exact ⟨_, (hv.compact_upper hc hc').mono fun n hn ↦
      ENNReal.toReal_mono hc''.ne ((bd n K hK).trans hn.le)⟩
  obtain ⟨ν,hν,hv'⟩ := VagueTendsto.exists_limit U bdd
  have := VagueTendsto.finite_map (ν := ν) hp
  refine ⟨fin, ν, hν, hv', hp.continuous.measurable, (hv'.map hp).unique ?_⟩
  exact fun f hc hk ↦ (hv f hc hk).congr' (Eventually.of_forall fun n ↦
    congrArg (fun m ↦ ∫ z, f z ∂m) (push n (hm n)).symm)

lemma joint_lower (hU : U.toFilter ≤ atTop)
    (hm : ∀ n, AEMeasurable (F n) B.β)
    {proj : X → Z G} (hp : IsProperMap proj) (eq : ∀ n i, proj (F n i) = R.θ n i)
    {c : X → ℝ} (hc : Continuous c) {a b : ℝ} {obs : ℝ → B.Site → ℝ}
    (agree : ∀ᶠ n in U.toFilter, ∀ i ∈ B.band n a b, c (F n i) = obs n i)
    {f : Z G → ℝ} (hf : IntegrableOn f (Z.t ⁻¹' Icc a b) (kappa G))
    (hle : ∀ g : Germ R, g.U = U → g.z.t ∈ Ioo a b →
      f g.z ≤ limUnder g.u.toFilter (uncurry obs)) :
    ∀ r < ∫ z in Z.t ⁻¹' Icc a b, f z ∂kappa G,
      ∀ᶠ n in U.toFilter, r < ∫ x in B.band n a b, obs n x ∂B.β := by
  obtain ⟨fin,ν,finν,hv,projν⟩ := H.joint_limit hU hm hp eq
  have marg := (kappa_time G).comp projν
  let K := (Z.t ∘ proj) ⁻¹' Icc a b
  have hK : IsCompact K := hp.isCompact_preimage (Z.isCompact_t isCompact_Icc)
  have hproj := projν.restrict_preimage (Z.measurable_t (measurableSet_Icc (a := a) (b := b)))
  intro r hr
  have inner : ∀ᵐ x ∂ν, x ∈ K → (proj x).t ∈ Ioo a b :=
    marg.quasiMeasurePreserving.ae (p := fun t ↦ t ∈ Icc a b → t ∈ Ioo a b)
      (Ioo_ae_eq_Icc.symm.mono fun _ h ↦ h.mp)
  have lower : r < ∫ x in K, c x ∂ν := by
    have fi := hproj.integrable_comp_of_integrable hf
    have fi' := hproj.map_eq.symm ▸ (show Integrable f _ from hf)
    rw [← hproj.map_eq, integral_map hp.continuous.measurable.aemeasurable
      fi'.aestronglyMeasurable] at hr
    refine hr.trans_le (integral_mono_ae fi (hc.continuousOn.integrableOn_compact hK)
      ((ae_restrict_iff' hK.measurableSet).mpr ?_))
    filter_upwards [Measure.support_mem_ae, inner] with x hx hx' hxK
    obtain ⟨g,hg,hz,ht⟩ := realize hU (Eventually.of_forall hm) hv hx hp.continuous eq
    have hz' : g.z.t ∈ Ioo a b := hz.symm ▸ hx' hxK
    have ht' : Tendsto (uncurry obs) g.u.toFilter (𝓝 (c x)) := by
      refine ((hc.tendsto x).comp ht).congr' ?_
      filter_upwards [g.eventually_band hz', g.tendsto_U.eventually
        (show ∀ᶠ _ in g.U.toFilter, _ from hg.symm ▸ agree)] with i hi h
      exact h _ hi
    simpa only [hz, ht'.limUnder_eq] using hle g hg hz'
  have null : ν (frontier K) = 0 := by
    rw [← compl_mem_ae_iff]
    refine inner.mono fun x hx hf ↦ hf.2 ?_
    have hxK := hK.isClosed.closure_subset hf.1
    exact mem_interior_iff_mem_nhds.mpr
      ((Z.continuous_t.comp hp.continuous).tendsto x (Icc_mem_nhds (hx hxK).1 (hx hxK).2))
  have ht := hv.setIntegral hK.measurableSet hK.isBounded null hc
  filter_upwards [ht.eventually (lt_mem_nhds lower), Eventually.of_forall hm, agree] with n hn hmn ha
  refine hn.trans_eq ?_
  have pre : F n ⁻¹' K = B.band n a b := by
    ext
    simp [K, eq, EvalBase.mem_band]
  rw [setIntegral_map hK.measurableSet hc.aestronglyMeasurable hmn, pre]
  exact setIntegral_congr_fun (B.measurableSet_band n a b) (fun i ↦ ha i)

end Joint

variable {l : Filter ℝ} (hl : l ≤ atTop) {a b : ℝ} {obs : ℝ → B.Site → ℝ}
    (hi : ∀ᶠ n in l, IntegrableOn (obs n) (B.band n a b) B.β)
    {C : ℝ} (hb : ∀ᶠ n in l, ∀ x ∈ B.band n a b, |obs n x| ≤ C)
    {f : Z G → ℝ} (hf : IntegrableOn f (Z.t ⁻¹' Icc a b) (kappa G))

include hl hi hb hf

 
theorem integral_lower
    (hle : ∀ g : Germ R, g.U.toFilter ≤ l → g.z.t ∈ Ioo a b →
      f g.z ≤ limUnder g.u.toFilter (uncurry obs)) :
    ∀ r < ∫ z in Z.t ⁻¹' Icc a b, f z ∂kappa G,
      ∀ᶠ n in l, r < ∫ x in B.band n a b, obs n x ∂B.β := by
  intro r hr
  refine mem_iff_ultrafilter.mpr fun U hU ↦ ?_
  have hC : -|C| ≤ |C| := neg_le_self (abs_nonneg _)
  classical
  
  let obs' n := if IntegrableOn (obs n) (B.band n a b) B.β then
    (B.band n a b).indicator (obs n) else fun _ => 0
  let F (n) (x) := (R.θ n x, projIcc _ _ hC (obs' n x))
  have hm (n) : AEMeasurable (F n) B.β := by
    refine (R.measurable_θ n).aemeasurable.prodMk
      (continuous_projIcc.measurable.comp_aemeasurable ?_)
    dsimp only [obs']
    split
    · rename_i hn
      exact ((integrable_indicator_iff (B.measurableSet_band n a b)).mpr hn).aemeasurable
    · exact aemeasurable_const
  refine H.joint_lower (hU.trans hl) hm isProperMap_fst_of_compactSpace (fun _ _ ↦ rfl)
    (continuous_subtype_val.comp continuous_snd) ?_ hf (fun g hg ↦ hle g (hg.symm ▸ hU)) r hr
  filter_upwards [hb.filter_mono hU, hi.filter_mono hU] with n hn hi x hx
  have hx' := abs_le.mp ((hn x hx).trans (le_abs_self _))
  simp only [F, obs', ite_eq_left hi, Function.comp_apply, indicator_of_mem hx, projIcc_of_mem hC hx']

 
theorem integral_upper
    (hle : ∀ g : Germ R, g.U.toFilter ≤ l → g.z.t ∈ Ioo a b →
      limUnder g.u.toFilter (uncurry obs) ≤ f g.z) :
    ∀ r > ∫ z in Z.t ⁻¹' Icc a b, f z ∂kappa G,
      ∀ᶠ n in l, (∫ x in B.band n a b, obs n x ∂B.β) < r := by
  intro r hr
  have hle' (g : Germ R) (hU : g.U.toFilter ≤ l) (hz : g.z.t ∈ Ioo a b) :
      -f g.z ≤ limUnder g.u.toFilter (uncurry (fun n x ↦ -obs n x)) :=
    (neg_le_neg (hle g hU hz)).trans_eq
      (Germ.tendsto_limUnder g hz (hb.filter_mono hU)).neg.limUnder_eq.symm
  simpa only [integral_neg, neg_lt_neg_iff] using
    H.integral_lower hl (obs := fun n x ↦ -obs n x) (f := fun z ↦ -f z)
      (hi.mono fun _ hn ↦ hn.neg) (C := C) (by simpa) hf.neg hle' (-r)
      (by rwa [integral_neg, neg_lt_neg_iff])

theorem integral_limit
    (heq : ∀ g : Germ R, g.U.toFilter ≤ l → g.z.t ∈ Ioo a b →
      limUnder g.u.toFilter (uncurry obs) = f g.z) :
    Tendsto (fun n ↦ ∫ x in B.band n a b, obs n x ∂B.β) l
      (𝓝 (∫ z in Z.t ⁻¹' Icc a b, f z ∂kappa G)) :=
  tendsto_order.mpr
    ⟨H.integral_lower hl hi hb hf (fun g hg hz ↦ (heq g hg hz).ge),
     H.integral_upper hl hi hb hf (fun g hg hz ↦ (heq g hg hz).le)⟩

end Haar

namespace Germ
variable (g : Germ R)

 
theorem tendsto_zero {a b : ℝ} (hz : g.z.t ∈ Ioo a b)
    {obs : ℝ → B.Site → ℝ}
    (hi : ∀ᶠ n in g.U.toFilter, IntegrableOn (obs n) (B.band n a b) B.β)
    (ht : Tendsto (fun n ↦ ∫ x in B.band n a b, |obs n x| ∂B.β) g.U.toFilter (𝓝 0)) :
    Tendsto (fun i ↦ obs i.1 i.2) g.u.toFilter (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let A (n) := {x | ε ≤ |obs n x|} ∩ B.band n a b
  have ht' := ENNReal.tendsto_ofReal (ht.div_const ε)
  rw [zero_div, ENNReal.ofReal_zero] at ht'
  have hA : Tendsto (fun n ↦ B.β (A n)) g.U.toFilter (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
      (.of_forall fun _ ↦ zero_le) (hi.mono fun n hn ↦ ?_)
    dsimp only [A]
    rw [← Measure.restrict_apply' (B.measurableSet_band n a b),
      ← ENNReal.ofReal_toReal (hn.abs.measure_ge_lt_top hε).ne]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hε).mpr
      (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hn.abs ε))
  filter_upwards [g.eventually_band hz, g.avoid A hA] with i hi h
  rw [Real.dist_0_eq_abs]
  exact not_le.mp fun h' ↦ h ⟨h', hi⟩

end Germ
end Rotation

theorem EvalBase.tendsto_integral_band (B : EvalBase.{1}) (a b : ℝ)
    {f : B.Site → ℝ} (hf : Integrable f B.β) :
    Tendsto (fun n ↦ ∫ x in B.band n a b, f x ∂B.β) atTop (𝓝 0) := by
  rw [← integral_zero B.Site ℝ (μ := B.β)]
  simp only [← integral_indicator (B.measurableSet_band _ a b)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun n ↦ (hf.indicator (B.measurableSet_band n a b)).aestronglyMeasurable)
    (.of_forall fun _ ↦ .of_forall fun _ ↦ norm_indicator_le_norm_self ..)
    hf.norm (.of_forall fun x ↦ tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (logPrime x.1 - a)] with n hn
  exact (indicator_of_notMem (fun hx => not_le_of_gt (sub_lt_comm.mp hn) (And.left hx)) _).symm

theorem Rotation.Germ.tendsto_zero_fixed {B : EvalBase.{1}} {G : QGroup} {R : Rotation B G}
    (g : Germ R) {obs : B.Site → ℝ} (hi : Integrable obs B.β) :
    Tendsto (fun i ↦ obs i.2) g.u.toFilter (𝓝 0) := by
  obtain ⟨a,ha⟩ := exists_lt g.z.t
  obtain ⟨b,hb⟩ := exists_gt g.z.t
  exact Germ.tendsto_zero g (obs := fun _ ↦ obs) (show g.z.t ∈ Ioo a b from ⟨ha,hb⟩)
    (.of_forall fun _ ↦ hi.integrableOn) ((B.tendsto_integral_band a b hi.abs).mono_left g.U_le)

end Conjectures.Bsd.SeedC07

end
