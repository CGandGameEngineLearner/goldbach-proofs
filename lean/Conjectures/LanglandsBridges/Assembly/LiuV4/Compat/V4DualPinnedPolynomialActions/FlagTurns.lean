-- Adapted from the community proof Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.FlagTurns in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob c3b759394ce45e277dfd0317fd88938f5c5244d7.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.RootScale
import Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.Turns
namespace PinFlag
noncomputable section
open FL ST PI PI.SS InnerForms ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a : Weight r}

open MvPolynomial in
theorem torus_closed (hG : ZClosed G) (T : TorusChart r G) : ZClosed T.t.range := by
  intro g hg
  apply T.maximal g (hG g fun p hp => hg p fun z hz => hp z (T.inside hz))
  intro t
  apply Units.ext
  ext i j
  let P : Reg n K := (∑ l, X (true,i,l) * C ((T.t t).val l j)) -
    (∑ l, C ((T.t t).val i l) * X (true,l,j))
  have hP (x : MatGroup n K) : eval (entriesInv x) P =
      (x * T.t t).val i j - (T.t t * x).val i j := by
    simp [P,entriesInv,Matrix.mul_apply]
  apply sub_eq_zero.mp
  rw [← hP]
  apply hg
  intro x hx
  rw [hP,(torus_comm T hx ⟨t,rfl⟩).eq,sub_self]

variable [IsAlgClosed K]

/-- A closed subgroup meeting neither root ray nontrivially has the torus as
its identity component when it is aligned on the corresponding weight line. -/
theorem part_torus (hG : GeomReductive G) (T : TorusChart r G) (a : Weight r)
    (hc : ZClosed H) (hg : H ≤ G) (ht : T.t.range ≤ H) (hal : H ≤ aligned T a)
    (hp : ∀ z ∈ H, z ∈ posStream T G a → z = 1)
    (hm : ∀ z ∈ H, z ∈ posStream T G (-a) → z = 1) :
    T.t.range = partGroup H := by
  have hin : partGroup H ≤ H := part_subset H
  have hT := split_part H T.t ht
  have hs := stable_of_le hT
  have hnr : ∀ c : Weight r, ¬ Positive T (partGroup H) c := by
    rintro c ⟨u,hu⟩
    have huG : RootMap T G c u :=
      ⟨hu.1,hu.2.1,hu.2.2.1,fun x => hg (hin (hu.2.2.2.1 x)),hu.2.2.2.2⟩
    have hz := root_in_posStream hG.1 huG 1
    have h1 : u 1 ≠ 1 := fun e => one_ne_zero (root_inj hu (e.trans hu.2.1.symm))
    have h2 := hin (hu.2.2.2.1 1)
    obtain ⟨m,he⟩ := aligned_weight (hin.trans hal) (positive_occurs ⟨u,hu⟩)
    rcases lt_trichotomy m 0 with h|h|h
    · have hneg : c ∈ posRay (-a) := by
        apply ray_subset_posRay
        refine ⟨(-m).toNat,by omega,?_⟩
        have eq : (((-m).toNat : ℕ) : ℤ) = -m := by omega
        rw [← natCast_zsmul,eq,neg_smul,smul_neg,neg_neg]
        exact he
      rw [posStream_eq T G hneg] at hz
      exact h1 (hm _ h2 hz)
    · exact hu.1 (by rw [he,h,zero_smul])
    · have hpos : c ∈ posRay a := by
        apply ray_subset_posRay
        refine ⟨m.toNat,by omega,?_⟩
        rw [← natCast_zsmul,Int.toNat_of_nonneg h.le]
        exact he
      rw [posStream_eq T G hpos] at hz
      exact h1 (hp _ h2 hz)
  apply equal_of_tangent hT (torus_closed hG.1 T) (torus_irred T) (irr_part H)
  intro X hX
  obtain ⟨s,f,he,hf⟩ := decomp T _ hs X hX
  rw [← he]
  apply Submodule.sum_mem
  intro c h
  obtain ⟨hy,hw⟩ := hf c h
  by_cases h0 : c = 0
  · subst c
    exact zero_weight_le T hG.2.1 hG.1 _ (tangent_mono (hin.trans hg) hy) hw
  by_cases hz : f c = 0
  · rw [hz]
    exact Submodule.zero_mem _
  obtain ⟨i,_,hi⟩ := ray_root (T:=T) (H := partGroup H) (a:=c) (irr_part H) (part_closed H hc) hs h0 ⟨_,hy,hz,hw⟩
  exact False.elim (hnr _ hi)

theorem joint_torus (hG : GeomReductive G) (T : TorusChart r G) {a : Weight r}
    (ha : a ≠ 0) (hc : ZClosed H) (hg : H ≤ G) (ht : T.t.range ≤ H) (hal : H ≤ aligned T a)
    (hp : ∀ z ∈ H, z ∈ posStream T G a → z = 1)
    (hm : ∀ z ∈ H, z ∈ posStream T G (-a) → z = 1)
    {w : MatGroup n K} (hw : w ∈ rayNorm T a) (hn : w ∉ T.t.range)
    (hwH : w ∉ H) : H ≤ T.t.range := by
  have hT := part_torus hG T a hc hg ht hal hp hm
  intro x hx
  have hr : x ∈ rayNorm T a := by
    refine ⟨⟨hg hx,torus_norm T (hg hx) ?_⟩,hal hx⟩
    rintro _ ⟨z,rfl⟩
    let f := (MulAut.conj x).toMonoidHom.comp T.t
    have hh : f.range ≤ H := by
      rintro _ ⟨t,rfl⟩
      exact H.mul_mem (H.mul_mem hx (ht ⟨t,rfl⟩)) (H.inv_mem hx)
    rw [hT]
    exact split_part H f hh (show f z ∈ f.range from ⟨z,rfl⟩)
  rcases ray_cosets T a ha hw hn hr with h|⟨t,rfl⟩
  · exact h
  · exact False.elim (hwH ((Subgroup.mul_mem_cancel_right H (ht ⟨t,rfl⟩)).mp hx))

/- SPDX-License-Identifier: Apache-2.0
The matrix calculation in root_neg specializes FL.reflect_positive
from the verified FullLeviBySimpleRoots.Reflections source to a prescribed lift. -/
omit [IsAlgClosed K] in
theorem root_neg {u : K → MatGroup n K} (hu : RootMap T G a u)
    {g : MatGroup n K} (hg : g ∈ G) {b : Weight r} (hab : pairing a b = 2)
    (he : ∀ t, g * T.t t * g⁻¹ = T.t (t * coEval b (wtEval a t)⁻¹)) :
    RootMap T G (-a) (fun x => g⁻¹ * u x * g) := by
  classical
  have eq : -a = reflWeight a b a := (reflection_self hab).symm
  rw [eq]
  obtain ⟨hv,h0,hm,hin,hr,⟨F,hF⟩,ht⟩ := hu
  let w := fun x => g⁻¹ * u x * g
  change RootMap T G _ w
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact (reflection a b hab).map_ne_zero_iff.mpr hv
  · simp [w,h0]
  · intro x y
    dsimp only [w]
    rw [hm]
    group
  · intro x
    exact G.mul_mem (G.mul_mem (G.inv_mem (hg)) (hin _)) (hg)
  · choose p hp using hr
    intro i j
    refine ⟨∑ k, (∑ l, Polynomial.C ((g⁻¹).val i l) * p l k) *
      Polynomial.C (g.val k j),fun x => ?_⟩
    simp only [w,Units.val_mul,Matrix.mul_apply,Polynomial.eval_finsetSum,
      Polynomial.eval_mul,Polynomial.eval_C,hp]
  · let f : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K := fun ij =>
      ∑ k, (∑ l, MvPolynomial.C (g.val ij.1 l) * MvPolynomial.X (l,k)) *
        MvPolynomial.C ((g⁻¹).val k ij.2)
    refine ⟨MvPolynomial.bind₁ f F, fun x => ?_⟩
    have e : (fun ij => MvPolynomial.eval (fun b : Fin n × Fin n => (w x).val b.1 b.2)
        (f ij)) = (fun b : Fin n × Fin n => (u x).val b.1 b.2) := by
      have eq : g * w x * g⁻¹ = u x := by dsimp only [w]; group
      funext ij
      have h := congrArg (fun z : MatGroup n K => z.val ij.1 ij.2) eq
      simp only [Units.val_mul,Matrix.mul_apply] at h
      simpa only [f,map_mul,map_sum,MvPolynomial.eval_C,MvPolynomial.eval_X] using h
    have heval : ∀ z : Fin n × Fin n → K,
        MvPolynomial.eval z (MvPolynomial.bind₁ f F) =
          MvPolynomial.eval (fun i => MvPolynomial.eval z (f i)) F :=
      fun z => MvPolynomial.eval₂Hom_bind₁ (RingHom.id K) z f F
    rw [heval,e,hF]
  · intro t x
    dsimp only [w]
    rw [wt_reflect,← ht,← he]
    group

def co (T : TorusChart r G) (b : Weight r) : Kˣ →* MatGroup n K :=
  T.t.comp { toFun := coEval b
             map_one' := by ext i; simp [coEval]
             map_mul' := by intro x y; ext i; simp [coEval,mul_zpow] }

theorem wt_onto {b : Weight r} (hb : pairing a b = 2) (z : Kˣ) :
    ∃ t : SplitPoints r K, wtEval a t = z := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (z : K) (show (0:ℕ) < 2 by decide)
  have hn : x ≠ 0 := fun h => z.ne_zero (hx.symm.trans (by simp [h]))
  refine ⟨coEval b (Units.mk0 x hn),?_⟩
  rw [eval_pair,hb]
  apply Units.ext
  simpa using hx

end
end PinFlag



namespace PinFlag
noncomputable section
open FL ST PI PI.SS InnerForms ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PinTurns
open scoped Pointwise
variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b : Weight r} {u : K → MatGroup n K} {w : MatGroup n K}

/-- The two endpoints are recorded by their line stabilizers. -/
structure EndsData (T : TorusChart r G) (u : K → MatGroup n K) (w : MatGroup n K) where
  L : Subgroup (MatGroup n K)
  R : Subgroup (MatGroup n K)
  closedL : ZClosed L
  closedR : ZClosed R
  le : L ≤ G
  torL : T.t.range ≤ L
  torR : T.t.range ≤ R
  flip : ∀ x, x ∈ R ↔ w*x*w⁻¹ ∈ L
  moved : u 1 ∉ L
  fixed : ∀ s, u s ∈ R
  meet : ∃ t, u 1 * T.t t * w⁻¹ * u 1 ∈ L

theorem conjugate_pos (hu : RootMap T G a u) (t : SplitPoints r K) (x : K) :
    T.t t * u x = u ((wtEval a t).val*x) * T.t t := by
  rw [← hu.2.2.2.2.2.2 t x,inv_mul_cancel_right]

theorem param (hu : RootMap T G a u) : AdditiveParam u :=
  ⟨hu.2.1,fun x y => (hu.2.2.1 x y).symm⟩

variable [IsAlgClosed K]

theorem EndsData.free (h : EndsData T u w) (hu : RootMap T G a u)
    (hb : pairing a b = 2) {s : K} (hs : u s ∈ h.L) : s = 0 := by
  by_contra hn
  obtain ⟨t,ht⟩ := wt_onto hb (Units.mk0 s hn)⁻¹
  have h1 := h.torL (show T.t t ∈ T.t.range from ⟨_,rfl⟩)
  have hh := h.L.mul_mem (h.L.mul_mem h1 hs) (h.L.inv_mem h1)
  rw [hu.2.2.2.2.2.2,ht,Units.val_inv_eq_inv_val,Units.val_mk0,inv_mul_cancel₀ hn] at hh
  exact h.moved hh

theorem EndsData.joint (h : EndsData T u w) (hG : GeomReductive G)
    (hu : RootMap T G a u) (hw : w ∈ rayNorm T a) (hn : w ∉ T.t.range)
    (hb : pairing a b = 2)
    (he : ∀ t, w * T.t t * w⁻¹ = T.t (t * coEval b (wtEval a t)⁻¹)) :
    (h.L ⊓ h.R) ⊓ aligned T a ≤ T.t.range := by
  obtain ⟨B,hB,hBT⟩ := borel_exists T hG.1 hG.2.1
  have hr := reflection_exists hG T
  have hv := root_neg hu hw.1.1 hb he
  have hLR : ZClosed (h.L ⊓ h.R) := by
    intro g hg
    exact ⟨h.closedL g (fun p hp => hg p fun z hz => hp z hz.1),
      h.closedR g (fun p hp => hg p fun z hz => hp z hz.2)⟩
  apply joint_torus hG T hu.1 (ray_inter_closed T a hLR)
    (inf_le_left.trans (inf_le_left.trans h.le))
    (le_inf (le_inf h.torL h.torR) (torus_aligned T a)) inf_le_right _ _ hw hn
  · intro hh
    have h1 := h.fixed 1
    have h2 := (h.flip _).mp h1
    have h3 := h.L.mul_mem (h.L.mul_mem (h.L.inv_mem hh.1.1) h2) hh.1.1
    exact h.moved (by simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using h3)
  · intro z hz hz'
    obtain ⟨s,rfl⟩ := (hr.full_ray hG hB hBT hu).ge hz'
    rw [h.free hu hb hz.1.1,hu.2.1]
  · intro z hz hz'
    obtain ⟨s,rfl⟩ := (hr.full_ray hG hB hBT hv).ge hz'
    have hs : u s ∈ h.L := by
      simpa only [mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left] using (h.flip _).mp hz.1.2
    simp [h.free hu hb hs,hu.2.1]

theorem EndsData.axis (h : EndsData T u w) (hG : GeomReductive G)
    (hu : RootMap T G a u) (hw : w ∈ rayNorm T a) (hn : w ∉ T.t.range)
    (hb : pairing a b = 2)
    (he : ∀ t, w * T.t t * w⁻¹ = T.t (t * coEval b (wtEval a t)⁻¹)) :
    Axis u (fun x => w⁻¹ * u x * w) (co T b)
      (h.L : Set (MatGroup n K)) (w⁻¹ • (h.L : Set (MatGroup n K))) := by
  let lo := (h.L : Set (MatGroup n K))
  let hi := w⁻¹ • lo
  let v := fun x => w⁻¹ * u x * w
  have hv : RootMap T G (-a) v := root_neg hu hw.1.1 hb he
  have hL (x : MatGroup n K) : x • lo = lo ↔ x ∈ h.L := by
    have h0 := leftCoset_eq_iff h.L (x := 1) (y := x)
    simpa [lo,eq_comm] using h0
  have hR (x : MatGroup n K) : x • hi = hi ↔ x ∈ h.R := by
    rw [h.flip,← hL,mul_smul,mul_smul]
    change x • hi = hi ↔ w • (x • hi) = lo
    symm
    rw [smul_eq_iff_eq_inv_smul]
  have hw1 : w • hi = lo := smul_inv_smul _ _
  have hw2 : w • lo = hi := by
    change w • lo = w⁻¹ • lo
    rw [← smul_eq_iff_eq_inv_smul,← mul_smul]
    exact (hL _).mpr (h.torL (ray_product T a hu.1 hw hw hn hn))
  refine ⟨param hu,param hv,fun x => (hR _).mpr (h.fixed x),?_,?_,
    fun z => (hL _).mpr (h.torL ⟨coEval b z,rfl⟩),?_,?_,?_⟩
  · intro x
    change v x • lo = lo
    have hh := (hR _).mpr (h.fixed x)
    unfold v
    rw [mul_smul,mul_smul,hw2,hh,← hw2,inv_smul_smul]
  · intro s t hs
    have hh : (u t)⁻¹ * u s ∈ h.L := by
      apply (hL _).mp
      rw [mul_smul,show u s • lo = u t • lo from hs,inv_smul_smul]
    rw [(param hu).neg,(param hu).add] at hh
    exact (neg_add_eq_zero.mp (h.free hu hb hh)).symm
  · intro z x
    change T.t (coEval b z) * u x = _
    rw [conjugate_pos hu,eval_pair,hb]
    simp [co]
  · obtain ⟨t,ht⟩ := h.meet
    have hx := (hL _).mpr ht
    rw [mul_smul,mul_smul,mul_smul] at hx
    have hp : w⁻¹ • (u 1 • lo) = (T.t t)⁻¹ • ((u 1)⁻¹ • lo) := by
      rw [← smul_eq_iff_eq_inv_smul,← smul_eq_iff_eq_inv_smul]
      exact hx
    refine ⟨-((wtEval a t⁻¹).val),1,neg_ne_zero.mpr (Units.ne_zero _),one_ne_zero,?_⟩
    change u _ • lo = (w⁻¹ * u 1 * w) • hi
    rw [mul_smul,mul_smul,hw1,hp,(param hu).neg,← map_inv,← mul_smul,
      conjugate_pos hu,mul_neg,mul_one,mul_smul,
      (hL _).mpr (h.torL (show T.t t⁻¹ ∈ T.t.range from ⟨_,rfl⟩))]
  intro z
  obtain ⟨t,ht⟩ := wt_onto hb z
  have htor : T.t t ∈ T.t.range := ⟨_,rfl⟩
  refine ⟨T.t t,(hL _).mpr (h.torL htor),(hR _).mpr (h.torR htor),?_,?_,?_⟩
  · intro x
    rw [conjugate_pos hu,ht]
  · intro y
    change T.t t * v y = v (y/z.val) * T.t t
    rw [conjugate_pos hv,show -a = (-1:ℤ) • a by simp,wt_smul,ht,zpow_neg_one]
    simp [div_eq_mul_inv,mul_comm]
  intro x y g hxy hyx
  have hw' : w⁻¹ * g ∈ T.t.range := by
    apply h.joint hG hu hw hn hb he
    refine ⟨⟨(hL _).mp ?_,(hR _).mp ?_⟩,?_⟩
    · rw [mul_smul,show g • lo = hi from hxy,← hw2,inv_smul_smul]
    · rw [mul_smul,show g • hi = lo from hyx]
    · have hu' := root_aligned T G a 1 u (by simpa using hu) x
      have hv' := root_aligned T G a (-1) v (by simpa using hv) y
      let A := aligned T a
      exact A.mul_mem (A.inv_mem hw.2) (A.mul_mem (A.mul_mem hu' hv') hu')
  have eq : T.t t * w = co T b z * w * T.t t := by
    have h1 := he t
    rw [ht,map_mul,show coEval b z⁻¹ = (coEval b z)⁻¹ from by
      ext i; simp [coEval],map_inv] at h1
    change w * T.t t * w⁻¹ = T.t t * (co T b z)⁻¹ at h1
    have cm := torus_comm T htor (show co T b z ∈ T.t.range from ⟨coEval b z,rfl⟩)
    rw [cm.inv_right.eq] at h1
    have e := congrArg (fun h => co T b z * h * w) h1
    simp only [mul_assoc,inv_mul_cancel,mul_one,mul_inv_cancel_left] at e
    simpa only [mul_assoc] using e.symm
  calc
    T.t t * g = T.t t * w * (w⁻¹*g) := by group
    _ = co T b z * w * T.t t * (w⁻¹*g) := by rw [eq]
    _ = co T b z * g * T.t t := by
      rw [mul_assoc _ (T.t t), (torus_comm T htor hw').eq]
      group

theorem makeEnds (hG : GeomReductive G) (hu : RootMap T G a u)
    (hw : w ∈ rayNorm T a) (hn : w ∉ T.t.range) :
    Nonempty (EndsData T u w) := by
  obtain ⟨B,hB,ht⟩ := borel_exists T hG.1 hG.2.1
  let _ : Module.Finite K (FP K n) := fp_finite K n
  obtain ⟨ρ,C,v,h,hf⟩ := full_flags hG hB T ht
  obtain ⟨D⟩ := split_rep T ρ h.regular
  let hc := h.toHomCone hG.1 hG.2.1
  let z : G := ⟨u 1,hu.2.2.2.1 1⟩
  have hz : z.val ∈ posStream T G a := root_in_posStream hG.1 hu 1
  have haz : z.val ∈ aligned T a := root_aligned T G a 1 u (by simpa using hu) 1
  have hz1 : z.val ≠ 1 := fun he => one_ne_zero (root_inj hu (he.trans hu.2.1.symm))
  obtain ⟨y,hy,hy0,hyt,hm⟩ := h.pos_moves hf hG hB hu.1 hz hz1
  obtain ⟨p,_,hwt⟩ := D.fixed_weight hy0 (fun t =>
    (mem_lineStab ρ y (torusMon T t)).mp (hyt ⟨t,rfl⟩))
  obtain ⟨b,e,hb⟩ := D.moved_high hc hu.1 (u := z) hz haz hy hy0 hwt hm
  let d : G := ⟨w⁻¹,G.inv_mem hw.1.1⟩
  have hd : d.val ∈ rayNorm T a := (rayNorm T a).inv_mem hw
  have hdn : d.val ∉ T.t.range := fun h' => hn ((Subgroup.inv_mem_iff _).mp h')
  have hv := e.flip_lo hc D (w := d) hd hdn hwt
  refine ⟨⟨LineStab ρ y, LineStab ρ (ρ d y),
    lineStab_closed ρ hG.1 h.regular y hy0,
    lineStab_closed ρ hG.1 h.regular _ (action_ne ρ hy0 d),
    LineStab_le ρ y, hyt, hv.stab, ?_,hm,?_,?_⟩⟩
  · intro x
    have iff (hx : x ∈ G) : x ∈ LineStab ρ (ρ d y) ↔ w*x*w⁻¹ ∈ LineStab ρ y := by
      have hh := stab_translates ρ (v:=y) (w:=ρ d y) one_ne_zero d
        (one_smul K _).symm (⟨x,hx⟩ : G)
      simpa only [d,inv_inv] using hh
    constructor
    · intro hwx
      exact (iff (LineStab_le ρ _ hwx)).mp hwx
    · intro hwx
      have hh := G.mul_mem (G.mul_mem (G.inv_mem hw.1.1) (LineStab_le ρ _ hwx)) hw.1.1
      exact (iff (by simpa [mul_assoc] using hh)).mpr hwx
  · intro s
    let g : G := ⟨u s,hu.2.2.2.1 s⟩
    have ha : g.val ∈ aligned T a := root_aligned T G a 1 u (by simpa using hu) s
    have he := e.fix_upper hc D (u:=g) (root_in_posStream hG.1 hu s) ha (hc.stable d y hy) hv
    exact (mem_lineStab ρ _ g).mpr ⟨1,he.trans (one_smul K _).symm⟩
  · have hp : D.P p (ρ z y) ≠ 0 := by
      rw [D.path_low hc.hr e.ne hz hwt (e.lo_in D) le_rfl,(D.project_self hwt hy0).2]
      exact hy0
    have hr := D.align_rail hc z haz hwt
    have hzy := hc.stable z _ hy
    obtain ⟨h1,h2⟩ := e.both (w:=d) hc hd hdn hzy (action_ne ρ hy0 z) hr hp hb
    obtain ⟨t,ht'⟩ := e.kill_high (u:=z) hc hz haz hy hy0 hwt hb
      (hc.stable d _ hzy) (hr.move hc d hd.2) h1 h2
    refine ⟨t,(mem_lineStab ρ y (z * torusMon T t * d * z)).mpr ?_⟩
    simp only [map_mul,mul_apply_eq_comp]
    exact (hc.vertex D p e.lo).2 y hy hy0 hwt _
      (hc.stable z _ (hc.stable (torusMon T t) _ (hc.stable d _ hzy))) ht'

/-- The opposite root polynomial and full Gaussian exchange come from the
given positive root in a geometrically reductive matrix model. -/
theorem gauss (hG : GeomReductive G) (hu : RootMap T G a u) :
    ∃ (b : Weight r) (v : K → MatGroup n K), CorootOf T a b ∧ RootMap T G (-a) v ∧
      (∀ (s t : K) (z : Kˣ), z.val = 1 + s*t →
        u s * v t = v (t/z.val) * co T b z * u (s/z.val)) ∧
      (∀ (s t q l : K) (z z' : Kˣ), v s * co T b z * u t = v q * co T b z' * u l → t = l) ∧
      (∀ q r : Kˣ, turn u v q = co T b (q/r) * turn u v r) := by
  obtain ⟨w,hw,hn⟩ := reflection_exists hG T a ⟨u,hu⟩
  obtain ⟨b,hb,he⟩ := coroot_formula T G le_rfl a hu.1 w hw.1.1 hn hw.2
    (fun t => ((show w ∈ Subgroup.normalizer T.t.range from hw.1.2) (T.t t)).mp ⟨t,rfl⟩)
  obtain ⟨h⟩ := makeEnds hG hu hw hn
  have ax := h.axis hG hu hw hn hb he
  obtain ⟨c,hc,hc'⟩ := ax.normalize
  have hr := ax.turn_ratio c hc'
  have hv := PinLines.rescale (root_neg hu hw.1.1 hb he) hc
  refine ⟨b,_,⟨hb,w,hw.1.1,he⟩,hv,exchange ax.pos (ax.neg.rescale c) ax.square hr,?_,hr⟩
  exact read_positive ax.pos ax.free_lo (V := fun s => w⁻¹ * u (c*s) * w)
    (fun t => ax.fixes_lo (c*t)) ax.cofix

end
end PinFlag
