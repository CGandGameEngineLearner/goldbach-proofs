-- Adapted from the community proof Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.IsoRoots in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 486a8cacdda23fa4bffe9746884ec8f128ca0661.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.IsoRootsA
/- SPDX-License-Identifier: Apache-2.0
   Matrix sections adapted from Goldbach Conjectures.GeneralizedRamanujan,
   including FullLeviBySimpleRoots. Adelic sections and unrelated imports omitted. -/

/- Matrix source: Detection.lean -/

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


open Module
variable {V : Type} [AddCommGroup V] [Module K V]
  {ρ : G →* Module.End K V} {T : TorusChart r G}
  {C : Set V} {v : V}

def LineFlags (ρ : G →* End K V) (C : Set V) :=
  ∀ v ∈ C, v ≠ 0 → ∃ F : ℕ → Submodule K (Fin n → K), Monotone F ∧
    (∀ i ≤ n, finrank K (F i) = i) ∧
      ∀ g ∈ LineStab ρ v, ∀ i, ∀ x ∈ F i, Matrix.toLin' g.val x ∈ F i

variable [IsAlgClosed K]

theorem full_flags (hG : GeomReductive G) (hB : IsBorelOf B G)
    (T : TorusChart r G) (ht : T.t.range ≤ B) :
    ∃ (ρ : G →* End K (FP K n)) (C : Set (FP K n)) (v : FP K n),
      FlagOrbit ρ C v T B ∧ LineFlags ρ C := by
  let _ : Module.Finite K (FP K n) := fp_finite K n
  obtain ⟨σ,Y,hr,hy,hn,hs,hf⟩ := flag_model G
  have hf' : LineFlags σ Y := by
    intro v hv h0
    obtain ⟨F,hM,hD,hI⟩ := hf v hv h0
    refine ⟨F,hM,hD,fun g hg => ?_⟩
    let u : G := ⟨g,LineStab_le σ v hg⟩
    exact hI u ((mem_lineStab _ _ u).mp hg)
  have hsol : ∀ v ∈ Y, v ≠ 0 → Group.IsSolvable (LineStab σ v) := by
    intro v hv h0
    obtain ⟨F,hM,hD,hI⟩ := hf' v hv h0
    exact flag_solvable _ F hM hD hI
  obtain ⟨U,v,hUY,hs⟩ := make_orbit σ hG.1 hG.2.1 hB T ht hr Y hy hn hs hsol
  exact ⟨σ,U,v,hs,fun x hx => hf' x (hUY hx)⟩

/-- The subgroup which preserves every torus-fixed line in the orbit. -/
def coreT (T : TorusChart r G) (ρ : G →* End K V) (C : Set V) :
    Subgroup (MatGroup n K) :=
  G ⊓ ⨅ w ∈ C, ⨅ (_ : w ≠ 0) (_ : T.t.range ≤ LineStab ρ w), LineStab ρ w

omit [IsAlgClosed K] in
theorem le_coreT {D : Subgroup (MatGroup n K)} :
    D ≤ coreT T ρ C ↔ D ≤ G ∧ Silent T ρ C D := by
  simp only [coreT,le_inf_iff,le_iInf_iff,Silent]

omit [IsAlgClosed K] in
theorem mem_coreT {x : MatGroup n K} :
    x ∈ coreT T ρ C ↔ x ∈ G ∧ ∀ w ∈ C, w ≠ 0 → T.t.range ≤ LineStab ρ w →
      x ∈ LineStab ρ w := by
  simp only [coreT, Subgroup.mem_inf,Subgroup.mem_iInf]

variable [Module.Finite K V]

theorem FlagOrbit.rigid (h : FlagOrbit ρ C v T B) (hf : LineFlags ρ C)
    (hG : GeomReductive G) (hB : IsBorelOf B G) :
    partGroup (coreT T ρ C) = T.t.range := by
  let D := partGroup (coreT T ρ C)
  have hD : ZIrreducible D := irr_part _
  have le : D ≤ coreT T ρ C := part_subset _
  obtain ⟨hd,sil⟩ := le_coreT.mp le
  have hT : T.t.range ≤ D := split_part _ T.t
    (le_coreT.mpr ⟨T.inside,fun _ _ _ h => h⟩)
  obtain ⟨F,hM,hR,hs⟩ := hf v h.base h.nonzero
  have hI : ∀ x ∈ D, ∀ i, ∀ w ∈ F i, Matrix.toLin' x.val w ∈ F i :=
    fun _ hx => hs _ (sil v h.base h.nonzero h.fixed hx)
  have ho := h.toHomCone hG.1 hG.2.1
  have hC : ∀ g ∈ G, ∀ x ∈ D, ∀ y ∈ D, ∀ i, ∀ w ∈ F i,
      Matrix.toLin' (g*(x*y*x⁻¹*y⁻¹)*g⁻¹).val w ∈ F i := by
    intro g hg x hx y hy
    apply hs
    let a : G := ⟨g,hg⟩
    let s : D := ⟨x,hx⟩
    let t : D := ⟨y,hy⟩
    let u := Subgroup.inclusion hd (s*t*s⁻¹*t⁻¹)
    have he : ρ u (ρ a⁻¹ v) = ρ a⁻¹ v := by
      have hb := h.stable a⁻¹ v h.base
      let z : Submodule.span K C := ⟨_,Submodule.subset_span hb⟩
      have e := h.silent_fix_all hB sil hD hd ho.to_span (spans_span C) s t z hb
      exact congrArg Subtype.val e
    refine (mem_lineStab ρ v (a*u*a⁻¹)).mpr ⟨1,?_⟩
    rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,he,← mul_apply_eq_comp,← map_mul,
      mul_inv_cancel,map_one,one_apply_eq_self,one_smul]
  have abb := no_invisible hG hD hd F hM hR hI hC
  refine le_antisymm (fun x hx => T.maximal x (hd hx) (fun t => ?_)) hT
  exact (abb x hx _ (hT ⟨t,rfl⟩)).eq

theorem FlagOrbit.normalizes (h : FlagOrbit ρ C v T B) (hf : LineFlags ρ C)
    (hG : GeomReductive G) (hB : IsBorelOf B G)
    {x : MatGroup n K} (hx : x ∈ coreT T ρ C) :
    x ∈ normGrp T := by
  have hxG := (mem_coreT.mp hx).1
  refine ⟨hxG,torus_norm T hxG ?_⟩
  intro z hz
  have eq := h.rigid hf hG hB
  have hn : NormalIn (coreT T ρ C) (coreT T ρ C) :=
    ⟨le_rfl,fun _ hu _ hy => (coreT T ρ C).mul_mem
      ((coreT T ρ C).mul_mem hu hy) ((coreT T ρ C).inv_mem hu)⟩
  rw [← eq] at hz ⊢
  exact (part_normal hn).2 x hx _ hz

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI.CQ.Tangent (OH atPoint)

variable {K : Type} [Field K] {n r : ℕ} {G H D : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b : Weight r} {Y X₀ : Mat n K}
    {u : K → MatGroup n K} {g : GroupMatrices n K[X]}

/-- A closed immersion of the affine line contains the universal point
of any matrix subgroup whose field points lie on that line. -/
theorem root_universal (hu : RootMap T H a u) (he : ∀ z : K, plug z g = u z)
    (hr : (D : Set (MatGroup n K)) ⊆ Set.range u) :
    ∃ t : OH D, plug t g = uni D := by
  obtain ⟨_,_,_,_,_,⟨p,hp⟩,_⟩ := hu
  let t := MvPolynomial.aeval (R := K)
    (fun b : Fin n × Fin n => (uni D).val b.1 b.2) p
  have htt (h : D) : plug (atPoint (OH D) h t) g = h.val := by
    let f := atPoint (OH D) h
    have ht (i j : Fin n) : f ((uni D).val i j) = h.val.val i j := gen_eval (true,i,j) h
    have eq : f t = MvPolynomial.eval (fun b : Fin n × Fin n => h.val.val b.1 b.2) p := by
      unfold t
      rw [MvPolynomial.comp_aeval_apply,MvPolynomial.aeval_eq_eval]
      simp only [ht]
    obtain ⟨z,hz⟩ := hr h.property
    change plug (f t) g = h.val
    rw [eq,← hz,hp,he]
  refine ⟨t,Units.ext ?_⟩
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  funext h
  have e := htt h
  rw [← map_plug] at e
  exact (congrArg (fun A : MatGroup n K => A.val i j) e).trans
    (gen_eval (true,i,j) h).symm

theorem root_point {A : Type} [CommRing A] [Algebra K A] (hu : RootMap T H a u)
    (he : ∀ z : K, plug z g = u z) (hr : (D : Set (MatGroup n K)) ⊆ Set.range u)
    {x : GroupMatrices n A} (hx : Point D x) : ∃ t : A, plug t g = x := by
  obtain ⟨f,rfl⟩ := realize hx
  obtain ⟨t,ht⟩ := root_universal hu he hr
  exact ⟨f t,by rw [← ht,map_plug]⟩

theorem root_inj (hu : RootMap T H a u) : Function.Injective u := by
  obtain ⟨_,_,_,_,_,⟨p,hp⟩,_⟩ := hu
  intro x y h
  exact (hp x).symm.trans (by rw [h,hp])

theorem dual_form {x : Jet K 2} (hx : evaluateZero K 1 x = 0) :
    ∃ c : K, x = algebraMap K (Jet K 2) c * tau K 2 := by
  have hm : x ∈ layer (jetI K) 0 := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [layer_mk,pow_one]
    exact (baseIdeal_mk (jetI K) 0 p).mp (zero_iff.mp hx)
  obtain ⟨a,ha⟩ := top_repr hm
  rw [topCoeff,pow_one,mul_comm] at ha
  exact ⟨a,ha⟩

theorem tangent_of_range (hu : RootMap T H a u) (hc : Curve T H a Y g)
    (he : ∀ z : K, plug z g = u z) (hr : (D : Set (MatGroup n K)) ⊆ Set.range u)
    (hx : X₀ ∈ tangent D) : ∃ c : K, X₀ = c • Y := by
  obtain ⟨z,hz,hval⟩ := (mem_tangent_iff _ _).mp hx
  obtain ⟨t,rfl⟩ := root_point hu he hr hz
  have ht : evaluateZero K 1 t = 0 := by
    apply root_inj hu
    rw [hu.2.1,← he,← map_plug]
    apply Units.ext
    let q := evaluateZero K 1
    change q.toRingHom.mapMatrix (plug t g).val = 1
    rw [hval,map_add,map_one]
    change 1 + q.toRingHom.mapMatrix (dilation (tau K 2) X₀) = _
    rw [dilation_map,show q (tau K 2) = 0 from fromJet_tau _ _ _,dilation_zero,add_zero]
  obtain ⟨c,rfl⟩ := dual_form ht
  rw [← plug_resize,plug_val,hc.fx] at hval
  refine ⟨c,dilation_inj (i := 0) ?_⟩
  rw [topCoeff,pow_one]
  exact (add_left_cancel hval).symm

variable [IsAlgClosed K]

theorem weight_unique (hn : Y ≠ 0) (ha : weight T a Y) (hb : weight T b Y) : a = b := by
  classical
  obtain ⟨t,ht⟩ := separate (K := K) ({a,b} : Finset (Weight r))
  exact ht (by simp) (by simp) (smul_left_injective K hn ((ha t).symm.trans (hb t)))

theorem tangent_range_weight (hu : RootMap T H a u)
    (hr : (D : Set (MatGroup n K)) ⊆ Set.range u) (hx : X₀ ∈ tangent D) :
    weight T a X₀ := by
  obtain ⟨Y,g,_,_,hw,hc,he⟩ := from_rootMap hu
  obtain ⟨c,rfl⟩ := tangent_of_range hu hc he hr hx
  exact weight_smul hw c

theorem occurs_range_unique (hu : RootMap T H a u)
    (hr : (D : Set (MatGroup n K)) ⊆ Set.range u) (ho : occurs T D b) : b = a := by
  obtain ⟨Y,hy,hn,hw⟩ := ho
  exact weight_unique hn hw (tangent_range_weight hu hr hy)

theorem tangent_range_span (hu : RootMap T H a u)
    (hr : Set.range u = (D : Set (MatGroup n K))) :
    ∃ Y : Mat n K, Y ≠ 0 ∧ weight T a Y ∧ tangent D = Submodule.span K {Y} := by
  obtain ⟨Y,g,_,hn,hw,hc,he⟩ := from_rootMap hu
  refine ⟨Y,hn,hw,le_antisymm ?_ ?_⟩
  · intro Z hz
    obtain ⟨c,rfl⟩ := tangent_of_range hu hc he (D := D) hr.ge hz
    exact Submodule.mem_span_singleton.mpr ⟨c,rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    have hD : Point D g := by
      apply poly_point
      intro x
      rw [he]
      exact hr.le (Set.mem_range_self x)
    exact (mem_tangent_iff _ _).mpr ⟨_,hD.map (aeval (tau K 2)),hc.one⟩

theorem tangent_range_dim (hu : RootMap T H a u)
    (hr : Set.range u = (D : Set (MatGroup n K))) :
    Module.finrank K (tangent D) = 1 := by
  obtain ⟨Y,hy,_,he⟩ := tangent_range_span hu hr
  rw [he,finrank_span_singleton hy]

theorem no_ray_multiple (hu : RootMap T H a u) (hi : ZIrreducible H) (hc : ZClosed H)
    (ht : stable T H) (hr : Set.range u = (posStream T H a : Set (MatGroup n K)))
    (hb : b ∈ posRay a) (ho : occurs T H b) : b = a :=
  occurs_range_unique hu (D := posStream T H a) hr.ge
    ((occurs_posStream_iff hi hc ht hu.1).mpr ⟨ho,hb⟩)

theorem no_multiple (hu : RootMap T H a u) (hi : ZIrreducible H) (hc : ZClosed H)
    (ht : stable T H) (hr : Set.range u = (posStream T H a : Set (MatGroup n K))) :
    ∀ i : ℕ, 2 ≤ i → ¬ occurs T H (i • a) := by
  intro i hi' ho
  have h := no_ray_multiple hu hi hc ht hr (ray_subset_posRay a ⟨i,by omega,rfl⟩) ho
  have e := IsAddTorsionFree.nsmul_left_injective hu.1 (h.trans (one_smul ℕ a).symm)
  omega

end
end FL
end

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


open Module
variable {V : Type} [AddCommGroup V] [Module K V]
  {ρ : G →* Module.End K V} {T : TorusChart r G}
  {C : Set V} {v : V}

theorem stable_of_torus (T : TorusChart r G) (h : T.t.range ≤ H) : stable T H := by
  intro t x hx
  have h1 := h (show T.t t ∈ T.t.range from ⟨t,rfl⟩)
  exact H.mul_mem (H.mul_mem h1 hx) (H.inv_mem h1)

theorem torus_trivial [IsAlgClosed K] {s : Set (Weight r)} {hs : additive s}
    (hz : 0 ∉ s) {x : MatGroup n K} (hx : x ∈ flow T H s hs)
    (ht : x ∈ T.t.range) : x = 1 := by
  have hw : weight T 0 (x.val - 1) := by
    intro t
    have he : (T.t t).val * x.val = x.val * (T.t t).val :=
      congrArg Units.val (torus_comm T ⟨t,rfl⟩ ht).eq
    rw [mul_sub,mul_one,sub_mul,he,mul_assoc,Units.mul_inv,mul_one]
    simp [ev,wtEval]
  apply Units.ext
  apply sub_eq_zero.mp
  exact Classical.byContradiction fun h => hz (support_of_weight hx.2.1 hw h)

variable [IsAlgClosed K] [Module.Finite K V]

theorem FlagOrbit.moves (h : FlagOrbit ρ C v T B) (hf : LineFlags ρ C)
    (hG : GeomReductive G) (hB : IsBorelOf B G)
    {s : Set (Weight r)} {hs : additive s} (b : Weight r) (hb : ∀ a ∈ s, 0 < pairing a b)
    {x : MatGroup n K} (hx : x ∈ flow T G s hs) (hn : x ≠ 1) :
    ∃ w ∈ C, w ≠ 0 ∧ T.t.range ≤ LineStab ρ w ∧ x ∉ LineStab ρ w := by
  by_contra! hh
  have hT : T.t.range ≤ coreT T ρ C :=
    le_coreT.mpr ⟨T.inside,fun _ _ _ h => h⟩
  have hm : x ∈ flow T (coreT T ρ C) s hs :=
    ⟨mem_coreT.mpr ⟨hx.1,hh⟩,hx.2⟩
  have hc := component_le (flow_irred (stable_of_torus T hT) hs b hb)
    (flow_le T (coreT T ρ C) s hs) hm
  rw [h.rigid hf hG hB] at hc
  have hz : 0 ∉ s := by
    intro h0
    have he := hb _ h0
    simp [pairing] at he
  exact hn (torus_trivial hz hx hc)

theorem FlagOrbit.pos_moves (h : FlagOrbit ρ C v T B) (hf : LineFlags ρ C)
    (hG : GeomReductive G) (hB : IsBorelOf B G)
    {a : Weight r} (ha : a ≠ 0)
    {x : MatGroup n K} (hx : x ∈ posStream T G a) (hn : x ≠ 1) :
    ∃ w ∈ C, w ≠ 0 ∧ T.t.range ≤ LineStab ρ w ∧ x ∉ LineStab ρ w :=
  h.moves hf hG hB a (posRay_direction ha) hx hn

end
end FL
end

section
namespace FL
noncomputable section
open ST
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] {n r : ℕ} {G H D : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b : Weight r} {s : Set (Weight r)} {Y : Mat n K}

theorem supported_ray_le (T : TorusChart r G) (a : Weight r) :
    supported T {b | ∃ m : ℤ, b = m • a} ≤ raySubspace T a := by
  apply Submodule.span_le.mpr
  rintro Y ⟨_,⟨m,rfl⟩,hY⟩
  intro i j
  have he : (fun t => ((T.t t).val * Y * ((T.t t)⁻¹).val) i j) =
      Y i j • (fun t : SplitPoints r K => ((wtEval a t)^m : Kˣ).val) := by
    funext t
    rw [hY t,Matrix.smul_apply,ev,wt_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  rw [he]
  exact (rayAlg a).smul_mem (power_mem a m) _

theorem stream_aligned (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (a : Weight r) :
    stream T H a ≤ aligned T a := by
  have hs : supported T (ray a) ≤ raySubspace T a := by
    apply le_trans _ (supported_ray_le T a)
    apply supported_mono
    rintro b ⟨i,_,rfl⟩
    exact ⟨i,by simp⟩
  have he (M : Mat n K) (h : M - 1 ∈ supported T (ray a)) : M ∈ raySubspace T a := by
    have one : (1 : Mat n K) ∈ raySubspace T a := (aligned T a).one_mem.1
    simpa only [sub_add_cancel] using (raySubspace T a).add_mem (hs h) one
  intro x hx
  exact ⟨he _ hx.2.1, he _ hx.2.2⟩

theorem aligned_tangent (h : H ≤ aligned T a) : tangent H ≤ raySubspace T a := by
  apply tangent_supported
  intro g hg
  exact (raySubspace T a).sub_mem (h hg).1 (aligned T a).one_mem.1

theorem aligned_weight [IsAlgClosed K] (h : H ≤ aligned T a)
    (ho : occurs T H b) : ∃ m : ℤ, b = m • a := by
  obtain ⟨Y,hY,hn,hw⟩ := ho
  obtain ⟨i,j,hij⟩ : ∃ i j, Y i j ≠ 0 := by
    by_contra! he
    exact hn (Matrix.ext he)
  have he : (fun t : SplitPoints r K => ev b t) =
      (Y i j)⁻¹ • (fun t => ((T.t t).val * Y * ((T.t t)⁻¹).val) i j) := by
    funext t
    rw [Pi.smul_apply,hw t,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm,
      inv_mul_cancel₀ hij,mul_one]
  let f : SplitPoints r K →* K := {
    toFun := ev b
    map_one' := by simp [ev,wtEval]
    map_mul' := by intro x y; rw [ev,wt_mul,Units.val_mul] }
  have hm : (f : SplitPoints r K → K) ∈ rayAlg a := by
    change (fun t : SplitPoints r K => ev b t) ∈ rayAlg a
    rw [he]
    exact (rayAlg a).smul_mem (aligned_tangent h hY i j) _
  obtain ⟨m,hem⟩ := hom_in_ray a f hm
  obtain ⟨t,ht⟩ := separate (K := K) ({b,m • a} : Finset (Weight r))
  refine ⟨m,ht (by simp) (by simp) ?_⟩
  change ev b t = ev (m • a) t
  rw [ev,ev,wt_smul]
  exact DFunLike.congr_fun hem t

end
end FL
end

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


variable {a b c : Weight r}

def Prim (a : Weight r) : Prop := a ≠ 0 ∧ posRay a = ray a

theorem along_diff (ha : a ≠ 0) (hb : b ∈ posRay a) (k : ℕ)
    (h : 0 < pairing b a - (k:ℤ) * pairing a a) : b-k • a ∈ posRay a := by
  obtain ⟨i,j,hi,hj,e⟩ := hb
  have hmul : (i:ℤ)*pairing a a = (j:ℤ)*pairing b a := by
    rw [← pairing_natural,e,pairing_natural]
  have hp := posRay_direction ha a (self_posRay a)
  have he : (0:ℤ) < ((i:ℤ) - j*k)*pairing a a := by
    rw [sub_mul,hmul,mul_assoc,← mul_sub]
    exact mul_pos (by exact_mod_cast hj) h
  have hk : j*k < i := by
    have : (0:ℤ) < i - (j:ℤ)*k := pos_of_mul_pos_left he hp.le
    exact_mod_cast (sub_pos.mp this)
  refine ⟨i-j*k,j,by omega,hj,?_⟩
  rw [smul_sub,eq_sub_iff_add_eq,← mul_smul,← add_smul,Nat.sub_add_cancel hk.le,e]

theorem minimal_integral (ha : a ≠ 0)
    (hh : ∀ c ∈ posRay a, pairing a a ≤ pairing c a) : Prim a := by
  have hp := posRay_direction ha a (self_posRay a)
  refine ⟨ha,Set.Subset.antisymm ?_ (ray_subset_posRay _)⟩
  intro y hy
  let k := (pairing y a / pairing a a).toNat
  have hk : (k:ℤ) = pairing y a / pairing a a :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (posRay_direction ha y hy).le hp.le)
  have hk0 : 0 < k := by
    have h : 1 ≤ (k:ℤ) := by rw [hk]; exact (Int.le_ediv_iff_mul_le hp).mpr (by simpa using hh y hy)
    omega
  have rem : pairing y a - (k:ℤ) * pairing a a = pairing y a % pairing a a := by
    rw [hk,mul_comm,Int.emod_def]
  have he : pairing y a = (k:ℤ) * pairing a a := by
    have l := Int.emod_nonneg (pairing y a) hp.ne'
    have u := Int.emod_lt_of_pos (pairing y a) hp
    by_contra hn
    have ht := hh _ (along_diff ha hy k (by omega))
    have hd : pairing (y - k • a) a = pairing y a - pairing (k • a) a := by
      simp only [pairing,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    rw [hd,pairing_natural] at ht
    omega
  refine ⟨k,hk0,?_⟩
  obtain ⟨i,j,_,hj,e⟩ := hy
  have hmul : (i:ℤ)*pairing a a = (j:ℤ)*pairing y a := by
    rw [← pairing_natural,e,pairing_natural]
  rw [he,← mul_assoc] at hmul
  have hi : i = j*k := by exact_mod_cast mul_right_cancel₀ hp.ne' hmul
  rw [hi,mul_smul] at e
  funext u
  have h := congrFun e u
  simp only [Pi.smul_apply,nsmul_eq_mul] at h ⊢
  exact (mul_left_cancel₀ (by exact_mod_cast hj.ne' : (j:ℤ) ≠ 0) h).symm

theorem primitive_exists (ha : a ≠ 0) : ∃ b ∈ posRay a, Prim b := by
  classical
  let P := fun k : ℕ => ∃ b ∈ posRay a, pairing b a = (k:ℤ)
  have ex : ∃ k, P k := ⟨_,a,self_posRay a,(Int.toNat_of_nonneg
    (posRay_direction ha a (self_posRay a)).le).symm⟩
  obtain ⟨b,hb,he⟩ := Nat.find_spec ex
  have hb0 : b ≠ 0 := fun h => posRay_zero ha (h ▸ hb)
  refine ⟨b,hb,minimal_integral hb0 ?_⟩
  intro c hc
  have hc' := posRay_trans hb hc
  have hm : pairing b a ≤ pairing c a := by
    rw [he]
    have le := Nat.find_min' ex (show P (pairing c a).toNat from
      ⟨c,hc',(Int.toNat_of_nonneg (posRay_direction ha c hc').le).symm⟩)
    have pos := posRay_direction ha c hc'
    omega
  obtain ⟨i,j,hi,hj,e⟩ := hb
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<j by exact_mod_cast hj)
  rw [← pairing_natural, pairing_comm c b, ← pairing_natural,←e,pairing_natural,pairing_natural,
    pairing_comm a b,pairing_comm a c]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem Prim.aligned (ha : Prim a) (T : TorusChart r G) (H : Subgroup (MatGroup n K)) :
    posStream T H a ≤ FL.aligned T a :=
  le_trans (flow_mono le_rfl ha.2.le) (stream_aligned T H a)

end
end FL
end

section
namespace FL
noncomputable section
open ST PI PI.SS
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b c δ : Weight r} {g u w : G}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : G →* Module.End K V}
    {x y v : V} {C : Set V} {D : VSplit T ρ}

variable [Module.Finite K V] {B : Subgroup (MatGroup n K)}

theorem Ends.moves_lower (p : Ends T ρ C δ a b) (hδ : Prim δ) (D : VSplit T ρ)
    (h : FlagOrbit ρ C v T B) (hf : LineFlags ρ C)
    (hG : GeomReductive G) (hB : IsBorelOf B G) {w u : G}
    (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    (hu : u.val ∈ posStream T G δ) (hu1 : u.val ≠ 1)
    {x : V} (hx : x ∈ C) (hx0 : x ≠ 0) (hwt : VWeight T ρ a x) :
    u.val ∉ LineStab ρ x := by
  let hc := h.toHomCone hG.1 hG.2.1
  obtain ⟨y,hy,hy0,hst,hm⟩ := h.pos_moves hf hG hB hδ.1 hu hu1
  obtain ⟨d,_,hd⟩ := D.fixed_weight hy0 (fun t =>
    (mem_lineStab ρ y (torusMon T t)).mp (hst ⟨_,rfl⟩))
  have hhi := p.flip_lo hc D hw hn hwt
  have ho := hδ.aligned T G hu
  have he := p.fix_upper hc D hu ho (hc.stable w _ hx) hhi
  have hwx : w.val ∉ LineStab ρ x := by
    intro he'
    obtain ⟨c,hec⟩ := (mem_lineStab ρ x w).mp he'
    exact p.different (VWeight.unique (hec.symm ▸ hwt.scaled c) hhi (action_ne ρ hx0 w))
  intro hu'
  apply no_double_fix D hc hδ.1 hw hn hu ho hy hy0 hd hm hx hx0 hwt hwx hu'
  exact (mem_lineStab ρ (ρ w x) u).mpr ⟨1,he.trans (one_smul K _).symm⟩

end
end FL
end

section
namespace FL
noncomputable section
open ST PI PI.SS
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b c δ : Weight r} {g u w : G}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : G →* Module.End K V}
    {x y v : V} {C : Set V} {D : VSplit T ρ}

variable [Module.Finite K V] {B : Subgroup (MatGroup n K)}

theorem pos_transitive (hδ : Prim δ) (D : VSplit T ρ)
    (h : FlagOrbit ρ C v T B) (hf : LineFlags ρ C)
    (hG : GeomReductive G) (hB : IsBorelOf B G) {w u z : G}
    (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    (hu : u.val ∈ posStream T G δ) (hu1 : u.val ≠ 1)
    (hz : z.val ∈ posStream T G δ) (hz1 : z.val ≠ 1) :
    ∃ t : SplitPoints r K, (T.t t)⁻¹ * u.val * T.t t * z.val = 1 := by
  let hc := h.toHomCone hG.1 hG.2.1
  obtain ⟨y,hy,hy0,hst,hm⟩ := h.pos_moves hf hG hB hδ.1 hu hu1
  obtain ⟨a,_,hya⟩ := D.fixed_weight hy0 (fun t =>
    (mem_lineStab ρ y (torusMon T t)).mp (hst ⟨_,rfl⟩))
  have hu' := hδ.aligned T G hu
  have hz' := hδ.aligned T G hz
  obtain ⟨b,p,hb⟩ := D.moved_high hc hδ.1 hu hu' hy hy0 hya hm
  have hzx := hc.stable z _ hy
  have hr := D.align_rail hc z hz' hya
  have h1 : D.P a (ρ z y) ≠ 0 := by
    rw [D.path_low h.regular hδ.1 hz hya (p.lo_in D) le_rfl,(D.project_self hya hy0).2]
    exact hy0
  have h2 : D.P b (ρ z y) ≠ 0 := by
    intro he
    have hwt := p.only_lo hc hr hzx (action_ne ρ hy0 z) he
    exact p.moves_lower hδ D h hf hG hB hw hn hz hz1 hy hy0 hya
      ((mem_lineStab ρ y z).mpr ((hc.vertex D a p.lo).2 y hy hy0 hya _ hzx hwt))
  obtain ⟨t,ht⟩ := p.kill_high hc hu hu' hy hy0 hya hb hzx hr h1 h2
  have hm : (u * torusMon T t * z).val ∈ LineStab ρ y := by
    apply (mem_lineStab ρ y _).mpr
    rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp]
    exact (hc.vertex D a p.lo).2 y hy hy0 hya _
      (hc.stable u _ (hc.stable (torusMon T t) _ hzx)) ht
  let k := (torusMon T t)⁻¹ * (u * torusMon T t * z)
  have hk : k.val = (T.t t)⁻¹ * u.val * T.t t * z.val := by
    change (T.t t)⁻¹ * (u.val * T.t t * z.val) = _
    simp only [mul_assoc]
  have hk' : k.val ∈ posStream T G δ := by
    rw [hk]
    apply (posStream T G δ).mul_mem _ hz
    have h := posStream_stable (stable_of_le T.inside) δ t⁻¹ _ hu
    rwa [map_inv,inv_inv] at h
  refine ⟨t,?_⟩
  rw [← hk]
  by_contra hh
  exact p.moves_lower hδ D h hf hG hB hw hn hk' hh hy hy0 hya
    ((LineStab ρ y).mul_mem ((LineStab ρ y).inv_mem (hst ⟨t,rfl⟩)) hm)

theorem root_range_eq (hδ : Prim δ) (D : VSplit T ρ) (h : FlagOrbit ρ C v T B)
    (hf : LineFlags ρ C) (hG : GeomReductive G) (hB : IsBorelOf B G) {w : G}
    (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    {α : Weight r} (ha : α ∈ posRay δ) {u : K → MatGroup n K}
    (hu : RootMap T G α u) :
    Set.range u = (posStream T G δ : Set (MatGroup n K)) := by
  have mem (r : K) : u r ∈ posStream T G δ := by
    rw [← posStream_eq T G ha]
    exact root_in_posStream hG.1 hu r
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨r,rfl⟩
    exact mem r
  intro z hz
  by_cases h0 : z = 1
  · exact ⟨0,hu.2.1.trans h0.symm⟩
  let p : G := ⟨u 1,(mem 1).1⟩
  let q : G := ⟨z,(posStream_le T G δ) hz⟩
  have hp : u 1 ≠ 1 := fun he => one_ne_zero (root_inj hu (he.trans hu.2.1.symm))
  obtain ⟨t,ht⟩ := pos_transitive hδ D h hf hG hB (u := p) (z := q)
    hw hn (mem 1) hp hz h0
  change (T.t t)⁻¹ * u 1 * T.t t * z = 1 at ht
  have e := hu.2.2.2.2.2.2 t⁻¹ 1
  rw [map_inv,inv_inv,mul_one] at e
  rw [e] at ht
  refine ⟨-(wtEval α t⁻¹ : K),?_⟩
  apply mul_left_cancel (a := u (wtEval α t⁻¹ : K))
  rw [← hu.2.2.1,add_neg_cancel,hu.2.1,ht]

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]


variable {n r : ℕ} {G B H : Subgroup (MatGroup n K)} [IsAlgClosed K]

theorem torus_nil_one (T : TorusChart r G) {x : MatGroup n K} (ht : x ∈ T.t.range)
    (hx : IsNilpotent (x.val - 1)) : x = 1 := by
  obtain ⟨t,rfl⟩ := ht
  obtain ⟨s,A,hA,hw⟩ := ST.decompose T
  let X := (T.t t).val - 1
  have eq (a) (ha : a ∈ s) : X * A a = (ST.ev a t - 1) • A a := by
    dsimp only [X]
    rw [sub_mul,one_mul,(hw t a ha).1,sub_smul,one_smul]
  obtain ⟨m,hm⟩ := hx
  have hz (a) (ha : a ∈ s) : X * A a = 0 := by
    have pw (j : ℕ) : X^j * A a = (ST.ev a t - 1)^j • A a := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ',mul_assoc,ih,mul_smul_comm,eq a ha,smul_smul,pow_succ]
    have h := pw m
    change X^m = 0 at hm
    rw [hm,zero_mul,eq_comm,smul_eq_zero] at h
    rw [eq a ha]
    rcases h with h|h
    · rw [eq_zero_of_pow_eq_zero h,zero_smul]
    · rw [h,smul_zero]
  apply Units.ext
  apply sub_eq_zero.mp
  change X = 0
  rw [← mul_one X,← hA,Finset.mul_sum]
  exact Finset.sum_eq_zero hz

theorem normalizer_in_flag (T : TorusChart r G) {D : Subgroup (MatGroup n K)}
    (ht : T.t.range ≤ D)
    (F : ℕ → Submodule K (Fin n → K)) (hm : Monotone F)
    (hd : ∀ i ≤ n, finrank K (F i) = i)
    (hs : ∀ g ∈ D, ∀ i, ∀ v ∈ F i, Matrix.toLin' g.val v ∈ F i)
    {x : MatGroup n K} (hx : x ∈ D) (hn : x ∈ normGrp T) : x ∈ T.t.range := by
  have hst : ∀ g : D, ∀ i, ∀ v ∈ F i, standard D g v ∈ F i := fun g => hs g.val g.property
  apply T.maximal x hn.1
  intro t
  apply (commutatorElement_eq_one_iff_commute.mp _).eq
  have ht' : T.t t ∈ T.t.range := ⟨t,rfl⟩
  apply torus_nil_one T (T.t.range.mul_mem ((hn.2 _).mp ht') (T.t.range.inv_mem ht'))
  apply Invis.falls_nil F hd
  intro i hi v hv
  let a : D := ⟨x,hx⟩
  let b : D := ⟨T.t t,ht ht'⟩
  have he : ⁅a,b⁆ ∈ Subgroup.derivedSeries D 1 :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  exact flag_derived (standard D) F hm hd hst 1 _ he i hi v hv

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]


variable {n r : ℕ} {G B H : Subgroup (MatGroup n K)} [IsAlgClosed K]

theorem normalizer_power (T : TorusChart r G) {x : MatGroup n K} (hx : x ∈ normGrp T) :
    ∃ m : ℕ, 0 < m ∧ x^m ∈ T.t.range := by
  obtain ⟨t,ht⟩ := ST.reg_element T
  let f : normGrp T → ST.Mat n K := fun y => (y.val * T.t t * y.val⁻¹).val
  let _ : Finite (Set.range f) := (finite_conjugates T t).to_subtype
  let q : ℕ → ↥(Set.range f) := fun i => ⟨_,⟨_,(normGrp T).pow_mem hx i⟩,rfl⟩
  have aux (i j : ℕ) (hij : i < j) (he : q i = q j) :
      ∃ m : ℕ, 0 < m ∧ x^m ∈ T.t.range := by
    have h : x^i * T.t t * (x^i)⁻¹ = x^j * T.t t * (x^j)⁻¹ :=
      Units.ext (congrArg Subtype.val he)
    refine ⟨j-i,Nat.sub_pos_of_lt hij,ht _ (G.pow_mem hx.1 _) ?_⟩
    rw [show x^j = x^i * x^(j-i) by rw [← pow_add,Nat.add_sub_of_le hij.le]] at h
    calc
      _ = (x^i)⁻¹ * (x^i * x^(j-i) * T.t t * (x^i * x^(j-i))⁻¹) * (x^i * x^(j-i)) := by group
      _ = _ := by rw [← h];group
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite q
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux i j h he
  · exact aux j i h he.symm

theorem normalized_down (T : TorusChart r G) {x : MatGroup n K} (hx : x ∈ normGrp T)
    (ht : T.t.range ≤ B) (hb : B ≤ H) (h : ∀ u ∈ H, x*u*x⁻¹ ∈ B) :
    H = B := by
  obtain ⟨m,hm,he⟩ := normalizer_power T hx
  apply le_antisymm _ hb
  intro u hu
  have hh (j : ℕ) : x^(j+1)*u*(x^(j+1))⁻¹ ∈ B := by
    induction j with
    | zero => simpa using h u hu
    | succ j ih =>
      rw [pow_succ' x (j+1),show x * x^(j+1) * u * (x * x^(j+1))⁻¹ =
        x*(x^(j+1)*u*(x^(j+1))⁻¹)*x⁻¹ by group]
      exact h _ (hb ih)
  have hxB := ht he
  have hy := hh (m-1)
  rw [Nat.sub_add_cancel hm] at hy
  simpa [mul_assoc] using B.mul_mem (B.mul_mem (B.inv_mem hxB) hy) hxB

theorem solvable_fixed (ρ : G →* End K V) (C : Set V)
    (hr : Regular (ST.coords G) ρ) (hc : ClosedCone K C) (hne : ∃ v ∈ C, v ≠ 0)
    (hs : ∀ g : G, ∀ v ∈ C, ρ g v ∈ C)
    (hg : H ≤ G) (hi : ZIrreducible H) (hsol : Group.IsSolvable H) :
    ∃ w ∈ C, w ≠ 0 ∧ H ≤ LineStab ρ w := by
  obtain ⟨w,hw,hw0,hfix⟩ := borel_fixed H hi hsol _ (regular_sub ρ hr hg) C hc hne
    (fun g => hs (Subgroup.inclusion hg g))
  exact ⟨w,hw,hw0,fun y hy => (mem_lineStab ρ w ⟨y,hg hy⟩).mpr (hfix ⟨y,hy⟩)⟩

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.SS InnerForms Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]


variable {n r : ℕ} {G B H : Subgroup (MatGroup n K)} [IsAlgClosed K]

theorem borel_exists (T : TorusChart r G) (hc : ZClosed G) (hi : ZIrreducible G) :
    ∃ B, IsBorelOf B G ∧ T.t.range ≤ B := by
  let _ : Module.Finite K (FP K n) := fp_finite K n
  obtain ⟨ρ,C,hr,hC,hne,hs,hf⟩ := flag_model G
  obtain ⟨U,hUC,hu,hu0,hst,htr⟩ := minimal_orbit G hc hi ρ hr C hC hne hs
  have hsol : Group.IsSolvable T.t.range :=
    Group.isSolvable_of_comm fun a b => Subtype.ext (torus_comm T a.property b.property).eq
  obtain ⟨v,hv,hv0,ht⟩ := solvable_fixed ρ U hr hu hu0 hst T.inside (torus_irred T) hsol
  let D := partGroup (LineStab ρ v)
  have hle : D ≤ LineStab ρ v := part_subset _
  have ht' : T.t.range ≤ D := split_part _ T.t ht
  have hsolD : Group.IsSolvable D := by
    obtain ⟨F,hm,hd,hstab⟩ := hf _ (hUC hv) hv0
    apply flag_solvable D F hm hd
    intro x hx
    let g : G := ⟨x,LineStab_le ρ v (hle hx)⟩
    exact hstab g ((mem_lineStab ρ v g).mp (hle hx))
  refine ⟨D,⟨hle.trans (LineStab_le ρ v),part_closed _ (lineStab_closed ρ hc hr v hv0),
    irr_part _,hsolD,?_⟩,ht'⟩
  intro A hDA hAG _ hiA hsA
  obtain ⟨w,hw,hw0,hfix⟩ := solvable_fixed ρ U hr hu hu0 hst hAG hiA hsA
  obtain ⟨g,hg,c,hc0,he⟩ := fixed_lines_trans ρ T hc hr hv0 ht
    (ht'.trans (hDA.trans hfix)) (htr v hv hv0 w hw hw0)
  have hg' : g.val⁻¹ ∈ normGrp T := (normGrp T).inv_mem (show g.val ∈ normGrp T from
    ⟨g.property,hg⟩)
  apply normalized_down T hg' ht' hDA
  intro x hx
  rw [inv_inv]
  refine ⟨_,irr_translate (show Irr (A : Set (MatGroup n K)) from hiA) g.val⁻¹ g.val,
    ?_,⟨1,A.one_mem,by simp⟩,⟨x,hx,rfl⟩⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (stab_translates ρ hc0 g he ⟨y,hAG hy⟩).mp (hfix hy)

end
end FL
end


/- Matrix source: RankOne.lean -/

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]


variable {n r : ℕ} {G B H : Subgroup (MatGroup n K)}

def restrictTorus (T : TorusChart r G) {L : Subgroup (MatGroup n K)}
    (ht : T.t.range ≤ L) (hl : L ≤ G) : TorusChart r L where
  t := T.t
  inside := ht
  injective := T.injective
  regular := T.regular
  inverse := T.inverse
  maximal g hg := T.maximal g (hl hg)

theorem restrict_positive (T : TorusChart r G) {L : Subgroup (MatGroup n K)}
    (ht : T.t.range ≤ L) (hl : L ≤ G) (a : Weight r) :
    Positive (restrictTorus T ht hl) L a ↔ Positive T L a := Iff.rfl

theorem restrict_coroot (T : TorusChart r G) {L : Subgroup (MatGroup n K)}
    (ht : T.t.range ≤ L) (hl : L ≤ G) (a b : Weight r) :
    CorootOf (restrictTorus T ht hl) a b ↔ CorootIn T L a b := Iff.rfl

end
end FL
end

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


open Module
variable {V : Type} [AddCommGroup V] [Module K V]
  {ρ : G →* Module.End K V} {T : TorusChart r G}
  {C : Set V} {v : V}

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem aligned_factor (T : TorusChart r G) (a : Weight r) (i : ℕ) :
    aligned T (i • a) ≤ aligned T a := by
  have ha : rayAlg (K:=K) (i • a) ≤ rayAlg a := by
    apply Algebra.adjoin_le
    rintro _ ⟨m,rfl⟩
    have eq : (rayChar (K:=K) (i • a) m : SplitPoints r K → K) =
        fun t => ((wtEval a t)^((i:ℤ)*m) : Kˣ).val := by
      funext t
      change ((wtEval (i • a) t)^m : Kˣ).val = _
      rw [show i • a = (i:ℤ) • a by simp,wt_smul,zpow_mul]
    change (rayChar (K:=K) (i • a) m : SplitPoints r K → K) ∈ rayAlg a
    rw [eq]
    exact power_mem _ _
  intro g hg
  exact ⟨fun i j => ha (hg.1 i j),fun i j => ha (hg.2 i j)⟩

def Reflections (T : TorusChart r G) : Prop :=
  ∀ a, Positive T G a → ∃ w ∈ rayNorm T a, w ∉ T.t.range

theorem Reflections.coroot (hr : Reflections T) (a : Weight r) (ha : Positive T G a) :
    ∃ b, CorootOf T a b := by
  obtain ⟨w,hw,hn⟩ := hr a ha
  have norm : ∀ t, w * T.t t * w⁻¹ ∈ T.t.range := fun t =>
    ((show w ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)) from hw.1.2) (T.t t)).mp ⟨_,rfl⟩
  exact coroot_normalized T G le_rfl a ha.choose_spec.1 w hw.1.1 hn hw.2 norm

theorem Reflections.full_ray (hr : Reflections T) (hG : GeomReductive G)
    (hB : IsBorelOf B G) (ht : T.t.range ≤ B)
    {a : Weight r} {u : K → MatGroup n K} (hu : RootMap T G a u) :
    Set.range u = (posStream T G a : Set (MatGroup n K)) := by
  let _ : Module.Finite K (FP K n) := fp_finite K n
  obtain ⟨σ,U,y,h,hf⟩ := full_flags hG hB T ht
  obtain ⟨D⟩ := split_rep T σ h.regular
  obtain ⟨w,hw,hwt⟩ := hr a ⟨u,hu⟩
  obtain ⟨δ,hδ,hd⟩ := primitive_exists hu.1
  have ha := posRay_symm hδ
  have hw' : w ∈ rayNorm T δ := by
    refine ⟨hw.1,?_⟩
    obtain ⟨i,_,e⟩ := hd.2.le ha
    exact aligned_factor T δ i (e ▸ hw.2)
  let z : G := ⟨w,hw.1.1⟩
  rw [← posStream_eq T G hδ]
  exact root_range_eq hd D h hf hG hB (w := z) hw' hwt ha hu

def AlignedLimit (T : TorusChart r G) (ρ : G →* End K V) (C : Set V)
    (D : VSplit T ρ) : Prop :=
  ∀ (v : V), v ∈ C → v ≠ 0 → T.t.range ≤ LineStab ρ v →
    ∀ (u w : G) (δ b : Weight r), u.val ∈ aligned T δ →
    w.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)) → b ∈ D.S →
    (∀ i ∈ D.S, D.P i (ρ u v) ≠ 0 → i ≠ b → pairing i δ < pairing b δ) →
    (∃ k : K, k ≠ 0 ∧ D.P b (ρ u v) = k • ρ w v) → w.val ∈ aligned T δ

theorem lift_reflection [Module.Finite K V] (h : FlagOrbit ρ C v T B)
    (hf : LineFlags ρ C) (hG : GeomReductive G) (hB : IsBorelOf B G)
    (D : VSplit T ρ) (hlim : AlignedLimit T ρ C D) : Reflections T := by
  intro a
  rintro ⟨u,hu⟩
  let z : G := ⟨u 1,hu.2.2.2.1 1⟩
  have hz : z.val ∈ posStream T G a := root_in_posStream hG.1 hu 1
  have ha : z.val ∈ aligned T a := root_aligned T G a 1 u (by simpa using hu) 1
  have hz1 : z.val ≠ 1 := fun he => one_ne_zero (root_inj hu (he.trans hu.2.1.symm))
  obtain ⟨x,hx,hx0,ht,hmove⟩ := h.pos_moves hf hG hB hu.1 hz hz1
  have hom := h.toHomCone hG.1 hG.2.1
  obtain ⟨p,_,hwt⟩ := D.fixed_weight hx0 (fun t =>
    (mem_lineStab ρ x (torusMon T t)).mp (ht ⟨t,rfl⟩))
  obtain ⟨b,ends,hb⟩ := D.moved_high hom hu.1 (u := z) hz ha hx hx0 hwt hmove
  have hin := ends.hi_in D
  have ht' := ends.right_high hom (D.align_rail hom z ha hwt) (hom.stable z x hx)
  have hm := D.highest hom.closed (hom.t_stable T) _ (hom.stable z x hx) b a hin ht'
  obtain ⟨w,hw,he⟩ := fixed_lines_trans ρ T hG.1 hom.hr hx0 ht
    (D.is_weight hin (ρ z x)).stab (hom.trans x hx hx0 _ hm hb)
  have hwa := hlim x hx hx0 ht z w a b ha hw hin ht' he
  refine ⟨w.val,⟨⟨w.property,hw⟩,hwa⟩,?_⟩
  intro hwT
  obtain ⟨c,hc⟩ := (mem_lineStab ρ x w).mp (ht hwT)
  obtain ⟨k,_,hk⟩ := he
  have hwb : VWeight T ρ p (D.P b (ρ z x)) := by
    intro t
    rw [hk,hc,map_smul,map_smul,hwt t,smul_comm (ev p t) k,smul_comm (ev p t) c]
  have hel := D.project_eq hwb hin (show D.P b (D.P b (ρ z x)) ≠ 0 by
    rw [(D.project_self (D.is_weight hin _) hb).2]
    exact hb)
  exact ends.different hel

end
end FL
end


/- Matrix source: Limits.lean -/

/- SPDX-License-Identifier: Apache-2.0 -/

section
/-! A specialization lemma for the orbit map. The parameter over a
generic translate is never a zero divisor on the source base change.
We only need this statement after localizing away from zero in A. -/
namespace FL
open scoped TensorProduct nonZeroDivisors
open Algebra.TensorProduct
noncomputable section

section
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C]

theorem tmul_left_cancel (F : Type) [Field F] [Algebra A F] [Algebra F C]
    [IsScalarTower A F C] {t : C} [IsDomain C] (ht : t ≠ 0)
    (y : C ⊗[A] B) (hy : (t ⊗ₜ[A] (1:B)) * y = 0) : y = 0 := by
  let u := LinearMap.mulLeft F t
  have hu : Function.Injective u := fun _ _ h => mul_left_cancel₀ ht h
  obtain ⟨v,hv⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  let V := (v.restrictScalars A).rTensor B
  have back (w : C ⊗[A] B) : V ((t ⊗ₜ[A] (1:B))*w) = w := by
    induction w using TensorProduct.inductionOn with
    | add a b ha hb => rw [mul_add,map_add,ha,hb]
    | tmul c b =>
      rw [tmul_mul_tmul,one_mul]
      have e : v (t*c) = c := DFunLike.congr_fun hv c
      exact congrArg (fun x => x ⊗ₜ[A] b) e
  simpa only [hy,map_zero] using (back y).symm

set_option maxHeartbeats 800000 in
theorem tensor_specialize [IsDomain A] [IsDomain B] [IsDomain C] [FaithfulSMul A B]
    (e : C →ₐ[A] B) (t : C) (ht : t ≠ 0) (y : C ⊗[A] B)
    (hy : IsNilpotent ((t ⊗ₜ[A] (1:B)) * y)) :
    lift e (AlgHom.id A B) (fun _ _ => Commute.all _ _) y = 0 := by
  let S := (A⁰).map (algebraMap A C)
  let U := Localization S
  let L := FractionRing B
  let F := FractionRing A
  have hinj : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective _ _
  have hs (x : C) (hx : x ∈ S) : e x ≠ 0 := by
    obtain ⟨a,ha,rfl⟩ := hx
    rw [e.commutes]
    exact (map_ne_zero_iff _ hinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha)
  have hS : S ≤ C⁰ := by
    intro x hx
    exact mem_nonZeroDivisors_iff_ne_zero.mpr fun h => hs x hx (h ▸ map_zero e)
  let _ : IsDomain U := IsLocalization.isDomain_of_le_nonZeroDivisors U hS
  let i : C →ₐ[A] U := IsScalarTower.toAlgHom A C U
  let j : B →ₐ[A] L := IsScalarTower.toAlgHom A B L
  have jinj : Function.Injective j := IsFractionRing.injective B L
  have hu : ∀ x : A⁰, IsUnit (algebraMap A U x.val) := by
    intro x
    rw [IsScalarTower.algebraMap_apply A C U]
    exact IsLocalization.map_units U (⟨_,x.val,x.property,rfl⟩ : S)
  let _ : Algebra F U := (IsLocalization.lift (S:=F) hu).toAlgebra
  let _ : IsScalarTower A F U := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.lift_eq (S:=F) hu a).symm
  have hju : ∀ x : S, IsUnit ((j.comp e) x.val) := fun x =>
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff j jinj).mpr (hs x.val x.property))
  let ev : U →ₐ[A] L := IsLocalization.liftAlgHom hju
  have hev (c : C) : ev (i c) = j (e c) := IsLocalization.lift_eq hju c
  let q : C ⊗[A] B →ₐ[A] U ⊗[A] B := Algebra.TensorProduct.map i (AlgHom.id A B)
  have ht' : i t ≠ 0 := (map_ne_zero_iff i (IsLocalization.injective U hS)).mpr ht
  have hz : IsNilpotent (q y) := by
    obtain ⟨n,hn⟩ := hy.map q
    rw [map_mul,Algebra.TensorProduct.map_tmul,map_one,mul_pow] at hn
    refine ⟨n,?_⟩
    suffices ∀ m : ℕ, (i t ⊗ₜ[A] (1:B))^m * (q y)^n = 0 → (q y)^n = 0 from this n hn
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',mul_assoc]
      exact fun h => ih (tmul_left_cancel F ht' _ h)
  let p := lift ev j (fun _ _ => Commute.all _ _)
  let p' := lift e (AlgHom.id A B) (fun _ _ => Commute.all _ _)
  have eq (x : C ⊗[A] B) : p (q x) = j (p' x) := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      change ev (i a) * j b = j (e a * b)
      rw [hev,map_mul]
    | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  apply jinj
  change j (p' y) = _
  rw [←eq,map_zero]
  exact (hz.map p).eq_zero

end
end
end FL
end

section
namespace FL
open scoped TensorProduct
open Algebra.TensorProduct PI.SS
noncomputable section

variable {K A B C : Type} [Field K] [IsAlgClosed K]
    [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
    [CommRing C] [IsDomain C] [Algebra K C] [Algebra.FiniteType K C]

set_option maxHeartbeats 1600000 in
theorem generic_over [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra A B] [Algebra A C] [IsScalarTower K A B] [IsScalarTower K A C]
    [FaithfulSMul A B] (e : C →ₐ[A] B) (t : C) (ht : t ≠ 0) (y : C ⊗[K] B)
    (hy : lift (e.restrictScalars K) (AlgHom.id K B) (fun _ _ => Commute.all _ _) y ≠ 0) :
    ∃ (φ : C →ₐ[K] K) (ψ : B →ₐ[K] K), φ t ≠ 0 ∧
      (∀ a : A, φ (algebraMap A C a) = ψ (algebraMap A B a)) ∧
      lift φ ψ (fun _ _ => Commute.all _ _) y ≠ 0 := by
  let _ : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType K A B
  let _ : IsScalarTower K A (C ⊗[A] B) :=
    IsScalarTower.of_algebraMap_eq fun k => by
      rw [Algebra.TensorProduct.algebraMap_apply,Algebra.TensorProduct.algebraMap_apply,
        IsScalarTower.algebraMap_apply K A C]
  let _ : Algebra.FiniteType K (C ⊗[A] B) :=
    Algebra.FiniteType.trans (S:=C) inferInstance inferInstance
  let i : C →ₐ[K] C ⊗[A] B := includeLeft
  let j : B →ₐ[K] C ⊗[A] B := (includeRight : B →ₐ[A] C ⊗[A] B).restrictScalars K
  let Q := lift i j (fun _ _ => Commute.all _ _)
  have pair (a : A) : i (algebraMap A C a) = j (algebraMap A B a) :=
    Algebra.TensorProduct.algebraMap_apply' a
  by_contra hn
  have htq : IsNilpotent ((t ⊗ₜ[A] (1:B)) * Q y) := by
    apply nilpotent_of_vanishes (K:=K)
    intro s
    rw [map_mul]
    by_cases h : s (i t) = 0
    · change s (i t) * _ = _
      rw [h,zero_mul]
    have hh (z : C ⊗[K] B) :
        s (Q z) = lift (s.comp i) (s.comp j) (fun _ _ => Commute.all _ _) z := by
      induction z using TensorProduct.inductionOn with
      | tmul c b =>
        change s (i c * j b) = s (i c) * s (j b)
        rw [map_mul]
      | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
    by_cases hz : s (Q y) = 0
    · rw [hz,mul_zero]
    exact False.elim (hn ⟨s.comp i,s.comp j,h,fun a => congrArg s (pair a),
      (hh y).symm.trans_ne hz⟩)
  have he := tensor_specialize e t ht (Q y) htq
  let r := lift e (AlgHom.id A B) (fun _ _ => Commute.all _ _)
  have hh (z : C ⊗[K] B) : r (Q z) =
      lift (e.restrictScalars K) (AlgHom.id K B) (fun _ _ => Commute.all _ _) z := by
    induction z using TensorProduct.inductionOn with
    | tmul c b =>
      change r (i c * j b) = e c * b
      rw [map_mul]
      change e c * 1 * (e 1 * b) = _
      rw [map_one,mul_one,one_mul]
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  exact hy ((hh y).symm.trans he)

set_option maxHeartbeats 1600000 in
theorem generic_pair {ι : Type} (e : C →ₐ[K] B) (u : ι → C) (v : ι → B)
    (he : ∀ i, e (u i) = v i)
    (hker : ∀ p : MvPolynomial ι K, MvPolynomial.aeval (R:=K) v p = 0 → MvPolynomial.aeval (R:=K) u p = 0)
    (t : C) (ht : t ≠ 0) (y : C ⊗[K] B)
    (hy : lift e (AlgHom.id K B) (fun _ _ => Commute.all _ _) y ≠ 0) :
    ∃ (φ : C →ₐ[K] K) (ψ : B →ₐ[K] K), φ t ≠ 0 ∧
      (∀ i, φ (u i) = ψ (v i)) ∧ lift φ ψ (fun _ _ => Commute.all _ _) y ≠ 0 := by
  let A := (MvPolynomial.aeval (R:=K) v).range
  let π : MvPolynomial ι K →ₐ[K] A := (MvPolynomial.aeval (R:=K) v).rangeRestrict
  have hs : Function.Surjective π := AlgHom.rangeRestrict_surjective _
  have hle : RingHom.ker π.toRingHom ≤ RingHom.ker (MvPolynomial.aeval (R:=K) u).toRingHom :=
    fun p hp => hker p (congrArg Subtype.val hp)
  let f : A →ₐ[K] C := AlgHom.liftOfSurjective π hs (MvPolynomial.aeval (R:=K) u) hle
  have hf (p) : f (π p) = MvPolynomial.aeval (R:=K) u p := AlgHom.liftOfSurjective_apply _ _ _ _ _
  let _ : Algebra A C := f.toRingHom.toAlgebra
  let _ : IsScalarTower K A C := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  let E : C →ₐ[A] B :=
    { e.toRingHom with
      commutes' := by
        intro a
        obtain ⟨p,rfl⟩ := hs a
        change e (f (π p)) = MvPolynomial.aeval (R:=K) v p
        rw [hf,MvPolynomial.comp_aeval_apply,funext he] }
  obtain ⟨φ,ψ,ht',hp,hy'⟩ := generic_over (K:=K) E t ht y hy
  refine ⟨φ,ψ,ht',fun i => ?_,hy'⟩
  have hh := hp (π (MvPolynomial.X i))
  change φ (f (π (MvPolynomial.X i))) = ψ (MvPolynomial.aeval (R:=K) v (MvPolynomial.X i)) at hh
  rwa [hf,MvPolynomial.aeval_X,MvPolynomial.aeval_X] at hh

end
end FL
end

section
namespace FL
open scoped TensorProduct
open PI PI.SS ST MvPolynomial
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
noncomputable section

variable {K : Type} [Field K] {n : ℕ} {G : Subgroup (MatGroup n K)}

theorem mixed_test {B C : Type} [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (i : Rg G →ₐ[K] C) (j : Rg G →ₐ[K] B)
    (f : G → K) (hf : RegOn (ST.coords G) f) :
    ∃ y : C ⊗[K] B, ∀ (φ : C →ₐ[K] K) (ψ : B →ₐ[K] K) (g h : G),
      (∀ a : Rg G, φ (i a) = a.val g) → (∀ a : Rg G, ψ (j a) = a.val h) →
      Algebra.TensorProduct.lift φ ψ (fun _ _ => Commute.all _ _) y = f (g⁻¹*h) := by
  let U (x : PI.Slot n) := i (regGen (ST.coords G) x)
  let V (x : PI.Slot n) := j (regGen (ST.coords G) x)
  let X (x : PI.Slot n) : C ⊗[K] B :=
    if x.1 then ∑ k : Fin n, U (false,x.2.1,k) ⊗ₜ[K] V (true,k,x.2.2)
    else ∑ k : Fin n, U (true,k,x.2.2) ⊗ₜ[K] V (false,x.2.1,k)
  obtain ⟨p,hp⟩ := hf
  refine ⟨aeval X p,?_⟩
  intro φ ψ g h hg hh
  let Φ := Algebra.TensorProduct.lift φ ψ (fun _ _ => Commute.all _ _)
  have he : (fun x => Φ (X x)) = ST.coords G (g⁻¹*h) := by
    funext x
    rcases x with ⟨e,u,v⟩
    cases e
    · simp only [X,Bool.false_eq_true,↓reduceIte,map_sum,Φ,Algebra.TensorProduct.lift_tmul,
        U,V,hg,hh]
      change (∑ k, g.val.val k v * (h.val⁻¹).val u k) =
        (((g⁻¹*h).val)⁻¹).val u v
      rw [Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,inv_inv,Units.val_mul,Matrix.mul_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [X,↓reduceIte,map_sum,Φ,Algebra.TensorProduct.lift_tmul,U,V,hg,hh]
      change (∑ k, (g.val⁻¹).val u k * h.val.val k v) = (g⁻¹*h).val.val u v
      rw [Subgroup.coe_mul,Subgroup.coe_inv,Units.val_mul,Matrix.mul_apply]
  change Φ (aeval X p) = _
  rw [comp_aeval_apply,he,aeval_eq_eval,hp]

theorem mixed_nonzero {B C : Type} [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (e : C →ₐ[K] B) (φ : B →ₐ[K] K) (y : C ⊗[K] B)
    (h : Algebra.TensorProduct.lift (φ.comp e) φ (fun _ _ => Commute.all _ _) y ≠ 0) :
    Algebra.TensorProduct.lift e (AlgHom.id K B) (fun _ _ => Commute.all _ _) y ≠ 0 := by
  have eq : φ (Algebra.TensorProduct.lift e (AlgHom.id K B) (fun _ _ => Commute.all _ _) y) =
      Algebra.TensorProduct.lift (φ.comp e) φ (fun _ _ => Commute.all _ _) y := by
    clear h
    induction y using TensorProduct.inductionOn with
    | tmul a b => exact map_mul φ (e a) b
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  intro he
  rw [he,map_zero] at eq
  exact h eq.symm

abbrev Lines (G : Subgroup (MatGroup n K)) := Polynomial (Rg G)
abbrev Arcs (G : Subgroup (MatGroup n K)) := Polynomial (Lines G)

def lineBase (G : Subgroup (MatGroup n K)) : Rg G →ₐ[K] Lines G :=
  IsScalarTower.toAlgHom K _ _

def arcBase (G : Subgroup (MatGroup n K)) : Lines G →ₐ[K] Arcs G :=
  IsScalarTower.toAlgHom K _ _

def arcZero (G : Subgroup (MatGroup n K)) : Arcs G →ₐ[K] Lines G :=
  (Polynomial.aeval (0 : Lines G)).restrictScalars K

def lineAt (g : G) (a : K) : Lines G →ₐ[K] K :=
  let f := (Pi.evalAlgHom K (fun _ : G => K) g).comp (Rg G).val
  Polynomial.eval₂AlgHom f a (fun _ => Commute.all _ _)

theorem lineAt_base (g : G) (a : K) (b : Rg G) :
    lineAt g a (lineBase G b) = b.val g := by
  change Polynomial.eval₂ _ a (Polynomial.C b) = _
  rw [Polynomial.eval₂_C]
  rfl

theorem lineAt_var (g : G) (a : K) :
    lineAt g a Polynomial.X = a := by
  change Polynomial.eval₂ _ a Polynomial.X = _
  rw [Polynomial.eval₂_X]

theorem arcZero_base (G : Subgroup (MatGroup n K)) (a : Lines G) :
    arcZero G (arcBase G a) = a := (Polynomial.aeval (0:Lines G)).commutes a

theorem arcZero_var (G : Subgroup (MatGroup n K)) :
    arcZero G Polynomial.X = 0 := Polynomial.aeval_X _

variable {V : Type} [AddCommGroup V] [Module K V]
    {I : Type} [Fintype I]

theorem arc_coords (ρ : G →* Module.End K V) (hr : Regular (ST.coords G) ρ)
    (b : Module.Basis I K V) (u : K → V)
    (hu : ∀ l : V →ₗ[K] K, ∃ p : Polynomial K, ∀ t, l (u t) = p.eval t) :
    ∃ Q : I → Arcs G, ∀ (φ : Arcs G →ₐ[K] K) (g : G),
      (∀ d : Rg G, φ (arcBase G (lineBase G d)) = d.val g) → ∀ i,
      φ (Q i) = b.equivFun (φ (arcBase G Polynomial.X) • ρ g (u (φ Polynomial.X))) i := by
  classical
  choose p hp using fun i => hu (b.coord i)
  let Y (i j : I) : Rg G := ⟨fun x => (b.coord i) (ρ x (b j)),
    (mem_regAlg _ _).mpr (hr (b j) (b.coord i)).1⟩
  let X : Arcs G := Polynomial.X
  let Q (i : I) : Arcs G := ∑ j,
    arcBase G Polynomial.X * (Polynomial.aeval X (p j)) * arcBase G (lineBase G (Y i j))
  refine ⟨Q,fun φ g h i => ?_⟩
  have hu' := b.sum_repr (u (φ Polynomial.X))
  change φ (Q i) = b.coord i (_ • ρ g (u (φ Polynomial.X)))
  conv_rhs => rw [← hu',map_sum,Finset.smul_sum,map_sum]
  rw [show Q i = _ from rfl,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,map_mul,h,← Polynomial.aeval_algHom_apply]
  rw [map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hp' : b.repr (u (φ Polynomial.X)) j = Polynomial.aeval (φ X) (p j) := hp _ _
  rw [hp',mul_assoc]

theorem arc_limit (G : Subgroup (MatGroup n K)) (Q : I → Arcs G) (ρ : G →* Module.End K V)
    (b : Module.Basis I K V) (u : K → V)
    (hQ : ∀ (φ : Arcs G →ₐ[K] K) (g : G),
      (∀ d : Rg G, φ (arcBase G (lineBase G d)) = d.val g) → ∀ i,
      φ (Q i) = b.equivFun (φ (arcBase G Polynomial.X) • ρ g (u (φ Polynomial.X))) i)
    (ψ : Lines G →ₐ[K] K) (g : G) (hg : ∀ d : Rg G, ψ (lineBase G d) = d.val g) (i : I) :
    ψ (arcZero G (Q i)) = b.equivFun (ψ Polynomial.X • ρ g (u 0)) i := by
  have h := hQ (ψ.comp (arcZero G)) g
    (fun d => by rw [AlgHom.comp_apply,arcZero_base,hg]) i
  simpa only [AlgHom.comp_apply,arcZero_base,arcZero_var,map_zero] using h

set_option maxHeartbeats 900000 in
theorem lifted_generic [IsAlgClosed K]
    {B C : Type} [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    [IsDomain B] [IsDomain C] [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    (hc : ZClosed G) (ρ : G →* Module.End K V) (b : Module.Basis I K V)
    (u : K → V) (hne : ∀ t, u t ≠ 0)
    (horb : ∀ t, ∃ (g : G) (k : K), u t = k • ρ g (u 0))
    (f : G → K) (hf : RegOn (ST.coords G) f) (h1 : f 1 ≠ 0)
    (i : Rg G →ₐ[K] C) (j : Rg G →ₐ[K] B) (e : C →ₐ[K] B)
    (he : ∀ x, e (i x) = j x) (X Y : C) (ht : X * Y ≠ 0) (W : B) (Q : I → C)
    (hQ : ∀ (φ : C →ₐ[K] K) (g : G), (∀ d : Rg G, φ (i d) = d.val g) → ∀ t,
      φ (Q t) = b.equivFun (φ Y • ρ g (u (φ X))) t)
    (hZ : ∀ (ψ : B →ₐ[K] K) (g : G), (∀ d : Rg G, ψ (j d) = d.val g) → ∀ t,
      ψ (e (Q t)) = b.equivFun (ψ W • ρ g (u 0)) t)
    (atLine : G → K → (B →ₐ[K] K))
    (at_base : ∀ g s d, atLine g s (j d) = d.val g)
    (at_var : ∀ g s, atLine g s W = s) :
    ∃ t : K, t ≠ 0 ∧ ∃ (g : G) (k : K), f g ≠ 0 ∧ k ≠ 0 ∧ u t = k • ρ g (u 0) := by
  let Z := fun t => e (Q t)
  have params (φ : C →ₐ[K] K) : ∃ g : G, ∀ d : Rg G, φ (i d) = d.val g :=
    closed_point hc (φ.comp i)
  have eq (g : G) (s : K) (t) : atLine g s (Z t) = b.equivFun (s • ρ g (u 0)) t := by
    simpa only [at_var] using hZ (atLine g s) g (at_base _ _) t
  have ker (p : MvPolynomial I K) (hp : aeval Z p = 0) :
      aeval Q p = 0 := by
    refine (nilpotent_of_vanishes (K:=K) (aeval Q p) ?_).eq_zero
    intro φ
    obtain ⟨g,hg⟩ := params φ
    obtain ⟨h,k,hk⟩ := horb (φ X)
    have he : (fun t => φ (Q t)) =
        (fun t => atLine (g*h) (φ Y*k) (Z t)) := by
      funext t
      rw [hQ _ _ hg,eq]
      rw [hk,(ρ g).map_smul,smul_smul,map_mul,mul_apply_eq_comp]
    rw [comp_aeval_apply,he,←comp_aeval_apply,hp,map_zero]
  obtain ⟨y,hy⟩ := mixed_test i j f hf
  have hy' : Algebra.TensorProduct.lift e (AlgHom.id K B)
      (fun _ _ => Commute.all _ _) y ≠ 0 := by
    apply mixed_nonzero _ (atLine (1:G) 1)
    rw [hy _ _ 1 1 (fun d => by rw [AlgHom.comp_apply,he,at_base]) (at_base _ _),inv_one,one_mul]
    exact h1
  obtain ⟨φ,ψ,ht',huv,hy₁⟩ :=
    generic_pair e Q Z (fun _ => rfl) ker _ ht y hy'
  obtain ⟨g,hg⟩ := params φ
  obtain ⟨h,hh⟩ := closed_point hc (ψ.comp j)
  have hh' : ∀ d : Rg G, ψ (j d) = d.val h := hh
  rw [hy _ _ g h hg hh'] at hy₁
  rw [map_mul] at ht'
  have hx := left_ne_zero_of_mul ht'
  have hyy := right_ne_zero_of_mul ht'
  have H : φ Y • ρ g (u (φ X)) = ψ W • ρ h (u 0) := by
    apply b.equivFun.injective
    funext t
    exact (hQ φ g hg t).symm.trans
      ((huv t).trans (hZ ψ h hh' t))
  have HH := congrArg (ρ g⁻¹) H
  rw [map_smul,map_smul,←mul_apply_eq_comp,←map_mul,inv_mul_cancel,map_one,
    one_apply_eq_self,←mul_apply_eq_comp,←map_mul] at HH
  have hfinal : u (φ X) = ((φ Y)⁻¹ * ψ W) • ρ (g⁻¹*h) (u 0) := by
    rw [mul_smul,←HH,inv_smul_smul₀ hyy]
  exact ⟨φ X,hx,g⁻¹*h,_,hy₁,fun h => hne _ (by rw [hfinal,h,zero_smul]),hfinal⟩

set_option maxHeartbeats 1200000 in
theorem orbit_curve_lift [IsAlgClosed K] [Module.Finite K V]
    (hc : ZClosed G) (hi : ZIrreducible G) (ρ : G →* Module.End K V)
    (hr : Regular (ST.coords G) ρ) (u : K → V)
    (hu : ∀ l : V →ₗ[K] K, ∃ p : Polynomial K, ∀ t, l (u t) = p.eval t)
    (hne : ∀ t, u t ≠ 0)
    (horb : ∀ t, ∃ (g : G) (k : K), u t = k • ρ g (u 0))
    (f : G → K) (hf : RegOn (ST.coords G) f) (h1 : f 1 ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ ∃ (g : G) (k : K), f g ≠ 0 ∧ k ≠ 0 ∧ u t = k • ρ g (u 0) := by
  classical
  let _ : CommRing (Arcs G) := AddMonoidAlgebra.commRing (R:=Lines G) (M:=ℕ)
  let _ : IsDomain (Rg G) := domain_of_irred hi
  let _ : Algebra.FiniteType K (Rg G) := reg_finite _
  let _ : Algebra.FiniteType K (Lines G) :=
    Algebra.FiniteType.trans (S:=Rg G) inferInstance inferInstance
  let _ : Algebra.FiniteType K (Arcs G) :=
    Algebra.FiniteType.trans (S:=Lines G) inferInstance inferInstance
  let b := Module.finBasis K V
  obtain ⟨Q,hQ⟩ := arc_coords ρ hr b u hu
  let i := (arcBase G).comp (lineBase G)
  let j := lineBase G
  let X : Arcs G := Polynomial.X
  let Y := arcBase G Polynomial.X
  have ht : X * Y ≠ 0 := by
    refine mul_ne_zero Polynomial.X_ne_zero ?_
    exact fun h => Polynomial.X_ne_zero
      (Polynomial.C_injective (h.trans (map_zero Polynomial.C).symm))
  exact lifted_generic (B:=Lines G) (C:=Arcs G) hc ρ b u hne horb f hf h1 i j (arcZero G)
    (fun d => arcZero_base G (lineBase G d)) X Y ht Polynomial.X Q hQ
    (arc_limit G Q ρ b u hQ) lineAt lineAt_base lineAt_var

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.PinOnlyC3 PI PI.SS ST Module Finset

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V]
    {T : TorusChart r G} {ρ : G →* Module.End K V}

def natRep (G : Subgroup (MatGroup n K)) : G →* Module.End K (Fin n → K) where
  toFun g := Matrix.toLin' g.val.val
  map_one' := Matrix.toLin'_one
  map_mul' _ _ := Matrix.toLin'_mul _ _

theorem nat_regular (G : Subgroup (MatGroup n K)) : Regular (ST.coords G) (natRep G) := by
  intro v l
  let f : ST.Mat n K →ₗ[K] K :=
    l.comp ((LinearMap.applyₗ (R:=K) v).comp (Matrix.toLin').toLinearMap)
  let p (b : Bool) : Reg n K := ∑ i, ∑ j, MvPolynomial.X (b,i,j) *
    MvPolynomial.C (f (Matrix.single i j 1))
  constructor
  · refine ⟨p true,fun g => ?_⟩
    simp only [p,map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C]
    exact (linear_eq f g.val.val).symm
  · refine ⟨p false,fun g => ?_⟩
    simp only [p,map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C]
    exact (linear_eq f ((g.val)⁻¹).val).symm

def Linked (δ a b : Weight r) : Prop := ∃ m : ℤ, b = a + m • δ

theorem Linked.refl (δ a : Weight r) : Linked δ a a := ⟨0,by simp⟩

theorem Linked.symm {δ a b : Weight r} (h : Linked δ a b) : Linked δ b a := by
  obtain ⟨m,rfl⟩ := h
  exact ⟨-m,by rw [neg_smul]; abel⟩

theorem Linked.trans {δ a b c : Weight r} (h : Linked δ a b) (k : Linked δ b c) :
    Linked δ a c := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨n,rfl⟩ := k
  exact ⟨m+n,by rw [add_smul,add_assoc]⟩

namespace VSplit
variable (D : VSplit T ρ)

open scoped Classical in
def block (δ a : Weight r) : Module.End K V :=
  ∑ b ∈ D.S with Linked δ a b, D.P b

variable [IsAlgClosed K]

theorem part_mem (W : Submodule K V) (hs : ∀ t, ∀ v ∈ W, ρ (torusMon T t) v ∈ W)
    (a : Weight r) (ha : a ∈ D.S) {v : V} (hv : v ∈ W) : D.P a v ∈ W := by
  by_contra h
  obtain ⟨l,hl,hker⟩ := Submodule.exists_le_ker_of_notMem h
  let c := fun i => l (D.P i v)
  have he : ∑ i ∈ D.S, c i • (ST.ev i : SplitPoints r K → K) = 0 := by
    funext t
    have hz := LinearMap.mem_ker.mp (hker (hs t v hv))
    rw [D.decompose_action,map_sum] at hz
    refine Eq.trans ?_ hz
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.smul_apply,map_smul,smul_eq_mul,c,mul_comm]
  exact hl (linearIndependent_iff'.mp (PI.CQ.char_independent (K:=K)) D.S c he a ha)

theorem block_mem (W : Submodule K V)
    (hs : ∀ t, ∀ v ∈ W, ρ (torusMon T t) v ∈ W)
    (δ a : Weight r) {v : V} (hv : v ∈ W) : D.block δ a v ∈ W := by
  classical
  rw [block,LinearMap.sum_apply]
  exact W.sum_mem fun b hb => D.part_mem W hs b (mem_filter.mp hb).1 hv

open scoped Classical in
theorem block_pure {v : V} {b : Weight r} (hw : VWeight T ρ b v) (δ a : Weight r) :
    D.block δ a v = if Linked δ a b then v else 0 := by
  by_cases h0 : v = 0
  · simp [h0]
  obtain ⟨hb,eh⟩ := D.project_self hw h0
  rw [block,LinearMap.sum_apply]
  split
  · rename_i h
    rw [sum_eq_single_of_mem b (mem_filter.mpr ⟨hb,h⟩)]
    · exact eh
    · exact fun i hi ne => Classical.byContradiction fun hne =>
        ne (D.project_eq hw (mem_filter.mp hi).1 hne).symm
  · rename_i h
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    exact Classical.byContradiction fun hne => h ((D.project_eq hw hi hne).symm ▸ hj)

theorem blocks_eq (δ : Weight r) (g : G)
    {a : Weight r} {v : V} (hw : VWeight T ρ a v)
    (h : ∀ b ∈ D.S, D.P b (ρ g v) ≠ 0 → Linked δ a b) (e : Weight r) :
    D.block δ e (ρ g v) = ρ g (D.block δ e v) := by
  classical
  rw [D.block_pure hw]
  conv_lhs => rw [← D.apply_total (ρ g v),map_sum]
  by_cases he : Linked δ e a
  · rw [ite_eq_left he]
    conv_rhs => rw [← D.apply_total (ρ g v)]
    refine Finset.sum_congr rfl fun b hb => ?_
    by_cases hn : D.P b (ρ g v) = 0
    · rw [hn,map_zero]
    rw [D.block_pure (D.is_weight hb _),ite_eq_left (he.trans (h b hb hn))]
  · rw [ite_eq_right he,map_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    by_cases hn : D.P b (ρ g v) = 0
    · rw [hn,map_zero]
    rw [D.block_pure (D.is_weight hb _),ite_eq_right
      (show ¬ Linked δ e b from fun he' => he (he'.trans (h b hb hn).symm))]

theorem block_comm (δ : Weight r) (g : G) (hr : Regular (ST.coords G) ρ)
    (hg : g.val ∈ aligned T δ) (e : Weight r) (v : V) :
    D.block δ e (ρ g v) = ρ g (D.block δ e v) := by
  rw [← D.apply_total v,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  exact D.blocks_eq δ g (D.is_weight ha _) (fun _ hb hn =>
    D.aligned_proj hr g hg (D.is_weight ha _) hb hn) e

end VSplit

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3 PI PI.SS ST Module Finset
noncomputable section

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V]
    {T : TorusChart r G} {ρ : G →* Module.End K V}

theorem act_inj (ρ : G →* Module.End K V) (g : G) : Function.Injective (ρ g) := by
  intro x y h
  simpa only [←mul_apply_eq_comp,←map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
    using congrArg (ρ g⁻¹) h

theorem map_rank_eq [Module.Finite K V] (ρ : G →* Module.End K V)
    (g : G) (W : Submodule K V) :
    finrank K (W.map (ρ g)) = finrank K W := by
  refine le_antisymm (Submodule.finrank_map_le _ _) ?_
  have e : (W.map (ρ g)).map (ρ g⁻¹) = W := by
    rw [←Submodule.map_comp]
    have h : (ρ g⁻¹).comp (ρ g) = LinearMap.id := by
      change ρ g⁻¹ * ρ g = (1:Module.End K V)
      rw [←map_mul,inv_mul_cancel,map_one]
    rw [h,Submodule.map_id]
  have hh := Submodule.finrank_map_le (ρ g⁻¹) (W.map (ρ g))
  rwa [e] at hh

theorem map_commute (F : Submodule K V) (P Q : Module.End K V)
    (h : ∀ y ∈ F, P (Q y) = Q (P y)) :
    F.map (P.comp Q) = (F.map P).map Q := by
  rw [←Submodule.map_comp]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,(h _ hy).symm⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,h _ hy⟩

theorem block_step [Module.Finite K V] (ρ : G →* Module.End K V)
    (g : G) (F U : Submodule K V) (hf : F ≤ U)
    (hd : finrank K U = finrank K F + 1)
    (A : Module.End K V) (hm : ∀ y ∈ F, A y ∈ F)
    (hc : ∀ y ∈ F, A (ρ g y) = ρ g (A y))
    (hr : finrank K (U.map (A.comp (ρ g))) ≤ finrank K (U.map A))
    (x : V) (hx : x ∈ U) (hx0 : x ∉ F) (he : A x = 0) (hg : A (ρ g x) = ρ g x) :
    False := by
  have heq : F ⊔ Submodule.span K {x} = U := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le hf (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)))
    have hlt : F < F ⊔ Submodule.span K {x} :=
      lt_of_le_not_ge le_sup_left fun h => hx0 (h (Submodule.mem_sup_right
        (Submodule.subset_span (Set.mem_singleton _))))
    exact hd.trans_le (Submodule.finrank_lt_finrank_of_lt hlt)
  have ha : U.map A = F.map A := by
    rw [← heq,Submodule.map_sup,Submodule.map_span,Set.image_singleton,he]
    simp
  have hlt : F.map (A.comp (ρ g)) < U.map (A.comp (ρ g)) := by
    refine lt_of_le_not_ge (Submodule.map_mono hf) fun hn => ?_
    have hmem : ρ g x ∈ U.map (A.comp (ρ g)) := ⟨x,hx,hg⟩
    obtain ⟨y,hy,hy'⟩ := hn hmem
    exact hx0 (((act_inj ρ g) ((hc _ hy).symm.trans hy')) ▸ hm _ hy)
  have h := Submodule.finrank_lt_finrank_of_lt hlt
  rw [map_commute F A _ hc,map_rank_eq] at h
  rw [ha] at hr
  exact h.not_ge hr

variable [IsAlgClosed K]

theorem VSplit.flag_grades [Module.Finite K V]
    (D : VSplit T ρ) (δ : Weight r)
    (w : G) (hn : w.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)))
    {e : Weight r ≃+ Weight r} (he : ActsOnWeights T w e)
    (F : ℕ → Submodule K V) (hm : Monotone F)
    (hd : ∀ i ≤ finrank K V, finrank K (F i) = i)
    (hs : ∀ t i, ∀ v ∈ F i, ρ (torusMon T t) v ∈ F i)
    (hr : ∀ i ≤ finrank K V, ∀ b,
      finrank K ((F i).map ((D.block δ b).comp (ρ w))) ≤ finrank K ((F i).map (D.block δ b))) :
    ∀ a : Weight r, ∀ x : V, x ≠ 0 → VWeight T ρ a x → Linked δ a (e a) := by
  classical
  have induction' (i : ℕ) (hi : i ≤ finrank K V) :
      ∀ a : Weight r, ∀ x ∈ F i, x ≠ 0 → VWeight T ρ a x → Linked δ a (e a) := by
    induction i with
    | zero =>
      intro a x hx h0 _
      rw [Submodule.finrank_eq_zero.mp (hd 0 hi),Submodule.mem_bot] at hx
      exact False.elim (h0 hx)
    | succ i ih =>
      have hle : i ≤ finrank K V := by omega
      intro a x hx h0 ha
      by_cases hx0 : x ∈ F i
      · exact ih hle a x hx0 h0 ha
      by_contra hbad
      let b := e a
      have hc (y : V) (hy : y ∈ F i) :
          D.block δ b (ρ w y) = ρ w (D.block δ b y) := by
        rw [←D.apply_total y,map_sum,map_sum,map_sum,map_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        by_cases he0 : D.P j y = 0
        · rw [he0,map_zero,map_zero,map_zero]
        have hj' := D.part_mem (F i) (fun t => hs t i) _ hj hy
        have hweight := D.is_weight hj y
        have link := ih hle j _ hj' he0 hweight
        refine D.blocks_eq δ w hweight (fun k hk hne => ?_) b
        have eq := D.project_eq (hweight.move w hn he) hk hne
        exact eq ▸ link
      apply block_step ρ w (F i) (F (i+1)) (hm (by omega))
        (by rw [hd _ hi,hd _ hle]) (D.block δ b)
        (fun _ h => D.block_mem _ (fun t => hs t i) _ _ h) hc (hr _ hi b) x hx hx0
      · rw [D.block_pure ha,ite_eq_right (show ¬ Linked δ b a from fun h => hbad h.symm)]
      · rw [D.block_pure (ha.move w hn he),ite_eq_left (Linked.refl _ _)]
  intro a x hx h
  exact induction' _ le_rfl a x
    (by rw [Submodule.eq_top_of_finrank_eq (hd _ le_rfl)];exact Submodule.mem_top) hx h

end
end FL
end

section
namespace FL
noncomputable section
open PI PI.SS Module
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {K : Type} [Field K] {n : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem reg_det_endo (M : G → End K V)
    (hr : ∀ v : V, ∀ l : V →ₗ[K] K, RegOn (ST.coords G) (fun g => l (M g v))) :
    RegOn (ST.coords G) (fun g => LinearMap.det (M g)) := by
  classical
  let I := Fin (finrank K V)
  let b := Module.finBasis K V
  let A (i j : I) : G → K := fun g => b.coord i (M g (b j))
  have e : (fun g => LinearMap.det (M g)) =
      ∑ σ : Equiv.Perm I, (fun _ : G => ((Equiv.Perm.sign σ : ℤ) : K)) *
        ∏ i : I, A (σ i) i := by
    funext g
    rw [← LinearMap.det_toMatrix b,Matrix.det_apply']
    simp only [A,Finset.sum_apply,Pi.mul_apply,Finset.prod_apply,
      LinearMap.toMatrix_apply,Basis.coord_apply]
    rfl
  rw [e]
  apply (mem_regAlg _ _).mp
  refine (Rg G).sum_mem fun σ _ => (Rg G).mul_mem (scalar_reg _ _) ?_
  exact (Rg G).prod_mem fun i _ => (mem_regAlg _ _).mpr (hr _ _)

theorem rank_open (W : Submodule K (Fin n → K)) (P : End K (Fin n → K)) (w : G) :
    ∃ f : G → K, RegOn (ST.coords G) f ∧ f 1 ≠ 0 ∧
      ∀ g : G, f g ≠ 0 → finrank K (W.map (P.comp (Matrix.toLin' w.val.val))) ≤
        finrank K (W.map (P.comp (Matrix.toLin' (g*w).val.val))) := by
  let Q (g : G) := P.comp (standard G g)
  let X := W.map (Q w)
  let q : W →ₗ[K] X := (Q w |>.comp W.subtype).codRestrict X
    (fun x => ⟨x.val,x.property,rfl⟩)
  have surj : q.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨y,z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective surj
  obtain ⟨p,hp⟩ := X.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype X)
  let M : G → End K X := fun g => p.comp ((Q (g*w)).comp (W.subtype.comp s))
  have he : M 1 = 1 := by
    apply LinearMap.ext
    intro x
    have hx : q (s x) = x := DFunLike.congr_fun hs x
    change p (Q (1*w) (s x).val) = x
    rw [one_mul]
    change p (q (s x)).val = x
    rw [hx]
    exact DFunLike.congr_fun hp x
  refine ⟨fun g => LinearMap.det (M g),reg_det_endo M ?_,by simpa only [he,map_one] using (one_ne_zero : (1:K) ≠ 0),?_⟩
  · intro x l
    apply (mem_regAlg _ _).mp
    have h : Morph G (fun g => g*w) := (morph_id G).mul (morph_const G w)
    exact h.precomp ((mem_regAlg _ _).mpr
      ((standard_regular G) (s x).val ((l.comp p).comp P)).1)
  intro g hg
  have unit : IsUnit (M g) := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hg)
  have sur := LinearMap.range_eq_top.mp ((LinearMap.isUnit_iff_range_eq_top _).mp unit)
  have hy : (W.map (Q (g*w))).map p = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x,rfl⟩ := sur y
    exact ⟨_,⟨(s x).val,(s x).property,rfl⟩,rfl⟩
  have h := Submodule.finrank_map_le p (W.map (Q (g*w)))
  rw [hy,finrank_top] at h
  exact h

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3 PI PI.SS ST Module Finset
noncomputable section
variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {T : TorusChart r G}

omit [IsAlgClosed K] in
theorem aligned_on_entries (D : VSplit T (natRep G)) (δ : Weight r)
    (w : G) (hn : w.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)))
    {e : Weight r ≃+ Weight r} (he : ActsOnWeights T w e)
    (hc : ∀ a : Weight r, ∀ x : Fin n → K, x ≠ 0 → VWeight T (natRep G) a x →
      Linked δ a (e a)) :
    rayEntries δ (fun t => T.t t * w.val * (T.t t)⁻¹) := by
  classical
  let ρ := natRep G
  let A (a : Weight r) := LinearMap.toMatrix' (ρ w * D.P a)
  have matrix_eq (t : SplitPoints r K) :
      (T.t t * w.val * (T.t t)⁻¹).val = ∑ a ∈ D.S, ST.ev (e a-a) t • A a := by
    apply (Matrix.toLin').injective
    change ρ (torusMon T t * w * (torusMon T t)⁻¹) = _
    rw [map_sum]
    apply LinearMap.ext
    intro v
    rw [LinearMap.sum_apply]
    conv_lhs => rw [← D.apply_total v,map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h := D.is_weight ha v
    have hw := h.move w hn he
    have heq : ST.ev a t⁻¹ * ST.ev (e a) t = ST.ev (e a-a) t := by
      refine congrArg Units.val (show wtEval a t⁻¹ * wtEval (e a) t = wtEval (e a - a) t from ?_)
      rw [wt_sub,div_eq_mul_inv,mul_comm]
      simp only [wtEval,Pi.inv_apply,inv_zpow,Finset.prod_inv_distrib]
    change natRep G _ _ = _
    rw [map_mul,mul_apply_eq_comp,←map_inv,h t⁻¹,map_smul,map_mul,mul_apply_eq_comp,hw,
        smul_smul,heq,map_smul,LinearMap.smul_apply]
    simp only [A,Matrix.toLin'_toMatrix',mul_apply_eq_comp,ρ]
  intro i j
  simp_rw [matrix_eq]
  have heq : (fun t => (∑ a ∈ D.S, ST.ev (e a-a) t • A a) i j) =
      ∑ a ∈ D.S, fun t : SplitPoints r K => ST.ev (e a-a) t * A a i j := by
    funext t
    simp only [Finset.sum_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [heq]
  refine Subalgebra.sum_mem _ fun a ha => ?_
  by_cases h0 : ∀ x, D.P a x = 0
  · have ha0 : D.P a = 0 := LinearMap.ext h0
    simp only [A,ha0,mul_zero,map_zero,Matrix.zero_apply,mul_zero]
    exact const_mem _ _
  obtain ⟨v,hv⟩ := not_forall.mp h0
  obtain ⟨m,hm⟩ := hc _ _ hv (D.is_weight ha v)
  have hh : e a - a = m • δ := by rw [hm]; abel
  simp only [hh,ST.ev,wt_smul]
  exact (rayAlg δ).mul_mem (power_mem δ m) (const_mem δ _)

theorem aligned_of_grade (D : VSplit T (natRep G)) (δ : Weight r)
    (w : G) (hn : w.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)))
    {e : Weight r ≃+ Weight r} (he : ActsOnWeights T w e)
    (hc : ∀ a : Weight r, ∀ x : Fin n → K, x ≠ 0 → VWeight T (natRep G) a x →
      Linked δ a (e a)) :
    w.val ∈ aligned T δ := by
  have hi : (w⁻¹).val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)) :=
    (Subgroup.normalizer (T.t.range : Set (MatGroup n K))).inv_mem hn
  obtain ⟨f,hf⟩ := weight_equiv T w⁻¹ hi
  refine ⟨aligned_on_entries D δ w hn he hc,aligned_on_entries D δ w⁻¹ hi hf ?_⟩
  intro a x hx ha
  have h := ha.move w⁻¹ hi hf
  have h' := h.move w hn he
  have hi' : natRep G w (natRep G w⁻¹ x) = x := by
    rw [←mul_apply_eq_comp,←map_mul,mul_inv_cancel,map_one,one_apply_eq_self]
  rw [hi'] at h'
  have ea := h'.unique ha hx
  have hq := hc _ _ (action_ne (natRep G) hx w⁻¹) h
  rw [ea] at hq
  exact hq.symm

theorem block_rank (D : VSplit T (natRep G)) (δ b : Weight r) (w : G)
    (hw : w.val ∈ aligned T δ) (d : G)
    (W : Submodule K (Fin n → K)) (hd : ∀ x ∈ W, natRep G d x ∈ W) :
    finrank K (W.map ((D.block δ b).comp (natRep G (w*d)))) ≤
    finrank K (W.map (D.block δ b)) := by
  rw [← map_rank_eq (natRep G) w (W.map (D.block δ b))]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨_,⟨_,hd x hx,rfl⟩,?_⟩
  rw [LinearMap.comp_apply,map_mul,mul_apply_eq_comp,
    D.block_comm δ w (nat_regular G) hw b]

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3 PI PI.SS ST Module Finset
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    {T : TorusChart r G} {ρ : G →* Module.End K V} {C : Set V}

/-- On an orbit arc with an aligned punctured lift and limiting flag w⋅v,
any specified principal open neighborhood of 1 contains an element that
sends w⋅v to an aligned translate of v. -/
theorem pick_aligned (hc : HomCone ρ C) (T : TorusChart r G) (δ : Weight r)
    {v : V} (hv : v ≠ 0) (u : K → V)
    (hu : ∀ l : V →ₗ[K] K, ∃ p : Polynomial K, ∀ t, l (u t) = p.eval t)
    (w : G) (hend : ∃ c : K, c ≠ 0 ∧ u 0 = c • ρ w v)
    (hreg : ∀ t : K, t ≠ 0 → ∃ (g : G) (k : K),
      g.val ∈ aligned T δ ∧ k ≠ 0 ∧ u t = k • ρ g v)
    (f : G → K) (hf : RegOn (ST.coords G) f) (h1 : f 1 ≠ 0) :
    ∃ g : G, f g ≠ 0 ∧ ∃ h d : G, h.val ∈ aligned T δ ∧ d.val ∈ LineStab ρ v ∧ g*w = h*d := by
  obtain ⟨c,hnc,hc0⟩ := hend
  have hne (t : K) : u t ≠ 0 := by
    rcases eq_or_ne t 0 with rfl|h
    · rw [hc0]
      exact smul_ne_zero hnc (action_ne ρ hv w)
    obtain ⟨g,k,_,hk,he⟩ := hreg t h
    rw [he]
    exact smul_ne_zero hk (action_ne ρ hv g)
  have horb (t : K) : ∃ (g : G) (k : K), u t = k • ρ g (u 0) := by
    rcases eq_or_ne t 0 with rfl|h
    · exact ⟨1,1,by simp⟩
    obtain ⟨g,k,_,_,he⟩ := hreg t h
    refine ⟨g*w⁻¹,k*c⁻¹,?_⟩
    rw [he,hc0,map_smul,←mul_apply_eq_comp,←map_mul,inv_mul_cancel_right,
      mul_smul,inv_smul_smul₀ hnc]
  obtain ⟨t,ht,g,k,hfg,hk,he⟩ := orbit_curve_lift hc.hc hc.hi ρ hc.hr u hu hne horb f hf h1
  obtain ⟨h,l,hh,_,hl⟩ := hreg t ht
  let d := h⁻¹ * (g*w)
  have eq : h*d = g*w := mul_inv_cancel_left _ _
  refine ⟨g,hfg,h,d,hh,(mem_lineStab ρ v d).mpr ?_,eq.symm⟩
  rw [hl,hc0,(ρ g).map_smul,smul_smul,←mul_apply_eq_comp,←map_mul,←eq,map_mul,
    mul_apply_eq_comp,←(ρ h).map_smul,←(ρ h).map_smul] at he
  have e : l • v = (k*c) • ρ d v := act_inj ρ h he
  exact ⟨(k*c)⁻¹*l,by rw [mul_smul,e,inv_smul_smul₀ (mul_ne_zero hk hnc)]⟩

set_option maxHeartbeats 750000 in
theorem VSplit.aligned_endpoint (D : VSplit T ρ) (hc : HomCone ρ C)
    (hf : LineFlags ρ C) {v : V} (hv : v ∈ C) (hv0 : v ≠ 0)
    (ht : T.t.range ≤ LineStab ρ v)
    (u w : G) {δ b : Weight r}
    (hu : u.val ∈ aligned T δ)
    (hw : w.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)))
    (hb : b ∈ D.S)
    (htop : ∀ i ∈ D.S, D.P i (ρ u v) ≠ 0 → i ≠ b → pairing i δ < pairing b δ)
    (he : ∃ k : K, k ≠ 0 ∧ D.P b (ρ u v) = k • ρ w v) :
    w.val ∈ aligned T δ := by
  classical
  let Y := D.contract (ρ u v) b δ
  have hend : ∃ k : K, k ≠ 0 ∧ Y 0 = k • ρ w v := by
    unfold Y
    rwa [D.contract_zero _ _ _ hb htop]
  have hreg (t : K) (ht' : t ≠ 0) : ∃ (g : G) (k : K),
      g.val ∈ aligned T δ ∧ k ≠ 0 ∧ Y t = k • ρ g v := by
    let z := Units.mk0 t ht'
    let s := coEval δ z⁻¹
    refine ⟨torusMon T s * u,(z ^ pairing b δ).val,
      (aligned T δ).mul_mem (torus_aligned T δ ⟨s,rfl⟩) hu,Units.ne_zero _,?_⟩
    rw [map_mul,mul_apply_eq_comp]
    exact D.contract_eq _ _ _ htop z
  obtain ⟨F,hm,hd,hs⟩ := hf v hv hv0
  obtain ⟨E⟩ := split_rep T (natRep G) (nat_regular G)
  obtain ⟨e,he'⟩ := weight_equiv T w hw
  have hn : finrank K (Fin n → K) = n := by simp
  refine aligned_of_grade E δ w hw he'
    (E.flag_grades δ w hw he' F hm (fun i hi => hd i (hn ▸ hi))
      (fun t i x hx => hs _ (ht ⟨t,rfl⟩) i x hx) ?_)
  intro i _ a
  obtain ⟨f,hr,h1,hopen⟩ := rank_open (F i) (E.block δ a) w
  obtain ⟨g,hfg,h,d,hh,hD,eq⟩ :=
    pick_aligned hc T δ hv0 Y (D.contract_poly _ _ _) w hend hreg f hr h1
  have hle := hopen g hfg
  rw [eq] at hle
  exact hle.trans (block_rank E δ a h hh d _ (hs _ hD i))

end
end FL
end


/- Matrix source: Criterion.lean -/

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]


variable {n r : ℕ} {G B H : Subgroup (MatGroup n K)} [IsAlgClosed K]

theorem normalizer_of_solvable (T : TorusChart r G) (ht : T.t.range ≤ B)
    (hb : B ≤ G) (hi : ZIrreducible B) (hsol : Group.IsSolvable B)
    {x : MatGroup n K} (hx : x ∈ B) (hn : x ∈ normGrp T) : x ∈ T.t.range := by
  let _ : Module.Finite K (FP K n) := fp_finite K n
  obtain ⟨ρ,C,hr,hC,hne,hs,hf⟩ := flag_model G
  obtain ⟨v,hv,hv0,hfix⟩ := solvable_fixed ρ C hr hC hne hs hb hi hsol
  obtain ⟨F,hm,hd,hstab⟩ := hf _ hv hv0
  refine normalizer_in_flag T ht F hm hd ?_ hx hn
  intro y hy
  let g : G := ⟨y,hb hy⟩
  exact hstab g ((mem_lineStab ρ v g).mp (hfix hy))

omit [Module.Finite K V] in
theorem LineFlags.normalizer {ρ : G →* End K V} {C : Set V} (hf : LineFlags ρ C)
    (T : TorusChart r G) {w : V} (hw : w ∈ C) (hw0 : w ≠ 0) (ht : T.t.range ≤ LineStab ρ w)
    {x : MatGroup n K} (hx : x ∈ LineStab ρ w) (hn : x ∈ normGrp T) :
    x ∈ T.t.range := by
  obtain ⟨F,hm,hd,hs⟩ := hf _ hw hw0
  exact normalizer_in_flag T ht F hm hd hs hx hn

omit [Module.Finite K V] in
theorem LineFlags.free {ρ : G →* End K V} {C : Set V} (hf : LineFlags ρ C)
    (T : TorusChart r G) {w : V} (hw : w ∈ C) (hw0 : w ≠ 0) (ht : T.t.range ≤ LineStab ρ w)
    (x y : G) (hx : x.val ∈ normGrp T) (hy : y.val ∈ normGrp T)
    (h : ∃ c : K, ρ x w = c • ρ y w) : y.val⁻¹*x.val ∈ T.t.range := by
  apply hf.normalizer T hw hw0 ht _ ((normGrp T).mul_mem ((normGrp T).inv_mem hy) hx)
  obtain ⟨c,hc⟩ := h
  apply (mem_lineStab ρ w (y⁻¹*x)).mpr
  exact ⟨c,by rw [map_mul,mul_apply_eq_comp,hc,map_smul,← mul_apply_eq_comp,← map_mul,
      inv_mul_cancel,map_one,one_apply_eq_self]⟩

end
end FL
end

section
namespace FL
noncomputable section
open ST PI PI.SS Module
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {K : Type} [Field K] {n r : ℕ} {G B : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {α β a δ : Weight r} {w : G}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : G →* End K V}
    {v : V} {C : Set V}

theorem rayAlg_zsmul (δ : Weight r) (m : ℤ) : rayAlg (K := K) (m • δ) ≤ rayAlg δ := by
  apply Algebra.adjoin_le
  rintro _ ⟨j,rfl⟩
  have he : (rayChar (m • δ) j : SplitPoints r K →* K) = rayChar δ (m*j) := by
    apply MonoidHom.ext
    intro t
    change ((wtEval (m • δ) t)^j : Kˣ).val = ((wtEval δ t)^(m*j) : Kˣ).val
    rw [wt_smul,zpow_mul]
  change ((rayChar (m • δ) j : SplitPoints r K →* K) : _ → K) ∈ rayAlg δ
  rw [he]
  exact power_mem δ (m*j)

theorem rayNorm_zsmul (T : TorusChart r G) (δ : Weight r) (m : ℤ) :
    rayNorm T (m • δ) ≤ rayNorm T δ := by
  intro y hy
  exact ⟨hy.1,fun i j => rayAlg_zsmul δ m (hy.2.1 i j),fun i j => rayAlg_zsmul δ m (hy.2.2 i j)⟩

theorem Prim.rayNorm_le (hδ : Prim δ) (T : TorusChart r G) (ha : a ∈ posRay δ) :
    rayNorm T a ≤ rayNorm T δ := by
  rw [hδ.2] at ha
  obtain ⟨m,_,rfl⟩ := ha
  simpa only [natCast_zsmul] using rayNorm_zsmul T δ m

theorem height_sign (ha : a ∈ posRay δ) (L : Weight r →+ ℤ) :
    (0 < L δ → 0 < L a) ∧ (L δ < 0 → L a < 0) := by
  obtain ⟨i,j,hi,hj,he⟩ := ha
  have h := congrArg L he
  rw [map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul] at h
  constructor
  · intro hδ
    have hp := mul_pos (show (0:ℤ) < i by exact_mod_cast hi) hδ
    rw [h] at hp
    exact pos_of_mul_pos_right hp (by positivity)
  · intro hδ
    have hp := mul_neg_of_pos_of_neg (show (0:ℤ) < i by exact_mod_cast hi) hδ
    rw [h] at hp
    exact neg_of_mul_neg_right hp (by positivity)

variable [IsAlgClosed K]

theorem FlagOrbit.sign_ends (h : FlagOrbit ρ C v T B) (hf : LineFlags ρ C)
    (hc : HomCone ρ C) (D : VSplit T ρ)
    (hv : VWeight T ρ α v) (L : Weight r →+ ℤ)
    (hL : ∀ b ∈ FixWeights T ρ C, b ≠ α → L b < L α)
    (hδ : δ ≠ 0) (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range) :
    (∃ b, Ends T ρ C δ b α ∧ 0 < L δ) ∨ (∃ b, Ends T ρ C δ α b ∧ L δ < 0) := by
  obtain ⟨e,he⟩ := weight_equiv T w hw.1.2
  have hx := hv.move w hw.1.2 he
  have hx0 := action_ne ρ h.nonzero w
  have hy : ρ w v ∈ C := h.stable w v h.base
  have ha : α ∈ FixWeights T ρ C := ⟨v,h.base,h.nonzero,hv⟩
  have hb : e α ∈ FixWeights T ρ C := ⟨_,hy,hx0,hx⟩
  have hne : e α ≠ α := by
    intro eq
    rw [eq] at hx
    have hp := (hc.vertex D α ha).2 v h.base h.nonzero hv _ hy hx
    exact hn (hf.normalizer T h.base h.nonzero h.fixed ((mem_lineStab ρ v w).mpr hp) hw.1)
  obtain ⟨hm,hp⟩ := D.project_self hx hx0
  obtain ⟨k,hk⟩ := D.align_rail hc w hw.2 hv _ hm (hp.trans_ne hx0)
  have hlt := hL _ hb hne
  rw [hk,map_add,map_zsmul] at hlt
  change L α + k * L δ < L α at hlt
  have hneg : k * L δ < 0 := by omega
  rcases mul_neg_iff.mp hneg with ⟨hk₀,hδ₀⟩|⟨hk₀,hδ₀⟩
  · right
    exact ⟨e α,⟨hδ,ha,hb,k,hk₀,hk⟩,hδ₀⟩
  · left
    exact ⟨e α,⟨hδ,hb,ha,-k,neg_pos.mpr hk₀,by rw [hk,neg_smul,add_neg_cancel_right]⟩,hδ₀⟩

end
end FL
end

section
namespace FL
noncomputable section
open ST PI PI.SS Module
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {K : Type} [Field K] {n r : ℕ} {G B : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {α β a δ : Weight r} {w : G}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : G →* End K V}
    {v : V} {C : Set V}

variable [IsAlgClosed K]

theorem FlagOrbit.upper_borel (h : FlagOrbit ρ C v T B) (hc : HomCone ρ C)
    (D : VSplit T ρ) (hv : VWeight T ρ α v) (hδ : Prim δ)
    (p : Ends T ρ C δ β α) : posStream T G δ ≤ B := by
  rw [← h.borel]
  apply component_le (posStream_irred (stable_of_torus T T.inside) hδ.1)
  intro x hx
  let u : G := ⟨x,posStream_le _ _ _ hx⟩
  exact (mem_lineStab ρ v u).mpr ⟨1,
    (p.fix_upper (u := u) hc D hx (hδ.aligned _ _ hx) h.base hv).trans (one_smul K _).symm⟩

theorem FlagOrbit.upper_pos (h : FlagOrbit ρ C v T B) (hc : HomCone ρ C)
    (D : VSplit T ρ) (hv : VWeight T ρ α v) (hδ : Prim δ)
    (p : Ends T ρ C δ β α) (ha : a ∈ posRay δ) (hpos : Positive T G a) :
    Positive T B a := by
  obtain ⟨u,hu⟩ := hpos
  have hle : posStream T G a ≤ B := by
    rw [posStream_eq T G ha]
    exact h.upper_borel hc D hv hδ p
  exact ⟨u,hu.1,hu.2.1,hu.2.2.1,fun z => hle (root_in_posStream hc.hc hu z),hu.2.2.2.2⟩

variable [Module.Finite K V]

theorem FlagOrbit.lower_neg (h : FlagOrbit ρ C v T B) (hf : LineFlags ρ C)
    (hG : GeomReductive G) (hB : IsBorelOf B G) (D : VSplit T ρ)
    (hv : VWeight T ρ α v) (hδ : Prim δ)
    (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    (p : Ends T ρ C δ α β) (ha : a ∈ posRay δ) :
    ¬ Positive T B a := by
  rintro ⟨u,hu⟩
  have hm := hu.2.2.2.1 1
  let g : G := ⟨_,hB.1 hm⟩
  have hsg : g.val ∈ posStream T G δ := by
    rw [← posStream_eq T G ha]
    exact posStream_sub hB.1 T a (root_in_posStream hB.2.1 hu 1)
  have hg1 : g.val ≠ 1 := fun he => one_ne_zero (root_inj hu (he.trans hu.2.1.symm))
  apply p.moves_lower hδ D h hf hG hB hw hn hsg hg1 h.base h.nonzero hv
  have hh : B ≤ LineStab ρ v := by rw [← h.borel]; exact part_subset _
  exact hh hm

theorem FlagOrbit.weight_sign (h : FlagOrbit ρ C v T B) (hf : LineFlags ρ C)
    (hG : GeomReductive G) (hB : IsBorelOf B G) (D : VSplit T ρ)
    (hv : VWeight T ρ α v) (L : Weight r →+ ℤ)
    (hL : ∀ b ∈ FixWeights T ρ C, b ≠ α → L b < L α)
    (hpos : Positive T G a) (hw : w.val ∈ rayNorm T a) (hn : w.val ∉ T.t.range) :
    (0 < L a ∧ Positive T B a) ∨ (L a < 0 ∧ ¬ Positive T B a) := by
  have hc := h.toHomCone hG.1 hG.2.1
  obtain ⟨δ,he,hδ⟩ := primitive_exists hpos.choose_spec.1
  have ha := posRay_symm he
  have hw' : w.val ∈ rayNorm T δ := hδ.rayNorm_le T ha hw
  rcases h.sign_ends hf hc D hv L hL hδ.1 hw' hn with ⟨b,p,ht⟩|⟨b,p,ht⟩
  · exact Or.inl ⟨(height_sign ha L).1 ht,h.upper_pos hc D hv hδ p ha hpos⟩
  · exact Or.inr ⟨(height_sign ha L).2 ht,h.lower_neg hf hG hB D hv hδ hw' hn p ha⟩

end
end FL
end

section
namespace FL
noncomputable section
open ST PI PI.SS Module
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {K : Type} [Field K] {n r : ℕ} {G B : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {α β a δ : Weight r} {w : G}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : G →* End K V}
    {v : V} {C : Set V}

variable [IsAlgClosed K]

theorem sign_criterion (hG : GeomReductive G) (hB : IsBorelOf B G)
    (T : TorusChart r G) (ht : T.t.range ≤ B)
    (hr : ∀ a, Positive T G a → ∃ w ∈ rayNorm T a, w ∉ T.t.range) :
    ∃ height : Weight r →+ ℤ, (∀ a, Positive T B a → 0 < height a) ∧
      ∀ a, Positive T G a → Positive T B a ∨ Positive T B (-a) := by
  let _ : Module.Finite K (FP K n) := fp_finite K n
  obtain ⟨ρ,C,v,h,hf⟩ := full_flags hG hB T ht
  obtain ⟨D⟩ := split_rep T ρ h.regular
  obtain ⟨α,_,hv⟩ := D.fixed_weight h.nonzero (fun t =>
    (mem_lineStab ρ v (torusMon T t)).mp (h.fixed ⟨_,rfl⟩))
  have hc := h.toHomCone hG.1 hG.2.1
  obtain ⟨L,hL⟩ := (hc.vertex D α ⟨v,h.base,h.nonzero,hv⟩).1
  have cor (a : Weight r) (ha : Positive T G a) : ∃ b, CorootIn T G a b := by
    obtain ⟨x,hx,hn⟩ := hr a ha
    exact coroot_normalized T G le_rfl a ha.choose_spec.1 x hx.1.1 hn hx.2
      (fun t => (hx.1.2 _).mp ⟨t,rfl⟩)
  have sign (a : Weight r) (ha : Positive T G a) :
      (0 < L a ∧ Positive T B a) ∨ (L a < 0 ∧ ¬ Positive T B a) := by
    obtain ⟨x,hx,hn⟩ := hr a ha
    exact h.weight_sign (w := ⟨x,hx.1.1⟩) hf hG hB D hv L hL ha hx hn
  refine ⟨L,?_,?_⟩
  · intro a ha
    rcases sign a (pos_mono T hB.1 ha) with hp | hp
    · exact hp.1
    · exact False.elim (hp.2 ha)
  intro a ha
  rcases sign a ha with hp|hp
  · exact Or.inl hp.2
  rcases sign (-a) (pos_neg T cor ha) with hn | hn
  · exact Or.inr hn.2
  have e := hn.1
  rw [map_neg] at e
  exact False.elim ((neg_pos.mpr hp.1).not_ge e.le)

end
end FL
end

section
namespace FL
noncomputable section
open ST
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}

theorem all_roots_group (T : TorusChart r G) (hi : ZIrreducible G) (hc : ZClosed G)
    (hL : H ≤ G) (hiL : ZIrreducible H) (hcL : ZClosed H) (ht : T.t.range ≤ H)
    (hall : ∀ {a : Weight r} {u : K → MatGroup n K},
      RootMap T G a u → Set.range u = (posStream T G a : Set _))
    (hroot : ∀ a, Positive T G a → Positive T H a) : G ≤ H := by
  apply group_of_posStreams T hi hc hL hiL hcL ht
  intro a ha ho
  obtain ⟨i,hp,hpos⟩ := ray_root hi hc (stable_of_le T.inside) ha ho
  obtain ⟨u,hu⟩ := hroot _ hpos
  have hg : RootMap T G (i • a) u :=
    ⟨hu.1,hu.2.1,hu.2.2.1,fun z => hL (hu.2.2.2.1 z),hu.2.2.2.2⟩
  have e := posStream_eq T G (ray_subset_posRay a (show i • a ∈ ray a from ⟨i,hp,rfl⟩))
  rw [← e]
  intro x hx
  obtain ⟨t,rfl⟩ := (hall hg).ge hx
  exact hu.2.2.2.1 t

theorem roots_reduced (T : TorusChart r G) (hi : ZIrreducible G) (hc : ZClosed G)
    (hall : ∀ {a : Weight r} {u : K → MatGroup n K},
      RootMap T G a u → Set.range u = (posStream T G a : Set _)) :
    ∀ a, Positive T G a → ∀ b, Positive T G b → ∀ i j : ℤ, 0 < i → 0 < j →
      i • a = j • b → a = b := by
  rintro a ⟨u,hu⟩ b hb i j hi' hj' e
  have hp : b ∈ posRay a := by
    refine ⟨i.toNat,j.toNat,by omega,by omega,?_⟩
    rw [← Int.toNat_of_nonneg hi'.le, ← Int.toNat_of_nonneg hj'.le] at e
    simpa only [natCast_zsmul] using e
  exact (no_ray_multiple hu hi hc (stable_of_le T.inside) (hall hu) hp
    (positive_occurs hb)).symm

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ}
    {G B L : Subgroup (MatGroup n K)}

theorem reflection_exists (hG : GeomReductive G) (T : TorusChart r G) :
    Reflections T := by
  obtain ⟨B,hB,ht⟩ := borel_exists T hG.1 hG.2.1
  let _ : Module.Finite K (FP K n) := fp_finite K n
  obtain ⟨ρ,U,v,h,hf⟩ := full_flags hG hB T ht
  obtain ⟨D⟩ := split_rep T ρ h.regular
  apply lift_reflection h hf hG hB D
  intro y hy hy0 ht' u w δ b hu hw hb htop he
  exact D.aligned_endpoint (h.toHomCone hG.1 hG.2.1) hf hy hy0 ht' u w hu hw hb htop he

theorem full_of_simple (hG : GeomReductive G) (hB : IsBorelOf B G)
    (hL : GeomReductive L) (hLG : L ≤ G) (T : TorusChart r G)
    (ht : T.t.range ≤ B) (hl : T.t.range ≤ L)
    (hsimple : ∀ a b, SimpleWeight T B a → CorootOf T a b → Positive T L a) :
    G ≤ L := by
  have hr := reflection_exists hG T
  have hall : ∀ {a : Weight r} {u : K → MatGroup n K},
      RootMap T G a u → Set.range u = (posStream T G a : Set _) :=
    fun {_} {_} hu => hr.full_ray hG hB ht hu
  have red := roots_reduced T hG.2.1 hG.1 hall
  have hrL := reflection_exists hL (restrictTorus T hl hLG)
  obtain ⟨height,hp,hcover⟩ := sign_criterion hG hB T ht hr
  have hf : Set.Finite {a | Positive T B a} :=
    (finite_occurs T B).subset (fun _ hx => positive_occurs hx)
  have ha (a : Weight r) (h : Positive T L a) : ∃ b, CorootIn T L a b :=
    hrL.coroot a h
  have reduced : ∀ a, Positive T B a → ∀ b, Positive T B b → ∀ i j : ℤ,
      0 < i → 0 < j → i • a = j • b → a = b :=
    fun _ a _ b => red _ (pos_mono T hB.1 a) _ (pos_mono T hB.1 b)
  have hroot := roots_in_levi T B L hLG hB.1 height hf hp reduced hcover hr.coroot ha hsimple
  exact all_roots_group T hG.2.1 hG.1 hLG hL.2.1 hL.1 hl hall hroot

end
end FL
end
