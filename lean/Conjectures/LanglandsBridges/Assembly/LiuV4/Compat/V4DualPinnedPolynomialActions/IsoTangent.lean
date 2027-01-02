-- Adapted from the community proof Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.IsoTangent in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 9cf87aa8b26cc762ec4bc2de466cf5f1ca8486c6.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.IsoTangentB
/- SPDX-License-Identifier: Apache-2.0
   Matrix sections adapted from Goldbach Conjectures.GeneralizedRamanujan,
   including FullLeviBySimpleRoots. Adelic sections and unrelated imports omitted. -/

/- Matrix source: TorusLines.lean -/

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


def normGrp (T : TorusChart r G) : Subgroup (MatGroup n K) :=
  G ⊓ Subgroup.normalizer (T.t.range : Set (MatGroup n K))

variable [IsAlgClosed K]

theorem finite_conjugates (T : TorusChart r G) (t : SplitPoints r K) :
    Set.Finite (Set.range (fun g : normGrp T => (g.val * T.t t * g.val⁻¹).val)) := by
  classical
  obtain ⟨s,A,hA,hw⟩ := ST.decompose T
  let f : Module.End K (ST.Mat n K) := LinearMap.mulLeft K (T.t t).val
  let C : Set K := insert 0 {z | f.HasEigenvalue z}
  let _ : Fintype C := (f.finite_hasEigenvalue.insert 0).fintype
  let v := fun b : ↥s → C => ∑ i : ↥s, (b i).val • A i.val
  apply (Set.finite_range v).subset
  rintro _ ⟨g,rfl⟩
  have hgt := (show g.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K))
    from g.property.2) (T.t t)
  obtain ⟨u,hu⟩ := hgt.mp (show T.t t ∈ (T.t.range : Set (MatGroup n K)) from ⟨_,rfl⟩)
  have hval : (T.t t).val * (g.val⁻¹).val = (g.val⁻¹).val * (T.t u).val := by
    rw [hu,Units.val_mul,Units.val_mul,← mul_assoc,← mul_assoc,Units.inv_mul,one_mul]
  have coef (i : ↥s) : ∃ z : C, (T.t u).val * A i.val = z.val • A i.val := by
    by_cases h : A i.val = 0
    · exact ⟨⟨0,Set.mem_insert _ _⟩,by simp [h]⟩
    have hne : (g.val⁻¹).val * A i.val ≠ 0 := by
      intro e
      apply h
      simpa only [← mul_assoc,Units.mul_inv,one_mul,mul_zero] using
        congrArg (fun x => g.val.val * x) e
    have hz : f.HasEigenvalue (ST.ev i.val u) := by
      apply Module.End.hasEigenvalue_of_hasEigenvector
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hne⟩
      change (T.t t).val * ((g.val⁻¹).val * A i.val) = _
      rw [← mul_assoc,hval,mul_assoc,(hw u i.val i.property).1,mul_smul_comm]
    exact ⟨⟨_, Set.mem_insert_of_mem _ hz⟩,(hw u i.val i.property).1⟩
  choose b hb using coef
  refine ⟨b,?_⟩
  change v b = (g.val * T.t t * g.val⁻¹).val
  rw [← hu]
  dsimp only [v]
  simp_rw [← hb]
  rw [← Finset.mul_sum]
  have eq : (∑ i : ↥s, A i.val) = ∑ i ∈ s, A i := Finset.sum_attach s A
  rw [eq,hA,mul_one]

theorem finite_fixed_image {Y : Type} (T : TorusChart r G) (D : Subgroup (MatGroup n K))
    (hc : ZClosed D) (hd : D ≤ G) (hb : T.t.range ≤ D)
    (f : MatGroup n K → Y)
    (hinv : ∀ x ∈ G, ∀ d ∈ D, f (x*d) = f x) :
    (f '' {g | g ∈ G ∧ ∀ t, g⁻¹*T.t t*g ∈ D}).Finite := by
  classical
  obtain ⟨t,ht⟩ := ST.reg_element T
  let F : normGrp T → ST.Mat n K := fun g => (g.val*T.t t*g.val⁻¹).val
  have hp (v w : normGrp T) (he : F v = F w) : f v.val = f w.val := by
    have h : v.val*T.t t*v.val⁻¹ = w.val*T.t t*w.val⁻¹ := Units.ext he
    have hD : w.val⁻¹*v.val ∈ D := by
      apply hb
      refine ht _ (G.mul_mem (G.inv_mem w.property.1) v.property.1) ?_
      calc
        _ = w.val⁻¹*(v.val*T.t t*v.val⁻¹)*v.val := by group
        _ = _ := by rw [h];group
    simpa using hinv w.val w.property.1 _ hD
  let a (z : Set.range F) : normGrp T := z.property.choose
  have ha (z : Set.range F) : F (a z) = z.val := z.property.choose_spec
  let _ : Fintype (Set.range F) := (finite_conjugates T t).fintype
  apply (Set.finite_range (fun z => f (a z).val)).subset
  rintro _ ⟨g,⟨hg,hg'⟩,rfl⟩
  obtain ⟨w,hw,hw',d,hd',rfl⟩ := fixed_lift T D hc hd hb g hg hg'
  let v : normGrp T := ⟨w,hw,hw'⟩
  refine ⟨⟨F v,v,rfl⟩,?_⟩
  rw [hinv w hw d hd']
  exact hp _ v (ha _)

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


open scoped Pointwise
variable {V : Type} [AddCommGroup V] [Module K V]
    (ρ : G →* Module.End K V)

theorem action_ne {v : V} (hv : v ≠ 0) (g : G) : ρ g v ≠ 0 := by
  intro h
  apply hv
  calc v = ρ g⁻¹ (ρ g v) := by simp [← mul_apply_eq_comp,← map_mul]
       _ = 0 := by rw [h,map_zero]

def fixedLine (v : V) : Subgroup G where
  carrier := {g | ∃ a : K, ρ g v = a • v}
  one_mem' := ⟨1,by simp⟩
  mul_mem' := by
    rintro g h ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨b*a,by rw [map_mul,mul_apply_eq_comp,hb,map_smul,ha,smul_smul]⟩
  inv_mem' := by
    rintro g ⟨a,ha⟩
    have h : v = a • ρ g⁻¹ v := by
      rw [← map_smul,← ha,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
    by_cases h0 : a = 0
    · rw [h0,zero_smul] at h
      exact ⟨0,by simp [h]⟩
    refine ⟨a⁻¹,?_⟩
    exact (inv_smul_smul₀ h0 _).symm.trans (congrArg (a⁻¹ • ·) h.symm)

def LineStab (v : V) : Subgroup (MatGroup n K) := (fixedLine ρ v).map G.subtype

theorem LineStab_le (v : V) : LineStab ρ v ≤ G := by
  rintro _ ⟨g,_,rfl⟩
  exact g.property

theorem mem_lineStab (v : V) (g : G) :
    g.val ∈ LineStab ρ v ↔ ∃ a : K, ρ g v = a • v := by
  constructor
  · rintro ⟨u,hu,h⟩
    have e : u = g := Subtype.ext h
    subst u
    exact hu
  · exact fun h => ⟨g,h,rfl⟩

theorem lineStab_closed (hc : ZClosed G) (hr : Regular (ST.coords G) ρ)
    (v : V) (hv : v ≠ 0) : ZClosed (LineStab ρ v) := by
  intro x h
  have hx : x ∈ G := hc x fun p hp => h p fun g hg => hp _ (LineStab_le ρ v hg)
  let g : G := ⟨x,hx⟩
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K hv
  refine (mem_lineStab ρ v g).mpr ⟨l (ρ g v), ?_⟩
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro m
  obtain ⟨p,hp⟩ := (hr v m).1
  obtain ⟨q,hq⟩ := (hr v l).1
  have hz : eval (entriesInv x) (p-q*C (m v)) = 0 := by
    apply h
    intro y hy
    let u : G := ⟨y,LineStab_le ρ v hy⟩
    obtain ⟨b,hb⟩ := (mem_lineStab ρ v u).mp hy
    change eval (ST.coords G u) (p-q*C (m v)) = 0
    rw [map_sub,map_mul,eval_C,← hp,← hq]
    simp [hb,hl]
  change eval (ST.coords G g) (p-q*C (m v)) = 0 at hz
  rw [map_sub,map_mul,eval_C,← hp,← hq] at hz
  rw [map_sub,map_smul,smul_eq_mul]
  exact hz

theorem stab_translates {v w : V} {a : K} (ha : a ≠ 0) (g : G)
    (he : w = a • ρ g v) (u : G) :
    u.val ∈ LineStab ρ w ↔ g.val⁻¹ * u.val * g.val ∈ LineStab ρ v := by
  change _ ↔ (g⁻¹ * u * g).val ∈ LineStab ρ v
  rw [mem_lineStab,mem_lineStab]
  subst w
  simp only [map_smul,map_mul,mul_apply_eq_comp]
  constructor
  · rintro ⟨b,hb⟩
    rw [smul_comm b] at hb
    have hs := congrArg (a⁻¹ • ·) hb
    simp only [inv_smul_smul₀ ha] at hs
    refine ⟨b,?_⟩
    rw [hs,map_smul,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
  · rintro ⟨b,hb⟩
    refine ⟨b,?_⟩
    have hs := congrArg (ρ g) hb
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self,map_smul] at hs
    rw [hs,smul_comm a]

theorem finite_fixed_lines [IsAlgClosed K] (T : TorusChart r G) (hc : ZClosed G)
    (hr : Regular (ST.coords G) ρ) (v : V) (hv : v ≠ 0) (ht : T.t.range ≤ LineStab ρ v) :
    Set.Finite {p : Submodule K V | ∃ g : G, p = Submodule.span K {ρ g v} ∧
      T.t.range ≤ LineStab ρ (ρ g v)} := by
  classical
  let f := fun g : MatGroup n K =>
    if h : g ∈ G then Submodule.span K {ρ ⟨g,h⟩ v} else ⊥
  have fe (g : G) : f g.val = Submodule.span K {ρ g v} := by simp [f,g.property]
  have eq (g : MatGroup n K) (hg : g ∈ G) (d : MatGroup n K) (hd : d ∈ LineStab ρ v) :
      f (g*d) = f g := by
    let x : G := ⟨g,hg⟩
    let y : G := ⟨d,LineStab_le ρ v hd⟩
    obtain ⟨a,ha⟩ := (mem_lineStab ρ v y).mp hd
    have hn : a ≠ 0 := by rintro rfl;exact action_ne ρ hv y (ha.trans (zero_smul K v))
    change f (x*y).val = f x.val
    rw [fe,fe,map_mul,mul_apply_eq_comp,ha,map_smul]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hn) _
  apply (finite_fixed_image T (LineStab ρ v) (lineStab_closed ρ hc hr v hv)
    (LineStab_le ρ v) ht f eq).subset
  rintro p ⟨g,rfl,h⟩
  refine ⟨g.val,⟨g.property,fun t => ?_⟩,fe g⟩
  exact (stab_translates ρ one_ne_zero g (one_smul K (ρ g v)).symm
    (torusMon T t)).mp (h ⟨t,rfl⟩)

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.SS ST Finset
noncomputable section

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V]

structure HomCone (ρ : G →* Module.End K V) (C : Set V) : Prop where
  hc : ZClosed G
  hi : ZIrreducible G
  hr : Regular (ST.coords G) ρ
  closed : ClosedCone K C
  nonzero : ∃ v ∈ C, v ≠ 0
  stable : ∀ g : G, ∀ v ∈ C, ρ g v ∈ C
  trans : ∀ v ∈ C, v ≠ 0 → ∀ w ∈ C, w ≠ 0 →
    ∃ (g : G) (a : K), a ≠ 0 ∧ w = a • ρ g v

variable {T : TorusChart r G} {ρ : G →* Module.End K V} {C : Set V}

theorem VWeight.stab {a : Weight r} {v : V} (h : VWeight T ρ a v) :
    T.t.range ≤ LineStab ρ v := by
  rintro _ ⟨t,rfl⟩
  exact (mem_lineStab ρ v (torusMon T t)).mpr ⟨_,h t⟩

theorem HomCone.t_stable (hc : HomCone ρ C) (T : TorusChart r G) :
    ∀ t, ∀ v ∈ C, ρ (torusMon T t) v ∈ C := fun t => hc.stable (torusMon T t)

theorem HomCone.in_one (hc : HomCone ρ C) (A : Module.End K V)
    (S : Set (Submodule K V)) (hS : S.Finite) (hm : ∀ v ∈ C, ∃ U ∈ S, A v ∈ U) :
    ∃ U ∈ S, ∀ v ∈ C, A v ∈ U := by
  classical
  obtain ⟨v,hv,hne⟩ := hc.nonzero
  suffices ∃ U ∈ S, ∀ g : G, A (ρ g v) ∈ U by
    obtain ⟨U,hU,h⟩ := this
    refine ⟨U,hU,fun w hw => ?_⟩
    by_cases hn : w = 0
    · simp [hn]
    obtain ⟨g,a,_,rfl⟩ := hc.trans _ hv hne _ hw hn
    rw [map_smul]
    exact U.smul_mem _ (h g)
  by_contra! h
  choose g hg using fun U : S => h _ U.property
  choose l hl hd using fun U : S => Submodule.exists_le_ker_of_notMem (hg U)
  let _ : Fintype S := hS.fintype
  let _ : IsDomain (regAlg (ST.coords G)) := domain_of_irred hc.hi
  let F (U : S) : regAlg (ST.coords G) :=
    ⟨_,(mem_regAlg _ _).mpr (hc.hr v ((l U).comp A)).1⟩
  have hn (U : S) : F U ≠ 0 := fun he =>
    hl U (congrArg (fun f : regAlg (ST.coords G) => f.val (g U)) he)
  have hz : ∏ U : S, F U = 0 := by
    apply Subtype.ext
    funext x
    change (regAlg (ST.coords G)).val (∏ U : S, F U) x = 0
    rw [map_prod,Finset.prod_apply]
    obtain ⟨U,hU,hx⟩ := hm _ (hc.stable x _ hv)
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨U,hU⟩ : S))
      (LinearMap.mem_ker.mp (hd ⟨U,hU⟩ hx))
  exact (Finset.prod_ne_zero_iff.mpr (fun U _ => hn U)) hz

variable [IsAlgClosed K]

theorem HomCone.projected_line (hc : HomCone ρ C) (D : VSplit T ρ)
    (a : Weight r) (ha : a ∈ D.S) (hp : ∀ x ∈ C, D.P a x ∈ C) :
    ∃ w : V, ∀ y ∈ C, D.P a y ∈ Submodule.span K {w} := by
  classical
  obtain ⟨b,_,⟨v,hv,hv0,hvb⟩,_,_⟩ := D.peak hc.closed hc.nonzero (hc.t_stable T)
  let S := {p : Submodule K V | ∃ g : G, p = Submodule.span K {ρ g v} ∧
      T.t.range ≤ LineStab ρ (ρ g v)}
  have hf : S.Finite := finite_fixed_lines ρ T hc.hc hc.hr v hv0 hvb.stab
  have hm (y : V) (hy : y ∈ C) : ∃ U ∈ S, D.P a y ∈ U := by
    by_cases h0 : D.P a y = 0
    · exact ⟨Submodule.span K {ρ 1 v},⟨1,rfl,by simpa using hvb.stab⟩,by simp [h0]⟩
    obtain ⟨g,c,hn,he⟩ := hc.trans v hv hv0 _ (hp y hy) h0
    have hu : VWeight T ρ a (ρ g v) := by
      intro t
      have hi := D.is_weight ha y t
      rw [he,map_smul,smul_comm (ST.ev a t)] at hi
      exact smul_right_injective _ hn hi
    refine ⟨Submodule.span K {ρ g v},⟨g,rfl,hu.stab⟩,?_⟩
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨U,⟨g,rfl,_⟩,h⟩ := hc.in_one _ S hf hm
  exact ⟨_,h⟩

end
end FL
end


/- Matrix source: ProjectiveOrbits.lean -/

/- SPDX-License-Identifier: Apache-2.0 -/

section
/- SPDX-License-Identifier: Apache-2.0 -/
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open scoped commutatorElement
open PI PI.SS MvPolynomial
noncomputable section
variable {K E : Type} [Field K] [Field E] [Algebra K E]
open Module

theorem pick_point [IsAlgClosed K] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (x : A) (hx : ¬ IsUnit x) :
    ∃ f : A →ₐ[K] K, f x = 0 := by
  let J := Ideal.span ({x} : Set A)
  have hJ : J ≠ ⊤ := fun h => hx (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨I,hI,hJI⟩ := J.exists_le_maximal hJ
  let _ : Field (A ⧸ I) := Ideal.Quotient.field I
  let _ := finite_of_finite_type_of_isJacobsonRing K (A ⧸ I)
  let φ : (A ⧸ I) →ₐ[K] K := IsAlgClosed.lift
  refine ⟨φ.comp (Ideal.Quotient.mkₐ K I),?_⟩
  change φ (Ideal.Quotient.mk I x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hJI (Ideal.subset_span (Set.mem_singleton x))),map_zero]

theorem detect_pole [IsAlgClosed K] (z : E) (hz : ¬∃ a : K, z = algebraMap K E a) :
    ∃ R : ValuationSubring E, (∀ a : K, algebraMap K E a ∈ R) ∧ z ∉ R := by
  let S := integralClosure K E
  have hS : z ∉ S.toSubring := by
    intro h
    obtain ⟨a,ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=K)).2 (⟨z,h⟩ : S)
    exact hz ⟨a,congrArg Subtype.val ha.symm⟩
  obtain ⟨R,hR,hn⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hS
  exact ⟨R,fun a => hR (S.algebraMap_mem a),hn⟩

variable {Y : Type} [AddCommGroup Y] [Module K Y] [Module.Finite K Y]

theorem limit_line [IsAlgClosed K] (L : Y →ₗ[K] E) (u v : Y)
    (hu : L u ≠ 0) (hv : ¬ ∃ a : K, L v = a • L u) :
    ∃ q : Y →ₗ[K] K, q u = 0 ∧ q ≠ 0 ∧ ∀ p : MvPolynomial Y K,
      (∀ a : E, aeval (fun y => a * L y) p = 0) → eval q p = 0 := by
  classical
  obtain ⟨R,hr,hp⟩ := detect_pole (K := K) (L v / L u) (by
    rintro ⟨a,ha⟩
    exact hv ⟨a,by rw [Algebra.smul_def];exact (div_eq_iff hu).mp ha⟩)
  let W : Subalgebra K E := { R.toSubring with algebraMap_mem' := hr }
  let b := Module.finBasis K Y
  let S := insert u (Finset.univ.image fun i => b i)
  have us : u ∈ S := Finset.mem_insert_self _ _
  obtain ⟨w,hw,hm⟩ := S.exists_max_image (fun x => R.valuation (L x)) ⟨u,us⟩
  have hn : L w ≠ 0 := by
    obtain ⟨a,ha⟩ := (R.valuation_le_iff _ _).mp (hm u us)
    intro e
    exact hu (by rw [← ha,e,mul_zero])
  let T : Y →ₗ[K] E := (L w)⁻¹ • L
  have hT (y : Y) (hy : y ∈ S) : T y ∈ W := by
    change (L w)⁻¹ * L y ∈ R
    obtain ⟨a,ha⟩ := (R.valuation_le_iff _ _).mp (hm y hy)
    rw [← ha,mul_comm (a : E),inv_mul_cancel_left₀ hn]
    exact a.property
  let A := Algebra.adjoin K (Set.range fun i => T (b i))
  let _ : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have hAW : A ≤ W := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i,rfl⟩
    exact hT _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hmA (y : Y) : T y ∈ A := by
    rw [← b.sum_repr y, map_sum]
    refine A.sum_mem ?_
    intro i _
    rw [map_smul]
    exact A.smul_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _
  let Z : Y →ₗ[K] A := T.codRestrict A.toSubmodule hmA
  have nh : ¬ IsUnit (Z u) := by
    intro hunit
    obtain ⟨a,ha⟩ := hunit.exists_right_inv
    have e : (L w)⁻¹ * L u * a.val = 1 := congrArg Subtype.val ha
    apply hp
    have eq : L v / L u = T v * a.val := by
      apply (div_eq_iff hu).mpr
      change L v = (L w)⁻¹ * L v * a.val * L u
      linear_combination - (L v) * e
    rw [eq]
    exact W.mul_mem (hAW (hmA v)) (hAW a.property)
  obtain ⟨φ,hφ⟩ := pick_point (K := K) (Z u) nh
  let q := φ.toLinearMap.comp Z
  refine ⟨q,hφ,?_,fun p h => ?_⟩
  · have eq : Z w = 1 := Subtype.ext (inv_mul_cancel₀ hn)
    have h1 : q w = 1 := by change φ (Z w) = 1; rw [eq,map_one]
    intro hz
    simp [hz] at h1
  · have e : aeval Z p = 0 := by
      apply Subtype.ext
      change A.val (aeval Z p) = A.val 0
      rw [comp_aeval_apply,map_zero]
      exact h (L w)⁻¹
    rw [← aeval_eq_eval]
    exact (comp_aeval_apply Z φ p).symm.trans (by rw [e,map_zero])

end
end FL
end

section
/- SPDX-License-Identifier: Apache-2.0 -/
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open scoped commutatorElement
open PI PI.SS MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n : ℕ} (B : Subgroup (MatGroup n K))
abbrev Rg := regAlg (ST.coords B)

theorem scalar_reg (a : K) : (fun _ : B => a) ∈ Rg B :=
  (Rg B).algebraMap_mem a

theorem finite_const (hi : ZIrreducible B) (f : B → K)
    (hf : f ∈ Rg B) (h : (Set.range f).Finite) : ∀ x : B, f x = f 1 := by
  classical
  let _ : IsDomain (Rg B) := domain_of_irred hi
  let p : Rg B := ⟨f,hf⟩
  let L := fun a : K => (⟨fun _ => a,scalar_reg B a⟩ : Rg B)
  have h0 : ∏ c ∈ h.toFinset, (p - L c) = 0 := by
    apply Subtype.ext
    funext x
    change (Rg B).val (∏ c ∈ h.toFinset, (p - L c)) x = 0
    rw [map_prod,Finset.prod_apply]
    exact Finset.prod_eq_zero (h.mem_toFinset.mpr ⟨x,rfl⟩) (sub_self (f x))
  obtain ⟨c,_,hc⟩ := Finset.prod_eq_zero_iff.mp h0
  have he (x : B) : f x = c := congrArg (fun a : Rg B => a.val x) (sub_eq_zero.mp hc)
  exact fun x => (he x).trans (he 1).symm

def Morph (u : B → B) := ∀ i : Slot n, (fun x => ST.coords B (u x) i) ∈ Rg B

theorem morph_id : Morph B id := fun i => (regGen (ST.coords B) i).property
theorem morph_const (b : B) : Morph B (fun _ => b) := fun _ => scalar_reg _ _

variable {B}

theorem Morph.inv {u : B → B} (h : Morph B u) : Morph B (fun x => (u x)⁻¹) := by
  rintro ⟨b,i,j⟩
  have he : (fun x => ST.coords B ((u x)⁻¹) (b,i,j)) =
      (fun x => ST.coords B (u x) (!b,i,j)) := by
    cases b <;> simp [ST.coords,coord]
  rw [he]
  exact h _

theorem Morph.mul {u v : B → B} (hu : Morph B u) (hv : Morph B v) :
    Morph B (fun x => u x * v x) := by
  rintro ⟨b,i,j⟩
  cases b
  · have he : (fun x => ST.coords B (u x * v x) (false,i,j)) =
        ∑ l, (fun x => ST.coords B (v x) (false,i,l)) * (fun x => ST.coords B (u x) (false,l,j)) := by
      funext x
      simp only [ST.coords,coord,Subgroup.coe_mul,Bool.false_eq_true,↓reduceIte,mul_inv_rev,
        Units.val_mul,Matrix.mul_apply,Finset.sum_apply,Pi.mul_apply]
    rw [he]
    exact (Rg B).sum_mem fun l _ => (Rg B).mul_mem (hv _) (hu _)
  · have he : (fun x => ST.coords B (u x * v x) (true,i,j)) =
        ∑ l, (fun x => ST.coords B (u x) (true,i,l)) * (fun x => ST.coords B (v x) (true,l,j)) := by
      funext x
      simp only [ST.coords,coord,Subgroup.coe_mul,↓reduceIte,Units.val_mul,Matrix.mul_apply,
        Finset.sum_apply,Pi.mul_apply]
    rw [he]
    exact (Rg B).sum_mem fun l _ => (Rg B).mul_mem (hu _) (hv _)

theorem Morph.precomp {u : B → B} (hu : Morph B u) {f : B → K} (hf : f ∈ Rg B) :
    (fun x => f (u x)) ∈ Rg B := by
  obtain ⟨p,hp⟩ := (mem_regAlg _ _).mp hf
  refine regAlg_le (ST.coords B) (b := ST.coords B ∘ u)
      (fun j => (mem_regAlg _ _).mp (hu j)) ?_
  exact (mem_regAlg _ _).mpr ⟨p,fun x => hp _⟩

variable (B)
def Connected (D : Subgroup B) := ∀ (f : B → K), f ∈ Rg B →
    (f '' (D : Set B)).Finite → ∀ x ∈ D, f x = f 1

theorem derived_connected (hi : ZIrreducible B) (k : ℕ) :
    Connected B (Subgroup.derivedSeries B k) := by
  induction k with
  | zero =>
    intro f hf h x _
    have he : (Set.range f).Finite := by
      simpa [Subgroup.derivedSeries_zero] using h
    exact finite_const B hi f hf he x
  | succ k ih =>
    let D := Subgroup.derivedSeries B k
    let E := Subgroup.derivedSeries B (k+1)
    intro f hf h x hx
    let Q : B → Prop := fun y => ∀ z ∈ E, f (z*y) = f z
    have hQ : Q x := by
      change x ∈ Subgroup.closure {y | ∃ a ∈ D, ∃ b ∈ D, ⁅a,b⁆ = y} at hx
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨a,ha,b,hb,rfl⟩ := hy
        intro z hz
        let u : B → B := fun t => z * ⁅t,b⁆
        have hu : Morph B u := by
          apply (morph_const B z).mul
          exact (((morph_id B).mul (morph_const B b)).mul (morph_id B).inv).mul
            (morph_const B b).inv
        have hm : ((fun t => f (u t)) '' (D : Set B)).Finite := by
          refine h.subset ?_
          rintro _ ⟨t,ht,rfl⟩
          exact ⟨u t,E.mul_mem hz (Subgroup.commutator_mem_commutator ht hb),rfl⟩
        simpa [u] using ih _ (hu.precomp hf) hm a ha
      | one => intro z _; simp
      | mul a b ha _ pa pb =>
        intro z hz
        rw [← mul_assoc,pb _ (E.mul_mem hz ha),pa z hz]
      | inv a ha pa =>
        intro z hz
        simpa using (pa _ (E.mul_mem hz (E.inv_mem ha))).symm
    simpa using hQ 1 E.one_mem

end
end FL
end

section
/- SPDX-License-Identifier: Apache-2.0 -/
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open scoped commutatorElement
open PI PI.SS MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n : ℕ} (B : Subgroup (MatGroup n K))

variable {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
open Module

theorem simultaneous [IsAlgClosed K] [Nontrivial V] {G : Type} [Group G]
    (ρ : G →* End K V) (h : ∀ a b, ρ a * ρ b = ρ b * ρ a) :
    ∃ v : V, v ≠ 0 ∧ ∀ a, ∃ c : K, ρ a v = c • v := by
  classical
  let P (i : ℕ) := ∃ E : Submodule K V, Stable ρ E ∧ E ≠ ⊥ ∧ Module.finrank K E = i
  have hp : ∃ i, P i := ⟨_,⊤,fun _ _ _ => Submodule.mem_top,top_ne_bot,rfl⟩
  obtain ⟨E,hE,hne,hmin⟩ := Nat.find_spec hp
  let _ : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨v,hv,hv0⟩ := E.ne_bot_iff.mp hne
  refine ⟨v,hv0,fun g => ?_⟩
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (subAction hE g)
  obtain ⟨w,hw⟩ := hc.exists_hasEigenvector
  let U := E ⊓ Module.End.eigenspace (ρ g) c
  have hu : U ≠ ⊥ := U.ne_bot_iff.mpr ⟨w.val,⟨w.property,Module.End.mem_eigenspace_iff.mpr
      (congrArg Subtype.val hw.apply_eq_smul)⟩,fun he => hw.2 (Subtype.ext he)⟩
  have hss : Stable ρ U := by
    rintro a x ⟨hx,he⟩
    refine ⟨hE a x hx,Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [← mul_apply_eq_comp,h g a,mul_apply_eq_comp,Module.End.mem_eigenspace_iff.mp he,map_smul]
  have eq : U = E := by
    by_contra hne'
    have lt : U < E := lt_of_le_of_ne inf_le_left hne'
    have low := Submodule.finrank_lt_finrank_of_lt lt
    have high := Nat.find_min' hp (show P (Module.finrank K U) from ⟨U,hss,hu,rfl⟩)
    omega
  have hv' : v ∈ U := eq.symm ▸ hv
  exact ⟨c,Module.End.mem_eigenspace_iff.mp hv'.2⟩

theorem choose_dual {v : V} (hv : v ≠ 0) : ∃ l : V →ₗ[K] K, l v = 1 := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero K hv
  exact ⟨(l v)⁻¹ • l,by simp [hl]⟩

theorem weight_space [IsAlgClosed K] [Nontrivial V]
    (hi : ZIrreducible B) (ρ : B →* End K V) (hr : Regular (ST.coords B) ρ)
    (D : Subgroup B) [D.Normal] (h : ∀ g ∈ D, ∀ t ∈ D, ρ g * ρ t = ρ t * ρ g) :
    ∃ E : Submodule K V, E ≠ ⊥ ∧ ∃ hE : Stable ρ E,
      ∀ g ∈ D, ∃ c : K, subAction hE g = c • (1 : End K E) := by
  classical
  obtain ⟨v,hv,hv'⟩ := simultaneous (ρ.comp D.subtype) (fun a b => h _ a.property _ b.property)
  obtain ⟨l,hl⟩ := choose_dual (K := K) hv
  let f : B → K := fun g => l (ρ g v)
  have hf : f ∈ Rg B := (mem_regAlg _ _).mpr (hr v l).1
  have ev (g : B) (hg : g ∈ D) : ρ g v = f g • v := by
    obtain ⟨c,hc⟩ := hv' ⟨g,hg⟩
    change ρ g v = _ at hc
    simp only [f,hc,map_smul,hl,smul_eq_mul,mul_one]
  have constant (g : B) (hg : g ∈ D) (x : B) : f (x⁻¹*g*x) = f g := by
    let u := fun x : B => x⁻¹*g*x
    have hu : Morph B u := ((morph_id B).inv.mul (morph_const B g)).mul (morph_id B)
    have fin : (Set.range (fun x => f (u x))).Finite := by
      apply (ρ g).finite_hasEigenvalue.subset
      rintro _ ⟨y,rfl⟩
      have hy : u y ∈ D := by
        simpa [u] using Subgroup.Normal.conj_mem (H:=D) g hg y⁻¹
      have ne : ρ y v ≠ 0 := by
        intro he
        apply hv
        simpa only [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,
          one_apply_eq_self,map_zero] using congrArg (ρ y⁻¹) he
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := ρ y v)
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,ne⟩
      have he := congrArg (ρ y) (ev (u y) hy)
      rwa [map_smul,← mul_apply_eq_comp,← map_mul,show y * u y = g * y by unfold u;group,
        map_mul,mul_apply_eq_comp] at he
    simpa [u] using finite_const B hi _ (hu.precomp hf) fin x
  let E := ⨅ g : D, Module.End.eigenspace (ρ g.val) (f g.val)
  have mem (w : V) : w ∈ E ↔ ∀ g : D, ρ g.val w = f g.val • w := by
    simp only [E,Submodule.mem_iInf,Module.End.mem_eigenspace_iff]
  have hne : E ≠ ⊥ := E.ne_bot_iff.mpr ⟨v,(mem v).mpr fun g => ev _ g.property,hv⟩
  have hE : Stable ρ E := by
    intro x w hw
    rw [mem] at hw ⊢
    intro g
    have hy : x⁻¹*g.val*x ∈ D := by
      simpa using Subgroup.Normal.conj_mem (H:=D) g.val g.property x⁻¹
    have he := congrArg (ρ x) (hw ⟨_,hy⟩)
    change ρ x (ρ (x⁻¹*g.val*x) w) = ρ x (f (x⁻¹*g.val*x) • w) at he
    rwa [map_smul,constant _ g.property x,← mul_apply_eq_comp,← map_mul,
        show x * (x⁻¹ * g.val * x) = g.val * x by group,map_mul,mul_apply_eq_comp] at he
  refine ⟨E,hne,hE,fun g hg => ⟨f g,?_⟩⟩
  apply LinearMap.ext
  intro w
  exact Subtype.ext ((mem _).mp w.property ⟨g,hg⟩)

end
end FL
end

section
/- SPDX-License-Identifier: Apache-2.0 -/
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open scoped commutatorElement
open PI PI.SS MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n : ℕ} (B : Subgroup (MatGroup n K))
open Module

theorem derived_scalar {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    [Nontrivial V] (hi : ZIrreducible B) (k : ℕ)
    (ρ : B →* End K V) (hr : Regular (ST.coords B) ρ)
    (h : ∀ x ∈ Subgroup.derivedSeries B (k+1), ∃ c : K, ρ x = c • (1 : End K V)) :
    ∀ x ∈ Subgroup.derivedSeries B (k+1), ρ x = 1 := by
  classical
  let D := Subgroup.derivedSeries B (k+1)
  have det1 (x : B) (hx : x ∈ D) : LinearMap.det (ρ x) = 1 := by
    have hc : x ∈ commutator B :=
      Subgroup.derivedSeries_antitone B (show 1 ≤ k+1 by omega) hx
    let d : B →* Kˣ := (LinearMap.det.comp ρ).toHomUnits
    exact congrArg Units.val (show d x = 1 from Group.Abelianization.commutator_le_ker d hc)
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  obtain ⟨l,hl⟩ := choose_dual (K := K) hv
  let f := fun x : B => l (ρ x v)
  have he (x : B) (hx : x ∈ D) : ρ x = f x • (1 : End K V) := by
    obtain ⟨c,hc⟩ := h x hx
    simp only [f,hc,LinearMap.smul_apply,one_apply_eq_self,map_smul,hl,smul_eq_mul,mul_one]
  have fin : (f '' (D : Set B)).Finite := by
    apply (Polynomial.finite_setOfPred_isRoot
      (Polynomial.X_pow_sub_C_ne_zero (Module.finrank_pos (R:=K) (M:=V)) (1:K))).subset
    rintro _ ⟨x,hx,rfl⟩
    have ha := det1 x hx
    rw [he x hx,LinearMap.det_smul,map_one,mul_one] at ha
    exact show Polynomial.IsRoot _ _ from by simp [Polynomial.IsRoot,ha]
  intro x hx
  rw [he x hx,derived_connected B hi (k+1) f ((mem_regAlg _ _).mpr (hr v l).1) fin x hx]
  simp [f,hl]

theorem lie_kolchin_aux [IsAlgClosed K] (hi : ZIrreducible B) (k : ℕ) :
    ∀ {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V] [Nontrivial V]
      (ρ : B →* End K V), Regular (ST.coords B) ρ →
      (∀ x ∈ Subgroup.derivedSeries B (k+1), ρ x = 1) →
      ∃ v : V, v ≠ 0 ∧ ∀ g : B, ∃ c : K, ρ g v = c • v := by
  have cm {V : Type} [AddCommGroup V] [Module K V] (ρ : B →* End K V)
      (l : ℕ) (he : ∀ x ∈ Subgroup.derivedSeries B (l+1), ρ x = 1)
      (a : B) (ha : a ∈ Subgroup.derivedSeries B l)
      (b : B) (hb : b ∈ Subgroup.derivedSeries B l) : ρ a * ρ b = ρ b * ρ a := by
    calc
      _ = ρ (⁅a,b⁆ * (b*a)) := by rw [show ⁅a,b⁆ * (b*a) = a*b by rw [commutatorElement_def];group,map_mul]
      _ = _ := by rw [map_mul,he _ (Subgroup.commutator_mem_commutator ha hb),one_mul,map_mul]
  induction k with
  | zero =>
    intro V _ _ _ _ ρ _ he
    exact simultaneous ρ fun a b => cm ρ 0 he a (Subgroup.mem_top _) b (Subgroup.mem_top _)
  | succ k ih =>
    intro V _ _ _ _ ρ hr he
    obtain ⟨E,hn,hE,hs⟩ := weight_space B hi ρ hr _ (cm ρ (k+1) he)
    let _ : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hn
    have hsub := hr.subAction hE
    obtain ⟨v,hv,hv'⟩ := ih _ hsub (derived_scalar B hi k _ hsub hs)
    refine ⟨v.val,fun e => hv (Subtype.ext e),fun g => ?_⟩
    obtain ⟨c,hc⟩ := hv' g
    exact ⟨c,congrArg Subtype.val hc⟩

theorem lie_kolchin [IsAlgClosed K] (hi : ZIrreducible B) (hs : Group.IsSolvable B)
    {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V] [Nontrivial V]
    (ρ : B →* End K V) (hr : Regular (ST.coords B) ρ) :
    ∃ v : V, v ≠ 0 ∧ ∀ g : B, ∃ c : K, ρ g v = c • v := by
  obtain ⟨k,hk⟩ := hs.solvable
  apply lie_kolchin_aux B hi k ρ hr
  intro x hx
  have he : x ∈ Subgroup.derivedSeries B k :=
    Subgroup.derivedSeries_antitone B (Nat.le_succ k) hx
  rw [hk,Subgroup.mem_bot] at he
  rw [he,map_one]

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.SS MvPolynomial Module
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem scale_extend [Infinite K] {E : Type} [Field E] [Algebra K E] {Y : Type}
    (L : Y → E) (p : MvPolynomial Y K)
    (h : ∀ a : K, aeval (fun i => algebraMap K E a * L i) p = 0) :
    ∀ z : E, aeval (fun i => z * L i) p = 0 := by
  let F : Polynomial E := aeval (fun i => Polynomial.X * Polynomial.C (L i)) p
  have he (z : E) : Polynomial.eval z F = aeval (fun i => z * L i) p := by
    let φ : Polynomial E →ₐ[K] E := (Polynomial.aeval z).restrictScalars K
    have hp (v : Polynomial E) : φ v = Polynomial.eval z v := by
      change Polynomial.eval₂ (algebraMap E E) z v = _
      rfl
    have hφ (i : Y) : φ (Polynomial.X * Polynomial.C (L i)) = z * L i := by
      rw [hp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    rw [← hp]
    unfold F
    rw [comp_aeval_apply,funext hφ]
  have hz : F = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (algebraMap K E).injective).mono ?_
    rintro _ ⟨a,rfl⟩
    exact (he _).trans ((h a).trans (Polynomial.eval_zero.symm))
  intro z
  rw [← he,hz,Polynomial.eval_zero]

variable {X I : Type} (c : X → I → K)

def orbitMap (v : X → V) (h : ∀ l : V →ₗ[K] K, RegOn c fun g => l (v g)) :
    (V →ₗ[K] K) →ₗ[K] regAlg c where
  toFun l := ⟨_,(mem_regAlg _ _).mpr (h l)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cone_specialize [IsAlgClosed K] [IsDomain (regAlg c)] (v : X → V)
    (h : ∀ l : V →ₗ[K] K, RegOn c fun g => l (v g))
    {C : Set V} (hC : ClosedCone K C) (hv : ∀ x, v x ∈ C)
    (l r : V →ₗ[K] K) (x : X) (hx : l (v x) ≠ 0)
    (hn : ¬ ∃ a : K, ∀ g, r (v g) = a * l (v g)) :
    ∃ w : V, w ∈ C ∧ w ≠ 0 ∧ l w = 0 := by
  let A := regAlg c
  let E := FractionRing A
  let φ := IsScalarTower.toAlgHom K A E
  have inj : Function.Injective φ := IsFractionRing.injective A E
  let F := orbitMap c v h
  let L := φ.toLinearMap.comp F
  have hl : L l ≠ 0 := by
    intro e
    have hz : F l = 0 := inj (e.trans (map_zero φ).symm)
    exact hx (congrArg (fun a : A => a.val x) hz)
  have hr : ¬∃ a : K, L r = a • L l := by
    rintro ⟨a,ha⟩
    have he : F r = a • F l := inj (ha.trans (map_smul φ a (F l)).symm)
    exact hn ⟨a,fun g => congrArg (fun u : A => u.val g) he⟩
  obtain ⟨q,hq,ne,ev⟩ := limit_line L l r hl hr
  obtain ⟨w,rfl⟩ := (Module.evalEquiv K V).surjective q
  refine ⟨w,hC.2 w ?_,fun hw => ne (by rw [hw,map_zero]),hq⟩
  intro p hp
  apply ev
  apply scale_extend
  intro a
  let u := fun b : V →ₗ[K] K => algebraMap K A a * F b
  have hφ (b : V →ₗ[K] K) : φ (u b) = algebraMap K E a * L b := by
    dsimp only [u]
    rw [map_mul,φ.commutes]
    rfl
  rw [← funext hφ,← comp_aeval_apply]
  suffices e : aeval u p = 0 by rw [e,map_zero]
  apply Subtype.ext
  funext g
  let π := (Pi.evalAlgHom K (fun _ : X => K) g).comp (regAlg c).val
  change π (aeval u p) = 0
  have hπ (b : V →ₗ[K] K) : π (u b) = b (a • v g) := by
    rw [map_smul]
    rfl
  rw [comp_aeval_apply,funext hπ,aeval_eq_eval]
  exact hp _ (hC.1 a _ (hv g))

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.SS MvPolynomial Module
noncomputable section
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

/- The argument under the generic point is adapted from the Apache-2.0
   proof PI.CQ.principal_prime_lift in PureInnerClassFiniteness.ReductiveGroups. -/
section
open PrimeSpectrum Topology

theorem prime_lift {R S : Type} [CommRing R] [CommRing S]
    [IsNoetherianRing S] [IsDomain S] (f : R →+* S) (hf : f.FinitePresentation) :
    ∃ r : R, f r ≠ 0 ∧ ∀ m : Ideal R, m.IsPrime → RingHom.ker f ≤ m → r ∉ m →
      ∃ M : Ideal S, M.IsMaximal ∧ m ≤ M.comap f := by
  let J : Ideal S := ⊥
  have hJ : J.IsPrime := inferInstanceAs ((⊥ : Ideal S).IsPrime)
  have hc : IsConstructible (zeroLocus (J : Set S)) := by
    apply IsConstructible.of_compl
    exact (isRetrocompact_zeroLocus_compl_of_fg (IsNoetherian.noetherian J)).isConstructible
      (isClosed_zeroLocus _).isOpen_compl
  obtain ⟨T, hT⟩ := exists_constructibleSetData_iff.mpr (isConstructible_comap_image hf hc)
  let η : PrimeSpectrum S := ⟨J,hJ⟩
  have hη : comap f η ∈ T.toSet := by
    rw [hT]
    exact ⟨η, (mem_zeroLocus _ _).mpr (Set.Subset.refl _), rfl⟩
  obtain ⟨D,hD,hd⟩ := Set.mem_iUnion₂.mp hη
  rw [BasicConstructibleSetData.toSet,Set.mem_sdiff,mem_zeroLocus,
     mem_zeroLocus,Set.singleton_subset_iff] at hd
  refine ⟨D.f,hd.2,?_⟩
  intro m hm hle hr
  let z : PrimeSpectrum R := ⟨m,hm⟩
  have hz : z ∈ T.toSet := by
    apply Set.mem_iUnion₂.mpr
    refine ⟨D,hD,?_⟩
    rw [BasicConstructibleSetData.toSet,Set.mem_sdiff,mem_zeroLocus,
      mem_zeroLocus,Set.singleton_subset_iff]
    exact ⟨fun _ hx => hle (hd.1 hx),hr⟩
  rw [hT] at hz
  obtain ⟨Q,_,hq⟩ := hz
  obtain ⟨M,hM,hQM⟩ := Q.asIdeal.exists_le_maximal Q.isPrime.ne_top
  have hqm : Q.asIdeal.comap f = m := congrArg PrimeSpectrum.asIdeal hq
  exact ⟨M,hM,hqm.symm.le.trans (Ideal.comap_mono hQM)⟩
end

theorem principal_chart [IsAlgClosed K] {I A : Type} [Finite I] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (Q : I → A) :
    ∃ P : MvPolynomial I K, aeval Q P ≠ 0 ∧
      ∀ z : I → K, (∀ p : MvPolynomial I K, aeval Q p = 0 → eval z p = 0) →
      eval z P ≠ 0 → ∃ φ : A →ₐ[K] K, ∀ i, φ (Q i) = z i := by
  let _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let f := (aeval Q : MvPolynomial I K →ₐ[K] A).toRingHom
  have hf : f.FinitePresentation := by
    apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K (MvPolynomial I K))
    rw [show f.comp (algebraMap K (MvPolynomial I K)) = algebraMap K A from
      RingHom.ext fun x => (aeval Q).commutes x]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨P,hn,hP⟩ := prime_lift f hf
  refine ⟨P,hn,?_⟩
  intro z hz he
  let m := RingHom.ker (eval z)
  have hle : RingHom.ker f ≤ m := fun p hp => hz p hp
  obtain ⟨M,hM,hm⟩ := hP m (RingHom.ker_isPrime _) hle he
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  let _ := finite_of_finite_type_of_isJacobsonRing K (A ⧸ M)
  let φ : (A ⧸ M) →ₐ[K] K := IsAlgClosed.lift
  let π := φ.comp (Ideal.Quotient.mkₐ K M)
  refine ⟨π,fun i => ?_⟩
  have hx : X i - C (z i) ∈ m := by
    change eval z (X i - C (z i)) = 0
    simp
  have h : π (aeval Q (X i - C (z i))) = 0 := by
    change φ (Ideal.Quotient.mk M (f (X i - C (z i)))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show f (X i - C (z i)) ∈ M from hm hx),map_zero]
  rwa [map_sub,aeval_X,aeval_C,map_sub,π.commutes,Algebra.algebraMap_self_apply,sub_eq_zero] at h

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.SS MvPolynomial Module
noncomputable section
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

variable {n : ℕ} (G : Subgroup (MatGroup n K)) {I : Type} [Fintype I]

theorem orbit_open [IsAlgClosed K] (hc : ZClosed G) (hi : ZIrreducible G)
    (ρ : G →* End K V) (hr : Regular (ST.coords G) ρ) (b : Basis I K V)
    (v : V) (hv : v ≠ 0) :
    ∃ P : MvPolynomial I K,
      (∃ (g : G) (a : K), eval (b.equivFun (a • ρ g v)) P ≠ 0) ∧
      ∀ w : V, (∀ p : MvPolynomial I K,
        (∀ (g : G) (a : K), eval (b.equivFun (a • ρ g v)) p = 0) →
           eval (b.equivFun w) p = 0) →
        eval (b.equivFun w) P ≠ 0 →
          ∃ (g : G) (a : K), a ≠ 0 ∧ w = a • ρ g v := by
  classical
  let A := Rg G
  let _ : IsDomain A := domain_of_irred hi
  let _ : Algebra.FiniteType K A := reg_finite _
  let _ : Algebra.FiniteType K (Polynomial A) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  let F (i : I) : A := ⟨fun g => (b.coord i) (ρ g v),(mem_regAlg _ _).mpr (hr v (b.coord i)).1⟩
  let Q (i : I) := Polynomial.X * Polynomial.C (F i)
  have params (φ : Polynomial A →ₐ[K] K) :
      ∃ (g : G) (a : K), ∀ i, φ (Q i) = b.equivFun (a • ρ g v) i := by
    obtain ⟨g,hg⟩ := closed_point hc (φ.comp (IsScalarTower.toAlgHom K A (Polynomial A)))
    refine ⟨g,φ Polynomial.X,fun i => ?_⟩
    have he : φ (Polynomial.C (F i)) = b.coord i (ρ g v) := hg (F i)
    dsimp only [Q]
    rw [map_mul,he,map_smul,Pi.smul_apply,smul_eq_mul,Basis.coord_apply,Basis.equivFun_apply]
  have ker (p : MvPolynomial I K)
      (hp : ∀ (g : G) (a : K), eval (b.equivFun (a • ρ g v)) p = 0) :
      aeval Q p = 0 := by
    refine (nilpotent_of_vanishes (K:=K) (A:=Polynomial A) (aeval Q p) ?_).eq_zero
    intro φ
    obtain ⟨g,a,hg⟩ := params φ
    rw [comp_aeval_apply,funext hg,aeval_eq_eval]
    exact hp g a
  obtain ⟨i,hiv⟩ : ∃ i, (b.coord i) v ≠ 0 := by
    by_contra! h
    apply hv
    apply b.ext_elem
    intro i
    simpa using h i
  have hF : F i ≠ 0 := by
    intro h
    have he : (b.coord i) (ρ 1 v) = 0 := congrArg (fun x : A => x.val 1) h
    exact hiv (by simpa using he)
  have hQ : Q i ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (fun he => hF (Polynomial.C_injective (he.trans (map_zero _).symm)))
  obtain ⟨P,hP,h⟩ := principal_chart (K := K) Q
  refine ⟨P * X i,?_,?_⟩
  · by_contra! bad
    have e := ker _ bad
    rw [map_mul,aeval_X] at e
    exact mul_ne_zero hP hQ e
  · intro w hw he
    rw [map_mul,eval_X] at he
    have hker (p : MvPolynomial I K) (hp : aeval Q p = 0) (g : G) (a : K) :
        eval (b.equivFun (a • ρ g v)) p = 0 := by
      let e := (Pi.evalAlgHom K (fun _ : G => K) g).comp (Rg G).val
      let π : Polynomial A →ₐ[K] K := Polynomial.eval₂AlgHom e a (fun _ => Commute.all _ _)
      have hπ (j : I) : π (Q j) = b.equivFun (a • ρ g v) j := by
        change Polynomial.eval₂ e.toRingHom a (Polynomial.X * Polynomial.C (F j)) = _
        rw [Polynomial.eval₂_mul,Polynomial.eval₂_X,Polynomial.eval₂_C,map_smul,
          Pi.smul_apply,smul_eq_mul]
        rfl
      rw [← funext hπ,← aeval_eq_eval,← comp_aeval_apply,hp,map_zero]

    obtain ⟨φ,hφ⟩ := h (b.equivFun w) (fun p hp => hw p (hker p hp))
      (left_ne_zero_of_mul he)
    obtain ⟨g,a,hg⟩ := params φ
    have ew := b.equivFun.injective (funext fun j => (hφ j).symm.trans (hg j))
    refine ⟨g,a,?_,ew⟩
    intro ha
    apply right_ne_zero_of_mul he
    rw [ew,ha,zero_smul,map_zero]
    rfl
end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.SS MvPolynomial Module
noncomputable section
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

variable {I : Type} [Fintype I] (b : Basis I K V)

theorem linear_eval {J : Type} (u : J → V →ₗ[K] K) (p : MvPolynomial J K) :
    ∃ q : MvPolynomial I K, ∀ x : V, eval (fun j => u j x) p = eval (b.equivFun x) q := by
  have h (j : J) : RegOn (⇑b.equivFun) (fun x => u j x) := by
    refine ⟨∑ i, X i * C (u j (b i)),fun x => ?_⟩
    have hx := congrArg (u j) (b.sum_repr x)
    simpa only [map_sum,map_smul,smul_eq_mul,map_mul,eval_X,eval_C,Basis.equivFun_apply] using hx.symm
  apply (mem_regAlg _ _).mp
  apply regAlg_le _ (b := fun x j => u j x) h
  exact (mem_regAlg _ _).mpr ⟨p,fun _ => rfl⟩

variable {n : ℕ} {G : Subgroup (MatGroup n K)} (ρ : G →* End K V)

def orbIdeal (x : V) : Ideal (MvPolynomial I K) :=
  vanishingIdeal K (Set.range fun g : G × K => b.equivFun (g.2 • ρ g.1 x))

theorem orbIdeal_iff (x : V) (p : MvPolynomial I K) :
    p ∈ orbIdeal b ρ x ↔ ∀ (g : G) (a : K), eval (b.equivFun (a • ρ g x)) p = 0 := by
  rw [orbIdeal,mem_vanishingIdeal_iff]
  constructor
  · intro h g a
    simpa only [aeval_eq_eval] using h _ (Set.mem_range_self (g,a))
  · rintro h _ ⟨⟨g,a⟩,rfl⟩
    rw [aeval_eq_eval]
    exact h g a

def orbCone (x : V) : Set V :=
  {z : V | ∀ p ∈ orbIdeal b ρ x, eval (b.equivFun z) p = 0}

theorem orb_mem (x : V) : x ∈ orbCone b ρ x := by
  intro p hp
  simpa using (orbIdeal_iff b ρ x p).mp hp 1 1

theorem orb_map {x : V} {z : V} (hz : z ∈ orbCone b ρ x) (g : G) (a : K) :
    a • ρ g z ∈ orbCone b ρ x := by
  intro p hp
  obtain ⟨q,hq⟩ := linear_eval b (fun i => a • ((b.coord i).comp (ρ g))) p
  have e (v : V) : eval (b.equivFun (a • ρ g v)) p = eval (b.equivFun v) q := by
    rw [← hq]
    rw [map_smul]
    rfl
  rw [e]
  apply hz
  rw [orbIdeal_iff]
  intro g' a'
  rw [← e,map_smul (ρ g),smul_smul,← mul_apply_eq_comp,← map_mul]
  exact (orbIdeal_iff b ρ x p).mp hp (g*g') (a*a')

theorem orb_ideal_mono {x z : V} (hz : z ∈ orbCone b ρ x) :
    orbIdeal b ρ x ≤ orbIdeal b ρ z := by
  intro p hp
  rw [orbIdeal_iff]
  exact fun g a => orb_map b ρ hz g a p hp

theorem closed_orbCone (x : V) : ClosedCone K (orbCone b ρ x) := by
  constructor
  · intro a z hz
    simpa using orb_map b ρ hz 1 a
  · intro z hz p hp
    have h := hz (rename b.coord p) (fun y hy => by
      rw [eval_rename]
      exact hy p hp)
    rw [eval_rename] at h
    exact h

theorem orb_subset {C : Set V} (hC : ClosedCone K C) (hst : ∀ g : G, ∀ v ∈ C, ρ g v ∈ C)
    {x : V} (hx : x ∈ C) : orbCone b ρ x ⊆ C := by
  intro z hz
  apply hC.2
  intro p hp
  obtain ⟨q,hq⟩ := linear_eval b (fun l : V →ₗ[K] K => l) p
  rw [hq]
  apply hz
  rw [orbIdeal_iff]
  intro g a
  rw [← hq]
  exact hp _ (hC.1 a _ (hst g x hx))

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.SS MvPolynomial Module
noncomputable section
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

variable {n : ℕ} (G : Subgroup (MatGroup n K))

theorem orbit_match [IsAlgClosed K] (hc : ZClosed G) (hi : ZIrreducible G)
    (ρ : G →* End K V) (hr : Regular (ST.coords G) ρ) {I : Type} [Fintype I]
    (b : Basis I K V) {v w : V} (hv : v ≠ 0)
    (he : orbIdeal b ρ v = orbIdeal b ρ w) :
    ∃ (g : G) (a : K), a ≠ 0 ∧ w = a • ρ g v := by
  obtain ⟨P,⟨g,a,hP⟩,h⟩ := orbit_open G hc hi ρ hr b v hv
  have hp : P ∉ orbIdeal b ρ v := fun h => hP ((orbIdeal_iff b ρ _ _).mp h g a)
  rw [he,orbIdeal_iff] at hp
  push Not at hp
  obtain ⟨g₁,a₁,h₁⟩ := hp
  have hcone : a₁ • ρ g₁ w ∈ orbCone b ρ v := by
    intro p hp
    rw [he,orbIdeal_iff] at hp
    exact hp g₁ a₁
  obtain ⟨g₂,a₂,ha₂,e⟩ := h _ (fun p hp => hcone p ((orbIdeal_iff b ρ _ _).mpr hp)) h₁
  have ha₁ : a₁ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at e
    have nn : ρ g₂ v ≠ 0 := by
      intro hz
      apply hv
      simpa only [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,
        map_zero] using congrArg (ρ g₂⁻¹) hz
    exact (smul_ne_zero ha₂ nn) e.symm
  refine ⟨g₁⁻¹*g₂,a₁⁻¹*a₂,mul_ne_zero (inv_ne_zero ha₁) ha₂,?_⟩
  rw [map_mul,mul_apply_eq_comp,mul_smul,← map_smul,← e,
      map_smul,inv_smul_smul₀ ha₁,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]

theorem minimal_orbit [IsAlgClosed K] (hc : ZClosed G) (hi : ZIrreducible G)
    [Module.Finite K V] (ρ : G →* End K V) (hr : Regular (ST.coords G) ρ)
    (C : Set V) (hC : ClosedCone K C) (hne : ∃ v ∈ C, v ≠ 0)
    (hst : ∀ g : G, ∀ v ∈ C, ρ g v ∈ C) :
    ∃ U : Set V, U ⊆ C ∧ ClosedCone K U ∧ (∃ v ∈ U, v ≠ 0) ∧
      (∀ g : G, ∀ v ∈ U, ρ g v ∈ U) ∧ ∀ v ∈ U, v ≠ 0 → ∀ w ∈ U, w ≠ 0 →
      ∃ (g : G) (a : K), a ≠ 0 ∧ w = a • ρ g v := by
  classical
  let I := Fin (Module.finrank K V)
  let b := Module.finBasis K V
  let L : Set (Ideal (MvPolynomial I K)) :=
    {J | ∃ v ∈ C, v ≠ 0 ∧ orbIdeal b ρ v = J}
  obtain ⟨v₀,hv₀,hn₀⟩ := hne
  have hL : L.Nonempty := ⟨_,v₀,hv₀,hn₀,rfl⟩
  obtain ⟨J,hJ,hmax⟩ := wellFounded_gt.has_min L hL
  obtain ⟨v,hv,hn,rfl⟩ := hJ
  let U := orbCone b ρ v
  have hsub : U ⊆ C := orb_subset b ρ hC hst hv
  have eq (w : V) (hw : w ∈ U) (hw₀ : w ≠ 0) : orbIdeal b ρ v = orbIdeal b ρ w := by
    by_contra ne
    exact hmax _ ⟨w,hsub hw,hw₀,rfl⟩ (lt_of_le_of_ne (orb_ideal_mono b ρ hw) ne)
  refine ⟨U,hsub,closed_orbCone b ρ v,⟨v,orb_mem b ρ v,hn⟩,?_,?_⟩
  · intro g x hx
    simpa using orb_map b ρ hx g 1
  · intro x hx hn₁ y hy hn₂
    exact orbit_match G hc hi ρ hr b hn₁ ((eq x hx hn₁).symm.trans (eq y hy hn₂))

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.SS MvPolynomial Module
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

variable {n : ℕ} (B : Subgroup (MatGroup n K))

def dualAct (ρ : B →* End K V) : B →* End K (Dual K V) where
  toFun g := (ρ g⁻¹).dualMap
  map_one' := by rw [inv_one,map_one]; rfl
  map_mul' g h := by rw [mul_inv_rev,map_mul];rfl

theorem dual_regular (ρ : B →* End K V) (hr : Regular (ST.coords B) ρ) :
    Regular (ST.coords B) (dualAct B ρ) := by
  intro l r
  obtain ⟨v,rfl⟩ := (Module.evalEquiv K V).surjective r
  refine ⟨(hr v l).2,?_⟩
  change RegOn _ (fun g : B => l (ρ g⁻¹⁻¹ v))
  simp only [inv_inv]
  exact (hr v l).1

theorem invariant_hyperplane [IsAlgClosed K] (hi : ZIrreducible B)
    (hs : Group.IsSolvable B) [Nontrivial V]
    (ρ : B →* End K V) (hr : Regular (ST.coords B) ρ) :
    ∃ l : V →ₗ[K] K, l ≠ 0 ∧ Stable ρ (LinearMap.ker l) := by
  obtain ⟨l,hl,h⟩ := lie_kolchin B hi hs _ (dual_regular B ρ hr)
  refine ⟨l,hl,fun g v hv => ?_⟩
  obtain ⟨a,ha⟩ := h g⁻¹
  have he := DFunLike.congr_fun ha v
  change l (ρ g⁻¹⁻¹ v) = a • l v at he
  rw [inv_inv,LinearMap.mem_ker.mp hv,smul_zero] at he
  exact he

omit [Module.Finite K V] in
theorem ClosedCone.restrict {C : Set V} (h : ClosedCone K C) (U : Submodule K V) :
    ClosedCone K (U.subtype ⁻¹' C) := by
  refine ⟨fun a v hv => h.1 a _ hv,?_⟩
  intro x hx
  apply h.2
  intro p hp
  let f := fun l : V →ₗ[K] K => l.comp U.subtype
  have hh := hx (MvPolynomial.rename f p) (fun y hy => by
    rw [eval_rename]
    exact hp y.val hy)
  rw [eval_rename] at hh
  exact hh

theorem borel_fixed_aux [IsAlgClosed K] (hi : ZIrreducible B) (hs : Group.IsSolvable B)
    (d : ℕ) :
    ∀ {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
      (ρ : B →* End K V), Regular (ST.coords B) ρ →
      ∀ C : Set V, ClosedCone K C → (∃ v ∈ C, v ≠ 0) →
      (∀ g : B, ∀ v ∈ C, ρ g v ∈ C) → Module.finrank K V ≤ d →
      ∃ v ∈ C, v ≠ 0 ∧ ∀ g : B, ∃ c : K, ρ g v = c • v := by
  classical
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ ρ hr C hC hne hst hD
    obtain ⟨v,hv,hv0⟩ := hne
    let _ : Nontrivial V := ⟨v,0,hv0⟩
    obtain ⟨l,hl,hu⟩ := invariant_hyperplane B hi hs ρ hr
    by_cases small : ∃ w ∈ C, w ≠ 0 ∧ l w = 0
    · obtain ⟨w,hw,hne,he⟩ := small
      let U := LinearMap.ker l
      have hdim : Module.finrank K U < d :=
        lt_of_lt_of_le (Submodule.finrank_lt (fun h => hl (LinearMap.ker_eq_top.mp h))) hD
      have hsub : ∃ y ∈ U.subtype ⁻¹' C, y ≠ 0 :=
        ⟨⟨w,he⟩,hw,fun h => hne (congrArg Subtype.val h)⟩
      obtain ⟨y,hy,hy0,hfix⟩ := ih _ hdim (subAction hu) (hr.subAction hu) _
        (hC.restrict U) hsub (fun g v' hv' => hst g v'.val hv') le_rfl
      refine ⟨y.val,hy,fun h => hy0 (Subtype.ext h),fun g => ?_⟩
      obtain ⟨c,hc⟩ := hfix g
      exact ⟨c,congrArg Subtype.val hc⟩
    let _ : IsDomain (Rg B) := domain_of_irred hi
    have hlv : l v ≠ 0 := fun h => small ⟨v,hv,hv0,h⟩
    have hratio (r : V →ₗ[K] K) : ∃ a : K, ∀ g : B, r (ρ g v) = a * l (ρ g v) := by
      by_contra hn
      exact small (cone_specialize (ST.coords B) (fun g => ρ g v) (fun r => (hr v r).1)
        hC (fun g => hst g v hv) l r 1 (by simpa using hlv) hn)
    refine ⟨v,hv,hv0,fun g => ⟨l (ρ g v) / l v,?_⟩⟩
    apply (Module.evalEquiv K V).injective
    apply LinearMap.ext
    intro r
    change r (ρ g v) = r ((l (ρ g v) / l v) • v)
    obtain ⟨a,ha⟩ := hratio r
    have he : r v = a * l v := by simpa using ha 1
    rw [ha g,map_smul,he,smul_eq_mul]
    field_simp

theorem borel_fixed [IsAlgClosed K] (hi : ZIrreducible B) (hs : Group.IsSolvable B)
    (ρ : B →* End K V) (hr : Regular (ST.coords B) ρ)
    (C : Set V) (hC : ClosedCone K C) (hne : ∃ v ∈ C, v ≠ 0)
    (hst : ∀ g : B, ∀ v ∈ C, ρ g v ∈ C) :
    ∃ v ∈ C, v ≠ 0 ∧ ∀ g : B, ∃ c : K, ρ g v = c • v :=
  borel_fixed_aux B hi hs _ ρ hr C hC hne hst le_rfl

end
end FL
end
