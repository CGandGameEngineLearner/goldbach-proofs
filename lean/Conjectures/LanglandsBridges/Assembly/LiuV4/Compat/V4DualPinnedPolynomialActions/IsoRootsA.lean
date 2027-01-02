-- Adapted from the community proof Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.IsoRootsA in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 26dddf7199fac6ba65b40785bc2234554f8b3a23.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.IsoTangent
/- SPDX-License-Identifier: Apache-2.0
   Matrix sections adapted from Goldbach Conjectures.GeneralizedRamanujan,
   including FullLeviBySimpleRoots. Adelic sections and unrelated imports omitted. -/

/- Matrix source: FixedPoints.lean -/

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


variable {V : Type} [AddCommGroup V] [Module K V]
    (ρ : G →* Module.End K V)


theorem fixed_lines_trans [IsAlgClosed K] (T : TorusChart r G)
    (hc : ZClosed G) (hr : Regular (ST.coords G) ρ)
    {v w : V} (hv : v ≠ 0) (ht : T.t.range ≤ LineStab ρ v)
    (hu : T.t.range ≤ LineStab ρ w)
    (he : ∃ (g : G) (a : K), a ≠ 0 ∧ w = a • ρ g v) :
    ∃ g : G, g.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)) ∧
      ∃ c : K, c ≠ 0 ∧ w = c • ρ g v := by
  obtain ⟨g,a,ha,e⟩ := he
  have hf : ∀ t, g.val⁻¹ * T.t t * g.val ∈ LineStab ρ v :=
    fun t => (stab_translates ρ ha g e (torusMon T t)).mp (hu ⟨_,rfl⟩)
  obtain ⟨z,hz,hn,d,hd,eq⟩ :=
    fixed_lift T _ (lineStab_closed ρ hc hr v hv) (LineStab_le ρ v) ht g.val g.property hf
  let k : G := ⟨d,LineStab_le ρ v hd⟩
  let y : G := ⟨z,hz⟩
  have eg : y * k = g := Subtype.ext eq
  obtain ⟨b,hb⟩ := (mem_lineStab ρ v k).mp hd
  have b0 : b ≠ 0 := fun h => action_ne ρ hv k (by rw [hb,h,zero_smul])
  refine ⟨y,hn,a*b,mul_ne_zero ha b0,?_⟩
  rw [e,← eg,map_mul,mul_apply_eq_comp,hb,map_smul,smul_smul]

theorem regular_sub (hr : Regular (ST.coords G) ρ) (h : B ≤ G) :
    Regular (ST.coords B) (ρ.comp (Subgroup.inclusion h)) := by
  intro v l
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := hr v l
  exact ⟨⟨p,fun g => hp (Subgroup.inclusion h g)⟩,⟨q,fun g => hq (Subgroup.inclusion h g)⟩⟩

theorem component_le {S : Subgroup (MatGroup n K)} (hi : ZIrreducible B) (h : B ≤ S) :
    B ≤ partGroup S :=
  fun _ hx => ⟨B,hi,h,B.one_mem,hx⟩

theorem borel_point [IsAlgClosed K] [Module.Finite K V] (hB : IsBorelOf B G)
    (hr : Regular (ST.coords G) ρ)
    (U : Set V) (hU : ClosedCone K U) (hne : ∃ v ∈ U, v ≠ 0)
    (hst : ∀ g : G, ∀ v ∈ U, ρ g v ∈ U) :
    ∃ v ∈ U, v ≠ 0 ∧ B ≤ LineStab ρ v := by
  obtain ⟨v,hv,hv0,h⟩ :=
    borel_fixed B hB.2.2.1 hB.2.2.2.1 (ρ.comp (Subgroup.inclusion hB.1))
      (regular_sub ρ hr hB.1) U hU hne (fun b => hst (Subgroup.inclusion hB.1 b))
  exact ⟨v,hv,hv0,fun g hg => (mem_lineStab ρ v ⟨_,hB.1 hg⟩).mpr (h ⟨g,hg⟩)⟩

theorem borel_is_part (hc : ZClosed G) (hB : IsBorelOf B G)
    (hr : Regular (ST.coords G) ρ) {v : V} (hv : v ≠ 0)
    (hs : Group.IsSolvable (LineStab ρ v)) (hb : B ≤ LineStab ρ v) :
    partGroup (LineStab ρ v) = B := by
  have le : partGroup (LineStab ρ v) ≤ LineStab ρ v := part_subset _
  have solv : Group.IsSolvable (partGroup (LineStab ρ v)) :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective le)
  exact hB.2.2.2.2 _ (component_le hB.2.2.1 hb) (le.trans (LineStab_le ρ v))
    (part_closed _ (lineStab_closed ρ hc hr v hv)) (irr_part _) solv

structure FlagOrbit (U : Set V) (v : V) (T : TorusChart r G) (B : Subgroup (MatGroup n K)) : Prop where
  regular : Regular (ST.coords G) ρ
  closed : ClosedCone K U
  base : v ∈ U
  nonzero : v ≠ 0
  fixed : T.t.range ≤ LineStab ρ v
  borel : partGroup (LineStab ρ v) = B
  stable : ∀ g : G, ∀ w ∈ U, ρ g w ∈ U
  transitive : ∀ w ∈ U, w ≠ 0 → ∃ (g : G) (a : K), a ≠ 0 ∧ w = a • ρ g v
  solvable : ∀ w ∈ U, w ≠ 0 → Group.IsSolvable (LineStab ρ w)

theorem make_orbit [IsAlgClosed K] [Module.Finite K V]
    (hc : ZClosed G) (hi : ZIrreducible G) (hB : IsBorelOf B G)
    (T : TorusChart r G) (ht : T.t.range ≤ B) (hr : Regular (ST.coords G) ρ)
    (C : Set V) (hC : ClosedCone K C) (hne : ∃ v ∈ C, v ≠ 0)
    (hst : ∀ g : G, ∀ v ∈ C, ρ g v ∈ C)
    (hsolv : ∀ v ∈ C, v ≠ 0 → Group.IsSolvable (LineStab ρ v)) :
    ∃ (U : Set V) (v : V), U ⊆ C ∧ FlagOrbit ρ U v T B := by
  obtain ⟨U,hUC,cu,ne,su,tr⟩ := minimal_orbit G hc hi ρ hr C hC hne hst
  obtain ⟨v,hv,hv0,hb⟩ := borel_point ρ hB hr U cu ne su
  exact ⟨U,v,hUC,hr,cu,hv,hv0,ht.trans hb,borel_is_part ρ hc hB hr hv0
    (hsolv v (hUC hv) hv0) hb,su,tr v hv hv0,fun w hw => hsolv w (hUC hw)⟩

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.SS ST Finset
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V]

omit [IsAlgClosed K] in
theorem wt_sum {ι : Type} (f : ι → Weight r) (s : Finset ι) (t : SplitPoints r K) :
    wtEval (∑ i ∈ s, f i) t = ∏ i ∈ s, wtEval (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wtEval]
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,←ih]
    exact PI.CQ.character_add _ _ _

omit [IsAlgClosed K] in
theorem hom_character (f : SplitPoints r K →* K) (hf : LaurentCoord (f : SplitPoints r K → K)) :
    ∃ a : Weight r, ∀ t, f t = ST.ev a t := by
  have he : f ∈ Set.range (PI.CQ.charHom (n:=r) K) := by
    by_contra h
    apply (linearIndependent_monoidHom (SplitPoints r K) K).notMem_span_image h
    obtain ⟨s,c,hc⟩ := hf
    have eq : (f : SplitPoints r K → K) = ∑ a ∈ s, c a • (ST.ev a : SplitPoints r K → K) := by
      funext t
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hc t
    rw [eq]
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨PI.CQ.charHom K a,⟨a,rfl⟩,rfl⟩
  obtain ⟨a,rfl⟩ := he
  exact ⟨a,fun _ => rfl⟩

omit [IsAlgClosed K] in
theorem pull_torus (T : TorusChart r G) (g : G)
    (hn : g.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K))) :
    ∃ τ : SplitPoints r K →* SplitPoints r K,
      (∀ t, torusMon T (τ t) = g⁻¹ * torusMon T t * g) ∧
      ∃ e : Weight r →+ Weight r, ∀ a t, wtEval (e a) t = wtEval a (τ t) := by
  classical
  have hh (t : SplitPoints r K) :
      ∃ s : SplitPoints r K, torusMon T s = g⁻¹ * torusMon T t * g := by
    have he := (Subgroup.normalizer (T.t.range : Set (MatGroup n K))).inv_mem hn
    obtain ⟨s,hs⟩ := (he _).mp (show T.t t ∈ (T.t.range : Set (MatGroup n K)) from ⟨t,rfl⟩)
    rw [inv_inv] at hs
    exact ⟨s,Subtype.ext hs⟩
  choose y hy using hh
  have inj : Function.Injective (torusMon T) :=
    fun _ _ h => T.injective (congrArg Subtype.val h)
  let τ : SplitPoints r K →* SplitPoints r K :=
    { toFun := y
      map_one' := inj (by simp [hy])
      map_mul' := by intro t s; apply inj; rw [hy,map_mul,map_mul,hy,hy]; group }
  have hτ (t : SplitPoints r K) : torusMon T (τ t) = g⁻¹ * torusMon T t * g := hy t
  let χ (i : Fin r) : SplitPoints r K →* K :=
    { toFun := fun t => (τ t i : K)
      map_one' := by simp
      map_mul' := by intros; simp }
  have hχ (i : Fin r) : LaurentCoord (χ i : SplitPoints r K → K) := by
    obtain ⟨p,hp⟩ := T.inverse i
    have H : Morph G (fun y => g⁻¹ * y * g) :=
      ((morph_const G g⁻¹).mul (morph_id G)).mul (morph_const G g)
    let f : G → K := fun y => MvPolynomial.eval (ST.coords G y) p
    have hf : f ∈ Rg G := (mem_regAlg _ _).mpr ⟨p,fun _ => rfl⟩
    have h0 := reg_torus T _ ((mem_regAlg _ _).mp (H.precomp hf))
    have eq : (χ i : SplitPoints r K → K) = fun t => f (g⁻¹ * torusMon T t * g) := by
      funext t
      rw [← hτ]
      exact (hp (τ t)).symm
    rw [eq]
    exact h0
  choose b hb using fun i => hom_character (χ i) (hχ i)
  let e : Weight r →+ Weight r :=
    { toFun := fun a => ∑ i, a i • b i
      map_zero' := by simp
      map_add' := by intros; simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib] }
  refine ⟨τ,hτ,e,fun a t => ?_⟩
  change wtEval (∑ i, a i • b i) t = ∏ i, (τ t i) ^ a i
  rw [wt_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [wt_smul,show wtEval (b i) t = τ t i from Units.ext (hb i t).symm]

def ActsOnWeights (T : TorusChart r G) (g : G) (e : Weight r ≃+ Weight r) : Prop :=
  ∀ t s, torusMon T s = g⁻¹ * torusMon T t * g → ∀ a, wtEval (e a) t = wtEval a s

theorem weight_equiv (T : TorusChart r G) (g : G)
    (hn : g.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K))) :
    ∃ e : Weight r ≃+ Weight r, ActsOnWeights T g e := by
  obtain ⟨τ,hτ,e,he⟩ := pull_torus T g hn
  obtain ⟨η,hη,d,hd⟩ := pull_torus T g⁻¹
    ((Subgroup.normalizer (T.t.range : Set (MatGroup n K))).inv_mem hn)
  have inj : Function.Injective (torusMon T) :=
    fun _ _ h => T.injective (congrArg Subtype.val h)
  have h1 (t) : τ (η t) = t := inj (by rw [hτ,hη]; group)
  have h2 (t) : η (τ t) = t := inj (by rw [hη,hτ]; group)
  have h3 (a) : d (e a) = a := by
    apply PI.CQ.character_unique (K:=K)
    intro t
    exact congrArg Units.val (show wtEval (d (e a)) t = wtEval a t by rw [hd,he,h1])
  have h4 (a) : e (d a) = a := by
    apply PI.CQ.character_unique (K:=K)
    intro t
    exact congrArg Units.val (show wtEval (e (d a)) t = wtEval a t by rw [he,hd,h2])
  let E : Weight r ≃+ Weight r := ⟨⟨e,d,h3,h4⟩,e.map_add⟩
  refine ⟨E,fun t s h a => ?_⟩
  have eq : s = τ t := inj (h.trans (hτ t).symm)
  exact eq.symm ▸ he a t

variable {T : TorusChart r G} {ρ : G →* Module.End K V} {C : Set V}

omit [IsAlgClosed K] in
theorem VWeight.scaled {v : V} {a : Weight r} (h : VWeight T ρ a v) (c : K) :
    VWeight T ρ a (c • v) := by
  intro t
  rw [map_smul,h t,smul_comm]

theorem VWeight.unique {v : V} {a b : Weight r} (ha : VWeight T ρ a v)
    (hb : VWeight T ρ b v) (hv : v ≠ 0) : a = b := by
  apply PI.CQ.character_unique (K:=K)
  intro t
  have he : (ST.ev a t - ST.ev b t) • v = 0 := by
    rw [sub_smul,←ha t,←hb t,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hv)

omit [IsAlgClosed K] in
theorem VWeight.move {v : V} {a : Weight r} (h : VWeight T ρ a v)
    (g : G) (hn : g.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)))
    {e : Weight r ≃+ Weight r} (he : ActsOnWeights T g e) : VWeight T ρ (e a) (ρ g v) := by
  intro t
  obtain ⟨τ,hτ,_⟩ := pull_torus T g hn
  have e1 : torusMon T t * g = g * torusMon T (τ t) := by rw [hτ]; group
  have e2 : ST.ev (e a) t = ST.ev a (τ t) := congrArg Units.val (he t _ (hτ t) a)
  rw [←mul_apply_eq_comp,←map_mul,e1,map_mul,mul_apply_eq_comp,h (τ t),map_smul,e2]

theorem HomCone.vertex (hc : HomCone ρ C) (D : VSplit T ρ) (a : Weight r)
    (ha : a ∈ FixWeights T ρ C) :
    (∃ L : Weight r →+ ℤ, ∀ b ∈ FixWeights T ρ C, b ≠ a → L b < L a) ∧
    (∀ v ∈ C, v ≠ 0 → VWeight T ρ a v →
      ∀ w ∈ C, VWeight T ρ a w → ∃ c : K, w = c • v) := by
  classical
  obtain ⟨b,d,⟨u,hu,hu0,hb⟩,hm,hp⟩ := D.peak hc.closed hc.nonzero (hc.t_stable T)
  obtain ⟨v,hv,hv0,hva⟩ := ha
  obtain ⟨g,hn,c,hc0,he⟩ :=
    fixed_lines_trans ρ T hc.hc hc.hr hv0 hva.stab hb.stab (hc.trans _ hv hv0 _ hu hu0)
  obtain ⟨e,het⟩ := weight_equiv T g hn
  have hea : e a = b := by
    have ht := (hva.move g hn het).scaled c
    rw [←he] at ht
    exact ht.unique hb hu0
  constructor
  · let L : Weight r →+ ℤ :=
      { toFun := fun x => pairing (e x) d
        map_zero' := by simp [pairing]
        map_add' := by intro x y;rw [map_add,pair_add] }
    refine ⟨L,?_⟩
    rintro f ⟨z,hz,hz0,hzf⟩ hne
    have hez : e f ∈ FixWeights T ρ C :=
      ⟨_,hc.stable g _ hz,action_ne ρ hz0 g,hzf.move g hn het⟩
    change pairing (e f) d < pairing (e a) d
    rw [hea]
    exact hm _ (D.fixed_cloud C hez) (by rw [←hea]; exact e.injective.ne hne)
  intro y hy hy0 hya z hz hza
  by_cases hz0 : z = 0
  · exact ⟨0,by rw [hz0,zero_smul]⟩
  obtain ⟨w,hw⟩ := hc.projected_line D b (D.project_self hb hu0).1 hp
  have hvw (y : V) (hy : y ∈ C) (hy0 : y ≠ 0) (hya : VWeight T ρ a y) :
      ∃ k : K, k • w = ρ g y := by
    have h := hya.move g hn het
    rw [hea] at h
    have hm := hw _ (hc.stable g y hy)
    rw [(D.project_self h (action_ne ρ hy0 g)).2] at hm
    exact Submodule.mem_span_singleton.mp hm
  obtain ⟨k,hk⟩ := hvw y hy hy0 hya
  obtain ⟨l,hl⟩ := hvw z hz hz0 hza
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact action_ne ρ hy0 g (hk.symm.trans (zero_smul _ _))
  have eq : ρ g z = (l*k⁻¹) • ρ g y := by
    rw [←hl,←hk, mul_smul,inv_smul_smul₀ hk0]
  refine ⟨l*k⁻¹,?_⟩
  have h := congrArg (ρ g⁻¹) eq
  simpa only [map_smul,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
    using h

theorem HomCone.no_middle (hc : HomCone ρ C) (D : VSplit T ρ)
    (a b c : Weight r) (ha : a ∈ FixWeights T ρ C) (hb : b ∈ FixWeights T ρ C)
    (hc' : c ∈ FixWeights T ρ C) (i j : ℤ) (hi : 0 < i) (hj : 0 < j)
    (he : i • a + j • b = (i+j) • c) : a = c := by
  obtain ⟨L,hL⟩ := (hc.vertex D c hc').1
  by_contra hn
  have ha' := hL _ ha hn
  have hb' : L b ≤ L c := (eq_or_ne b c).elim (fun e => by rw [e]) (fun h => (hL _ hb h).le)
  have h := congrArg L he
  rw [map_add,map_zsmul,map_zsmul,map_zsmul] at h
  change i * L a + j * L b = (i+j) * L c at h
  rw [add_mul] at h
  exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha' hi)
    (mul_le_mul_of_nonneg_left hb' hj.le)).ne h

theorem HomCone.ray_no_middle (hc : HomCone ρ C) (D : VSplit T ρ)
    (a δ : Weight r) (hδ : δ ≠ 0) {i j k : ℤ} (hij : i < j) (hjk : j < k)
    (hi : a + i • δ ∈ FixWeights T ρ C)
    (hj : a + j • δ ∈ FixWeights T ρ C)
    (hk : a + k • δ ∈ FixWeights T ρ C) : False := by
  have e : (k-j) • (a + i • δ) + (j-i) • (a + k • δ) =
      ((k-j)+(j-i)) • (a + j • δ) := by
    funext l
    change (k-j) * (a l + i * δ l) + (j-i) * (a l + k * δ l) =
      ((k-j)+(j-i)) * (a l + j * δ l)
    ring
  have h := hc.no_middle D _ _ _ hi hk hj _ _ (sub_pos.mpr hjk) (sub_pos.mpr hij) e
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hδ
  exact hij.ne (mul_right_cancel₀ (show δ l ≠ 0 from hl)
    (show i * δ l = j * δ l from congrFun (add_left_cancel h) l))

theorem HomCone.ray_endpoints (hc : HomCone ρ C) (D : VSplit T ρ)
    (a δ : Weight r) (hδ : δ ≠ 0) {i j : ℤ} (hij : i < j)
    (hi : a + i • δ ∈ FixWeights T ρ C) (hj : a + j • δ ∈ FixWeights T ρ C)
    (k : ℤ) (hk : a + k • δ ∈ FixWeights T ρ C) : k = i ∨ k = j := by
  rcases lt_trichotomy k i with h|h|h
  · exact False.elim (hc.ray_no_middle D a δ hδ h hij hk hi hj)
  · exact Or.inl h
  rcases lt_trichotomy k j with w|w|w
  · exact False.elim (hc.ray_no_middle D a δ hδ h w hi hk hj)
  · exact Or.inr w
  exact False.elim (hc.ray_no_middle D a δ hδ hij w hi hj hk)

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
noncomputable section

variable {K : Type} [Field K] {n r : ℕ} {H : Subgroup (MatGroup n K)}

def raySubspace (T : TorusChart r H) (a : Weight r) : Submodule K (ST.Mat n K) := by
  let L : Set (ST.Mat n K) := {g | ∀ i j,
    (fun t => ((T.t t).val * g * ((T.t t)⁻¹).val) i j) ∈ rayAlg a}
  have h0 : L.Nonempty := by
    refine ⟨0,fun i j => ?_⟩
    simp only [mul_zero,zero_mul,Matrix.zero_apply]
    exact const_mem _ _
  have ha : ∀ g h, g ∈ L → h ∈ L → g + h ∈ L := by
    intro g h hg hh i j
    simp only [mul_add,add_mul,Matrix.add_apply]
    exact (rayAlg a).add_mem (hg i j) (hh i j)
  have hs : ∀ (c : K) (g : ST.Mat n K), g ∈ L → c • g ∈ L := by
    intro c g hg i j
    simp only [mul_smul_comm,smul_mul_assoc,Matrix.smul_apply]
    exact (rayAlg a).smul_mem (hg i j) c
  exact Submodule.ofLinearComb L h0 fun g hg h hh a b => ha _ _ (hs a g hg) (hs b h hh)

theorem linear_eq (f : ST.Mat n K →ₗ[K] K) (x : ST.Mat n K) :
    (∑ i, ∑ j, x i j * f (Matrix.single i j 1)) = f x := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single x]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := f.map_smul (x i j) (Matrix.single i j 1)
  rw [Matrix.smul_single,smul_eq_mul,mul_one,smul_eq_mul] at h
  exact h.symm

theorem closure_subspace (U : Submodule K (ST.Mat n K))
    (H : Subgroup (MatGroup n K)) (b : Bool)
    (x : MatGroup n K) (hx : ∀ p : Reg n K, (∀ g ∈ H, MvPolynomial.eval (entriesInv g) p = 0) →
      MvPolynomial.eval (entriesInv x) p = 0)
    (h : ∀ g ∈ H, (if b then g.val else (g⁻¹).val) ∈ U) :
    (if b then x.val else (x⁻¹).val) ∈ U := by
  classical
  by_contra ht
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem ht
  let p : Reg n K := ∑ i, ∑ j, MvPolynomial.X (b,i,j) *
    MvPolynomial.C (f (Matrix.single i j 1))
  have he (g : MatGroup n K) :
      MvPolynomial.eval (entriesInv g) p = f (if b then g.val else (g⁻¹).val) := by
    simp only [p,map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,entriesInv]
    cases b
    · exact linear_eq f _
    · exact linear_eq f _
  apply hf
  rw [← he]
  exact hx p fun g hg => (he g).trans (LinearMap.mem_ker.mp (hker (h g hg)))

theorem aligned_closed (T : TorusChart r H) (a : Weight r) : ZClosed (aligned T a) := by
  intro x hx
  refine ⟨?_,?_⟩
  · exact closure_subspace (raySubspace T a) (aligned T a) true x hx (fun _ hg => hg.1)
  · exact closure_subspace (raySubspace T a) (aligned T a) false x hx (fun _ hg => hg.2)

variable [IsAlgClosed K]

theorem flip_weight (T : TorusChart r H) (a : Weight r) (ha : a ≠ 0)
    (g : MatGroup n K) (hg : g ∈ H) (hn : g ∉ T.t.range) (hu : g ∈ aligned T a)
    (hnorm : ∀ t, g * T.t t * g⁻¹ ∈ T.t.range) (t : SplitPoints r K) :
    ∃ s : SplitPoints r K, g * T.t t * g⁻¹ = T.t s ∧ wtEval a s = (wtEval a t)⁻¹ := by
  obtain ⟨b,he,hr⟩ := coroot_formula T H le_rfl a ha g hg hn hu hnorm
  refine ⟨_,hr t,?_⟩
  rw [← wt_reflect,reflWeight,he,show (2:ℤ) = 1+1 by norm_num,add_smul,one_smul,
    show a - (a + a) = -a by abel,show -a = (-1:ℤ) • a by simp,wt_smul,zpow_neg_one]

def rayNorm (T : TorusChart r H) (a : Weight r) : Subgroup (MatGroup n K) :=
  normGrp T ⊓ aligned T a

theorem ray_action (T : TorusChart r H) (a : Weight r) (ha : a ≠ 0)
    {g : MatGroup n K} (hg : g ∈ rayNorm T a) (hn : g ∉ T.t.range) (t : SplitPoints r K) :
    ∃ s : SplitPoints r K, g * T.t t * g⁻¹ = T.t s ∧ wtEval a s = (wtEval a t)⁻¹ := by
  refine flip_weight T a ha g hg.1.1 hn hg.2 ?_ t
  intro v
  have hh : g ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)) := hg.1.2
  exact (hh _).mp ⟨v,rfl⟩

theorem ray_product (T : TorusChart r H) (a : Weight r) (ha : a ≠ 0)
    {g h : MatGroup n K} (hg : g ∈ rayNorm T a) (hh : h ∈ rayNorm T a)
    (hgn : g ∉ T.t.range) (hhn : h ∉ T.t.range) : g*h ∈ T.t.range := by
  by_contra hn
  have e : a = -a := by
    apply PI.CQ.character_unique (K:=K)
    intro t
    obtain ⟨s,hs,es⟩ := ray_action T a ha hh hhn t
    obtain ⟨v,hv,ev⟩ := ray_action T a ha hg hgn s
    obtain ⟨w,hw,ew⟩ := ray_action T a ha ((rayNorm T a).mul_mem hg hh) hn t
    have eq : v = w := by
      apply T.injective
      rw [← hv,← hs,← hw]
      group
    rw [eq,es,inv_inv] at ev
    change (wtEval a t).val = (wtEval (-a) t).val
    rw [show -a = (-1:ℤ) • a by simp,wt_smul,zpow_neg_one,← ew,ev]
  apply ha
  funext i
  have he := congrFun e i
  change a i = -(a i) at he
  change a i = 0
  omega

theorem ray_cosets (T : TorusChart r H) (a : Weight r) (ha : a ≠ 0)
    {w : MatGroup n K} (hw : w ∈ rayNorm T a) (hn : w ∉ T.t.range)
    {g : MatGroup n K} (hg : g ∈ rayNorm T a) :
    g ∈ T.t.range ∨ ∃ t, w * T.t t = g := by
  by_cases h : g ∈ T.t.range
  · exact Or.inl h
  obtain ⟨t,ht⟩ := ray_product T a ha ((rayNorm T a).inv_mem hw) hg
    (fun h' => hn ((Subgroup.inv_mem_iff _).mp h')) h
  exact Or.inr ⟨t,by rw [ht,mul_inv_cancel_left]⟩

omit [IsAlgClosed K] in
theorem ray_inter_closed (T : TorusChart r H) (a : Weight r)
    {D : Subgroup (MatGroup n K)} (hc : ZClosed D) : ZClosed (D ⊓ aligned T a) := by
  intro x hx
  exact ⟨hc x fun p h => hx p fun g hg => h g hg.1,
    aligned_closed T a x fun p h => hx p fun g hg => h g hg.2⟩

theorem ray_lift (T : TorusChart r H) (a : Weight r) (D : Subgroup (MatGroup n K))
    (hc : ZClosed D) (hd : D ≤ H) (ht : T.t.range ≤ D)
    (g : MatGroup n K) (hg : g ∈ H) (ga : g ∈ aligned T a) (hf : ∀ t, g⁻¹*T.t t*g ∈ D) :
    ∃ w ∈ rayNorm T a, ∃ d ∈ D, w*d = g := by
  have htc : T.t.range ≤ D ⊓ aligned T a := le_inf ht (torus_aligned T a)
  obtain ⟨w,hw,hn,d,hd',rfl⟩ :=
    fixed_lift T _ (ray_inter_closed T a hc) (inf_le_left.trans hd) htc g hg
      (fun t => ⟨hf t,(aligned T a).mul_mem
        ((aligned T a).mul_mem ((aligned T a).inv_mem ga) (torus_aligned T a ⟨t,rfl⟩)) ga⟩)
  have e : w ∈ aligned T a := by
    simpa only [mul_inv_cancel_right] using
      (aligned T a).mul_mem ga ((aligned T a).inv_mem hd'.2)
  exact ⟨w,⟨⟨hw,hn⟩,e⟩,d,hd'.1,rfl⟩

theorem ray_fixed {Y : Type} (T : TorusChart r H) (a : Weight r) (ha : a ≠ 0)
    (D : Subgroup (MatGroup n K)) (hc : ZClosed D) (hd : D ≤ H) (ht : T.t.range ≤ D)
    (f : MatGroup n K → Y) (hinv : ∀ x ∈ H, ∀ d ∈ D, f (x*d) = f x)
    (g : MatGroup n K) (hg : g ∈ H) (ga : g ∈ aligned T a) (gf : ∀ t, g⁻¹*T.t t*g ∈ D)
    (h : MatGroup n K) (hh : h ∈ H) (ha' : h ∈ aligned T a) (hf : ∀ t, h⁻¹*T.t t*h ∈ D) :
    f g = f 1 ∨ f h = f 1 ∨ f g = f h := by
  obtain ⟨w,hw,d,hd',rfl⟩ := ray_lift T a D hc hd ht g hg ga gf
  obtain ⟨v,hv,u,hu,rfl⟩ := ray_lift T a D hc hd ht h hh ha' hf
  rw [hinv _ hw.1.1 _ hd',hinv _ hv.1.1 _ hu]
  have h0 {x} (hx : x ∈ T.t.range) : f x = f 1 := by
    simpa using hinv 1 H.one_mem x (ht hx)
  by_cases hn : w ∈ T.t.range
  · exact Or.inl (h0 hn)
  rcases ray_cosets T a ha hw hn hv with hy|⟨t,rfl⟩
  · exact Or.inr (Or.inl (h0 hy))
  exact Or.inr (Or.inr (hinv w hw.1.1 _ (ht ⟨t,rfl⟩)).symm)

end
end FL
end


/- Matrix source: Flags.lean -/

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

abbrev PForm (K V I : Type) [Field K] [AddCommGroup V] [Module K V] :=
  AlternatingMap K (Dual K V) K I

abbrev FlagPairs (n : ℕ) := Σ j : Fin n, Fin j.val

abbrev FP (K : Type) [Field K] (n : ℕ) :=
  PForm K (Module.End K (Fin n → K)) (FlagPairs n)

variable {I : Type}

theorem pform_finite [Fintype I] : Module.Finite K (PForm K V I) := by
  classical
  let u : PForm K V I →ₗ[K] ((I → Dual K V) →ₘₗ[K] K) :=
    AlternatingMap.toMultilinearMapLM
  exact Module.Finite.of_injective u fun x y h =>
    AlternatingMap.ext fun t => DFunLike.congr_fun h t

theorem fp_finite (K : Type) [Field K] (n : ℕ) : Module.Finite K (FP K n) :=
  pform_finite

theorem pair_card (n : ℕ) : Fintype.card (FlagPairs n) = n*(n-1)/2 := by
  change Fintype.card (Σ j : Fin n, Fin j.val) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i),Finset.sum_range_id]

def wedgeAct (I : Type) : End K V →* End K (PForm K V I) where
  toFun x := {
    toFun := fun f => f.compLinearMap x.dualMap
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro x
    apply AlternatingMap.ext
    intro u
    rfl
  map_mul' x y := by
    apply LinearMap.ext
    intro f
    apply AlternatingMap.ext
    intro u
    rfl

def value (u : I → Dual K V) : Dual K (PForm K V I) where
  toFun p := p u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [DecidableEq I]

def contract (f : I → Dual K V) (i : I) : PForm K V I →ₗ[K] V where
  toFun p := (evalEquiv K V).symm (p.toMultilinearMap.toLinearMap f i)
  map_add' a b := by rw [← map_add];rfl
  map_smul' c a := by rw [RingHom.id_apply,← map_smul];rfl

theorem contract_val (p : PForm K V I) (f : I → Dual K V) (i : I) (l : Dual K V) :
    l (contract f i p) = p (Function.update f i l) := by
  have he := (evalEquiv K V).apply_symm_apply (p.toMultilinearMap.toLinearMap f i)
  exact DFunLike.congr_fun he l

theorem contract_wedge (p : PForm K V I) (X : End K V) (f : I → Dual K V) (i : I) :
    contract f i (wedgeAct I X p) = X (contract (fun j => X.dualMap (f j)) i p) := by
  apply (evalEquiv K V).injective
  apply LinearMap.ext
  intro l
  change l (contract f i _) = (X.dualMap l) (contract _ i p)
  rw [contract_val,contract_val]
  change p (fun j => X.dualMap (Function.update f i l j)) = _
  congr 1
  funext j
  by_cases hj : j = i
  · subst j; simp
  simp [Function.update_of_ne hj]

def imageSpace (p : PForm K V I) : Submodule K V :=
  Submodule.span K (Set.range fun j : (I → Dual K V) × I => contract j.1 j.2 p)

theorem in_image (p : PForm K V I) (f : I → Dual K V) (i : I) :
    contract f i p ∈ imageSpace p := Submodule.subset_span ⟨(f,i),rfl⟩

theorem image_lower [Fintype I] (p : PForm K V I) (hp : p ≠ 0) :
    Fintype.card I ≤ finrank K (imageSpace p) := by
  obtain ⟨f,hf⟩ : ∃ f, p f ≠ 0 := by
    by_contra! h
    exact hp (AlternatingMap.ext h)
  let x : I → imageSpace p := fun i => ⟨_,in_image p f i⟩
  let y : I → Dual K (imageSpace p) :=
    fun i => (p f)⁻¹ • ((f i).comp (imageSpace p).subtype)
  suffices hi : LinearIndependent K x from hi.fintype_card_le_finrank
  apply LinearIndependent.of_pairwise_dual_eq_zero_one x y
  · intro i j h
    change (p f)⁻¹ * f i (contract f j p) = 0
    rw [contract_val,AlternatingMap.map_update_self p f h.symm,mul_zero]
  · intro i
    change (p f)⁻¹ * f i (contract f i p) = 1
    rw [contract_val,Function.update_eq_self,inv_mul_cancel₀ hf]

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

variable {X J I : Type} (c : X → J → K)

theorem detect_regular (q : X → V) (L : I → Dual K V)
    (h : ∀ x : V, (∀ i, L i x = 0) → x = 0)
    (reg : ∀ i, RegOn c fun g => L i (q g)) (l : Dual K V) :
    RegOn c fun g => l (q g) := by
  let m : Dual K V →ₗ[K] (X → K) :=
    ⟨⟨fun z g => z (q g),fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let S := (regAlg c).toSubmodule.comap m
  have hs : S = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro l' hl
    obtain ⟨x,rfl⟩ := (evalEquiv K V).surjective l'
    have hx : x = 0 := h x (fun i => ((Submodule.mem_dualCoannihilator x (Φ:=S)).mp hl) _ (show L i ∈ S from
      (mem_regAlg _ _).mpr (reg i)))
    rw [hx,map_zero]
    exact Submodule.zero_mem _
  apply (mem_regAlg _ _).mp
  exact show l ∈ S from hs.symm ▸ Submodule.mem_top

theorem alternating_regular [Fintype I] (p : PForm K V I)
    (x : X → I → Dual K V) (hx : ∀ i v, RegOn c fun g => x g i v) :
    RegOn c fun g => p (x g) := by
  classical
  let b := Module.finBasis K (Dual K V)
  have e (g : X) : p (x g) =
      ∑ f : I → Fin (finrank K (Dual K V)),
        (∏ i, b.coord (f i) (x g i)) * p (fun i => b (f i)) := by
    have hm : x g = fun i => ∑ j, b.coord j (x g i) • b j :=
      funext fun i => (b.sum_repr _).symm
    conv => lhs; rw [hm]
    change p.toMultilinearMap (fun i => ∑ j, _) = _
    rw [MultilinearMap.map_sum p.toMultilinearMap
      (fun i j => b.coord j (x g i) • b j)]
    refine Finset.sum_congr rfl fun f _ => ?_
    exact p.map_smul_univ (fun i => b.coord (f i) (x g i)) (fun i => b (f i))
  let R := regAlg c
  rw [funext e]
  apply (mem_regAlg _ _).mp
  have hprod (f : I → Fin (finrank K (Dual K V))) :
      (∏ i, (fun g => b.coord (f i) (x g i))) ∈ R := by
    apply R.prod_mem
    intro i _
    obtain ⟨v,hv⟩ := (evalEquiv K V).surjective (b.coord (f i))
    rw [← hv]
    exact (mem_regAlg _ _).mpr (hx i v)
  have H : (∑ f : I → Fin (finrank K (Dual K V)),
        (∏ i, (fun g => b.coord (f i) (x g i))) * (fun _ : X => p (fun i => b (f i)))) ∈ R :=
    R.sum_mem fun f _ => R.mul_mem (hprod f) (R.algebraMap_mem _)
  simpa only [Finset.sum_apply,Finset.prod_apply,Pi.mul_apply] using
    (show (fun g => (∑ f : I → Fin (finrank K (Dual K V)),
      (∏ i, (fun g => b.coord (f i) (x g i))) * (fun _ : X => p (fun i => b (f i)))) g) ∈ R from H)

variable {G : Type} [Group G] (q : G → J → K) (ρ : G →* End K V)

theorem wedge_regular (I : Type) [Fintype I] (h : Regular q ρ) :
    Regular q ((wedgeAct I).comp ρ) := by
  let _ : Module.Finite K (PForm K V I) := pform_finite
  have zero (f : PForm K V I) (hf : ∀ u, value u f = 0) : f = 0 :=
    AlternatingMap.ext hf
  intro p l
  constructor
  · refine detect_regular q (fun g => wedgeAct I (ρ g) p) value zero (fun u => ?_) l
    exact alternating_regular q p (fun g i => (ρ g).dualMap (u i)) fun i v => (h v (u i)).1
  · refine detect_regular q (fun g => wedgeAct I (ρ g⁻¹) p) value zero (fun u => ?_) l
    exact alternating_regular q p (fun g i => (ρ g⁻¹).dualMap (u i)) fun i v => (h v (u i)).2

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

namespace Nil
variable (L : Submodule K (End K V))

def flag : ℕ → Submodule K V
  | 0 => ⊥
  | i+1 => ⨅ a : L, (flag i).comap a.val

omit [Module.Finite K V] in
theorem mem {i : ℕ} {x : V} :
    x ∈ flag L (i+1) ↔ ∀ a ∈ L, a x ∈ flag L i := by
  simp only [flag,Submodule.mem_iInf,Submodule.mem_comap,Subtype.forall]

omit [Module.Finite K V] in
theorem mono : Monotone (flag L) := by
  apply monotone_nat_of_le_succ
  intro i
  induction i with
  | zero => exact bot_le
  | succ i ih =>
    intro x hx
    exact (mem L).mpr fun a ha => ih ((mem L).mp hx a ha)

omit [Module.Finite K V] in
theorem persist {i : ℕ} (h : flag L i = flag L (i+1)) :
    ∀ j, i ≤ j → flag L i = flag L j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    refine h.trans ?_
    conv => rhs;rw [flag,← ih]
    rfl

abbrev common := flag L 1

omit [Module.Finite K V] in
theorem kills (u : L) : common L ≤ LinearMap.ker u.val := by
  intro x hx
  exact (mem L).mp hx u.val u.property

def reduce : L →ₗ[K] End K (V ⧸ common L) where
  toFun u := (common L).mapQ (common L) u.val (fun {x} hx => by
    rw [Submodule.mem_comap,LinearMap.mem_ker.mp (kills L u hx)]
    exact Submodule.zero_mem _)
  map_add' u w := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := (common L).mkQ_surjective y
    change (common L).mkQ (u.val x + w.val x) = (common L).mkQ (u.val x) + (common L).mkQ (w.val x)
    exact map_add _ _ _
  map_smul' a u := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := (common L).mkQ_surjective y
    exact map_smul (common L).mkQ a (u.val x)

omit [Module.Finite K V] in
theorem reduce_apply (u : L) (v : V) :
    reduce L u ((common L).mkQ v) = (common L).mkQ (u.val v) := rfl

omit [Module.Finite K V] in
theorem kernel_val (u : LinearMap.ker (reduce L)) (x : V) : u.val.val x ∈ common L := by
  apply (Submodule.ker_mkQ (common L)).le
  rw [LinearMap.mem_ker,← reduce_apply,
      LinearMap.mem_ker.mp u.property,LinearMap.zero_apply]

def lower : LinearMap.ker (reduce L) →ₗ[K] ((V ⧸ common L) →ₗ[K] common L) where
  toFun u := (common L).liftQ (u.val.val.codRestrict (common L) (kernel_val L u)) (by
    intro x hx
    exact Subtype.ext (LinearMap.mem_ker.mp (kills L u.val hx)))
  map_add' u w := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := (common L).mkQ_surjective y
    rfl
  map_smul' a u := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := (common L).mkQ_surjective y
    rfl

omit [Module.Finite K V] in
theorem lower_inj : Function.Injective (lower L) := by
  intro u w he
  apply Subtype.ext
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact congrArg Subtype.val (LinearMap.congr_fun he ((common L).mkQ x))

theorem rank_ker : finrank K (LinearMap.ker (reduce L)) ≤
    finrank K (V ⧸ common L) * finrank K (common L) := by
  rw [← Module.finrank_linearMap K K]
  exact LinearMap.finrank_le_finrank_of_injective (lower_inj L)

omit [Module.Finite K V] in
theorem descend_mem (k : ℕ) (x : V) (hx : x ∈ flag L (k+1)) :
    (common L).mkQ x ∈ flag (LinearMap.range (reduce L)) k := by
  induction k generalizing x with
  | zero =>
    change (common L).mkQ x ∈ (⊥ : Submodule K _)
    rw [Submodule.mem_bot,← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact hx
  | succ k ih =>
    apply (mem _).mpr
    rintro _ ⟨u,rfl⟩
    exact ih _ ((mem L).mp hx u.val u.property)

omit [Module.Finite K V] in
theorem descend_top (k : ℕ) (ht : flag L (k+1) = ⊤) :
    flag (LinearMap.range (reduce L)) k = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := (common L).mkQ_surjective y
  exact descend_mem L k x (by rw [ht];trivial)

end Nil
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

namespace Nil

theorem combine_rank {u v d a b c : ℕ} (e : u+v=d)
    (h : b+c=a) (hb : 2*b+u ≤ u*u) (hc : c ≤ u*v) :
    2*a+d ≤ d*d ∧ (d*d ≤ 2*a+d → v ≤ 1 ∧ u*u ≤ 2*b+u) := by
  subst d a
  have hv : v ≤ v*v := by nlinarith
  refine ⟨by nlinarith,fun h' => ⟨?_,?_⟩⟩
  · by_contra! bad
    have : v < v*v := by nlinarith
    nlinarith
  · nlinarith

theorem nil_bound (k : ℕ) :
    ∀ {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
      (L : Submodule K (End K V)), flag L k = ⊤ →
      2*finrank K L + finrank K V ≤ finrank K V*finrank K V ∧
      (finrank K V*finrank K V ≤ 2*finrank K L + finrank K V → finrank K V ≤ k) := by
  induction k with
  | zero =>
    intro V _ _ _ L h
    have hd : finrank K V = 0 := by
      have e : (⊥ : Submodule K V) = ⊤ := h
      simpa using (congrArg (fun s : Submodule K V => finrank K s) e).symm
    have hL := L.finrank_le
    change finrank K L ≤ finrank K (V →ₗ[K] V) at hL
    rw [Module.finrank_linearMap,hd] at hL
    simp [hd,show finrank K L = 0 by omega]
  | succ k ih =>
    intro V _ _ _ L h
    have hq := ih _ (descend_top L k h)
    have e := combine_rank (common L).finrank_quotient_add_finrank
      (reduce L).finrank_range_add_finrank_ker hq.1 (rank_ker L)
    refine ⟨e.1,fun ha => ?_⟩
    have hv := (e.2 ha).1
    have hu := hq.2 (e.2 ha).2
    have hx := (common L).finrank_quotient_add_finrank
    omega

theorem full_rank (L : Submodule K (End K V))
    (h : flag L (finrank K V) = ⊤)
    (hr : finrank K V*finrank K V ≤ 2*finrank K L + finrank K V) :
    ∀ i ≤ finrank K V, finrank K (flag L i) = i := by
  have hs (i : ℕ) (hi : i < finrank K V) :
      finrank K (flag L i) < finrank K (flag L (i+1)) := by
    apply Submodule.finrank_lt_finrank_of_lt
    apply lt_of_le_of_ne (mono L (Nat.le_succ _))
    intro he
    have e := (persist L he _ hi.le).trans h
    exact (not_le_of_gt hi) ((nil_bound (K:=K) i L e).2 hr)
  have ge (i j : ℕ) (hij : i ≤ j) (hj : j ≤ finrank K V) :
      finrank K (flag L i) + j ≤ finrank K (flag L j) + i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      have h₁ := ih (by omega)
      have h₂ := hs j hj
      omega
  intro i hi
  have h₁ := ge 0 i (Nat.zero_le _) hi
  have h₂ := ge i (finrank K V) hi le_rfl
  rw [h,finrank_top] at h₂
  omega

end Nil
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

variable {G J : Type} [Group G] (ρ : G →* End K V)

def adjointAction : G →* End K (End K V) where
  toFun g := {
    toFun := fun A => ρ g * A * ρ g⁻¹
    map_add' := by intro X Y; rw [mul_add,add_mul]
    map_smul' := by intro a X; rw [RingHom.id_apply,mul_smul_comm,smul_mul_assoc] }
  map_one' := by
    apply LinearMap.ext
    intro X
    change ρ 1 * X * ρ (1:G)⁻¹ = X
    rw [map_one,inv_one,map_one,one_mul,mul_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro X
    change ρ (g*h) * X * ρ ((g*h)⁻¹) = ρ g * (ρ h * X * ρ h⁻¹) * ρ g⁻¹
    rw [map_mul,mul_inv_rev,map_mul]
    simp only [mul_assoc]

omit [Module.Finite K V] in
theorem adjoint_apply (g : G) (X : End K V) (v : V) :
    adjointAction ρ g X v = ρ g (X (ρ g⁻¹ v)) := rfl

def matrixProbe (u : V × Dual K V) : Dual K (End K V) where
  toFun f := u.2 (f u.1)
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _

theorem adjoint_reg (q : G → J → K) (h : Regular q ρ) : Regular q (adjointAction ρ) := by
  let b := Module.finBasis K V
  let R := regAlg q
  have basic (u w : G → End K V)
      (hu : ∀ v l, RegOn q fun g => (l : Dual K V) (u g v))
      (hw : ∀ v l, RegOn q fun g => (l : Dual K V) (w g v))
      (X : End K V) (v : V) (l : Dual K V) :
      RegOn q (fun g => l (u g (X (w g v)))) := by
    have e (g : G) : l (u g (X (w g v))) =
        ∑ i, b.coord i (w g v) * l (u g (X (b i))) := by
      conv => lhs;rw [← b.sum_repr (w g v)]
      simp only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply]
    rw [funext e]
    apply (mem_regAlg _ _).mp
    have hh : (∑ i, (fun g => b.coord i (w g v)) * (fun g => l (u g (X (b i))))) ∈ R :=
      R.sum_mem fun i _ => R.mul_mem ((mem_regAlg _ _).mpr (hw v (b.coord i)))
        ((mem_regAlg _ _).mpr (hu (X (b i)) l))
    rw [show (fun g => ∑ i, b.coord i (w g v) * l (u g (X (b i)))) =
        ∑ i, (fun g => b.coord i (w g v)) * (fun g => l (u g (X (b i)))) by
          funext g;rw [Finset.sum_apply];rfl]
    exact hh
  have zero (A : End K V) (hh : ∀ t, matrixProbe t A = 0) : A = 0 := by
    apply LinearMap.ext
    intro x
    apply (evalEquiv K V).injective
    rw [LinearMap.zero_apply,map_zero]
    exact LinearMap.ext fun l => hh (x,l)
  intro X l
  constructor
  · apply detect_regular q (fun g => adjointAction ρ g X) matrixProbe zero _ l
    rintro ⟨x,j⟩
    exact basic ρ (fun g => ρ g⁻¹) (fun v t => (h v t).1) (fun v t => (h v t).2) X x j
  · apply detect_regular q (fun g => adjointAction ρ g⁻¹ X) matrixProbe zero _ l
    rintro ⟨x,j⟩
    change RegOn q (fun g => j (ρ g⁻¹ (X (ρ g⁻¹⁻¹ x))))
    simp only [inv_inv]
    exact basic (fun g => ρ g⁻¹) ρ (fun v t => (h v t).2) (fun v t => (h v t).1) X x j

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

variable {I : Type} [DecidableEq I]

abbrev kernelFlag (p : PForm K (End K V) I) := Nil.flag (imageSpace p)
abbrev flags (K V I : Type) [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [DecidableEq I] :=
  {p : PForm K (End K V) I | kernelFlag p (finrank K V) = ⊤}

theorem kernel_succ (p : PForm K (End K V) I) {i : ℕ} {x : V} :
    x ∈ kernelFlag p (i+1) ↔
    ∀ (f : I → Dual K (End K V)) (j : I), contract f j p x ∈ kernelFlag p i := by
  rw [kernelFlag,Nil.mem]
  constructor
  · exact fun h f j => h _ (in_image p f j)
  intro h X hX
  unfold imageSpace at hX
  induction hX using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨f,j⟩,rfl⟩ := ha
    exact h f j
  | zero => exact Submodule.zero_mem _
  | add u v _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul a v _ h' => exact Submodule.smul_mem _ a h'

theorem kernel_scale (p : PForm K (End K V) I) (a : K) (i : ℕ) :
    kernelFlag p i ≤ kernelFlag (a • p) i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    intro x hx
    rw [kernel_succ] at hx ⊢
    intro f j
    rw [map_smul,LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (ih (hx f j))

def vc (K : Type) [Field K] {Y : Type} [AddCommGroup Y] [Module K Y] :
    Y → (Y →ₗ[K] K) → K := fun p l => l p

theorem contract_regular {q : PForm K (End K V) I → V}
    (hq : ∀ l : Dual K V, RegOn (vc K) fun p => l (q p))
    (f : I → Dual K (End K V)) (j : I) (l : Dual K V) :
    RegOn (vc K) fun p => l (contract f j p (q p)) := by
  let T := PForm K (End K V) I
  let b := Module.finBasis K V
  let R := regAlg (vc K (Y := T))
  let L (i) := (matrixProbe (b i,l)).comp (contract f j)
  have hr (i) : (fun p => L i p) ∈ R := (regGen (vc K) (L i)).property
  have e : (fun p => l (contract f j p (q p))) =
      ∑ i, (fun p => b.coord i (q p)) * (fun p => L i p) := by
    funext p
    conv => lhs;rw [← b.sum_repr (q p)]
    simp only [Finset.sum_apply,Pi.mul_apply,map_sum,map_smul,smul_eq_mul,Basis.coord_apply]
    rfl
  rw [e]
  exact (mem_regAlg _ _).mp (R.sum_mem fun i _ =>
    R.mul_mem ((mem_regAlg _ _).mpr (hq (b.coord i))) (hr i))

theorem kernel_specialize (s : Set (PForm K (End K V) I)) (p : PForm K (End K V) I)
    (hp : ∀ r : MvPolynomial (Dual K (PForm K (End K V) I)) K,
      (∀ w ∈ s, MvPolynomial.eval (vc K w) r = 0) → MvPolynomial.eval (vc K p) r = 0)
    (i : ℕ) (q : PForm K (End K V) I → V)
    (hq : ∀ l : Dual K V, RegOn (vc K) fun w => l (q w))
    (hm : ∀ w ∈ s, q w ∈ kernelFlag w i) :
    q p ∈ kernelFlag p i := by
  induction i generalizing q with
  | zero =>
    change q p = 0
    apply (evalEquiv K V).injective
    rw [map_zero]
    apply LinearMap.ext
    intro l
    obtain ⟨r,hr⟩ := hq l
    change l (q p) = 0
    change ∀ x, l (q x) = MvPolynomial.eval (vc K x) r at hr
    rw [hr]
    refine hp r fun w hw => ?_
    rw [← hr,show q w = 0 from hm w hw,map_zero]
  | succ i ih =>
    rw [kernel_succ]
    intro f j
    exact ih _ (contract_regular hq f j) (fun w hw => (kernel_succ w).mp (hm w hw) f j)

theorem closed_flags (K V I : Type) [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [DecidableEq I] : ClosedCone K (flags K V I) := by
  constructor
  · intro a p hp
    exact top_unique ((show ⊤ ≤ kernelFlag p (finrank K V) from le_of_eq (Eq.symm hp)).trans
      (kernel_scale p a _))
  intro p hp
  apply top_unique
  intro x _
  exact kernel_specialize (flags K V I) p hp _ (fun _ => x)
    (fun l => ⟨MvPolynomial.C (l x),fun _ => MvPolynomial.eval_C _ |>.symm⟩)
    (fun w hw => (show ⊤ ≤ kernelFlag w (finrank K V) from le_of_eq (Eq.symm hw)) (Submodule.mem_top (x:=x)))

variable {G : Type} [Group G] (ρ : G →* End K V)
def flagAction (I : Type) : G →* End K (PForm K (End K V) I) :=
  (wedgeAct I).comp (adjointAction ρ)

theorem kernel_action (g : G) (p : PForm K (End K V) I) (i : ℕ) :
    ∀ x ∈ kernelFlag p i, ρ g x ∈ kernelFlag (flagAction ρ I g p) i := by
  induction i with
  | zero =>
    intro x hx
    change x = 0 at hx
    change ρ g x = 0
    rw [hx,map_zero]
  | succ i ih =>
    intro x hx
    rw [kernel_succ] at hx ⊢
    intro f j
    rw [flagAction,MonoidHom.comp_apply,contract_wedge,adjoint_apply,
      ← mul_apply_eq_comp (ρ g⁻¹),← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
    exact ih _ (hx _ _)

theorem stable_flags (g : G) (p : PForm K (End K V) I) (hp : p ∈ flags K V I) :
    flagAction ρ I g p ∈ flags K V I := by
  apply top_unique
  intro x _
  have h : ρ g⁻¹ x ∈ kernelFlag p (finrank K V) := by
    rw [show kernelFlag p _ = ⊤ from hp]
    trivial
  simpa only [←mul_apply_eq_comp,←map_mul,mul_inv_cancel,map_one,one_apply_eq_self] using
    kernel_action ρ g p _ _ h

theorem stable_line (g : G) (p : PForm K (End K V) I) (hp : p ≠ 0)
    (h : ∃ c : K, flagAction ρ I g p = c • p) :
    ∀ i, ∀ x ∈ kernelFlag p i, ρ g x ∈ kernelFlag p i := by
  obtain ⟨c,he⟩ := h
  have hn : c ≠ 0 := by
    intro hc
    apply hp
    rw [hc,zero_smul] at he
    simpa only [←mul_apply_eq_comp,←map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] using
      congrArg (flagAction ρ I g⁻¹) he
  intro i x hx
  have hm := kernel_scale _ c⁻¹ i (kernel_action ρ g p i x hx)
  rwa [he,inv_smul_smul₀ hn] at hm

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

section
variable {n : ℕ}

theorem flag_scale (F : ℕ → Submodule K V) (hm : Monotone F)
    (hd : ∀ i ≤ n, finrank K (F i) = i)
    (S : End K V) (hS : ∀ i, ∀ x ∈ F i, S x ∈ F i)
    (i : ℕ) (hi : i < n) (x : V) (hx : x ∈ F (i+1)) :
    ∃ a : K, S x - a • x ∈ F i := by
  by_cases h : x ∈ F i
  · exact ⟨0,by simpa using hS i x h⟩
  have hle : F i ⊔ (K ∙ x) ≤ F (i+1) :=
    sup_le (hm (Nat.le_succ i)) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  have hlt : F i < F i ⊔ (K ∙ x) := by
    refine lt_of_le_not_ge le_sup_left fun e => h ?_
    exact e (show x ∈ F i ⊔ (K ∙ x) from Submodule.mem_sup_right
      (Submodule.subset_span (Set.mem_singleton x)))
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  rw [hd i hi.le] at hdim
  have eq := Submodule.eq_of_le_of_finrank_eq hle
    (le_antisymm (Submodule.finrank_mono hle) ((hd _ hi).le.trans hdim))
  obtain ⟨u,hu,w,hw,e⟩ := Submodule.mem_sup.mp (show S x ∈ F i ⊔ (K ∙ x) by
    rw [eq];exact hS _ x hx)
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨a,by rw [← e,add_sub_cancel_right];exact hu⟩

variable {G : Type} [Group G] (ρ : G →* End K V)
    (F : ℕ → Submodule K V) (hm : Monotone F)
    (hd : ∀ i ≤ n, finrank K (F i) = i)
    (hs : ∀ g : G, ∀ i, ∀ x ∈ F i, ρ g x ∈ F i)

include hm hd hs

theorem flag_first (g h : G) (i : ℕ) (hi : i < n) (x : V) (hx : x ∈ F (i+1)) :
    ρ g (ρ h x) - ρ h (ρ g x) ∈ F i := by
  obtain ⟨a,ha⟩ := flag_scale F hm hd (ρ g) (hs g) i hi x hx
  obtain ⟨b,hb⟩ := flag_scale F hm hd (ρ h) (hs h) i hi x hx
  have hg := hs g i _ hb
  have hh := hs h i _ ha
  rw [map_sub,map_smul] at hg hh
  have e := (F i).sub_mem ((F i).add_mem hg ((F i).smul_mem b ha))
    ((F i).add_mem hh ((F i).smul_mem a hb))
  simpa only [smul_sub,smul_smul,mul_comm b a,sub_add_sub_cancel,sub_sub_sub_cancel_right] using e

theorem flag_derived (t : ℕ) (g : G) (hg : g ∈ Subgroup.derivedSeries G t) :
    ∀ i, i+t ≤ n → ∀ x ∈ F (i+t), ρ g x - x ∈ F i := by
  induction t generalizing g with
  | zero =>
    intro i _ x hx
    exact (F i).sub_mem (hs g i x hx) hx
  | succ t ih =>
    let D := Subgroup.derivedSeries G t
    change g ∈ Subgroup.closure {z | ∃ a ∈ D, ∃ b ∈ D, ⁅a,b⁆ = z} at hg
    induction hg using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨a,ha,b,hb,rfl⟩ := hz
      intro i hi x hx
      let y := ρ ((b*a)⁻¹) x
      have hy := hs (b*a)⁻¹ _ x hx
      have eq₁ : ρ ⁅a,b⁆ x = ρ a (ρ b y) := by
        dsimp only [y]
        rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul]
        simp only [commutatorElement_def,mul_inv_rev,mul_assoc]
      have eq₂ : ρ b (ρ a y) = x := by
        dsimp only [y]
        rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,
            mul_inv_cancel,map_one,one_apply_eq_self]
      rw [eq₁,← eq₂]
      by_cases ht : t = 0
      · subst t
        exact flag_first ρ F hm hd hs a b i hi y hy
      have h1 : ρ a y - y ∈ F (i+t) := by
        apply hm (show i+1 ≤ i+t by omega)
        exact ih a ha _ (by omega) y (by rw [show i+1+t=i+t.succ by omega];exact hy)
      have h2 : ρ b y - y ∈ F (i+t) := by
        apply hm (show i+1 ≤ i+t by omega)
        exact ih b hb _ (by omega) y (by rw [show i+1+t=i+t.succ by omega];exact hy)
      have he := (F i).sub_mem (ih a ha i (by omega) _ h2) (ih b hb i (by omega) _ h1)
      rw [map_sub,map_sub] at he
      convert he using 1
      abel
    | one => intro i _ x _; simp
    | mul a b _ _ pa pb =>
      intro i hi x hx
      rw [map_mul,mul_apply_eq_comp]
      simpa using (F i).add_mem (pa i hi _ (hs b _ _ hx)) (pb i hi _ hx)
    | inv a _ pa =>
      intro i hi x hx
      have h := pa i hi _ (hs a⁻¹ _ _ hx)
      rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self] at h
      simpa using (F i).neg_mem h
end

theorem flag_solvable {n : ℕ} (L : Subgroup (MatGroup n K))
    (F : ℕ → Submodule K (Fin n → K)) (hm : Monotone F)
    (hd : ∀ i ≤ n, Module.finrank K (F i) = i)
    (hs : ∀ g ∈ L, ∀ i, ∀ x ∈ F i, Matrix.toLin' g.val x ∈ F i) :
    Group.IsSolvable L := by
  let ρ : L →* End K (Fin n → K) :=
    (Matrix.toLinAlgEquiv'.toMonoidHom.comp (Units.coeHom _)).comp L.subtype
  have hs' : ∀ g : L, ∀ i, ∀ x ∈ F i, ρ g x ∈ F i :=
    fun g => hs g.val g.property
  have h0 : F 0 = ⊥ := Submodule.finrank_eq_zero.mp (hd _ (Nat.zero_le _))
  have hn : F n = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hd n le_rfl,finrank_pi,Fintype.card_fin])
  refine ⟨n,eq_bot_iff.mpr ?_⟩
  intro g hg
  have he : ρ g = ρ 1 := by
    apply LinearMap.ext
    intro x
    have h := flag_derived ρ F hm hd hs' n g hg 0 (by omega) x (by rw [zero_add,hn];trivial)
    rw [h0,Submodule.mem_bot,sub_eq_zero] at h
    rw [map_one,one_apply_eq_self,h]
  exact Subtype.ext (Units.ext (Matrix.toLin'.injective he))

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

namespace Seed

variable {n : ℕ} (K : Type) [Field K]

abbrev singleOp (u : FlagPairs n) : Module.End K (Fin n → K) :=
  (LinearMap.proj u.1).smulRight (Pi.single (⟨u.2.val,u.2.isLt.trans u.1.isLt⟩ : Fin n) (1 : K))

def cell (i j : Fin n) : Dual K (Module.End K (Fin n → K)) :=
  matrixProbe (Pi.single j (1:K),LinearMap.proj i)

theorem on_cell (i j : Fin n) (u : FlagPairs n) :
    cell K i j (singleOp K u) = (if u.1 = j then 1 else 0) *
      (if i.val = u.2.val then 1 else 0) := by
  change (Pi.single j (1:K) : Fin n → K) u.1 * (Pi.single (⟨u.2.val,u.2.isLt.trans u.1.isLt⟩:Fin n)
    (1:K) : Fin n → K) i = _
  simp [Pi.single_apply,Fin.ext_iff]

def probe (n : ℕ) :
    Dual K (Module.End K (Fin n → K)) →ₗ[K] (FlagPairs n → K) where
  toFun f i := f (singleOp K i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def seed (n : ℕ) : FP K n := Matrix.detRowAlternating.compLinearMap (probe K n)

theorem seed_ne (n : ℕ) : seed K n ≠ 0 := by
  let f := fun u : FlagPairs n => cell K (⟨u.2.val,u.2.isLt.trans u.1.isLt⟩ : Fin n) u.1
  have h : Matrix.of (fun i => probe K n (f i)) = (1 : Matrix (FlagPairs n) (FlagPairs n) K) := by
    apply Matrix.ext
    rintro ⟨a,i⟩ ⟨b,j⟩
    rw [Matrix.of_apply,Matrix.one_apply]
    change cell K (⟨i.val,i.isLt.trans a.isLt⟩ : Fin n) a (singleOp K ⟨b,j⟩) = _
    rw [on_cell]
    by_cases hab : a = b
    · subst b
      simp [Fin.ext_iff]
    simp [hab,Ne.symm hab]
  have he : seed K n f = 1 :=
    show Matrix.det (Matrix.of (fun i => probe K n (f i))) = 1 by rw [h,Matrix.det_one]
  intro e
  simp [e] at he

theorem seed_low (f : FlagPairs n → Dual K (Module.End K (Fin n → K))) (j : FlagPairs n)
    (i l : Fin n) (hil : l.val ≤ i.val) :
    contract f j (seed K n) (Pi.single l (1:K)) i = 0 := by
  change cell K i l (contract f j (seed K n)) = 0
  rw [contract_val,seed,AlternatingMap.compLinearMap_apply]
  apply Matrix.detRowAlternating.map_coord_zero j
  rw [Function.update_self]
  funext u
  change cell K i l (singleOp K u) = 0
  rw [on_cell]
  by_cases hu : u.1 = l
  · have hj : i.val ≠ u.2.val := ne_of_gt ((u.2.isLt.trans_eq (congrArg Fin.val hu)).trans_le hil)
    simp [hj]
  simp [hu]

theorem seed_filter (k : ℕ) (x : Fin n → K) (hx : ∀ i, k ≤ i.val → x i = 0) :
    x ∈ kernelFlag (seed K n) k := by
  induction k generalizing x with
  | zero => exact show x = 0 from funext (fun i => hx _ (Nat.zero_le _))
  | succ k ih =>
    rw [kernel_succ]
    intro f j
    apply ih
    intro i hi
    have ex : x = ∑ v, x v • Pi.single v (1:K) := by
      funext t
      simp [Pi.single_apply]
    conv => lhs;rw [ex,map_sum,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro v _
    rw [map_smul,Pi.smul_apply]
    by_cases hv : k+1 ≤ v.val
    · rw [hx _ hv,zero_smul]
    rw [seed_low K f j i v (by omega),smul_zero]

theorem seed_good (n : ℕ) : seed K n ∈ flags K (Fin n → K) (FlagPairs n) := by
  show kernelFlag (seed K n) (finrank K (Fin n → K)) = ⊤
  rw [finrank_pi,Fintype.card_fin]
  apply top_unique
  intro x _
  exact seed_filter K _ _ (fun i hi => False.elim ((not_le_of_gt i.isLt) hi))

end Seed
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

theorem flag_numbers (n : ℕ) : n*n = 2* Fintype.card (FlagPairs n) + n := by
  rw [pair_card,← Finset.sum_range_id, mul_comm 2, Finset.sum_range_id_mul_two]
  cases n
  · simp
  rename_i n
  simp only [Nat.add_sub_cancel]
  ring

theorem flag_model {n : ℕ} (G : Subgroup (MatGroup n K)) :
    ∃ (ρ : G →* End K (FP K n)) (C : Set (FP K n)),
      Regular (ST.coords G) ρ ∧ ClosedCone K C ∧
      (∃ v ∈ C, v ≠ 0) ∧ (∀ g : G, ∀ v ∈ C, ρ g v ∈ C) ∧
      ∀ v ∈ C, v ≠ 0 → ∃ flag : ℕ → Submodule K (Fin n → K),
        Monotone flag ∧ (∀ i ≤ n, finrank K (flag i) = i) ∧
        ∀ g : G, (∃ c : K, ρ g v = c • v) → ∀ i, ∀ x ∈ flag i,
          Matrix.toLin' g.val.val x ∈ flag i := by
  let A := standard G
  refine ⟨flagAction A (FlagPairs n), flags K (Fin n → K) (FlagPairs n),
    wedge_regular _ _ _ (adjoint_reg A _ (standard_regular G)),closed_flags _ _ _,
    ⟨_,Seed.seed_good K n,Seed.seed_ne K n⟩,stable_flags A,?_⟩
  intro v hv hn
  refine ⟨kernelFlag v,Nil.mono _,?_,fun g h => stable_line A g v hn h⟩
  have he : finrank K (Fin n → K) = n := by rw [finrank_pi,Fintype.card_fin]
  have hr : finrank K (Fin n → K) * finrank K (Fin n → K) ≤
       2*finrank K (imageSpace v)+finrank K (Fin n → K) := by
    rw [he,flag_numbers]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (image_lower v hn)) _
  have h := Nil.full_rank (imageSpace v) hv hr
  rw [he] at h
  exact h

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

namespace Invis
variable {n : ℕ} {G D : Subgroup (MatGroup n K)}

def lin : MatGroup n K →* End K (Fin n → K) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp (Units.coeHom _)

variable (F : ℕ → Submodule K (Fin n → K)) (hm : Monotone F)
  (hd : ∀ i ≤ n, finrank K (F i) = i)

def falls (x : MatGroup n K) : Prop :=
  ∀ i, i<n → ∀ v ∈ F (i+1), lin x v - v ∈ F i

include hm hd in
theorem falls_inv {x : MatGroup n K} (hx : falls F x) : falls F x⁻¹ := by
  have h0 : F 0 = ⊥ := Submodule.finrank_eq_zero.mp (hd _ (Nat.zero_le _))
  have stable (i : ℕ) (hi : i ≤ n) : ∀ v ∈ F i, lin x⁻¹ v ∈ F i := by
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      intro v hv
      have e := ih (Nat.le_of_succ_le hi) (lin x v - v) (hx i hi v hv)
      rw [map_sub,←mul_apply_eq_comp,←map_mul,inv_mul_cancel,map_one,one_apply_eq_self] at e
      simpa using (F (i+1)).sub_mem hv ((hm (Nat.le_succ _)) e)
  intro i hi v hv
  have h := stable i hi.le _ (hx i hi v hv)
  rwa [map_sub,←mul_apply_eq_comp,←map_mul,inv_mul_cancel,map_one,one_apply_eq_self,
       ← neg_sub (lin x⁻¹ v),Submodule.neg_mem_iff] at h

include hm in
theorem falls_mul {x y : MatGroup n K} (hx : falls F x) (hy : falls F y) :
    falls F (x*y) := by
  intro i hi v hv
  have hy' := hy i hi v hv
  have h : lin y v ∈ F (i+1) := by
    simpa using (F (i+1)).add_mem ((hm (Nat.le_succ i)) hy') hv
  rw [map_mul,mul_apply_eq_comp]
  simpa using (F i).add_mem (hx i hi _ h) hy'

include hd in
theorem falls_nil {x : MatGroup n K} (hx : falls F x) : IsNilpotent (x.val - 1) := by
  have h0 : F 0 = ⊥ := Submodule.finrank_eq_zero.mp (hd _ (Nat.zero_le _))
  have hn : F n = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hd n le_rfl,finrank_pi,Fintype.card_fin])
  have hz (i : ℕ) (hi : i ≤ n) (v : Fin n → K) (hv : v ∈ F i) :
      ((lin x - 1)^i) v = 0 := by
    induction i generalizing v with
    | zero =>
      rw [h0,Submodule.mem_bot] at hv
      simp [hv]
    | succ i ih =>
      rw [pow_succ,mul_apply_eq_comp,LinearMap.sub_apply,one_apply_eq_self]
      exact ih (Nat.le_of_succ_le hi) _ (hx i hi v hv)
  refine ⟨n,Matrix.toLinAlgEquiv'.injective ?_⟩
  rw [map_pow,map_sub,map_one,map_zero]
  exact LinearMap.ext fun v => hz n le_rfl v (by rw [hn];trivial)

theorem conjugate_nil (g x : MatGroup n K) (h : IsNilpotent (x.val-1)) :
    IsNilpotent ((g*x*g⁻¹).val-1) := by
  have eq : (g*x*g⁻¹).val-1 = g.val * (x.val-1) * (g⁻¹).val := by
    rw [Units.val_mul,Units.val_mul,mul_sub,mul_one,sub_mul,show g.val * (g⁻¹).val = 1 from g.val_inv]
  have he (m : ℕ) : ((g*x*g⁻¹).val - 1)^m = g.val * (x.val-1)^m * (g⁻¹).val := by
    induction m with
    | zero => rw [pow_zero,pow_zero,mul_one,show g.val * (g⁻¹).val = 1 from g.val_inv]
    | succ m ih =>
      rw [pow_succ,ih,eq,pow_succ]
      simp only [mul_assoc]
      rw [← mul_assoc (g⁻¹).val g.val,show (g⁻¹).val * g.val = 1 from g.inv_val,one_mul]
  obtain ⟨m,hm⟩ := h
  exact ⟨m,by rw [he,hm,mul_zero,zero_mul]⟩

include hm hd in
theorem nil_falls {x : MatGroup n K} (h : IsNilpotent (x.val - 1))
    (hs : ∀ i, ∀ v ∈ F i, lin x v ∈ F i) : falls F x := by
  intro i hi v hv
  let R := lin x - 1
  have hR (j) (u) (hu : u ∈ F j) : R u ∈ F j := (F j).sub_mem (hs j _ hu) hu
  obtain ⟨a,ha⟩ := flag_scale F hm hd R hR i hi v hv
  by_cases h0 : a = 0
  · simpa [h0,R] using ha
  have aux (m : ℕ) : (R^m) v - (a^m) • v ∈ F i := by
    induction m with
    | zero => simp
    | succ m ih =>
      have e := hR i _ ih
      rw [map_sub,map_smul] at e
      have h' := (F i).add_mem e ((F i).smul_mem (a^m) ha)
      rw [smul_sub,smul_smul,sub_add_sub_cancel] at h'
      rw [pow_succ' R,mul_apply_eq_comp,pow_succ a]
      exact h'
  have hnil : IsNilpotent R := by
    have h' := h.map (Matrix.toLinAlgEquiv' (R:=K) (n:=Fin n))
    rw [map_sub,map_one] at h'
    exact h'
  obtain ⟨m,hm⟩ := hnil
  have h' := aux m
  rw [hm,LinearMap.zero_apply,zero_sub,Submodule.neg_mem_iff] at h'
  have hv' : v ∈ F i := by
    have hc := (F i).smul_mem ((a^m)⁻¹) h'
    rwa [inv_smul_smul₀ (pow_ne_zero m h0)] at hc
  exact (F i).sub_mem (hs i _ hv') hv'

end Invis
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

namespace Invis
variable {n : ℕ} {G D : Subgroup (MatGroup n K)}
  (F : ℕ → Submodule K (Fin n → K)) (hm : Monotone F)
  (hd : ∀ i ≤ n, finrank K (F i) = i)

def core (G : Subgroup (MatGroup n K)) (hm : Monotone F)
    (hd : ∀ i ≤ n, finrank K (F i) = i) : Subgroup (MatGroup n K) where
  carrier := {x | x ∈ G ∧ ∀ g ∈ G, falls F (g*x*g⁻¹)}
  one_mem' := by
    refine ⟨G.one_mem,fun g _ => ?_⟩
    rw [mul_one,mul_inv_cancel]
    intro i _ v _
    simp
  mul_mem' := by
    rintro x y ⟨hx,hfx⟩ ⟨hy,hfy⟩
    refine ⟨G.mul_mem hx hy,fun g hg => ?_⟩
    rw [show g*(x*y)*g⁻¹ = (g*x*g⁻¹)*(g*y*g⁻¹) by group]
    exact falls_mul F hm (hfx g hg) (hfy g hg)
  inv_mem' := by
    rintro x ⟨hx,hfx⟩
    refine ⟨G.inv_mem hx,fun g hg => ?_⟩
    rw [show g*x⁻¹*g⁻¹ = (g*x*g⁻¹)⁻¹ by group]
    exact falls_inv F hm hd (hfx g hg)

theorem normal_core (G : Subgroup (MatGroup n K)) :
    NormalIn (core F G hm hd) G := by
  refine ⟨fun _ hx => hx.1,?_⟩
  intro g hg x hx
  refine ⟨G.mul_mem (G.mul_mem hg hx.1) (G.inv_mem hg),fun a ha => ?_⟩
  rw [show a*(g*x*g⁻¹)*a⁻¹ = (a*g)*x*(a*g)⁻¹ by group]
  exact hx.2 _ (G.mul_mem ha hg)

theorem core_nil (G : Subgroup (MatGroup n K)) :
    AllUnipotent (core F G hm hd) := by
  intro x hx
  apply falls_nil F hd
  simpa using hx.2 1 G.one_mem

theorem lower_test (g : MatGroup n K) (v : Fin n → K) (l : (Fin n → K) →ₗ[K] K) :
    ∃ p : Reg n K, ∀ x : MatGroup n K, l (lin (g*x*g⁻¹) v - v) = MvPolynomial.eval (entriesInv x) p := by
  let T : Subgroup (MatGroup n K) := ⊤
  let a : T := ⟨g,Subgroup.mem_top _⟩
  have h : Morph T (fun y => a*y*a⁻¹) :=
    ((morph_const T a).mul (morph_id T)).mul (morph_const T a⁻¹)
  have h₁ := h.precomp ((mem_regAlg _ _).mpr ((standard_regular T) v l).1)
  obtain ⟨p,hp⟩ := (mem_regAlg _ _).mp ((Rg T).sub_mem h₁ (scalar_reg T (l v)))
  refine ⟨p,fun x => ?_⟩
  rw [map_sub]
  exact hp ⟨x,Subgroup.mem_top x⟩

theorem core_closed (hG : ZClosed G) : ZClosed (core F G hm hd) := by
  intro x hx
  refine ⟨hG x (fun p hp => hx p (fun y hy => hp y hy.1)),?_⟩
  intro g hg i hi v hv
  by_contra hno
  obtain ⟨l,hl,he⟩ := Submodule.exists_le_ker_of_notMem hno
  obtain ⟨p,hp⟩ := lower_test g v l
  apply hl
  rw [hp]
  refine hx p fun y hy => ?_
  rw [← hp]
  exact he (hy.2 g hg i hi _ hv)

theorem core_finite (hG : GeomReductive G) : Finite (core F G hm hd) :=
  finite_unipotent _ _ hG (core_closed F hm hd hG.1) (normal_core F hm hd G) (core_nil F hm hd G)

theorem finite_constant_op {u : D → D} (hi : ZIrreducible D) (hu : Morph D u)
    (E : Subgroup (MatGroup n K)) [Finite E] (h : ∀ x : D, (u x).val ∈ E) (x : D) :
    (u x).val = (u 1).val := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  let t : Slot n := (true,i,j)
  have hf : (Set.range (fun y => ST.coords D (u y) t)).Finite := by
    refine (Set.finite_range (fun z : E => coord z.val t)).subset ?_
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨_,h y⟩,rfl⟩
  exact finite_const D hi _ (hu t) hf x

end Invis

open Invis in
theorem no_invisible [IsAlgClosed K] {n : ℕ} {G D : Subgroup (MatGroup n K)}
    (hG : GeomReductive G) (hD : ZIrreducible D) (hd : D ≤ G)
    (F : ℕ → Submodule K (Fin n → K)) (hm : Monotone F)
    (hd' : ∀ i ≤ n, finrank K (F i) = i)
    (hst : ∀ x ∈ D, ∀ i, ∀ v ∈ F i, Matrix.toLin' x.val v ∈ F i)
    (hcomm : ∀ g ∈ G, ∀ x ∈ D, ∀ y ∈ D, ∀ i, ∀ v ∈ F i,
       Matrix.toLin' (g*(x*y*x⁻¹*y⁻¹)*g⁻¹).val v ∈ F i) :
    ∀ x ∈ D, ∀ y ∈ D, Commute x y := by
  have hs : ∀ x : D, ∀ i, ∀ v ∈ F i, standard D x v ∈ F i := fun x => hst x.val x.property
  let U := core F G hm hd'
  let _ : Finite U := core_finite F hm hd' hG
  intro x hx y hy
  let b : D := ⟨y,hy⟩
  let u : D → D := fun a => ⁅a,b⁆
  have hu : Morph D u := (((morph_id D).mul (morph_const D b)).mul (morph_id D).inv).mul
    (morph_const D b).inv
  have h (a : D) : (u a).val ∈ U := by
    refine ⟨hd (u a).property,fun g hg => ?_⟩
    refine nil_falls F hm hd' (conjugate_nil g (u a).val ?_) (hcomm g hg _ a.property y hy)
    apply falls_nil F hd'
    intro i hi v hv
    have he : u a ∈ Subgroup.derivedSeries D 1 :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    exact flag_derived (standard D) F hm hd' hs 1 (u a) he i hi v hv
  apply commutatorElement_eq_one_iff_commute.mp
  have he := finite_constant_op hD hu U h ⟨x,hx⟩
  rw [show u 1 = 1 from commutatorElement_one_left b] at he
  exact he

end
end FL
end


/- Matrix source: Duality.lean -/

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.SS ST Finset Module
noncomputable section

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V]
    {T : TorusChart r G} {ρ : G →* Module.End K V} {C : Set V}

theorem VSplit.scalar_hit (D : VSplit T ρ) (v : V) (f : Module.Dual K V) (h : f v ≠ 0) :
    ∃ i ∈ D.S, f (D.P i v) ≠ 0 := by
  by_contra! hn
  apply h
  rw [← D.apply_total v,map_sum]
  exact Finset.sum_eq_zero hn

theorem detects_span (hspan : Submodule.span K C = ⊤) {f : Module.Dual K V} (hf : f ≠ 0) :
    ∃ x ∈ C, f x ≠ 0 := by
  by_contra! h
  apply hf
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← hspan]
  exact Submodule.span_le.mpr fun x hx => LinearMap.mem_ker.mpr (h x hx)

theorem VSplit.point_peak [Infinite K] (D : VSplit T ρ)
    (hc : HomCone ρ C) (x : V) (hx : x ∈ C) (hn : x ≠ 0) :
    ∃ i ∈ D.S, D.P i x ≠ 0 ∧ D.P i x ∈ C := by
  classical
  obtain ⟨j,hj,hj'⟩ := D.supported hn
  obtain ⟨b,hb⟩ := sep_height D.S
  let s := D.S.filter (fun i => D.P i x ≠ 0)
  obtain ⟨i,hi,hm⟩ := s.exists_max_image (fun i => pairing i b)
    ⟨j,mem_filter.mpr ⟨hj,hj'⟩⟩
  obtain ⟨hi,hne⟩ := mem_filter.mp hi
  refine ⟨i,hi,hne,D.highest hc.closed (hc.t_stable T) x hx i b hi ?_⟩
  intro k hk hk0 he
  exact lt_of_le_of_ne (hm k (mem_filter.mpr ⟨hk,hk0⟩)) (fun h => he (hb hk hi h))

variable [IsAlgClosed K]

theorem VWeight.dual_pair {a b : Weight r} {v : V} {f : Module.Dual K V}
    (hv : VWeight T ρ a v) (hf : VWeight T (dualAct G ρ) b f) (h : f v ≠ 0) : b = -a := by
  apply PI.CQ.character_unique (K:=K)
  intro t
  have e := congrArg (fun l : Module.Dual K V => l v) (hf t)
  change f (ρ ((torusMon T t)⁻¹) v) = ST.ev b t * f v at e
  rw [← map_inv,hv t⁻¹,map_smul,smul_eq_mul] at e
  change ST.ev b t = ST.ev (-a) t
  rw [← mul_right_cancel₀ h e]
  simp only [ST.ev,wtEval,Pi.inv_apply,Pi.neg_apply,inv_zpow,zpow_neg]

theorem HomCone.dual_pairing (hc : HomCone ρ C) (D : VSplit T ρ)
    (hspan : Submodule.span K C = ⊤) {Y : Set (Module.Dual K V)}
    (hcY : ClosedCone K Y) (hnY : ∃ f ∈ Y, f ≠ 0)
    (hsY : ∀ g : G, ∀ f ∈ Y, dualAct G ρ g f ∈ Y)
    (E : VSplit T (dualAct G ρ))
    (a b : Weight r) (hm : ∀ i ∈ D.cloud C, i ≠ a → pairing i b < pairing a b)
    (v : V) (hv : v ∈ C) (hne : v ≠ 0) (ha : VWeight T ρ a v) :
    ∃ f : Module.Dual K V, f ∈ Y ∧ VWeight T (dualAct G ρ) (-a) f ∧ f v ≠ 0 := by
  obtain ⟨l,hl,hl0⟩ := hnY
  obtain ⟨x,hx,hxl⟩ := detects_span hspan hl0
  have hx0 : x ≠ 0 := fun e => hxl (by rw [e,map_zero])
  obtain ⟨g,c,_,rfl⟩ := hc.trans v hv hne x hx hx0
  let f := dualAct G ρ g⁻¹ l
  have hf : f v ≠ 0 := by
    change l (ρ g⁻¹⁻¹ v) ≠ 0
    rw [inv_inv]
    intro h
    exact hxl (by rw [map_smul,h,smul_zero])
  obtain ⟨i,hi,he⟩ := E.scalar_hit f (Module.Dual.eval K V v) hf
  have eq : i = -a := ha.dual_pair (E.is_weight hi f) he
  subst i
  refine ⟨E.P (-a) f,?_,E.is_weight hi f,he⟩
  refine E.highest hcY (fun t => hsY (torusMon T t)) f (hsY _ _ hl) (-a) (-b) hi ?_
  intro j hj hjn hja
  obtain ⟨w,hw,hw'⟩ := detects_span hspan hjn
  obtain ⟨d,hd,hd'⟩ := D.scalar_hit w _ hw'
  have eq : j = -d := (D.is_weight hd w).dual_pair (E.is_weight hj f) hd'
  subst j
  have hdc : d ∈ D.cloud C := ⟨hd,w,hw,fun h => hd' (by rw [h,map_zero])⟩
  have heq (u : Weight r) : pairing (-u) (-b) = pairing u b := by
    simp only [pairing,Pi.neg_apply,neg_mul_neg]
  rw [heq,heq]
  exact hm d hdc (fun e => hja (congrArg Neg.neg e))

theorem HomCone.dual_detect [Module.Finite K V] (hc : HomCone ρ C) (T : TorusChart r G)
    (hspan : Submodule.span K C = ⊤) {Y : Set (Module.Dual K V)}
    (hcY : ClosedCone K Y) (hnY : ∃ f ∈ Y, f ≠ 0)
    (hsY : ∀ g : G, ∀ f ∈ Y, dualAct G ρ g f ∈ Y)
    (x : V) (hx : x ∈ C) (hne : x ≠ 0) :
    ∃ (f : Module.Dual K V) (a : Weight r), f ∈ Y ∧ VWeight T (dualAct G ρ) a f ∧ f x ≠ 0 := by
  classical
  obtain ⟨D⟩ := split_rep T ρ hc.hr
  obtain ⟨E⟩ := split_rep T _ (dual_regular G ρ hc.hr)
  obtain ⟨a,b,⟨v,hv,hv0,hva⟩,hm,_⟩ := D.peak hc.closed hc.nonzero (hc.t_stable T)
  obtain ⟨l,hl,hla,hlv⟩ := hc.dual_pairing D hspan hcY hnY hsY E a b hm v hv hv0 hva
  obtain ⟨i,hi,hi0,hiC⟩ := D.point_peak hc x hx hne
  obtain ⟨g,hg,c,_,he⟩ := fixed_lines_trans ρ T hc.hc hc.hr hi0 (D.is_weight hi x).stab
    hva.stab (hc.trans _ hiC hi0 _ hv hv0)
  have hgn : (g⁻¹).val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)) :=
    (Subgroup.normalizer (T.t.range : Set (MatGroup n K))).inv_mem hg
  obtain ⟨e,he'⟩ := weight_equiv T g⁻¹ hgn
  let f := dualAct G ρ g⁻¹ l
  have hfw : VWeight T (dualAct G ρ) (e (-a)) f := hla.move _ hgn he'
  have hfi : f (D.P i x) ≠ 0 := by
    change l (ρ g⁻¹⁻¹ (D.P i x)) ≠ 0
    rw [inv_inv]
    intro hz
    exact hlv (by rw [he,map_smul,hz,smul_zero])
  refine ⟨f,_,hsY _ _ hl,hfw,?_⟩
  have hwi := (D.is_weight hi x).dual_pair hfw hfi
  rw [← D.apply_total x,map_sum,Finset.sum_eq_single_of_mem _ hi]
  · exact hfi
  · intro j hj hji
    by_contra h
    exact hji (neg_injective ((D.is_weight hj x).dual_pair hfw h |>.symm.trans hwi))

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

theorem FlagOrbit.toHomCone (h : FlagOrbit ρ C v T B) (hc : ZClosed G)
    (hi : ZIrreducible G) : HomCone ρ C := by
  refine ⟨hc,hi,h.regular,h.closed,⟨v,h.base,h.nonzero⟩,h.stable,?_⟩
  intro x hx hx0 y hy hy0
  obtain ⟨g,a,ha,rfl⟩ := h.transitive _ hx hx0
  obtain ⟨k,b,hb,rfl⟩ := h.transitive _ hy hy0
  refine ⟨k*g⁻¹,b/a,div_ne_zero hb ha,?_⟩
  rw [map_smul,smul_smul,div_mul_cancel₀ _ ha,← mul_apply_eq_comp,← map_mul,inv_mul_cancel_right]

theorem sub_stable (h : HomCone ρ C) : Stable ρ (Submodule.span K C) := by
  intro g
  change Submodule.span K C ≤ (Submodule.span K C).comap (ρ g)
  exact Submodule.span_le.mpr fun x hx => Submodule.subset_span (h.stable g x hx)

theorem HomCone.to_span (h : HomCone ρ C) :
    HomCone (subAction (sub_stable h)) ((Submodule.span K C).subtype ⁻¹' C) := by
  let L := Submodule.span K C
  obtain ⟨x,hx,hx0⟩ := h.nonzero
  refine ⟨h.hc,h.hi,h.hr.subAction _,h.closed.restrict L,
    ⟨⟨x,Submodule.subset_span hx⟩,hx,fun he => hx0 (congrArg Subtype.val he)⟩,?_,?_⟩
  · exact fun g w hw => h.stable g _ hw
  intro y hy hy0 z hz hz0
  obtain ⟨g,a,ha,he⟩ := h.trans _ hy (fun e => hy0 (Subtype.ext e)) _ hz
    (fun e => hz0 (Subtype.ext e))
  exact ⟨g,a,ha,Subtype.ext he⟩

theorem spans_span (C : Set V) :
    Submodule.span K ((Submodule.span K C).subtype ⁻¹' C) = ⊤ := by
  let L := Submodule.span K C
  rw [eq_top_iff]
  intro x _
  have h : x.val ∈ Submodule.span K C := x.property
  suffices ∀ h : x.val ∈ L, (⟨x.val,h⟩ : L) ∈ Submodule.span K (L.subtype ⁻¹' C) from this _
  generalize x.val = y at h ⊢
  induction h using Submodule.span_induction with
  | mem y hy => intro h; exact Submodule.subset_span hy
  | zero => intro h; exact (Submodule.span K (L.subtype ⁻¹' C)).zero_mem
  | add a b ha hb ia ib => intro h;exact Submodule.add_mem _ (ia ha) (ib hb)
  | smul c a ha ih => intro h;exact Submodule.smul_mem _ c (ih ha)

theorem cone_constant [IsAlgClosed K] [Module.Finite K V] (hC : ClosedCone K C)
    {D : Subgroup (MatGroup n K)} (hi : ZIrreducible D)
    (u : D → V) (hu : ∀ x, u x ∈ C) (h0 : u 1 ≠ 0)
    (hr : ∀ l : V →ₗ[K] K, RegOn (coords D) fun x => l (u x))
    (hdet : ∀ v ∈ C, v ≠ 0 → ∃ l : V →ₗ[K] K, l v ≠ 0 ∧ ∀ x, l (u x) = l (u 1)) :
    ∀ x : D, u x = u 1 := by
  obtain ⟨l,hl,hlc⟩ := hdet _ (hu 1) h0
  let Y := {y : V | y ∈ C ∧ ∀ b : V →ₗ[K] K, (∀ x, b (u x) = b (u 1)) →
    l (u 1) * b y = b (u 1) * l y}
  have hy : ClosedCone K Y := by
    constructor
    · rintro t v ⟨hv,he⟩
      refine ⟨hC.1 _ _ hv,fun b hb => ?_⟩
      rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm,he b hb,mul_left_comm]
    intro v hv
    refine ⟨hC.2 _ (fun p h => hv p (fun _ h' => h _ h'.1)),fun b hb => ?_⟩
    have hc := hv (MvPolynomial.C (l (u 1)) * MvPolynomial.X b -
      MvPolynomial.C (b (u 1)) * MvPolynomial.X l)
    simp only [map_sub,map_mul,eval_C,eval_X,sub_eq_zero] at hc
    exact hc fun _ h => h.2 b hb
  have huy : ∀ x, u x ∈ Y := by
    intro x
    refine ⟨hu x,fun b hb => ?_⟩
    rw [hb x,hlc x,mul_comm]
  have hline (v : V) (hv : v ∈ Y) (hn : v ≠ 0) : l v ≠ 0 := by
    intro he
    obtain ⟨b,hb,hbc⟩ := hdet _ hv.1 hn
    exact (mul_ne_zero hl hb) ((hv.2 b hbc).trans (by rw [he,mul_zero]))
  let _ := PI.SS.domain_of_irred hi
  intro x
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro b
  have hp : ∃ a : K, ∀ g, b (u g) = a * l (u g) := by
    by_contra h
    obtain ⟨w,hw,hn,e⟩ := cone_specialize (coords D) u hr hy huy l b 1 hl h
    exact hline _ hw hn e
  obtain ⟨a,ha⟩ := hp
  rw [map_sub,ha x,ha 1,hlc x,sub_self]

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

variable [IsAlgClosed K] {D : Subgroup (MatGroup n K)}

def Silent (T : TorusChart r G) (ρ : G →* Module.End K V) (C : Set V)
    (D : Subgroup (MatGroup n K)) : Prop :=
  ∀ w ∈ C, w ≠ 0 → T.t.range ≤ LineStab ρ w → D ≤ LineStab ρ w


omit [IsAlgClosed K] in
theorem FlagOrbit.silent_conj (hv : FlagOrbit ρ C v T B) (hs : Silent T ρ C D)
    (hi : ZIrreducible D) (hd : D ≤ G)
    (g : G) (hn : g.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K))) :
    ∀ x ∈ D, g.val⁻¹*x*g.val ∈ B := by
  have hb : T.t.range ≤ LineStab ρ (ρ g v) := by
    intro x hx
    let a : G := ⟨x,T.inside hx⟩
    refine (stab_translates ρ one_ne_zero g (one_smul K (ρ g v)).symm a).mpr ?_
    apply hv.fixed
    have hn' := (Subgroup.normalizer (T.t.range : Set (MatGroup n K))).inv_mem hn
    have h := (hn' x).mp hx
    rw [inv_inv] at h
    exact h
  have le := hs _ (hv.stable g _ hv.base) (action_ne ρ hv.nonzero g) hb
  intro x hx
  rw [← hv.borel]
  refine ⟨_,irr_translate (show Irr (D : Set (MatGroup n K)) from hi) g.val⁻¹ g.val,
    ?_,⟨1,D.one_mem,by simp⟩,⟨x,hx,rfl⟩⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (stab_translates ρ one_ne_zero g (one_smul K (ρ g v)).symm ⟨y,hd hy⟩).mp (le hy)

theorem FlagOrbit.silent_transport {W : Type} [AddCommGroup W] [Module K W]
    [Module.Finite K W] (hv : FlagOrbit ρ C v T B) (hB : IsBorelOf B G)
    (hs : Silent T ρ C D) (hi : ZIrreducible D) (hd : D ≤ G)
    {σ : G →* Module.End K W} {Y : Set W} (hy : HomCone σ Y) :
    Silent T σ Y D := by
  obtain ⟨y,yy,yn,yb⟩ := borel_point σ hB hy.hr Y hy.closed hy.nonzero hy.stable
  have ty : T.t.range ≤ LineStab σ y := by
    apply le_trans _ yb
    rw [← hv.borel]
    exact split_part _ T.t hv.fixed
  intro w hw hw0 htw
  obtain ⟨g,hg,a,ha,he⟩ := fixed_lines_trans σ T hy.hc hy.hr yn ty htw
    (hy.trans _ yy yn _ hw hw0)
  intro x hx
  exact (stab_translates σ ha g he ⟨x,hd hx⟩).mpr (yb (hv.silent_conj hs hi hd g hg x hx))

omit [IsAlgClosed K] in
theorem commutator_fixed {W : Type} [AddCommGroup W] [Module K W]
    {σ : G →* Module.End K W} {w : W} (x y : G)
    (hx : x.val ∈ LineStab σ w) (hy : y.val ∈ LineStab σ w) :
    σ (x*y*x⁻¹*y⁻¹) w = w := by
  have hx' : (x⁻¹).val ∈ LineStab σ w := (LineStab σ w).inv_mem hx
  have hy' : (y⁻¹).val ∈ LineStab σ w := (LineStab σ w).inv_mem hy
  obtain ⟨a,ha⟩ := (mem_lineStab σ w x⁻¹).mp hx'
  obtain ⟨b,hb⟩ := (mem_lineStab σ w y⁻¹).mp hy'
  calc
    _ = σ (x*y) (σ x⁻¹ (σ y⁻¹ w)) := by rw [map_mul _ _ y⁻¹,map_mul _ _ x⁻¹];rfl
    _ = σ (x*y) (σ y⁻¹ (σ x⁻¹ w)) := by
      apply congrArg (σ (x*y))
      rw [hb,ha,map_smul,map_smul,ha,hb,smul_comm]
    _ = w := by rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,
      mul_inv_cancel_right,mul_inv_cancel,map_one,one_apply_eq_self]

theorem FlagOrbit.silent_fix_all {W : Type} [AddCommGroup W] [Module K W]
    [Module.Finite K W] (hv : FlagOrbit ρ C v T B) (hB : IsBorelOf B G)
    (hs : Silent T ρ C D) (hi : ZIrreducible D) (hd : D ≤ G)
    {σ : G →* Module.End K W} {Y : Set W} (hy : HomCone σ Y)
    (hspan : Submodule.span K Y = ⊤)
    (x y : D) (z : W) (hz : z ∈ Y) :
    σ (Subgroup.inclusion hd (x*y*x⁻¹*y⁻¹)) z = z := by
  classical
  by_cases h0 : z = 0
  · simp [h0]
  let τ := dualAct G σ
  have hrτ := dual_regular G σ hy.hr
  have hC : ClosedCone K (Set.univ : Set (Module.Dual K W)) :=
    ⟨fun _ _ _ => trivial,fun _ _ => trivial⟩
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K h0
  have hn : l ≠ 0 := fun h => one_ne_zero (hl.symm.trans (by rw [h];rfl))
  obtain ⟨U,_,hcl,hne,hst,htr⟩ := minimal_orbit G hy.hc hy.hi τ hrτ _ hC ⟨l,trivial,hn⟩
    (fun _ _ _ => trivial)
  have hτ : HomCone τ U := ⟨hy.hc,hy.hi,hrτ,hcl,hne,hst,htr⟩
  have silentτ := hv.silent_transport hB hs hi hd hτ
  let ι := Subgroup.inclusion hd
  let c : D → D := fun d => d*y*d⁻¹*y⁻¹
  have hc : Morph D c := (((morph_id D).mul (morph_const D y)).mul (morph_id D).inv).mul
    (morph_const D y).inv
  let u := fun d => σ (ι (c d)) z
  have u1 : u 1 = z := by simp [u,c,ι]
  have hr (f : W →ₗ[K] K) : RegOn (coords D) (fun d => f (u d)) := by
    have ha := (regular_sub σ hy.hr hd z f).1
    exact (mem_regAlg _ _).mp (hc.precomp ((mem_regAlg _ _).mpr ha))
  have det : ∀ w ∈ Y, w ≠ 0 → ∃ f : W →ₗ[K] K, f w ≠ 0 ∧ ∀ d, f (u d) = f (u 1) := by
    intro w hw hwn
    obtain ⟨f,a,hf,ha,hn⟩ := hy.dual_detect T hspan hcl hne hst _ hw hwn
    have fn : f ≠ 0 := fun e => hn (by rw [e];rfl)
    have hfix := silentτ f hf fn ha.stab
    refine ⟨f,hn,fun d => ?_⟩
    rw [u1]
    have hcom := commutator_fixed (σ := τ) (w := f) (ι y) (ι d) (hfix y.property) (hfix d.property)
    have he : (ι y * ι d * (ι y)⁻¹ * (ι d)⁻¹)⁻¹ = ι (c d) := by simp [c,mul_assoc]
    change f (σ (ι (c d)) z) = f z
    rw [← he]
    exact DFunLike.congr_fun hcom z
  exact (cone_constant hy.closed hi u (fun d => hy.stable _ _ hz) (u1.symm ▸ h0) hr det x).trans u1

end
end FL
end


/- Matrix source: Exchange.lean -/

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
noncomputable section
open ST PI PI.SS
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b δ : Weight r} {g u w : G}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : G →* Module.End K V}
    {x y v : V} {C : Set V}

def alongPath (T : TorusChart r G) (δ : Weight r) (u : G) (z : K) : G :=
  ⟨path T δ u.val z,by
    rw [path]
    split
    · exact G.one_mem
    · exact stable_of_le T.inside _ _ u.property⟩

omit [IsAlgClosed K] in
theorem alongPath_ne (T : TorusChart r G) (δ : Weight r) (u : G) (z : Kˣ) :
    alongPath T δ u z = torusMon T (coEval δ z) * u * (torusMon T (coEval δ z))⁻¹ := by
  apply Subtype.ext
  change path T δ u.val z = _
  rw [path,dite_eq_right z.ne_zero,Units.mk0_val]
  rfl

theorem alongPath_poly (hr : Regular (ST.coords G) ρ) (hδ : δ ≠ 0)
    (hu : u.val ∈ posStream T G δ) (y : V) (l : V →ₗ[K] K) :
    ∃ p : Polynomial K, ∀ z : K, l (ρ (alongPath T δ u z) y) = p.eval z := by
  obtain ⟨g,hg⟩ := path_poly (posRay_direction hδ) hu
  obtain ⟨q,hq⟩ := (hr y l).1
  refine ⟨MvPolynomial.aeval (vec g) q,fun z => ?_⟩
  refine (hq _).trans ?_
  rw [← aeval_scalar,MvPolynomial.comp_aeval_apply,MvPolynomial.aeval_eq_eval]
  have e : (fun i => Polynomial.aeval z (vec g i)) = ST.coords G (alongPath T δ u z) := by
    funext i
    have h := (vec_map (Polynomial.aeval z).toRingHom g i).symm
    change Polynomial.aeval z (vec g i) = vec (plug z g) i at h
    rw [hg] at h
    exact h
  rw [e]

omit [IsAlgClosed K] in
theorem VSplit.project_act (D : VSplit T ρ) (hb : b ∈ D.S) (v : V)
    (t : SplitPoints r K) : D.P b (ρ (torusMon T t) v) = ev b t • D.P b v := by
  rw [← mul_apply_eq_comp,D.right t b hb,LinearMap.smul_apply]

theorem VSplit.path_low (D : VSplit T ρ) (hr : Regular (ST.coords G) ρ)
    (hδ : δ ≠ 0) (hu : u.val ∈ posStream T G δ) (hv : VWeight T ρ a v)
    (hb : b ∈ D.S) (hle : pairing b δ ≤ pairing a δ) :
    D.P b (ρ u v) = D.P b v := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro l
  obtain ⟨p,hp⟩ := alongPath_poly hr hδ hu v (l.comp (D.P b))
  let d := (pairing a δ - pairing b δ).toNat
  let z0 := l (D.P b (ρ u v))
  have h1 (z : Kˣ) : (z:K)^d * p.eval (z:K) = z0 := by
    rw [← hp,LinearMap.comp_apply,alongPath_ne,← map_inv,map_mul,map_mul,
      mul_apply_eq_comp,mul_apply_eq_comp,hv,map_smul,map_smul,map_smul,
      D.project_act hb,map_smul]
    change _ = l _
    have hc : (z:K)^d * (ev a (coEval δ z)⁻¹ * ev b (coEval δ z)) = 1 := by
      rw [← Units.val_pow_eq_pow_val,ev,ev,← Units.val_mul,← Units.val_mul]
      rw [show (coEval δ z)⁻¹ = coEval δ z⁻¹ by funext i; simp [coEval],eval_pair,eval_pair,inv_zpow,← zpow_neg,← zpow_add,
        ← zpow_natCast,← zpow_add]
      rw [show (d : ℤ) + (-pairing a δ + pairing b δ) = 0 by dsimp [d];omega,zpow_zero]
      rfl
    rw [smul_eq_mul,map_smul,smul_eq_mul,← mul_assoc (ev a _),← mul_assoc,hc,one_mul]
  have hp' : Polynomial.X^d * p = Polynomial.C z0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_univ.sdiff (Set.finite_singleton (0:K))).mono ?_
    intro z hz
    change Polynomial.eval z _ = Polynomial.eval z _
    rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
    exact h1 (Units.mk0 z hz.2)
  have hzero := congrArg (Polynomial.eval (0:K)) hp'
  rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,← hp,
    LinearMap.comp_apply,show alongPath T δ u 0 = 1 from Subtype.ext (path_zero T δ u.val),
    map_one,one_apply_eq_self] at hzero
  rw [map_sub,sub_eq_zero]
  by_cases he : a = b
  · subst b
    simpa [d,z0] using hzero.symm
  · have hx : D.P b v = 0 := by
      by_contra hn
      exact he (D.project_eq hv hb hn)
    rw [hx,map_zero,mul_zero] at hzero
    rw [hx,map_zero]
    exact hzero.symm

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3 PI PI.SS ST
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V]
    {T : TorusChart r G} {ρ : G →* Module.End K V}

theorem VSplit.aligned_proj (D : VSplit T ρ) (hr : PI.SS.Regular (ST.coords G) ρ)
    (g : G) {a b δ : Weight r} {v : V} (hg : g.val ∈ aligned T δ) (hv : VWeight T ρ a v)
    (hb : b ∈ D.S) (hne : D.P b (ρ g v) ≠ 0) : ∃ k : ℤ, b = a + k • δ := by
  classical
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K hne
  obtain ⟨p,hp⟩ := (hr v (l.comp (D.P b))).1
  let h (t : SplitPoints r K) := torusMon T t * g * (torusMon T t)⁻¹
  have ha : ∀ i : PI.Slot n, (fun t => ST.coords G (h t) i) ∈ rayAlg δ := by
    rintro ⟨e,i,j⟩
    cases e
    · have hi (t : SplitPoints r K) : (h t).val⁻¹ =
          T.t t * g.val⁻¹ * (T.t t)⁻¹ := by
        change (T.t t * g.val * (T.t t)⁻¹)⁻¹ = _
        group
      change (fun t => ((h t).val⁻¹).val i j) ∈ rayAlg δ
      simp_rw [hi]
      exact hg.2 i j
    · exact hg.1 i j
  have he (t : SplitPoints r K) :
      MvPolynomial.eval (ST.coords G (h t)) p = ST.ev (b-a) t := by
    rw [← hp]
    change l (D.P b (ρ (h t) v)) = _
    dsimp only [h]
    rw [map_mul,mul_apply_eq_comp,←map_inv,hv,map_smul,map_smul,map_smul,
      map_mul,mul_apply_eq_comp,←mul_apply_eq_comp,D.right t b hb,LinearMap.smul_apply,map_smul,hl,smul_eq_mul,smul_eq_mul,mul_one]
    have hprod : wtEval a t⁻¹ * wtEval b t = wtEval (b-a) t := by
      rw [wt_sub,div_eq_mul_inv,mul_comm]
      simp only [wtEval,Pi.inv_apply,inv_zpow,Finset.prod_inv_distrib]
    exact congrArg Units.val hprod
  have hur : (PI.CQ.charHom K (b-a) : SplitPoints r K → K) ∈ rayAlg δ := by
    change ST.ev (b-a) ∈ rayAlg (K:=K) δ
    rw [← funext he]
    exact poly_many _ _ ha _
  obtain ⟨m,he⟩ := hom_in_ray _ _ hur
  have ht : b-a = m • δ := by
    apply PI.CQ.character_unique (K:=K)
    intro t
    change ST.ev (b-a) t = (wtEval (m • δ) t).val
    rw [wt_smul]
    exact DFunLike.congr_fun he t
  exact ⟨m,by rw [←ht];abel⟩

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
    {x y v : V} {C : Set V}

def OnRail (D : VSplit T ρ) (δ a : Weight r) (x : V) : Prop :=
  ∀ b ∈ D.S, D.P b x ≠ 0 → ∃ j : ℤ, b = a + j • δ

structure Ends (T : TorusChart r G) (ρ : G →* Module.End K V) (C : Set V)
    (δ a b : Weight r) : Prop where
  ne : δ ≠ 0
  lo : a ∈ FixWeights T ρ C
  hi : b ∈ FixWeights T ρ C
  dir : ∃ j : ℤ, 0 < j ∧ b = a + j • δ

theorem pair_rail (a b δ : Weight r) (z : ℤ) :
    pairing (a + z • δ) b = pairing a b + z * pairing δ b := by
  rw [show a + z • δ = a - (-z) • δ by rw [neg_smul,sub_neg_eq_add],pair_sub_mul,
    neg_mul,sub_neg_eq_add]

theorem pair_minus (a b : Weight r) : pairing a (-b) = -pairing a b := by
  simp only [pairing,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]

theorem pos_pair_self (hδ : δ ≠ 0) : 0 < pairing δ δ := ray_direction hδ δ (self_ray δ)

omit [IsAlgClosed K] in
theorem Ends.lt (e : Ends T ρ C δ a b) : pairing a δ < pairing b δ := by
  obtain ⟨j,hj,rfl⟩ := e.dir
  rw [pair_rail]
  exact lt_add_of_pos_right _ (mul_pos hj (pos_pair_self e.ne))

omit [IsAlgClosed K] in
theorem Ends.different (e : Ends T ρ C δ a b) : a ≠ b := by
  have h := e.lt
  rintro rfl
  exact lt_irrefl _ h

theorem Ends.either (e : Ends T ρ C δ a b) (hc : HomCone ρ C) (D : VSplit T ρ)
    (hc' : c ∈ FixWeights T ρ C) (hs : ∃ k : ℤ, c = a + k • δ) : c = a ∨ c = b := by
  obtain ⟨j,hj,rfl⟩ := e.dir
  obtain ⟨k,rfl⟩ := hs
  rcases hc.ray_endpoints D a δ e.ne (show (0:ℤ) < j from hj)
      (by simpa using e.lo) e.hi k hc' with rfl | rfl
  · left; simp
  · right; rfl

variable {D : VSplit T ρ}

theorem OnRail.top (h : OnRail D δ a x) (hc : HomCone ρ C) (hx : x ∈ C) (hn : x ≠ 0)
    (γ : Weight r) (hγ : pairing δ γ ≠ 0) :
    ∃ b ∈ D.S, D.P b x ≠ 0 ∧ D.P b x ∈ C ∧
      ∀ c ∈ D.S, D.P c x ≠ 0 → c ≠ b → pairing c γ < pairing b γ := by
  classical
  let L := D.S.filter (fun b => D.P b x ≠ 0)
  obtain ⟨k,hk,hkn⟩ := D.supported hn
  obtain ⟨b,hb,hmax⟩ := L.exists_max_image (fun b => pairing b γ)
    ⟨k,Finset.mem_filter.mpr ⟨hk,hkn⟩⟩
  obtain ⟨hs,hz⟩ := Finset.mem_filter.mp hb
  have hi (c : Weight r) (hc : c ∈ D.S) (hc' : D.P c x ≠ 0) (hne : c ≠ b) :
      pairing c γ < pairing b γ := by
    apply lt_of_le_of_ne (hmax c (Finset.mem_filter.mpr ⟨hc,hc'⟩))
    obtain ⟨i,rfl⟩ := h c hc hc'
    obtain ⟨j,rfl⟩ := h b hs hz
    rw [pair_rail,pair_rail]
    exact fun heq => hne (by rw [mul_right_cancel₀ hγ (add_left_cancel heq)])
  exact ⟨b,hs,hz,D.highest hc.closed (hc.t_stable T) x hx b γ hs hi,hi⟩

theorem Ends.bound (e : Ends T ρ C δ a b) (hc : HomCone ρ C) (h : OnRail D δ a x)
    (hx : x ∈ C) (hl : c ∈ D.S) (hn : D.P c x ≠ 0) :
    (c ≠ a → pairing a δ < pairing c δ) ∧ (c ≠ b → pairing c δ < pairing b δ) := by
  have hn' : x ≠ 0 := fun he => hn (by rw [he,map_zero])
  have hp := pos_pair_self e.ne
  obtain ⟨i,hi,hni,hiC,him⟩ := h.top hc hx hn' (-δ) (by rw [pair_minus]; omega)
  obtain ⟨j,hj,hnj,hjC,hjm⟩ := h.top hc hx hn' δ hp.ne'
  constructor
  · intro hca
    have hle : pairing a δ ≤ pairing i δ := by
      rcases e.either hc D ⟨_,hiC,hni,D.is_weight hi _⟩ (h _ hi hni) with eq|eq
      · rw [eq]
      · rw [eq];exact e.lt.le
    by_cases he : c = i
    · subst c
      rcases e.either hc D ⟨_,hiC,hni,D.is_weight hi _⟩ (h _ hi hni) with eq|eq
      · contradiction
      · rw [eq]; exact e.lt
    have hlt := him c hl hn he
    rw [pair_minus,pair_minus] at hlt
    omega
  · intro hcb
    have hle : pairing j δ ≤ pairing b δ := by
      rcases e.either hc D ⟨_,hjC,hnj,D.is_weight hj _⟩ (h _ hj hnj) with eq|eq
      · rw [eq];exact e.lt.le
      · rw [eq]
    by_cases he : c = j
    · subst c
      rcases e.either hc D ⟨_,hjC,hnj,D.is_weight hj _⟩ (h _ hj hnj) with eq|eq
      · rw [eq];exact e.lt
      · contradiction
    exact (hjm c hl hn he).trans_le hle

theorem Ends.only_lo (e : Ends T ρ C δ a b) (hc : HomCone ρ C) (h : OnRail D δ a x)
    (hx : x ∈ C) (hn : x ≠ 0) (hz : D.P b x = 0) : VWeight T ρ a x := by
  obtain ⟨j,hj,hne,hjc,hm⟩ := h.top hc hx hn δ (pos_pair_self e.ne).ne'
  rcases e.either hc D ⟨_,hjc,hne,D.is_weight hj _⟩ (h _ hj hne) with eq|eq
  · subst j
    have hh := D.apply_total x
    rw [Finset.sum_eq_single_of_mem a hj] at hh
    · rw [← hh]
      exact D.is_weight hj _
    intro c hc' hca
    by_contra hn'
    exact ((e.bound hc h hx hc' hn').1 hca).not_ge (hm c hc' hn' hca).le
  · subst j;contradiction

theorem Ends.only_hi (e : Ends T ρ C δ a b) (hc : HomCone ρ C) (h : OnRail D δ a x)
    (hx : x ∈ C) (hn : x ≠ 0) (hz : D.P a x = 0) : VWeight T ρ b x := by
  obtain ⟨j,hj,hne,hjc,hm⟩ := h.top hc hx hn (-δ)
    (by rw [pair_minus]; exact neg_ne_zero.mpr (pos_pair_self e.ne).ne')
  rcases e.either hc D ⟨_,hjc,hne,D.is_weight hj _⟩ (h _ hj hne) with eq|eq
  · subst j;contradiction
  · subst j
    have hh := D.apply_total x
    rw [Finset.sum_eq_single_of_mem b hj] at hh
    · rw [← hh]
      exact D.is_weight hj _
    intro c hc' hcb
    by_contra hn'
    have ht := hm c hc' hn' hcb
    rw [pair_minus,pair_minus] at ht
    exact ((e.bound hc h hx hc' hn').2 hcb).not_ge (neg_lt_neg_iff.mp ht).le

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

theorem VSplit.align_rail (D : VSplit T ρ) (hc : HomCone ρ C) (g : G)
    (hg : g.val ∈ aligned T δ) (hv : VWeight T ρ a v) : OnRail D δ a (ρ g v) :=
  fun _ hb hne => D.aligned_proj hc.hr g hg hv hb hne

theorem OnRail.move (h : OnRail D δ a x) (hc : HomCone ρ C) (g : G)
    (hg : g.val ∈ aligned T δ) : OnRail D δ a (ρ g x) := by
  intro b hb hn
  have ex : ∃ i ∈ D.S, D.P b (ρ g (D.P i x)) ≠ 0 := by
    by_contra! he
    apply hn
    rw [← D.apply_total x,map_sum,map_sum]
    exact Finset.sum_eq_zero he
  obtain ⟨i,hi,hb'⟩ := ex
  obtain ⟨j,hj⟩ := h i hi (fun e => hb' (by rw [e,map_zero,map_zero]))
  obtain ⟨k,hk⟩ := D.aligned_proj hc.hr g hg (D.is_weight hi x) hb hb'
  exact ⟨j+k,by rw [hk,hj,add_smul,add_assoc]⟩

theorem OnRail.of_weight (D : VSplit T ρ) (hv : VWeight T ρ b v) (hs : ∃ k : ℤ, b = a + k • δ) :
    OnRail D δ a v := by
  intro c hc hn
  rwa [← D.project_eq hv hc hn]

theorem VSplit.moved_high (D : VSplit T ρ) (hc : HomCone ρ C) (hδ : δ ≠ 0)
    (hu : u.val ∈ posStream T G δ) (hua : u.val ∈ aligned T δ)
    (hy : y ∈ C) (hy0 : y ≠ 0) (hw : VWeight T ρ a y)
    (hm : u.val ∉ LineStab ρ y) :
    ∃ b, Ends T ρ C δ a b ∧ D.P b (ρ u y) ≠ 0 := by
  have mem := hc.stable u y hy
  have hn := action_ne ρ hy0 u
  have line := D.align_rail hc u hua hw
  obtain ⟨b,hb,hne,hC,htop⟩ := line.top hc mem hn δ (pos_pair_self hδ).ne'
  have ha := (D.project_self hw hy0).1
  have he : a ≠ b := by
    rintro rfl
    apply hm
    refine (mem_lineStab ρ _ u).mpr ⟨1,?_⟩
    rw [one_smul]
    conv_lhs => rw [← D.apply_total (ρ u y)]
    conv_rhs => rw [← D.apply_total y]
    refine Finset.sum_congr rfl fun c hc' => ?_
    by_cases hz : pairing c δ ≤ pairing a δ
    · exact D.path_low hc.hr hδ hu hw hc' hz
    have ne : c ≠ a := fun e => hz (e ▸ le_rfl)
    have hc₀ : D.P c y = 0 := by
      by_contra hn'
      exact ne (D.project_eq hw hc' hn').symm
    rw [hc₀]
    by_contra hn'
    exact hz (htop c hc' hn' ne).le
  have hp : D.P a (ρ u y) ≠ 0 := by
    rw [D.path_low hc.hr hδ hu hw ha le_rfl,(D.project_self hw hy0).2]
    exact hy0
  have lt := htop a ha hp he
  obtain ⟨k,hk⟩ := line b hb hne
  have pos : 0 < k := by
    rw [hk,pair_rail] at lt
    exact pos_of_mul_pos_left (show 0 < k * pairing δ δ by omega) (pos_pair_self hδ).le
  exact ⟨b,⟨hδ,⟨y,hy,hy0,hw⟩,⟨_,hC,hne,D.is_weight hb _⟩,k,pos,hk⟩,hne⟩

theorem Ends.fix_upper (e : Ends T ρ C δ a b) (hc : HomCone ρ C) (D : VSplit T ρ)
    (hu : u.val ∈ posStream T G δ) (hua : u.val ∈ aligned T δ)
    (hy : y ∈ C) (hw : VWeight T ρ b y) : ρ u y = y := by
  have line : OnRail D δ a (ρ u y) :=
    (OnRail.of_weight D hw (by obtain ⟨k,_,hk⟩ := e.dir;exact ⟨k,hk⟩)).move hc u hua
  conv_lhs => rw [← D.apply_total (ρ u y)]
  conv_rhs => rw [← D.apply_total y]
  refine Finset.sum_congr rfl fun c hm => ?_
  by_cases h : pairing c δ ≤ pairing b δ
  · exact D.path_low hc.hr e.ne hu hw hm h
  have hne : c ≠ b := fun he => h (he ▸ le_rfl)
  have he : D.P c y = 0 := by
    by_contra hn
    exact hne (D.project_eq hw hm hn).symm
  rw [he]
  by_contra hn
  exact h ((e.bound hc line (hc.stable u _ hy) hm hn).2 hne).le

theorem ray_neg (hδ : δ ≠ 0) (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    {e : Weight r ≃+ Weight r} (he : ActsOnWeights T w e) : e δ = -δ := by
  apply PI.CQ.character_unique (K := K)
  intro t
  obtain ⟨s,hs,ht⟩ := ray_action T δ hδ ((rayNorm T δ).inv_mem hw)
    (fun h => hn ((Subgroup.inv_mem_iff _).mp h)) t
  have h' : torusMon T s = w⁻¹ * torusMon T t * w :=
    Subtype.ext (by change T.t s = w.val⁻¹ * T.t t * w.val; rw [inv_inv] at hs;exact hs.symm)
  change ev (e δ) t = ev (-δ) t
  rw [ev,ev,he t s h',ht,show -δ = (-1:ℤ) • δ by simp,wt_smul,zpow_neg_one]

theorem Ends.exchange (p : Ends T ρ C δ a b) (hc : HomCone ρ C) (D : VSplit T ρ)
    (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    {e : Weight r ≃+ Weight r} (he : ActsOnWeights T w e) : e a = b ∧ e b = a := by
  have swap (d : Weight r) (hd : d ∈ FixWeights T ρ C) (hd' : ∃ i : ℤ, d = a + i • δ) :
      e d = a ∨ e d = b := by
    obtain ⟨v,hv,hv0,hwt⟩ := hd
    have hx := hwt.move w hw.1.2 he
    have hx0 := action_ne ρ hv0 w
    have hr := (OnRail.of_weight D hwt hd').move hc w hw.2
    obtain ⟨hm,hp⟩ := D.project_self hx hx0
    exact p.either hc D ⟨_,hc.stable w _ hv,hx0,hx⟩ (hr _ hm (hp.trans_ne hx0))
  obtain ⟨k,hk,heq⟩ := p.dir
  have ha := swap a p.lo ⟨0,by simp⟩
  have hb := swap b p.hi ⟨k,heq⟩
  have hz : e b = e a - k • δ := by
    rw [heq,map_add,map_zsmul,ray_neg p.ne hw hn he,smul_neg,sub_eq_add_neg]
  rcases ha with ha|ha
  · rcases hb with hb|hb
    · exact False.elim (p.different (e.injective (ha.trans hb.symm)))
    · rw [ha,hb] at hz
      have hlt := p.lt
      rw [hz,pair_sub_mul] at hlt
      have hn' := mul_pos hk (pos_pair_self p.ne)
      omega
  · exact ⟨ha,hb.resolve_right (fun h => p.different (e.injective (ha.trans h.symm)))⟩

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

theorem Ends.left_high (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (h : OnRail D δ a x) (hx : x ∈ C) :
    ∀ i ∈ D.S, D.P i x ≠ 0 → i ≠ a → pairing i (-δ) < pairing a (-δ) := by
  intro i hi hn hne
  rw [pair_minus,pair_minus]
  exact neg_lt_neg ((e.bound hc h hx hi hn).1 hne)

theorem Ends.right_high (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (h : OnRail D δ a x) (hx : x ∈ C) :
    ∀ i ∈ D.S, D.P i x ≠ 0 → i ≠ b → pairing i δ < pairing b δ :=
  fun _ hi hn => (e.bound hc h hx hi hn).2

theorem Ends.lo_in (e : Ends T ρ C δ a b) (D : VSplit T ρ) : a ∈ D.S :=
  (D.fixed_cloud C e.lo).1

theorem Ends.hi_in (e : Ends T ρ C δ a b) (D : VSplit T ρ) : b ∈ D.S :=
  (D.fixed_cloud C e.hi).1

theorem Ends.proj_lo (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (h : OnRail D δ a x) (hx : x ∈ C) : D.P a x ∈ C :=
  D.highest hc.closed (hc.t_stable T) x hx a (-δ) (e.lo_in D) (e.left_high hc h hx)

theorem Ends.proj_hi (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (h : OnRail D δ a x) (hx : x ∈ C) : D.P b x ∈ C :=
  D.highest hc.closed (hc.t_stable T) x hx b δ (e.hi_in D) (e.right_high hc h hx)

theorem Ends.cross (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (h : OnRail D δ a x) (hx : x ∈ C) (l : V →ₗ[K] K)
    (hlo : l (D.P a x) ≠ 0) (hhi : l (D.P b x) ≠ 0) :
    ∃ t : SplitPoints r K, l (ρ (torusMon T t) x) = 0 := by
  obtain ⟨P,hP⟩ := D.contract_poly x a (-δ) l
  obtain ⟨Q,hQ⟩ := D.contract_poly x b δ l
  have hL := e.left_high hc h hx
  have hR := e.right_high hc h hx
  have hP0 : P.eval 0 ≠ 0 := by
    rw [← hP,D.contract_zero x a (-δ) (e.lo_in D) hL]
    exact hlo
  have hQ0 : Q.eval 0 ≠ 0 := by
    rw [← hQ,D.contract_zero x b δ (e.hi_in D) hR]
    exact hhi
  let m := (pairing b δ - pairing a δ).toNat
  have hm := e.lt
  have gm (z : Kˣ) : Q.eval (z:K) = (z:K)^m * P.eval (z⁻¹:Kˣ).val := by
    rw [← hP,← hQ,D.contract_eq x b δ hR,D.contract_eq x a (-δ) hL,inv_inv,
      show coEval (-δ) z = coEval δ z⁻¹ by funext i; simp [coEval],
      map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc]
    congr 1
    rw [← Units.val_pow_eq_pow_val,← Units.val_mul,pair_minus,inv_zpow,
      zpow_neg,inv_inv,← zpow_natCast,← zpow_add]
    rw [show (m:ℤ)+pairing a δ = pairing b δ by dsimp [m];omega]
  have hdeg : P.degree ≠ 0 := by
    intro he
    have heq : Q = Polynomial.X^m * Polynomial.C (P.coeff 0) := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine (Set.infinite_univ.sdiff (Set.finite_singleton (0:K))).mono ?_
      intro z hz
      change Q.eval z = Polynomial.eval z _
      rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
      have hz' : P.eval ((Units.mk0 z hz.2)⁻¹ : Kˣ).val = P.coeff 0 := by
        conv_lhs => rw [Polynomial.eq_C_of_degree_le_zero he.le]
        exact Polynomial.eval_C
      exact (gm (Units.mk0 z hz.2)).trans (congrArg ((z^m)*·) hz')
    apply hQ0
    rw [heq,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
       zero_pow (by dsimp [m];omega),zero_mul]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root P hdeg
  have nz : z ≠ 0 := by rintro rfl;exact hP0 hz
  let t := Units.mk0 z nz
  have hv : l (D.contract x a (-δ) t) = 0 := (hP z).trans hz
  rw [D.contract_eq x a (-δ) hL,map_smul,smul_eq_mul] at hv
  exact ⟨_,(mul_eq_zero.mp hv).resolve_left (Units.ne_zero _)⟩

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

theorem Ends.flip_lo (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (D : VSplit T ρ) (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    (hy : VWeight T ρ a y) : VWeight T ρ b (ρ w y) := by
  obtain ⟨φ,hφ⟩ := weight_equiv T w hw.1.2
  rw [← (e.exchange hc D hw hn hφ).1]
  exact hy.move w hw.1.2 hφ

theorem Ends.flip_hi (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (D : VSplit T ρ) (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    (hy : VWeight T ρ b y) : VWeight T ρ a (ρ w y) := by
  obtain ⟨φ,hφ⟩ := weight_equiv T w hw.1.2
  rw [← (e.exchange hc D hw hn hφ).2]
  exact hy.move w hw.1.2 hφ

theorem Ends.both (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    (hx : x ∈ C) (h0 : x ≠ 0) (h : OnRail D δ a x)
    (hx1 : D.P a x ≠ 0) (hx2 : D.P b x ≠ 0) :
    D.P a (ρ w x) ≠ 0 ∧ D.P b (ρ w x) ≠ 0 := by
  have h1 : (w⁻¹).val ∈ rayNorm T δ := (rayNorm T δ).inv_mem hw
  have h2 : (w⁻¹).val ∉ T.t.range := fun h => hn ((Subgroup.inv_mem_iff _).mp h)
  have r := h.move hc w hw.2
  have hz := action_ne ρ h0 w
  have hm := hc.stable w _ hx
  have he : ρ w⁻¹ (ρ w x) = x := by rw [←mul_apply_eq_comp,←map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
  constructor
  · intro hb
    have hwt := e.flip_hi hc D h1 h2 (e.only_hi hc r hm hz hb)
    rw [he] at hwt
    exact e.different (D.project_eq hwt (e.hi_in D) hx2)
  · intro ha
    have hwt := e.flip_lo hc D h1 h2 (e.only_lo hc r hm hz ha)
    rw [he] at hwt
    exact e.different (D.project_eq hwt (e.lo_in D) hx1).symm

theorem Ends.kill_high (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (hu : u.val ∈ posStream T G δ) (hua : u.val ∈ aligned T δ)
    (hy : y ∈ C) (hy0 : y ≠ 0) (hwy : VWeight T ρ a y)
    (hub : D.P b (ρ u y) ≠ 0) (hx : x ∈ C) (h : OnRail D δ a x)
    (hx1 : D.P a x ≠ 0) (hx2 : D.P b x ≠ 0) :
    ∃ t : SplitPoints r K, VWeight T ρ a (ρ u (ρ (torusMon T t) x)) := by
  let v := D.P b (ρ u y)
  have hy' : ρ u y ∈ C := hc.stable u _ hy
  have hv : v ∈ C := e.proj_hi hc (D.align_rail hc _ hua hwy) hy'
  have hvw : VWeight T ρ b v := D.is_weight (e.hi_in D) _
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K (show v ≠ 0 from hub)
  let L : V →ₗ[K] K := l.comp ((D.P b).comp (ρ u))
  have h1 : L (D.P a x) ≠ 0 := by
    obtain ⟨z,hz⟩ := (hc.vertex D a e.lo).2 y hy hy0 hwy
      _ (e.proj_lo hc h hx) (D.is_weight (e.lo_in D) _)
    have hzne : z ≠ 0 := fun eq => hx1 (by rw [hz,eq,zero_smul])
    rw [hz,map_smul,smul_eq_mul,show L y = 1 from hl,mul_one]
    exact hzne
  have h2 : L (D.P b x) ≠ 0 := by
    obtain ⟨z,hz⟩ := (hc.vertex D b e.hi).2 v hv hub hvw
      _ (e.proj_hi hc h hx) (D.is_weight (e.hi_in D) _)
    have hzne : z ≠ 0 := fun eq => hx2 (by rw [hz,eq,zero_smul])
    have he := e.fix_upper hc D hu hua hv hvw
    have hL : L v = 1 := by
      change l (D.P b (ρ u v)) = 1
      rw [he,(D.project_self hvw hub).2,hl]
    rw [hz,map_smul,smul_eq_mul,hL,mul_one]
    exact hzne
  obtain ⟨t,ht⟩ := e.cross hc h hx L h1 h2
  have hT : (torusMon T t).val ∈ aligned T δ := torus_aligned T δ ⟨_,rfl⟩
  have hZ := (h.move hc _ hT).move hc _ hua
  have hz := hc.stable u _ (hc.stable (torusMon T t) _ hx)
  have hx0 : x ≠ 0 := fun e => hx1 (by rw [e,map_zero])
  have hn := action_ne ρ (action_ne ρ hx0 (torusMon T t)) u
  refine ⟨t,e.only_lo hc hZ hz hn ?_⟩
  obtain ⟨c,he⟩ := (hc.vertex D b e.hi).2 v hv hub hvw
    _ (e.proj_hi hc hZ hz) (D.is_weight (e.hi_in D) _)
  change l (D.P b (ρ u (ρ (torusMon T t) x))) = 0 at ht
  rw [he,map_smul,hl,smul_eq_mul,mul_one] at ht
  rw [he,ht,zero_smul]

theorem Ends.switch (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    (hu : u.val ∈ posStream T G δ) (hua : u.val ∈ aligned T δ)
    (hy : y ∈ C) (hy0 : y ≠ 0) (hwy : VWeight T ρ a y)
    (hub : D.P b (ρ u y) ≠ 0) :
    ∃ t : SplitPoints r K, VWeight T ρ b (ρ (w⁻¹ * (u * torusMon T t) * w * u) y) := by
  have hv : D.P a (ρ u y) ≠ 0 := by
    rw [D.path_low hc.hr e.ne hu hwy (e.lo_in D) le_rfl,(D.project_self hwy hy0).2]
    exact hy0
  have hux := hc.stable u _ hy
  have r := D.align_rail hc u hua hwy
  obtain ⟨hx1,hx2⟩ := e.both hc hw hn hux (action_ne ρ hy0 u) r hv hub
  obtain ⟨t,ht⟩ := e.kill_high hc hu hua hy hy0 hwy hub
    (hc.stable w _ hux) (r.move hc w hw.2) hx1 hx2
  refine ⟨t,?_⟩
  simp only [map_mul,mul_apply_eq_comp]
  exact e.flip_lo hc D (w := w⁻¹) ((rayNorm T δ).inv_mem hw)
    (fun h => hn ((Subgroup.inv_mem_iff _).mp h)) ht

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

theorem no_double_fix (D : VSplit T ρ) (hc : HomCone ρ C) (hδ : δ ≠ 0)
    {w u : G} (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    (hu : u.val ∈ posStream T G δ) (hua : u.val ∈ aligned T δ)
    (hy : y ∈ C) (hy0 : y ≠ 0) (hwy : VWeight T ρ a y) (hm : u.val ∉ LineStab ρ y)
    (_hv : v ∈ C) (hv0 : v ≠ 0) (hwv : VWeight T ρ c v) (hwm : w.val ∉ LineStab ρ v)
    (hf : u.val ∈ LineStab ρ v) (hf' : u.val ∈ LineStab ρ (ρ w v)) : False := by
  obtain ⟨b,e,hb⟩ := D.moved_high hc hδ hu hua hy hy0 hwy hm
  obtain ⟨t,ht⟩ := e.switch hc hw hn hu hua hy hy0 hwy hb
  let g := w⁻¹ * (u * torusMon T t) * w * u
  have hg : VWeight T ρ b (ρ g y) := ht
  have hg0 : ρ g y ≠ 0 := action_ne ρ hy0 _
  have hgY : g.val ∉ LineStab ρ y := by
    intro hh
    obtain ⟨l,hl⟩ := (mem_lineStab ρ y g).mp hh
    exact e.different (VWeight.unique (hl.symm ▸ hwy.scaled l) hg hg0)
  have hgV : g.val ∈ LineStab ρ v := by
    obtain ⟨φ,hφ⟩ := weight_equiv T w hw.1.2
    have hfix : (torusMon T t).val ∈ LineStab ρ (ρ w v) :=
      (hwv.move w hw.1.2 hφ).stab ⟨_,rfl⟩
    have hh : (u * torusMon T t).val ∈ LineStab ρ (ρ w v) :=
      (LineStab ρ (ρ w v)).mul_mem hf' hfix
    have e' := (stab_translates ρ (v:=v) (w:=ρ w v) one_ne_zero w
      (one_smul K _).symm (u * torusMon T t)).mp hh
    exact (LineStab ρ v).mul_mem e' hf
  let L := LineStab ρ v ⊓ LineStab ρ y
  have hcL : ZClosed L := by
    intro x hx
    exact ⟨lineStab_closed ρ hc.hc hc.hr v hv0 _ (fun p h => hx p fun g hg => h g hg.1),
      lineStab_closed ρ hc.hc hc.hr y hy0 _ (fun p h => hx p fun g hg => h g hg.2)⟩
  have hl : L ≤ G := inf_le_left.trans (LineStab_le ρ v)
  have htL : T.t.range ≤ L := le_inf hwv.stab hwy.stab
  have hgt (r : SplitPoints r K) : g.val⁻¹ * T.t r * g.val ∈ L := by
    refine ⟨(LineStab ρ v).mul_mem ((LineStab ρ v).mul_mem
      ((LineStab ρ v).inv_mem hgV) (hwv.stab ⟨r,rfl⟩)) hgV, ?_⟩
    exact (stab_translates ρ (v:=y) (w:=ρ g y) one_ne_zero g
      (one_smul K _).symm (torusMon T r)).mp (hg.stab ⟨r,rfl⟩)
  have hga : g.val ∈ aligned T δ := by
    let S := aligned T δ
    have ht : (torusMon T t).val ∈ S := torus_aligned T δ ⟨_,rfl⟩
    exact S.mul_mem (S.mul_mem (S.mul_mem (S.inv_mem hw.2)
      (S.mul_mem hua ht)) hw.2) hua
  obtain ⟨z,hz,d,hd,hzd⟩ := ray_lift T δ L hcL hl htL _ g.property hga hgt
  have hzv : z ∈ LineStab ρ v := by
    rw [← hzd] at hgV
    exact (Subgroup.mul_mem_cancel_right (LineStab ρ v) hd.1).mp hgV
  rcases ray_cosets T δ hδ hw hn hz with hz'|⟨q,hq⟩
  · apply hgY
    rw [← hzd]
    exact (LineStab ρ y).mul_mem (hwy.stab hz') hd.2
  · apply hwm
    rw [← hq] at hzv
    exact (Subgroup.mul_mem_cancel_right (LineStab ρ v) (hwv.stab ⟨q,rfl⟩)).mp hzv

end
end FL
end
