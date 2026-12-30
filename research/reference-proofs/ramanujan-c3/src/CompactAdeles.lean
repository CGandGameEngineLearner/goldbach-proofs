import Conjectures.GeneralizedRamanujan.CompactLocalIntegers

/- EDGE-Public IV C3. Uniform support and compact representatives.
https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/function-field-ramanujan-and-reciprocity -/

section SourceAdditive
open Filter Topology
open scoped Pointwise
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {F : Type} [Field F] (v : Place F) [DecidableEq (Place F)]

theorem continuous_singleLocal : Continuous (singleLocal v) := by
  let B (w : Place F) := (LocalIntegers w : Set (LocalField w))
  let S := {w : Place F | w ≠ v}
  have hS : cofinite ≤ 𝓟 S := by
    rw [le_principal_iff]
    exact eventually_cofinite_ne v
  let e (t : LocalField v) : RestrictedProduct LocalField B (𝓟 S) :=
    ⟨(singleLocal v t).val,by
      rw [eventually_principal]
      intro w h
      change singleLocal v t w ∈ LocalIntegers w
      rw [singleLocal_other v t h]
      exact zero_mem _⟩
  change Continuous (RestrictedProduct.inclusion LocalField B hS ∘ e)
  apply (RestrictedProduct.continuous_inclusion hS).comp
  rw [RestrictedProduct.continuous_rng_of_principal]
  apply continuous_pi
  intro w
  change Continuous (fun t => singleLocal v t w)
  by_cases h : w = v
  · subst w
    simp
    exact continuous_id
  · simp only [singleLocal_other v _ h]
    exact continuous_const

def integerBox (F : Type) [Field F] : Set (Adeles F) :=
  {x | ∀ w, x w ∈ LocalIntegers w}

omit [DecidableEq (Place F)] in
theorem box_properties (hc : ∀ w : Place F, IsCompact (LocalIntegers w : Set (LocalField w))) :
    IsCompact (integerBox F) ∧ IsOpen (integerBox F) := by
  let B (w : Place F) := (LocalIntegers w : Set (LocalField w))
  have h (w) : IsOpen (B w) := Valued.isOpen_valuationSubring _
  have : ∀ w, CompactSpace (B w) := fun w => isCompact_iff_compactSpace.mp (hc w)
  have he : integerBox F = Set.range (RestrictedProduct.structureMap LocalField B cofinite) := by
    rw [RestrictedProduct.range_structureMap]
    rfl
  rw [he]
  have ho := RestrictedProduct.isOpenEmbedding_structureMap h
  exact ⟨isCompact_range ho.continuous,ho.isOpen_range⟩

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem additive_cover (hc : ∀ w : Place F, IsCompact (LocalIntegers w : Set (LocalField w)))
    (C : Set (LocalField v)) (hC : IsCompact C)
    (hs : ∀ t : LocalField v, ∃ r : F, (∀ w : Place F, w ≠ v → embedLocal w r ∈ LocalIntegers w)
      ∧ t - embedLocal v r ∈ C) :
    ∃ D : Set (Adeles F), IsCompact D ∧ ∀ x, ∃ a : F, x - globalDiagonal k a ∈ D := by
  obtain ⟨hb,ho⟩ := box_properties hc
  refine ⟨integerBox F + (singleLocal v '' C),hb.add (hC.image (continuous_singleLocal v)),fun x => ?_⟩
  have hz : x - x ∈ integerBox F := by
    rw [sub_self]
    exact fun _ => zero_mem _
  obtain ⟨y,⟨_,⟨a,rfl⟩,t,rfl⟩,hy⟩ := (adelicStrongApproximation v k).exists_mem_open
    (ho.preimage (continuous_const.sub continuous_id : Continuous (fun y => x - y))) ⟨x,hz⟩
  obtain ⟨r,hr,ht⟩ := hs t
  refine ⟨a+r,x - (globalDiagonal k a + singleLocal v t) -
      (globalDiagonal k r - singleLocal v (embedLocal v r)),?_,
      singleLocal v (t - embedLocal v r),⟨_,ht,rfl⟩,?_⟩
  · intro w
    apply sub_mem (show (x - (globalDiagonal k a + singleLocal v t)) w ∈ LocalIntegers w from hy w)
    change embedLocal w r - singleLocal v (embedLocal v r) w ∈ LocalIntegers w
    by_cases h : w = v
    · subst w
      rw [singleLocal_at,sub_self]
      exact zero_mem _
    · rw [singleLocal_other v _ h,sub_zero]
      exact hr w h
  · rw [map_add,map_sub]
    abel
end
end ResearchSupport.Defs.Ramanujan
end SourceAdditive

section SourceDigits
open Filter Topology
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {F L : Type} [Field F] [Field L] [TopologicalSpace L] [IsTopologicalRing L]
    {R : Subring F} (e : F →+* L) (B : AddSubgroup L)

lemma digits (hd : DenseRange e) (hc : IsCompact (B : Set L)) (ho : IsOpen (B : Set L))
    (a : F) [IsFractionRing R F] :
    ∃ d : F, d ≠ 0 ∧ ∀ u ∈ B, ∃ r ∈ R, ∃ z ∈ B, e d * (e a * u) = e r + e d * z := by
  let O := fun b : F => {x : L | x - e b ∈ B}
  have hop (b : F) : IsOpen (O b) := ho.preimage (continuous_id.sub continuous_const)
  have cov : (fun x => e a * x) '' (B : Set L) ⊆ ⋃ b : F, O b := by
    intro y _
    have h : y - y ∈ B := by rw [sub_self]; exact B.zero_mem
    obtain ⟨_,⟨b,rfl⟩,hb⟩ := (show Dense (Set.range e) from hd).exists_mem_open
      (ho.preimage (continuous_const.sub continuous_id : Continuous (fun x => y-x))) ⟨y,h⟩
    exact Set.mem_iUnion.mpr ⟨b,hb⟩
  obtain ⟨s,hs⟩ := (hc.image (continuous_const.mul continuous_id : Continuous (fun x => e a*x))).elim_finite_subcover O hop cov
  obtain ⟨d,he⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) s (id : F → F)
  refine ⟨d.val.val,?_,fun u hu => ?_⟩
  · exact fun h => (nonZeroDivisors.ne_zero d.property) (Subtype.ext h)
  · obtain ⟨b,hb⟩ := Set.mem_iUnion.mp (hs ⟨u,hu,rfl⟩)
    obtain ⟨hi,hz⟩ := Set.mem_iUnion.mp hb
    obtain ⟨r,hr⟩ := he b hi
    change r.val = d.val.val * b at hr
    exact ⟨r,r.property,_,hz,by change _ = e r.val + e d.val.val * (e a*u-e b); rw [hr,map_mul]; ring⟩

lemma approximate [IsFractionRing R F] (hd : DenseRange e)
    (hc : IsCompact (B : Set L)) (ho : IsOpen (B : Set L))
    (a : F) (ha : a ∈ R) (he : ∀ x : L, ∃ n : ℕ, ∃ u ∈ B, x = e a ^ n * u) :
    ∃ C : Set L, IsCompact C ∧ ∀ x : L, ∃ r ∈ R, x - e r ∈ C := by
  obtain ⟨d,hd',h⟩ := digits (R := R) e B hd hc ho a
  have hz := (map_ne_zero e).mpr hd'
  refine ⟨(fun x => e d * x) '' (B : Set L),hc.image (continuous_const.mul continuous_id),fun x => ?_⟩
  obtain ⟨n,u,hu,hx⟩ := he (x / e d)
  have aux (m : ℕ) : ∃ r ∈ R, ∃ z ∈ B, e d * (e a ^ m * u) = e r + e d * z := by
    induction m with
    | zero => exact ⟨0,R.zero_mem,u,hu,by simp⟩
    | succ m ih =>
      obtain ⟨r,hr,z,hz,hz'⟩ := ih
      obtain ⟨s,hs,v,hv,hv'⟩ := h z hz
      refine ⟨a*r+s,R.add_mem (R.mul_mem ha hr) hs,v,hv,?_⟩
      rw [map_add,map_mul,pow_succ]
      linear_combination e a * hz' + hv'
  obtain ⟨r,hr,z,hz',eq⟩ := aux n
  rw [← hx,mul_div_cancel₀ _ hz] at eq
  exact ⟨r,hr,z,hz',by rw [eq];ring⟩
end
end ResearchSupport.Defs.Ramanujan
end SourceDigits

section SourceLocalCover
open IsDedekindDomain
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {F : Type} [Field F] (v : Place F)

lemma embed_integral (x : F) : embedLocal v x ∈ LocalIntegers v ↔ x ∈ v.val := by
  change Valued.v (UniformSpace.Completion.coe' ((WithVal.equiv v.val.valuation).symm x)) ≤ 1 ↔ _
  rw [Valued.valuedCompletion_apply]
  exact v.val.valuation_le_one_iff x

lemma embed_dense : DenseRange (embedLocal v) := by
  intro x
  have he : Set.range (embedLocal v) = Set.range
      (UniformSpace.Completion.coe' : WithVal v.val.valuation → LocalField v) := by
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨(WithVal.equiv v.val.valuation).symm a,rfl⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨b,rfl⟩ := (WithVal.equiv v.val.valuation).symm.surjective a
      exact ⟨b,rfl⟩
  rw [he]
  exact UniformSpace.Completion.denseRange_coe x

lemma multiples {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] [Valued L Γ]
    (hc : IsCompact (Valued.integer L : Set L)) {a : L} (ha : a ∉ Valued.integer L)
    (x : L) : ∃ n : ℕ, ∃ u ∈ Valued.integer L, x = a ^ n * u := by
  let V := (Valued.v : Valuation L Γ)
  have h : 1 < V a := lt_of_not_ge ha
  have hp := lt_trans zero_lt_one h
  have hn : a ≠ 0 := by intro he; rw [he,map_zero] at hp;exact lt_irrefl _ hp
  have := Valued.integer.mulArchimedean_mrange_of_isCompact_integer hc
  let A : MonoidHom.mrange V := ⟨V a,a,rfl⟩
  let X : MonoidHom.mrange V := ⟨V x,x,rfl⟩
  obtain ⟨n,hn'⟩ := MulArchimedean.arch X (show 1 < A from h)
  refine ⟨n,x/a^n,?_,(mul_div_cancel₀ x (pow_ne_zero n hn)).symm⟩
  change V (x / a^n) ≤ 1
  rw [map_div₀,map_pow,div_le_one₀ (pow_pos hp n)]
  exact hn'

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
include k in
theorem local_cover (hc : IsCompact (LocalIntegers v : Set (LocalField v))) :
    ∃ C : Set (LocalField v), IsCompact C ∧ ∀ t : LocalField v, ∃ r : F,
      (∀ w : Place F, w ≠ v → embedLocal w r ∈ LocalIntegers w) ∧ t - embedLocal v r ∈ C := by
  let _ := v.property
  obtain ⟨R,hR,hf,b,hb⟩ := arbitraryPlaceChart k F v.val
  obtain ⟨a,ha,hg⟩ := existsOnlyPole k F v.val
  have h : a ∈ R := by
    have he := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := R) F a (fun i => by
      have := hg (b i).val (b i).property.1 (b i).property.2
      rw [hb] at this
      exact this)
    obtain ⟨z,hz⟩ := he
    exact (show z.val = a from hz) ▸ z.property
  have hn : embedLocal v a ∉ LocalIntegers v := fun e => ha ((embed_integral v a).mp e)
  obtain ⟨C,hC,hh⟩ := approximate (embedLocal v) (LocalIntegers v).toSubring.toAddSubgroup
    (embed_dense v) hc (Valued.isOpen_valuationSubring _) a h (multiples hc hn)
  refine ⟨C,hC,fun t => ?_⟩
  obtain ⟨r,hr,ht⟩ := hh t
  refine ⟨r,fun w hw => ?_,ht⟩
  rw [embed_integral]
  obtain ⟨i,hi⟩ := b.surjective ⟨w.val,w.property,fun e => hw (Subtype.ext e)⟩
  have hi' : (b i).val = w.val := congrArg Subtype.val hi
  rw [← hi',hb]
  exact i.valuation_le_one (K := F) (⟨r,hr⟩ : R)

theorem global_cover (hc : ∀ w : Place F, IsCompact (LocalIntegers w : Set (LocalField w))) :
    ∃ D : Set (Adeles F), IsCompact D ∧ ∀ x, ∃ a : F, x - globalDiagonal k a ∈ D := by
  classical
  by_cases he : Nonempty (Place F)
  · obtain ⟨w⟩ := he
    obtain ⟨C,hC,h⟩ := local_cover w k (hc w)
    exact additive_cover w k hc C hC h
  · refine ⟨{0},isCompact_singleton,fun x => ⟨0,?_⟩⟩
    exact Set.mem_singleton_iff.mpr (RestrictedProduct.ext _ _ fun w => (he ⟨w⟩).elim)
end
end ResearchSupport.Defs.Ramanujan
end SourceLocalCover

section SourceTower
open scoped Pointwise
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {A : Type} [Group A] [TopologicalSpace A] (Γ : Subgroup A)

/-- An adelic filtration by additive quotients, with rational lifts and continuous sections. -/
inductive AdditiveSteps : Subgroup A → Prop
  | trivial : AdditiveSteps ⊥
  | extend (G N : Subgroup A) (p : G →* Multiplicative (Adeles F))
      (s : Adeles F → A)
      (ker : p.ker.map G.subtype = N)
      (cont : Continuous s)
      (sec : ∀ x, ∃ h : s x ∈ G, p ⟨s x,h⟩ = Multiplicative.ofAdd x)
      (rat : ∀ r : F, ∃ y : G, y.val ∈ Γ ∧ p y = Multiplicative.ofAdd (globalDiagonal k r))
      (prev : AdditiveSteps N) : AdditiveSteps G

variable [IsTopologicalGroup A]
theorem steps_cover {G : Subgroup A}
    (hs : AdditiveSteps (F := F) k Γ G)
    (hc : ∀ w : Place F, IsCompact (LocalIntegers w : Set (LocalField w))) :
    ∃ C : Set A, IsCompact C ∧ ∀ x ∈ G, ∃ y ∈ Γ, x * y ∈ C := by
  obtain ⟨D,hD,hd⟩ := global_cover k hc
  induction hs with
  | trivial =>
    refine ⟨{1},isCompact_singleton,fun x hx => ⟨1,Γ.one_mem,?_⟩⟩
    simp [Subgroup.mem_bot.mp hx]
  | extend G N p s ker cont sec rat _ ih =>
    obtain ⟨C,hC,h⟩ := ih
    let f : G →* Multiplicative (Adeles F) := p
    refine ⟨s '' D * C,(hD.image cont).mul hC,fun x hx => ?_⟩
    let X : G := ⟨x,hx⟩
    obtain ⟨r,hr⟩ := hd (f X).toAdd
    obtain ⟨y,hy,ey⟩ := rat (-r)
    let t := (f X).toAdd - globalDiagonal k r
    obtain ⟨ht,et⟩ := sec t
    let z : G := ⟨s t,ht⟩
    have eq : f z = f X * f y := by
      change p z = f X * p y
      rw [ey,map_neg]
      exact et.trans (congrArg Multiplicative.ofAdd (sub_eq_add_neg _ _))
    have hn : (z⁻¹ * (X*y)).val ∈ N := by
      rw [← ker]
      refine ⟨z⁻¹ * (X*y),?_,rfl⟩
      change f (z⁻¹ * (X*y)) = 1
      rw [map_mul,map_inv,map_mul,eq,inv_mul_cancel]
    obtain ⟨w,hw,ew⟩ := h _ hn
    refine ⟨y.val*w,Γ.mul_mem hy hw,s t,⟨t,hr,rfl⟩,_,ew,?_⟩
    change s t * ((s t)⁻¹ * (x * y.val) * w) = x * (y.val*w)
    group
end
end ResearchSupport.Defs.Ramanujan
end SourceTower
