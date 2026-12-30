import Part03

section SourceReynoldsMean
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module MeasureTheory TopologicalSpace
variable {C V : Type} [TopologicalSpace C] [CompactSpace C] [MeasurableSpace C]
    [BorelSpace C] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (μ : Measure C) [IsProbabilityMeasure μ] (F : C → Module.End ℂ V)

def Weak (F : C → Module.End ℂ V) : Prop :=
  ∀ (x : V) (l : Dual ℂ V), Continuous (fun a => l (F a x))

omit [CompactSpace C] [MeasurableSpace C] [BorelSpace C] in
theorem weak_comp {D : C → Module.End ℂ V} (h : Weak F) (hd : Weak D) :
    Weak (fun a => (F a).comp (D a)) := by
  intro x l
  let b := Module.finBasis ℂ V
  have e (a : C) : l (F a (D a x)) =
      ∑ i, b.coord i (D a x) * l (F a (b i)) := by
    conv => lhs; rw [← b.sum_repr (D a x)]
    simp only [map_sum, map_smul, Basis.coord_apply,smul_eq_mul]
  exact (continuous_finsetSum _ fun i _ => (hd x (b.coord i)).mul (h (b i) l)).congr
    (fun a => (e a).symm)

variable (h : Weak F)
omit [FiniteDimensional ℂ V] in
include h in
theorem coeff_integrable (x : V) (l : Dual ℂ V) :
    Integrable (fun a => l (F a x)) μ :=
  (h x l).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def meanDual (h : Weak F) (x : V) : Dual ℂ (Dual ℂ V) where
  toFun l := ∫ a, l (F a x) ∂μ
  map_add' l m := integral_add (coeff_integrable μ F h x l) (coeff_integrable μ F h x m)
  map_smul' c l := integral_smul c (fun a => l (F a x))

def mean (h : Weak F) : Module.End ℂ V :=
  (Module.evalEquiv ℂ V).symm.toLinearMap.comp ({
    toFun := meanDual μ F h
    map_add' := by
      intro x y
      apply LinearMap.ext
      intro l
      change (∫ a, l (F a (x+y)) ∂μ) = (∫ a, l (F a x) ∂μ) + ∫ a, l (F a y) ∂μ
      simp only [map_add]
      exact integral_add (coeff_integrable μ F h x l) (coeff_integrable μ F h y l)
    map_smul' := by
      intro c x
      apply LinearMap.ext
      intro l
      change (∫ a, l (F a (c • x)) ∂μ) = c • ∫ a, l (F a x) ∂μ
      simp only [map_smul]
      exact integral_smul _ _ } : V →ₗ[ℂ] Dual ℂ (Dual ℂ V))

theorem mean_apply (h : Weak F) (x : V) (l : Dual ℂ V) :
    l (mean μ F h x) = ∫ a, l (F a x) ∂μ :=
  Module.apply_evalEquiv_symm_apply ℂ V l (meanDual μ F h x)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsMean


section SourceReynoldsProjection
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module MeasureTheory TopologicalSpace
variable {C V : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
  [CompactSpace C] [MeasurableSpace C] [BorelSpace C]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (μ : Measure C) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  (ρ : C →* Module.End ℂ V) (P : Module.End ℂ V)

def conjugates (a : C) := (ρ a).comp (P.comp (ρ a⁻¹))

omit [CompactSpace C] [MeasurableSpace C] [BorelSpace C] in
theorem weak_conjugates (h : Weak ρ) : Weak (conjugates ρ P) :=
  weak_comp ρ h (fun x l => (h x (l.comp P)).comp continuous_inv)

omit [IsTopologicalGroup C] [μ.IsMulLeftInvariant] in
theorem mean_projects (U : Submodule ℂ V) (hs : ∀ a x, x ∈ U → ρ a x ∈ U)
    (hp : ∀ x, P x ∈ U) (hf : ∀ x ∈ U, P x = x) (hc : Weak (conjugates ρ P)) :
    (∀ x, mean μ _ hc x ∈ U) ∧ ∀ x ∈ U, mean μ _ hc x = x := by
  constructor
  · intro x
    by_contra hn
    obtain ⟨l,hl,hz⟩ := Averaging.separate_one hn
    rw [mean_apply] at hl
    have e (a : C) : l (conjugates ρ P a x) = 0 := hz _ (hs a _ (hp _))
    simp [e] at hl
  intro x hx
  apply (Module.evalEquiv ℂ V).injective
  apply LinearMap.ext
  intro l
  change l (mean μ _ hc x) = l x
  have e (a : C) : conjugates ρ P a x = x := by
    change ρ a (P (ρ a⁻¹ x)) = x
    rw [hf _ (hs _ _ hx),← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
    rfl
  rw [mean_apply]
  simp [e]

theorem mean_equivariant (hc : Weak (conjugates ρ P)) (g : C) (x : V) :
    mean μ _ hc (ρ g x) = ρ g (mean μ _ hc x) := by
  apply (Module.evalEquiv ℂ V).injective
  apply LinearMap.ext
  intro l
  change l (mean μ _ hc (ρ g x)) = (l.comp (ρ g)) (mean μ _ hc x)
  rw [mean_apply,mean_apply,← integral_mul_left_eq_self _ g]
  apply integral_congr_ae
  filter_upwards with a
  change l (ρ (g*a) (P (ρ (g*a)⁻¹ (ρ g x)))) = l (ρ g (ρ a (P (ρ a⁻¹ x))))
  have he : ρ (g*a)⁻¹ (ρ g x) = ρ a⁻¹ x := by
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  rw [he,map_mul,mul_apply_eq_comp]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsProjection


section SourceReynoldsCompact
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module MeasureTheory TopologicalSpace
variable {C V : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
  [CompactSpace C] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem compact_complement (ρ : C →* Module.End ℂ V) (h : Weak ρ)
    (U : Submodule ℂ V) (hs : ∀ a x, x ∈ U → ρ a x ∈ U) :
    ∃ W : Submodule ℂ V, IsCompl U W ∧ ∀ a x, x ∈ W → ρ a x ∈ W := by
  let _ := borel C
  have : BorelSpace C := ⟨rfl⟩
  let μ := Measure.haarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts C)
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  obtain ⟨P,hp,hf⟩ := Averaging.lin_projection U
  have hc := weak_conjugates ρ P h
  let T := mean μ _ hc
  obtain ⟨hr,hi⟩ := mean_projects μ ρ P U hs hp hf hc
  refine ⟨LinearMap.ker T,⟨Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr ?_⟩,?_⟩
  · intro x hx h0
    exact (hi x hx).symm.trans h0
  · apply top_unique
    intro x _
    refine Submodule.mem_sup.mpr ⟨T x,hr x,x - T x,?_,add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker,map_sub]
    exact sub_eq_zero.mpr (hi _ (hr x)).symm
  · intro a x hx
    rw [LinearMap.mem_ker] at hx ⊢
    exact (mean_equivariant μ ρ P hc a x).trans (by change ρ a (T x) = 0; rw [hx,map_zero])

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsCompact


section SourceReynoldsRead
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

def readAt (W : Submodule ℂ (regularTuples G n)) (t : Fin n → G) : Dual ℂ W :=
  (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n → G => ℂ) t).comp
    ((regularTuples G n).val.toLinearMap.comp W.subtype)

theorem span_dual {X V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (l : X → Dual ℂ V) (hl : ∀ v, (∀ x, l x v = 0) → v = 0) :
    Submodule.span ℂ (Set.range l) = ⊤ := by
  let U := Submodule.span ℂ (Set.range l)
  have hz : U.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    exact hl g (fun x => ((Submodule.mem_dualCoannihilator g).mp hg) _
      (Submodule.subset_span (Set.mem_range_self x)))
  change U = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := U),hz]
  simp

set_option synthInstance.maxHeartbeats 60000 in
theorem read_span (W : Submodule ℂ (regularTuples G n)) [FiniteDimensional ℂ W] :
    Submodule.span ℂ (Set.range (readAt W)) = ⊤ :=
  span_dual (V := ↥W) (readAt W) (fun _ h => Subtype.ext (Subtype.ext (funext h)))

variable [Module.Finite ℂ A]
theorem regular_shift (f : regularTuples G n) (t : Fin n → G) :
    (fun g : Fin 2 → G => (doubleShift (g 0)⁻¹ (g 1) f).val t) ∈ regularTuples G 2 := by
  let s := fun (g : Fin 2 → G) i => (g 0)⁻¹ * t i * g 1
  have hs (i : Fin n) : RegularSlot (fun g => s g i) := by
    have hc : RegularSlot (fun _ : Fin 2 → G => t i) :=
      ⟨fun l => (regularTuples G 2).algebraMap_mem (l (t i).val.val),
       fun l => (regularTuples G 2).algebraMap_mem (l ((t i).val⁻¹).val)⟩
    exact (((RegularSlot.coord 0).inv).mul hc).mul (RegularSlot.coord 1)
  change f.val ∘ s ∈ regularTuples G 2
  obtain ⟨p,hp⟩ := f.property
  rw [← hp]
  exact regular_substitute hs p

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsRead


section SourceReynoldsShift
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

abbrev inside (G J : Subgroup Aˣ) := J.comap G.subtype

def shiftPair {W : Submodule ℂ (regularTuples G n)} (hs : DoubleStable J W) :
    (Fin 2 → inside G J) →* Module.End ℂ W where
  toFun a := {
    toFun x := ⟨doubleShift (a 0).val⁻¹ (a 1).val x.val,
      hs _ _ (J.inv_mem (a 0).property) (a 1).property _ x.property⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    funext t
    change x.val.val (fun i => (1 : G)⁻¹ * t i * 1) = x.val.val t
    simp
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    funext t
    change x.val.val (fun i => ((a 0).val * (b 0).val)⁻¹ * t i * ((a 1).val * (b 1).val)) =
      x.val.val (fun i => (b 0).val⁻¹ * ((a 0).val⁻¹ * t i * (a 1).val) * (b 1).val)
    simp only [mul_inv_rev,mul_assoc]

variable [Module.Finite ℂ A]

theorem shift_coeff {W : Submodule ℂ (regularTuples G n)} [FiniteDimensional ℂ W]
    (hs : DoubleStable J W) (x : W) (l : Dual ℂ W) :
    ∃ f : regularTuples G 2, ∀ a : Fin 2 → inside G J,
      f.val (fun i => (a i).val) = l (shiftPair hs a x) := by
  have hl : l ∈ Submodule.span ℂ (Set.range (readAt W)) := by rw [read_span]; trivial
  induction hl using Submodule.span_induction with
  | mem m h =>
    obtain ⟨t,rfl⟩ := h
    exact ⟨⟨_,regular_shift x.val t⟩,fun a => rfl⟩
  | zero => exact ⟨0, fun _ => rfl⟩
  | add u v _ _ hu hv =>
    obtain ⟨f,hf⟩ := hu
    obtain ⟨g,hg⟩ := hv
    exact ⟨f+g,fun a => congrArg₂ (· + ·) (hf a) (hg a)⟩
  | smul c u _ hu =>
    obtain ⟨f,hf⟩ := hu
    exact ⟨c • f,fun a => congrArg (c • ·) (hf a)⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsShift


section SourceReynoldsDensity
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}


structure CompactForm (G J : Subgroup Aˣ) where
  C : Type
  [grp : Group C]
  [top : TopologicalSpace C]
  [tg : IsTopologicalGroup C]
  [compact : CompactSpace C]
  incl : C →* inside G J
  continuous : ∀ f : regularTuples G 2,
    Continuous (fun a : Fin 2 → C => f.val (fun i => (incl (a i)).val))
  dense : ∀ f : regularTuples G 2, (∀ a : Fin 2 → C, f.val (fun i => (incl (a i)).val) = 0) →
    ∀ a : Fin 2 → inside G J, f.val (fun i => (a i).val) = 0

attribute [instance] CompactForm.grp CompactForm.top CompactForm.tg CompactForm.compact
variable (D : CompactForm G J)

def pairMap : (Fin 2 → D.C) →* (Fin 2 → inside G J) where
  toFun a i := D.incl (a i)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

variable [Module.Finite ℂ A] {W : Submodule ℂ (regularTuples G n)} [FiniteDimensional ℂ W]
  (hs : DoubleStable J W)

set_option synthInstance.maxHeartbeats 60000 in
theorem weak_shift : Weak (V := ↥W) (C := Fin 2 → D.C) ((shiftPair hs).comp (pairMap D)) := by
  intro x l
  obtain ⟨f,hf⟩ := shift_coeff hs x l
  exact (D.continuous f).congr fun a => hf (pairMap D a)

set_option synthInstance.maxHeartbeats 60000 in
theorem stable_extension (V : Submodule ℂ W)
    (h : ∀ a x, x ∈ V → shiftPair hs (pairMap D a) x ∈ V) :
    ∀ a x, x ∈ V → shiftPair hs a x ∈ V := by
  intro a x hx
  by_contra hn
  obtain ⟨l,hl,hz⟩ := Averaging.separate_one (E := ↥W) (U := V) (x := shiftPair hs a x) hn
  obtain ⟨f,hf⟩ := shift_coeff hs x l
  have he := D.dense f (fun b => (hf (pairMap D b)).trans (hz _ (h b x hx))) a
  exact one_ne_zero (hl.symm.trans ((hf a).symm.trans he))

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsDensity


section SourceReynoldsLift
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}


theorem lift_complement {E : Type} [AddCommGroup E] [Module ℂ E]
    (W U : Submodule ℂ E) (h : U ≤ W) (V : Submodule ℂ W)
    (hv : IsCompl (U.comap W.subtype) V) :
    Disjoint U (V.map W.subtype) ∧ U ⊔ V.map W.subtype = W := by
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro _ hx ⟨x,hx',rfl⟩
    exact congrArg Subtype.val (Submodule.disjoint_def.mp hv.disjoint x hx hx')
  · apply le_antisymm (sup_le h ?_)
    · intro x hx
      have htop : (⟨x,hx⟩ : W) ∈ U.comap W.subtype ⊔ V := by
        rw [hv.sup_eq_top]; trivial
      obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp htop
      exact Submodule.mem_sup.mpr ⟨a.val,ha,b.val,⟨b,hb,rfl⟩,congrArg Subtype.val he⟩
    · rintro _ ⟨x,_,rfl⟩
      exact x.property

theorem lift_stable {W : Submodule ℂ (regularTuples G n)} (hs : DoubleStable J W)
    (V : Submodule ℂ W) (hv : ∀ a x, x ∈ V → shiftPair hs a x ∈ V) :
    DoubleStable J (V.map W.subtype) := by
  rintro a b ha hb _ ⟨x,hx,rfl⟩
  let g : Fin 2 → inside G J := ![⟨a⁻¹,J.inv_mem ha⟩,⟨b,hb⟩]
  refine ⟨_,hv g x hx,?_⟩
  change doubleShift (a⁻¹)⁻¹ b x.val = doubleShift a b x.val
  rw [inv_inv]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsLift


section SourceReynoldsSplitting
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}


variable [Module.Finite ℂ A]
set_option synthInstance.maxHeartbeats 60000 in
theorem CompactForm.split (D : CompactForm G J) (n : ℕ) :
    SplitFiniteTranslations G J n := by
  intro W hw hs U hu hU
  let T := (shiftPair hs).comp (pairMap D)
  let U' := U.comap W.subtype
  have hstable (a : Fin 2 → D.C) (x : W) (hx : x ∈ U') : T a x ∈ U' :=
    hU _ _ (J.inv_mem (D.incl (a 0)).property) (D.incl (a 1)).property _ hx
  obtain ⟨V,hv,hsV⟩ := compact_complement (V := ↥W) T (weak_shift D hs) U' hstable
  exact ⟨V.map W.subtype,lift_stable hs V (stable_extension D hs V hsV),
    lift_complement W U hu V hv⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsSplitting


section SourceReynoldsPairs
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}


variable {C : Type} [Group C] (u : C →* inside G J)

def DenseImage (u : C →* inside G J) : Prop :=
  ∀ f : regularTuples G 1, (∀ c, f.val (fun _ => (u c).val) = 0) →
    ∀ a : inside G J, f.val (fun _ => a.val) = 0

theorem slot_const (g : G) : RegularSlot (fun _ : Fin 1 → G => g) :=
  ⟨fun l => (regularTuples G 1).algebraMap_mem (l g.val.val),
   fun l => (regularTuples G 1).algebraMap_mem (l (g.val⁻¹).val)⟩

theorem dense_pairs (hd : DenseImage u) (f : regularTuples G 2)
    (h : ∀ a : Fin 2 → C, f.val (fun i => (u (a i)).val) = 0) :
    ∀ a : Fin 2 → inside G J, f.val (fun i => (a i).val) = 0 := by
  have step (s : (Fin 1 → G) → Fin 2 → G) (hs : ∀ i, RegularSlot (fun t => s t i))
      (h0 : ∀ c, f.val (s (fun _ => (u c).val)) = 0) :
      ∀ a : inside G J, f.val (s (fun _ => a.val)) = 0 := by
    have hm : f.val ∘ s ∈ regularTuples G 1 := by
      obtain ⟨p,hp⟩ := f.property
      rw [← hp]
      exact regular_substitute hs p
    exact hd ⟨_,hm⟩ h0
  have e (a : inside G J) (b : C) : f.val ![a.val,(u b).val] = 0 := by
    apply step (fun t => ![t 0,(u b).val]) _ _ a
    · intro i
      fin_cases i
      · exact RegularSlot.coord 0
      · exact slot_const _
    · intro c
      convert h ![c,b] using 2
      funext i
      fin_cases i <;> rfl
  intro a
  have he : (fun i => (a i).val) = ![(a 0).val,(a 1).val] := by funext i; fin_cases i <;> rfl
  rw [he]
  apply step (fun t => ![(a 0).val,t 0]) _ (e (a 0)) (a 1)
  intro i
  fin_cases i
  · exact slot_const _
  · exact RegularSlot.coord 0

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsPairs


section SourceReynoldsContinuous
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}


variable {C : Type} [Group C] (u : C →* inside G J)

variable [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  (hc : ∀ l : A →ₗ[ℂ] ℂ, Continuous (fun a => l (u a).val.val.val))

omit [CompactSpace C] in
include hc in
theorem continuous_on_form (f : regularTuples G n) :
    Continuous (fun a : Fin n → C => f.val (fun i => (u (a i)).val)) := by
  obtain ⟨p,hp⟩ := f.property
  rw [← hp]
  let vars (a : Fin n → C) (z : Fin n × Bool × (A →ₗ[ℂ] ℂ)) :=
    z.2.2 (if z.2.1 then (u (a z.1)).val.val.val else ((u (a z.1)).val.val⁻¹).val)
  have h : Continuous vars := by
    apply continuous_pi
    rintro ⟨i,b,l⟩
    cases b
    · apply ((hc l).comp (continuous_apply i).inv).congr
      intro a
      change l (u (a i)⁻¹).val.val.val = l ((u (a i)).val.val⁻¹).val
      rw [map_inv]
      rfl
    · exact (hc l).comp (continuous_apply i)
  exact (MvPolynomial.continuous_eval p).comp h

def compactOfDense (hc : ∀ l : A →ₗ[ℂ] ℂ, Continuous (fun a => l (u a).val.val.val))
    (hd : DenseImage u) : CompactForm G J where
  C := C
  incl := u
  continuous := continuous_on_form u hc
  dense := dense_pairs u hd

include hc in
theorem split_of_dense [Module.Finite ℂ A] (hd : DenseImage u) (n : ℕ) :
    SplitFiniteTranslations G J n :=
  (compactOfDense u hc hd).split n

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsContinuous


section SourceReynoldsClosure
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}


variable {C : Type} [Group C] (u : C →* inside G J)

def regularClosure (u : C →* inside G J) : Subgroup G where
  carrier := {g | ∀ f : regularTuples G 1, (∀ c, f.val (fun _ => (u c).val) = 0) →
    f.val (fun _ => g) = 0}
  one_mem' := by
    intro f h
    have e := h 1
    rw [map_one] at e
    exact e
  mul_mem' := by
    intro a b ha hb f h
    have he (c : C) : f.val (fun _ => (u c).val * b) = 0 := by
      have h0 (d : C) : (doubleShift (u c).val 1 f).val (fun _ => (u d).val) = 0 := by
        change f.val (fun _ => (u c).val * (u d).val * 1) = 0
        have e := h (c*d)
        rw [map_mul] at e
        simp only [mul_one]
        exact e
      have hh := hb _ h0
      change f.val (fun _ => (u c).val * b * 1) = 0 at hh
      simpa only [mul_one] using hh
    have h1 (c : C) : (doubleShift 1 b f).val (fun _ => (u c).val) = 0 := by
      change f.val (fun _ => 1 * (u c).val * b) = 0
      simpa only [one_mul] using he c
    have hh := ha _ h1
    change f.val (fun _ => 1 * a * b) = 0 at hh
    simpa only [one_mul] using hh
  inv_mem' := by
    intro a ha f h
    let s := fun t : Fin 1 → G => fun i => (t i)⁻¹
    have hm : f.val ∘ s ∈ regularTuples G 1 := by
      obtain ⟨p,hp⟩ := f.property
      rw [← hp]
      exact regular_substitute (fun i => (RegularSlot.coord i).inv) p
    apply ha ⟨_,hm⟩
    intro c
    change f.val (fun _ => (u c).val⁻¹) = 0
    have e := h c⁻¹
    rw [map_inv] at e
    exact e

theorem dense_iff_closure :
    DenseImage u ↔ inside G J ≤ regularClosure u := by
  constructor
  · intro hd a ha f hf
    exact hd f hf ⟨a,ha⟩
  · intro hd f hf a
    exact hd a.property f hf

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsClosure


section SourceReynoldsGenerators
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} (D : BasedDual G B r)
  {C : Type} [Group C] (u : C →* inside B.G B.J)

def inClosure (x : GLPoints m ℂ) : Prop :=
  asGL m x ∈ (regularClosure u).map B.G.subtype

theorem dense_of_generators (hgen : neutral B ≤ Subgroup.closure D.simpleGenerators)
    (hg : ∀ x ∈ D.simpleGenerators, inClosure (B := B) u x) :
    DenseImage u := by
  have h : Subgroup.closure D.simpleGenerators ≤
      ((regularClosure u).map B.G.subtype).comap (asGL m).toMonoidHom :=
    by rw [Subgroup.closure_le]; exact fun x hx => hg x hx
  apply (dense_iff_closure u).mpr
  intro a ha
  let z := (asGL m).symm a.val
  have he : asGL m z = a.val := (asGL m).apply_symm_apply a.val
  have hz : z ∈ neutral B := by
    change asGL m z ∈ B.J
    rw [he]
    exact ha
  have hc : asGL m z ∈ (regularClosure u).map B.G.subtype := h (hgen hz)
  rw [he] at hc
  obtain ⟨b,hb,hba⟩ := hc
  exact (show b = a from Subtype.ext hba) ▸ hb

structure GeneratingCompact (D : BasedDual G B r) where
  C : Type
  [grp : Group C]
  [top : TopologicalSpace C]
  [tg : IsTopologicalGroup C]
  [compact : CompactSpace C]
  incl : C →* inside B.G B.J
  continuous : ∀ l : Module.End ℂ (Fin m → ℂ) →ₗ[ℂ] ℂ, Continuous (fun a => l (incl a).val.val.val)
  generators : ∀ x ∈ D.simpleGenerators, inClosure (B := B) incl x

attribute [instance] GeneratingCompact.grp GeneratingCompact.top GeneratingCompact.tg
  GeneratingCompact.compact

theorem GeneratingCompact.split {D : BasedDual G B r} (U : GeneratingCompact D)
    (hgen : neutral B ≤ Subgroup.closure D.simpleGenerators) (d : ℕ) :
    SplitFiniteTranslations B.G B.J d :=
  split_of_dense U.incl U.continuous (dense_of_generators D U.incl hgen U.generators) d

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsGenerators


section SourceReynoldsLattice
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {r : ℕ}

def lattice (z : ℂˣ) : Multiplicative (Weight r) →* SplitPoints r ℂ where
  toFun s i := z ^ (s.toAdd i)
  map_one' := by ext i; simp
  map_mul' := by intro s t; ext i; simp [zpow_add]

theorem lattice_dense (z : ℂˣ) (hz : Function.Injective (fun n : ℤ => z ^ n))
    {f : SplitPoints r ℂ → ℂ} (hf : f ∈ weightSpan ℂ r)
    (h : ∀ s, f (lattice z s) = 0) : f = 0 := by
  let χ := fun a : Weight r => (weightCharacter ℂ a).comp (lattice z)
  have hi : Function.Injective χ := by
    intro a b e
    funext i
    apply hz
    apply Units.ext
    have he := DFunLike.congr_fun e (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))
    simpa [χ,weightCharacter,wtEval,lattice,Pi.single_apply,apply_ite] using he
  have hl := (linearIndependent_monoidHom (Multiplicative (Weight r)) ℂ).comp χ hi
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  have he : c = 0 := by
    apply linearIndependent_iff.mp hl
    funext s
    simpa only [χ,Function.comp_apply,MonoidHom.comp_apply,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using h s
  rw [he,Finsupp.sum_zero_index]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsLattice


section SourceReynoldsCoordinates
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module MvPolynomial
variable {m r : ℕ} {H : Subgroup (GLPoints m ℂ)} (T : TorusChart r H)

theorem torus_linear (b : Bool) (l : Dual ℂ (End ℂ (Fin m → ℂ))) :
    (fun t => l (if b then (asGL m (T.t t)).val else ((asGL m (T.t t))⁻¹).val))
      ∈ weightSpan ℂ r := by
  let e : Fin m × Fin m → Dual ℂ (Matrix (Fin m) (Fin m) ℂ) :=
    fun i => ⟨⟨fun M => M i.1 i.2,by intros; rfl⟩,by intros; rfl⟩
  have hs := span_dual e (fun _ h => Matrix.ext fun i j => h (i,j))
  let d := l.comp Matrix.toLinAlgEquiv'.toLinearMap
  have hd : d ∈ Submodule.span ℂ (Set.range e) := hs.symm ▸ Submodule.mem_top
  have h : (fun t => d (if b then (T.t t).val else ((T.t t)⁻¹).val)) ∈ weightSpan ℂ r := by
    clear_value d
    induction hd using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      have h := T.entries_span (b,i)
      cases b <;> exact h
    | zero => exact (weightSpan ℂ r).zero_mem
    | add _ _ _ _ h k => exact add_mem h k
    | smul a _ _ h => exact Submodule.smul_mem _ a h
  cases b <;> exact h

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsCoordinates


section SourceReynoldsTorus
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m} (T : TorusChart r (neutral B))

def torusPoint (t : SplitPoints r ℂ) : B.G :=
  ⟨asGL m (T.t t), B.sub (T.inside ⟨t,rfl⟩)⟩

theorem torus_regular (f : regularTuples B.G 1) :
    (fun t => f.val (fun _ => torusPoint T t)) ∈ weightSpan ℂ r := by
  obtain ⟨_,p,rfl⟩ := f
  change (fun t => eval (fun i : Fin 1 × Bool × Dual ℂ (End ℂ (Fin m → ℂ)) =>
    i.2.2 (if i.2.1 then (asGL m (T.t t)).val else ((asGL m (T.t t))⁻¹).val)) p)
      ∈ weightSpan ℂ r
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    rw [show (fun _ : SplitPoints r ℂ => a) = a • (1 : SplitPoints r ℂ → ℂ) by ext; simp]
    exact (weightSpan ℂ r).smul_mem a weightSpan.one
  | add p q hp hq =>
    simp only [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact weightSpan.mul hp (torus_linear T i.2.1 i.2.2)

variable {C : Type} [Group C] (u : C →* inside B.G B.J)

theorem torus_closure (z : ℂˣ) (hz : Function.Injective (fun n : ℤ => z ^ n))
    (h : ∀ s, inClosure (B := B) u (T.t (lattice z s))) (t : SplitPoints r ℂ) :
    inClosure (B := B) u (T.t t) := by
  refine ⟨torusPoint T t,?_,rfl⟩
  intro f hf
  apply congrFun (lattice_dense z hz (torus_regular T f) ?_) t
  intro s
  obtain ⟨a,ha,e⟩ := h s
  have ea : a = torusPoint T (lattice z s) := Subtype.ext e
  rw [← ea]
  exact ha f hf

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsTorus


section SourceReynoldsRoot
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {r m : ℕ}

theorem unit_power (n : ℤ) (hn : n ≠ 0) (x : ℂˣ) : ∃ u : ℂˣ, u ^ n = x := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) (Int.natAbs_pos.mpr hn)
  have h : z ≠ 0 := by
    intro e
    rw [e,zero_pow (Int.natAbs_pos.mpr hn).ne'] at hz
    exact x.ne_zero hz.symm
  let u := Units.mk0 z h
  have hu : u ^ n.natAbs = x := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz)
  rcases le_total n 0 with e|e
  · exact ⟨u⁻¹,by rw [zpow_eq_inv_pow_natAbs _ e,inv_inv,hu]⟩
  · exact ⟨u,by simpa only [← zpow_natCast,Int.natCast_natAbs,abs_of_nonneg e] using hu⟩

theorem weight_onto {a : Weight r} (ha : a ≠ 0) (x : ℂˣ) :
    ∃ t : SplitPoints r ℂ, wtEval a t = x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  obtain ⟨u,hu⟩ := unit_power (a i) hi x
  exact ⟨lattice u (Multiplicative.ofAdd (Pi.single i (1 : ℤ))),
    by simp [wtEval,lattice,Pi.single_apply,apply_ite,hu]⟩

theorem root_line {H L : Subgroup (GLPoints m ℂ)} {T : TorusChart r H}
    {a : Weight r} {v : ℂ → GLPoints m ℂ} (hv : RootMap T H a v)
    (ht : ∀ t, T.t t ∈ L) (hp : ∃ x : ℂ, x ≠ 0 ∧ v x ∈ L) (y : ℂ) : v y ∈ L := by
  obtain ⟨x,hx,h⟩ := hp
  by_cases hy : y = 0
  · rw [hy,hv.2.1]; exact L.one_mem
  obtain ⟨t,e⟩ := weight_onto hv.1 (Units.mk0 (y/x) (div_ne_zero hy hx))
  have hh := L.mul_mem (L.mul_mem (ht t) h) (L.inv_mem (ht t))
  rw [hv.2.2.2.2.2.2,e,Units.val_mk0,div_mul_cancel₀ _ hx] at hh
  exact hh

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsRoot


section SourceReynoldsCompactData
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} (D : BasedDual G B r)
  {C : Type} [Group C] (u : C →* inside B.G B.J)

def compactPoint (c : C) : GLPoints m ℂ := (asGL m).symm (u c).val.val

def withTorus : Subgroup (GLPoints m ℂ) :=
  Subgroup.closure (Set.range (compactPoint (B := B) u) ∪ D.target.t.range)

theorem compact_mem (c : C) : inClosure (B := B) u (compactPoint (B := B) u c) :=
  ⟨(u c).val,fun _ h => h c,((asGL m).apply_symm_apply _).symm⟩

structure CompactData (D : BasedDual G B r) where
  C : Type
  [grp : Group C]
  [top : TopologicalSpace C]
  [tg : IsTopologicalGroup C]
  [compact : CompactSpace C]
  incl : C →* inside B.G B.J
  continuous : ∀ l : Module.End ℂ (Fin m → ℂ) →ₗ[ℂ] ℂ, Continuous (fun a => l (incl a).val.val.val)
  z : ℂˣ
  infiniteOrder : Function.Injective (fun n : ℤ => z ^ n)
  powers : ∀ s, D.target.t (lattice z s) ∈ Set.range (compactPoint (B := B) incl)
  roots : ∀ b v, SimpleWeight D.target D.borel b →
    (RootMap D.target (neutral B) b v ∨ RootMap D.target (neutral B) (-b) v) →
    ∃ x : ℂ, x ≠ 0 ∧ v x ∈ withTorus D incl

attribute [instance] CompactData.grp CompactData.top CompactData.tg CompactData.compact

def CompactData.generating {D : BasedDual G B r} (U : CompactData D) : GeneratingCompact D where
  C := U.C
  incl := U.incl
  continuous := U.continuous
  generators := by
    let L := ((regularClosure U.incl).map B.G.subtype).comap (asGL m).toMonoidHom
    have hc : ∀ x ∈ Set.range (compactPoint (B := B) U.incl), x ∈ L := by
      rintro _ ⟨c,rfl⟩
      exact compact_mem (B := B) U.incl c
    have ht : ∀ t, D.target.t t ∈ L :=
      torus_closure D.target U.incl U.z U.infiniteOrder (fun s => hc _ (U.powers s))
    have hs : withTorus D U.incl ≤ L := by
      unfold withTorus
      rw [Subgroup.closure_le]
      rintro x (hx|⟨t,rfl⟩)
      · exact hc _ hx
      · exact ht t
    rintro _ (⟨t,rfl⟩|⟨b,v,y,hb,hv,rfl⟩)
    · exact ht t
    apply hs
    have h : ∀ t, D.target.t t ∈ withTorus D U.incl :=
      fun t => Subgroup.subset_closure (Or.inr ⟨t,rfl⟩)
    exact hv.elim (fun e => root_line e h (U.roots b v hb hv) y)
      (fun e => root_line e h (U.roots b v hb hv) y)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsCompactData


section SourceReynoldsRotation
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Real

def rotation : ℂˣ := Circle.toUnits (Circle.exp 1)

theorem rotation_injective : Function.Injective (fun n : ℤ => rotation ^ n) := by
  intro a b e
  change Circle.toUnits (Circle.exp 1) ^ a = Circle.toUnits (Circle.exp 1) ^ b at e
  rw [← map_zpow Circle.toUnits,← map_zpow Circle.toUnits,← Circle.exp_intCast_mul,← Circle.exp_intCast_mul,
    mul_one,mul_one] at e
  have h : Circle.exp a = Circle.exp b := Subtype.ext (congrArg Units.val e)
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp h
  by_cases hz : m = 0
  · simp [hz] at hm
    exact hm
  exfalso
  apply (irrational_pi.intCast_mul (m := m*2) (by omega)).ne_int (a-b)
  push_cast
  linarith

variable {r : ℕ}
theorem rotations_generate (s : Multiplicative (Weight r)) :
    lattice rotation s = ∏ i : Fin r, (Pi.mulSingle i rotation : SplitPoints r ℂ) ^ s.toAdd i := by
  funext j
  simp [Finset.prod_apply,Pi.mulSingle_apply,lattice]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsRotation


section SourceReynoldsRotationData
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} (D : BasedDual G B r)
  {C : Type} [Group C] (u : C →* inside B.G B.J)

def compactHom : C →* GLPoints m ℂ :=
  (asGL m).symm.toMonoidHom.comp (B.G.subtype.comp ((inside B.G B.J).subtype.comp u))

def CompactData.ofRotations [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
    (hc : ∀ l : Module.End ℂ (Fin m → ℂ) →ₗ[ℂ] ℂ, Continuous (fun a => l (u a).val.val.val))
    (ht : ∀ i : Fin r, D.target.t (Pi.mulSingle i rotation) ∈ (compactHom (B := B) u).range)
    (hr : ∀ b v, SimpleWeight D.target D.borel b →
      (RootMap D.target (neutral B) b v ∨ RootMap D.target (neutral B) (-b) v) →
      ∃ x : ℂ, x ≠ 0 ∧ v x ∈ withTorus D u) : CompactData D where
  C := C
  incl := u
  continuous := hc
  z := rotation
  infiniteOrder := rotation_injective
  powers := by
    intro s
    let L := (compactHom (B := B) u).range.comap D.target.t
    change lattice rotation s ∈ L
    rw [rotations_generate]
    exact L.prod_mem (fun i _ => L.zpow_mem (ht i) _)
  roots := hr

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsRotationData


section SourceRankOneEmbedding
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} (D : BasedDual G B r)
  {S : Subgroup (GLPoints m ℂ)} (hs : S ≤ neutral B)

include D in
theorem closed_subgroup (hs : S ≤ neutral B) : S.topologicalClosure ≤ neutral B :=
  S.topologicalClosure_minimal hs (zclosed_complex D.red.1)

def closureMap (hs : S ≤ neutral B) : S.topologicalClosure →* inside B.G B.J :=
  let f := (asGL m).toMonoidHom.comp S.topologicalClosure.subtype
  let g : S.topologicalClosure →* B.G := f.codRestrict B.G
    (fun x => B.sub (closed_subgroup D hs x.property))
  g.codRestrict _ (fun x => closed_subgroup D hs x.property)

theorem closure_range (hs : S ≤ neutral B) :
    S ≤ (compactHom (B := B) (closureMap D hs)).range := by
  intro x hx
  exact ⟨⟨x,S.le_topologicalClosure hx⟩,(asGL m).symm_apply_apply x⟩

theorem closure_continuous (hs : S ≤ neutral B)
    (l : Module.End ℂ (Fin m → ℂ) →ₗ[ℂ] ℂ) :
    Continuous (fun a => l (closureMap D hs a).val.val.val) := by
  let d := l.comp Matrix.toLinAlgEquiv'.toLinearMap
  exact d.continuous_of_finiteDimensional.comp
    (Units.continuous_val.comp continuous_subtype_val)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneEmbedding


section SourceRankOneLatticeBound
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {m r : ℕ} {H : Subgroup (GLPoints m ℂ)} (T : TorusChart r H)

theorem rotation_weight (a : Weight r) (s : Multiplicative (Weight r)) :
    ‖(wtEval a (lattice rotation s) : ℂ)‖ = 1 := by
  simp [wtEval,lattice,rotation,norm_prod,norm_zpow,Complex.norm_exp]

theorem torus_entry_bound (i j : Fin m) :
    ∃ R : ℝ, ∀ s, ‖(T.t (lattice rotation s)).val i j‖ ≤ R := by
  obtain ⟨I,c,h⟩ := T.regular i j
  refine ⟨∑ a ∈ I, ‖c a‖,?_⟩
  intro s
  specialize h (lattice rotation s)
  dsimp only at h
  rw [h]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,rotation_weight,mul_one,le_refl]

theorem lattice_bound :
    ∃ R : ℝ, ∀ g ∈ (T.t.comp (lattice rotation)).range, ∀ i j, ‖g.val i j‖ ≤ R := by
  choose R h using torus_entry_bound T
  refine ⟨∑ i, ∑ j, |R i j|,?_⟩
  rintro _ ⟨s,rfl⟩ i j
  have hi : |R i j| ≤ ∑ k, |R i k| :=
    Finset.single_le_sum (f := fun k => |R i k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  exact (h i j s).trans ((le_abs_self _).trans (hi.trans
    (Finset.single_le_sum (f := fun l => ∑ k, |R l k|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))))

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneLatticeBound


section SourceRankOneWeights
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} (T : TorusChart r J)

theorem weight_const (c : ℂ) : (fun _ : SplitPoints r ℂ => c) ∈ weightSpan ℂ r := by
  rw [show (fun _ : SplitPoints r ℂ => c) = c • (1 : SplitPoints r ℂ → ℂ) by ext; simp]
  exact (weightSpan ℂ r).smul_mem _ weightSpan.one

theorem weight_polynomial (p : Polynomial ℂ) (b : Weight r) (z : ℂ) :
    (fun t => p.eval ((wtEval b t : ℂ)*z)) ∈ weightSpan ℂ r := by
  have hw : (fun t => (wtEval b t : ℂ)*z) ∈ weightSpan ℂ r :=
    weightSpan.mul (Submodule.subset_span ⟨b,rfl⟩) (weight_const z)
  induction p using Polynomial.induction_on with
  | C a => simp only [Polynomial.eval_C]; exact weight_const _
  | add p q hp hq => simp only [Polynomial.eval_add]; exact add_mem hp hq
  | monomial n a h =>
    rw [pow_succ,← mul_assoc]
    simp only [Polynomial.eval_mul,Polynomial.eval_X] at h ⊢
    exact weightSpan.mul h hw

theorem weight_sum (f : Fin m → SplitPoints r ℂ → ℂ)
    (h : ∀ i, f i ∈ weightSpan ℂ r) :
    (fun t => ∑ i, f i t) ∈ weightSpan ℂ r := by
  have e : (fun t => ∑ i, f i t) = ∑ i, f i := by ext; rw [Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => h i

theorem conjugate_span (x : GLPoints m ℂ) (i j : Fin m) :
    (fun t => (T.t t * x * (T.t t)⁻¹).val i j) ∈ weightSpan ℂ r := by
  simp only [Units.val_mul,Matrix.mul_apply]
  apply weight_sum
  intro l
  refine weightSpan.mul ?_ (T.entries_span (false,l,j))
  apply weight_sum
  intro k
  exact weightSpan.mul (T.entries_span (true,i,k)) (weight_const (x.val k l))

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneWeights


section SourceRankOneWeightExtension
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} (T : TorusChart r J)

theorem weight_extension (v : ℂ → GLPoints m ℂ) (b : Weight r)
    (hp : ∀ i j, ∃ p : Polynomial ℂ, ∀ x, (v x).val i j = p.eval x)
    (hs : ∀ s z, T.t (lattice rotation s) * v z * (T.t (lattice rotation s))⁻¹ =
      v ((wtEval b (lattice rotation s) : ℂ) * z)) (t : SplitPoints r ℂ) (z : ℂ) :
    T.t t * v z * (T.t t)⁻¹ = v ((wtEval b t : ℂ) * z) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  obtain ⟨p,hp⟩ := hp i j
  rw [hp]
  apply sub_eq_zero.mp
  refine congrFun (lattice_dense rotation rotation_injective
    (sub_mem (conjugate_span T (v z) i j) (weight_polynomial p b z)) ?_) t
  intro s
  simp only [Pi.sub_apply,hs,hp,sub_self]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneWeightExtension


section SourceRankOneUnitary
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m : ℕ}

theorem unitary_entry {M : Matrix (Fin m) (Fin m) ℂ}
    (h : M ∈ Matrix.unitaryGroup (Fin m) ℂ) (i j : Fin m) : ‖M i j‖ ≤ 1 := by
  have he := congrArg (fun N : Matrix (Fin m) (Fin m) ℂ => N i i)
    (Matrix.mem_unitaryGroup_iff.mp h)
  simp only [Matrix.mul_apply,star_eq_conjTranspose,conjTranspose_apply,
    Complex.star_def,Complex.mul_conj',Matrix.one_apply_eq] at he
  have hs : ∑ k, ‖M i k‖ ^ 2 = 1 := by exact_mod_cast he
  have hl := Finset.single_le_sum (f := fun k => ‖M i k‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [hs] at hl
  nlinarith

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneUnitary


section SourceRankOneConjugate
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m : ℕ}
abbrev Square (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

def rowBound (P : Square m) := ∑ i, ∑ j, ‖P i j‖

theorem product_entry (P Q : Square m) (R : ℝ) (h : ∀ i j, ‖Q i j‖ ≤ R)
    (i j : Fin m) : ‖(P * Q) i j‖ ≤ rowBound P * R := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k, ‖P i k * Q k j‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖P i k‖ * R := Finset.sum_le_sum fun k _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h k j) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun a => ∑ k, ‖P a k‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
        ((norm_nonneg _).trans (h i j))

theorem conjugated_bound (P : MatGroup m ℂ) (S : Subgroup (MatGroup m ℂ))
    (h : ∀ g ∈ S, (P * g * P⁻¹).val ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    ∃ R : ℝ, ∀ g ∈ S, ∀ i j, ‖g.val i j‖ ≤ R := by
  refine ⟨rowBound (P⁻¹).val * (rowBound P.valᵀ * 1),?_⟩
  intro g hg i j
  let U := (P * g * P⁻¹).val
  have hb (a b) : ‖(U * P.val) a b‖ ≤ rowBound P.valᵀ * 1 := by
    have hh := product_entry P.valᵀ Uᵀ 1 (fun k l => unitary_entry (h g hg) l k) b a
    rw [← transpose_mul] at hh
    exact hh
  have he : g.val = (P⁻¹).val * (U * P.val) :=
    congrArg Units.val (show g = P⁻¹ * (P * g * P⁻¹ * P) by group)
  rw [he]
  exact product_entry _ _ _ hb i j

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneConjugate


section SourceRankOnePreserving
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} (D : BasedDual G B r)

def preserves (P g : GLPoints m ℂ) : Prop :=
  (P * g * P⁻¹).val ∈ Matrix.unitaryGroup (Fin m) ℂ

def preserving (P : GLPoints m ℂ) : Subgroup (GLPoints m ℂ) where
  carrier := {g | preserves P g}
  one_mem' := by
    change preserves P 1
    simp [preserves]
  mul_mem' := by
    intro a b ha hb
    change preserves P (a*b)
    unfold preserves
    rw [show P * (a*b) * P⁻¹ = (P*a*P⁻¹)*(P*b*P⁻¹) by group]
    exact (Matrix.unitaryGroup (Fin m) ℂ).mul_mem ha hb
  inv_mem' := by
    intro a ha
    change preserves P a at ha
    change preserves P a⁻¹
    unfold preserves
    rw [show P * a⁻¹ * P⁻¹ = (P*a*P⁻¹)⁻¹ by group]
    have he : ((P*a*P⁻¹)⁻¹).val = star (P*a*P⁻¹).val :=
      left_inv_eq_right_inv (Units.inv_mul _) (Matrix.mem_unitaryGroup_iff.mp ha)
    rw [he]
    rw [mem_unitaryGroup_iff,star_star]
    exact Matrix.mem_unitaryGroup_iff'.mp ha

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOnePreserving


section SourceRankOneGram
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

theorem gram_basis {H : Square m} (h : H.PosDef) :
    ∃ P : GLPoints m ℂ, H = star P.val * P.val := by
  obtain ⟨M,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  have hu : IsUnit (star M * M) := e ▸ h.isUnit
  obtain ⟨P,rfl⟩ := isUnit_of_mul_isUnit_right hu
  exact ⟨P,e⟩

theorem preserves_of_gram {H : Square m} (P g : GLPoints m ℂ)
    (hp : H = star P.val * P.val) (hg : star g.val * H * g.val = H) :
    preserves P g := by
  subst H
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change star (P.val * g.val * (P⁻¹).val) * (P.val * g.val * (P⁻¹).val) = 1
  calc
    _ = star (P⁻¹).val * (star g.val * (star P.val * P.val) * g.val) * (P⁻¹).val := by
      simp only [star_mul,mul_assoc]
    _ = 1 := by
      rw [hg,← mul_assoc,← star_mul,Units.mul_inv,star_one,one_mul,Units.mul_inv]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneGram


section SourceRankOneDagger
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m : ℕ}

def dagger (a : RankOne) : RankOne :=
  ⟨a.valᴴ, by rw [det_conjTranspose,a.property,star_one]⟩

theorem dagger_mul (a b : RankOne) : dagger (a*b) = dagger b * dagger a :=
  Subtype.ext (conjTranspose_mul a.val b.val)

theorem dagger_inv (a : RankOne) (h : a.val ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    dagger a = a⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  exact Subtype.ext (mem_unitaryGroup_iff'.mp h)

def elementary (x : ℂ) : RankOne :=
  SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one x

theorem dagger_elementary (x : ℂ) :
    dagger (elementary (star x)) =
      SpecialLinearGroup.transvection (i := (1 : Fin 2)) (j := 0) one_ne_zero x := by
  apply Subtype.ext
  change (transvection (0 : Fin 2) 1 (star x))ᴴ = transvection (1 : Fin 2) 0 x
  simp [transvection]

theorem dagger_twice (a : RankOne) : dagger (dagger a) = a :=
  Subtype.ext (conjTranspose_conjTranspose _)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneDagger


section SourceRankOneAdjoint
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m : ℕ} {H : Square m} (φ : RankOne →* GLPoints m ℂ)

def adjointAt (H : Square m) (a : RankOne) : Prop :=
  star (φ a).val * H = H * (φ (dagger a)).val

theorem adjoint_all (hh : star H = H)
    (he : ∀ z, adjointAt φ H (elementary z)) (a : RankOne) : adjointAt φ H a := by
  refine SL2.transvection_induction (adjointAt φ H) ?_ ?_ a
  · intro i j hij x
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact he x
    · rw [← dagger_elementary]
      unfold adjointAt
      rw [dagger_twice]
      have hu := congrArg star (show star (φ (elementary (star x))).val * H =
        H * (φ (dagger (elementary (star x)))).val from he _)
      rwa [star_mul,star_mul,star_star,hh,eq_comm] at hu
    · exact (hij rfl).elim
  · intro a b ha hb
    unfold adjointAt at *
    rw [dagger_mul,map_mul,map_mul,Units.val_mul,Units.val_mul,star_mul,
      mul_assoc,ha,← mul_assoc,hb,mul_assoc]

theorem gram_invariant (hh : star H = H) (he : ∀ z, adjointAt φ H (elementary z))
    (g : RankOne) (hg : g.val ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    star (φ g).val * H * (φ g).val = H := by
  have h := adjoint_all φ hh he g
  unfold adjointAt at h
  rw [h,dagger_inv g hg,map_inv,mul_assoc,Units.inv_mul,mul_one]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneAdjoint


section SourceRankOneNatural
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m : ℕ} {H : Square m} (φ : RankOne →* GLPoints m ℂ)

theorem elementary_add (x y : ℂ) : elementary (x+y) = elementary x * elementary y :=
  Subtype.ext (transvection_mul_transvection_same (i := (0 : Fin 2)) (j := 1) zero_ne_one x y).symm

theorem elementary_zero : elementary 0 = 1 := by
  apply mul_left_cancel (a := elementary 0)
  rw [← elementary_add,zero_add,mul_one]

theorem adjoint_nat (he : adjointAt φ H (elementary 1)) (n : ℕ) :
    adjointAt φ H (elementary n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,elementary_zero]
    have h : dagger 1 = 1 := Subtype.ext (conjTranspose_one)
    simp [adjointAt,h]
  | succ n ih =>
    unfold adjointAt at *
    rw [Nat.cast_succ,elementary_add,dagger_mul,map_mul,map_mul,Units.val_mul,Units.val_mul,
      star_mul,mul_assoc,ih,← mul_assoc,he,mul_assoc]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneNatural


section SourceRankOnePolynomial
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Polynomial
variable {m : ℕ} {H : Square m} (φ : RankOne →* GLPoints m ℂ)

def polynomialRoots : Prop :=
  (∀ i j, ∃ p : ℂ[X], ∀ z, (φ (elementary z)).val i j = p.eval z) ∧
  (∀ i j, ∃ q : ℂ[X], ∀ z, (φ (dagger (elementary (star z)))).val i j = q.eval z)

theorem adjoint_one (hp : polynomialRoots φ) (he : adjointAt φ H (elementary 1))
    (z : ℂ) : adjointAt φ H (elementary z) := by
  choose p h using hp.1
  choose q k using hp.2
  apply Matrix.ext
  intro i j
  let a := ∑ l, (p l i).map (starRingEnd ℂ) * C (H l j)
  let b := ∑ l, C (H i l) * q l j
  have ha (x : ℂ) : (star (φ (elementary x)).val * H) i j = a.eval (star x) := by
    simp [a,Matrix.mul_apply,h,eval_finsetSum]
  have hb (x : ℂ) : (H * (φ (dagger (elementary x))).val) i j = b.eval (star x) := by
    simp [b,Matrix.mul_apply,eval_finsetSum,← k]
  have hab : a = b := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨n,rfl⟩
    have e := congrArg (fun M : Square m => M i j)
      (show star (φ (elementary n)).val * H = H * (φ (dagger (elementary n))).val from
        adjoint_nat φ he n)
    change a.eval (n : ℂ) = b.eval (n : ℂ)
    simpa only [ha,hb,star_natCast] using e
  rw [ha,hb,hab]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOnePolynomial


section SourceRankOneOpposite
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Polynomial
variable {m : ℕ} (φ : RankOne →* GLPoints m ℂ)

def reflection : RankOne := ⟨!![0,-1;1,0],by simp [det_fin_two]⟩

theorem opposite (z : ℂ) : dagger (elementary (star z)) =
    reflection * elementary (-z) * reflection⁻¹ := by
  rw [dagger_elementary,eq_mul_inv_iff_mul_eq]
  apply Subtype.ext
  change transvection (1 : Fin 2) 0 z * reflection.val =
    reflection.val * transvection (0 : Fin 2) 1 (-z)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflection,Matrix.mul_apply,Fin.sum_univ_two,transvection,single_apply]

theorem polynomial_opposite
    (hu : ∀ i j, ∃ p : ℂ[X], ∀ z, (φ (elementary z)).val i j = p.eval z) :
    polynomialRoots φ := by
  refine ⟨hu,?_⟩
  choose p hp using hu
  intro i j
  let A := (φ reflection).val
  let B := (φ reflection⁻¹).val
  refine ⟨∑ l, (∑ k, C (A i k) * (p k l).comp (-X)) * C (B l j),?_⟩
  intro z
  rw [opposite,map_mul,map_mul,Units.val_mul,Units.val_mul]
  simp only [Matrix.mul_apply,hp,eval_finsetSum,eval_mul,eval_C,eval_comp,eval_neg,eval_X,A,B]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneOpposite


section SourceRankOnePinned
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

abbrev SimpleIndex (D : BasedDual G B r) := {b // SimpleWeight D.target D.borel b}

structure PinnedCharts (C : PinnedAction D) where
  H : Square m
  positive : H.PosDef
  torus : ∀ i : Fin r, let g := D.target.t (Pi.mulSingle i rotation)
                      star g.val * H * g.val = H
  φ : SimpleIndex D → RankOne →* GLPoints m ℂ
  diagonal : ∀ b (g : RankOne), g.val 0 1 = 0 → g.val 1 0 = 0 → φ b g ∈ D.target.t.range
  pin : ∀ b z, φ b (elementary z) = C.pin b.val z
  oppositeRoot : ∀ b, RootMap D.target (neutral B) (-b.val)
    (fun z => φ b (dagger (elementary (star z))))
  paired : ∀ b, adjointAt (φ b) H (elementary 1)
  generate : ∀ L : Subgroup (GLPoints m ℂ), D.target.t.range ≤ L →
    (∀ b, (φ b).range ≤ L) → neutral B ≤ L

variable {C} (A : PinnedCharts C)

theorem PinnedCharts.roots (b : SimpleIndex D) : polynomialRoots (A.φ b) := by
  apply polynomial_opposite
  intro i j
  obtain ⟨p,h⟩ := (C.pinned b.val b.property).2.2.2.2.1 i j
  exact ⟨p,fun z => by rw [A.pin,h]⟩

theorem PinnedCharts.invariant (b : SimpleIndex D) (g : RankOne)
    (hg : g.val ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    star (A.φ b g).val * A.H * (A.φ b g).val = A.H :=
  gram_invariant _ A.positive.isHermitian (adjoint_one _ (A.roots b) (A.paired b)) g hg

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOnePinned


section SourceRankOneTransport
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {H : Square m}

theorem adjoint_transport (hh : IsUnit H) (t x y u v : GLPoints m ℂ)
    (ht : star t.val * H * t.val = H)
    (hx : star x.val * H = H * u.val) (hy : star y.val * H = H * v.val)
    (e : t * x * t⁻¹ = y) : t * u * t⁻¹ = v := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Units.ext
  have h : star t.val * H = H * (t⁻¹).val := by
    exact (show star t.val * H * t.val * (t⁻¹).val = star t.val * H by simp [mul_assoc]).symm.trans
      (congrArg (fun a => a * (t⁻¹).val) ht)
  have he : t.val * x.val = y.val * t.val := congrArg Units.val (mul_inv_eq_iff_eq_mul.mp e)
  have h₁ : H * (u.val * (t⁻¹).val) = H * ((t⁻¹).val * v.val) := by
    calc
      _ = star (t.val * x.val) * H := by rw [star_mul,mul_assoc,h,← mul_assoc,← hx,mul_assoc]
      _ = _ := by rw [he,star_mul,mul_assoc,hy,← mul_assoc,h,mul_assoc]
  have h₂ := hh.mul_left_cancel h₁
  change t.val * u.val = v.val * t.val
  calc
    _ = t.val * (u.val * (t⁻¹).val) * t.val := by simp [mul_assoc]
    _ = _ := by rw [h₂,← mul_assoc,Units.mul_inv,one_mul]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneTransport


section SourceRankOneIsometries
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} (H : Square m)

def isometries : Subgroup (GLPoints m ℂ) where
  carrier := {g | star g.val * H * g.val = H}
  one_mem' := by change star (1 : Square m) * H * 1 = H; simp
  mul_mem' := by
    intro a b ha hb
    change star a.val * H * a.val = H at ha
    change star (a.val*b.val) * H * (a.val*b.val) = H
    rw [star_mul,← mul_assoc,mul_assoc (star b.val),mul_assoc (star b.val),ha]
    exact hb
  inv_mem' := by
    intro a ha
    change star a.val * H * a.val = H at ha
    change star (a⁻¹).val * H * (a⁻¹).val = H
    calc
      _ = star (a⁻¹).val * (star a.val * H * a.val) * (a⁻¹).val := by rw [ha]
      _ = _ := by rw [← mul_assoc,← mul_assoc,← star_mul,Units.mul_inv,star_one,
        one_mul,mul_assoc,Units.mul_inv,mul_one]

theorem rotations_isometric {J : Subgroup (GLPoints m ℂ)} (T : TorusChart r J)
    (ht : ∀ i : Fin r, T.t (Pi.mulSingle i rotation) ∈ isometries H)
    (s : Multiplicative (Weight r)) : T.t (lattice rotation s) ∈ isometries H := by
  let L := (isometries H).comap T.t
  change lattice rotation s ∈ L
  rw [rotations_generate]
  exact L.prod_mem (fun i _ => L.zpow_mem (ht i) _)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneIsometries


section SourceRankOneReadLower
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix MvPolynomial
variable {m : ℕ}

def readConjugate (g : GLPoints m ℂ) (b : Fin m × Fin m) :
    MvPolynomial (Fin m × Fin m) ℂ :=
  ∑ j, (∑ i, C ((g⁻¹).val b.1 i) * X (i,j)) * C (g.val j b.2)

theorem eval_conjugate (g y : GLPoints m ℂ) (p : MvPolynomial (Fin m × Fin m) ℂ) :
    eval (fun b => y.val b.1 b.2) (bind₁ (readConjugate g) p) =
      eval (fun b => (g⁻¹ * y * g).val b.1 b.2) p := by
  have h := aeval_bind₁ (fun b : Fin m × Fin m => y.val b.1 b.2) (readConjugate g) p
  simp only [aeval_eq_eval] at h
  rw [h]
  simp only [readConjugate,map_sum,map_mul,eval_C,eval_X,Units.val_mul,Matrix.mul_apply]

theorem inverse_lower (φ : RankOne →* GLPoints m ℂ) (p : MvPolynomial (Fin m × Fin m) ℂ)
    (hp : ∀ z, eval (fun b => (φ (elementary z)).val b.1 b.2) p = z) (x : ℂ) :
    eval (fun b => (φ (dagger (elementary (star x)))).val b.1 b.2)
      (-bind₁ (readConjugate (φ reflection)) p) = x := by
  rw [map_neg,eval_conjugate,opposite,map_mul,map_mul,map_inv]
  rw [show (φ reflection)⁻¹ * (φ reflection * φ (elementary (-x)) * (φ reflection)⁻¹) *
    φ reflection = φ (elementary (-x)) by group,hp,neg_neg]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneReadLower


section SourceRankOneLowerWeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {m r : ℕ} {H : Square m} {J U : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b : Weight r} (φ : RankOne →* GLPoints m ℂ)

theorem lower_weight (hu : RootMap T U b (fun z => φ (elementary z)))
    (hh : H.PosDef) (ht : ∀ i : Fin r, T.t (Pi.mulSingle i rotation) ∈ isometries H)
    (he : adjointAt φ H (elementary 1)) (t : SplitPoints r ℂ) (x : ℂ) :
    let v := fun z => φ (dagger (elementary (star z)))
    T.t t * v x * (T.t t)⁻¹ = v ((wtEval (-b) t : ℂ) * x) := by
  have hp := polynomial_opposite φ hu.2.2.2.2.1
  have ha := adjoint_all φ hh.isHermitian (adjoint_one φ hp he)
  refine weight_extension T _ (-b) hp.2 ?_ t x
  intro s z
  let a := lattice rotation s
  have hw : star (wtEval (-b) a : ℂ) = (wtEval b a : ℂ) := by
    rw [Complex.star_def,← Complex.inv_eq_conj (rotation_weight (-b) s)]
    simp [a,wtEval,Finset.prod_inv_distrib]
  refine adjoint_transport hh.isUnit _ _ _ _ _ (rotations_isometric H T ht s)
    (ha (elementary (star z))) (ha (elementary (star ((wtEval (-b) a : ℂ)*z)))) ?_
  rw [star_mul,hw,mul_comm (star z)]
  exact hu.2.2.2.2.2.2 a (star z)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneLowerWeight


section SourceRankOneLowerRoot
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {m r : ℕ} {H : Square m} {J U : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b : Weight r} (φ : RankOne →* GLPoints m ℂ)

theorem lower_root (hu : RootMap T U b (fun z => φ (elementary z)))
    (hm : φ.range ≤ J) (hh : H.PosDef)
    (ht : ∀ i : Fin r, T.t (Pi.mulSingle i rotation) ∈ isometries H)
    (he : adjointAt φ H (elementary 1)) :
    RootMap T J (-b) (fun z => φ (dagger (elementary (star z)))) := by
  refine ⟨neg_ne_zero.mpr hu.1,?_,?_,fun z => hm ⟨_,rfl⟩,
    (polynomial_opposite φ hu.2.2.2.2.1).2,?_,lower_weight φ hu hh ht he⟩
  · dsimp only
    rw [star_zero,elementary_zero,show dagger 1 = 1 from Subtype.ext conjTranspose_one,map_one]
  · intro x y
    dsimp only
    rw [add_comm,star_add,elementary_add,dagger_mul,map_mul]
  · obtain ⟨p,hp⟩ := hu.2.2.2.2.2.1
    exact ⟨_,inverse_lower φ p hp⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneLowerRoot


section SourceAdjointRootRead
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J U : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b : Weight r} {u : ℂ → GLPoints m ℂ} (P : GLPoints m ℂ)

def adjRoot (u : ℂ → GLPoints m ℂ) (z : ℂ) : GLPoints m ℂ :=
  P⁻¹ * star (u (star z)) * P

theorem adjRoot_eq (u : ℂ → GLPoints m ℂ) (z : ℂ) :
    star (u (star z)).val * P.val = P.val * (adjRoot P u z).val := by
  simp [adjRoot,← mul_assoc]

open MvPolynomial

def dualRead (p : MvPolynomial (Fin m × Fin m) ℂ) :=
  rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) p)

theorem eval_dualRead (y : GLPoints m ℂ) (p : MvPolynomial (Fin m × Fin m) ℂ) :
    eval (fun i => (star y).val i.1 i.2) (dualRead p) =
      star (eval (fun i => y.val i.1 i.2) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [dualRead]
  | add p q hp hq =>
    unfold dualRead at *
    rw [map_add,map_add,map_add,hp,hq,map_add,star_add]
  | mul_X p i hp =>
    unfold dualRead at *
    rw [map_mul,map_mul,map_mul,hp,map_mul,star_mul,mul_comm]
    simp

theorem adjRoot_inverse (h : RootMap T U b u) :
    ∃ q : MvPolynomial (Fin m × Fin m) ℂ, ∀ z,
      eval (fun i => (adjRoot P u z).val i.1 i.2) q = z := by
  obtain ⟨p,hp⟩ := h.2.2.2.2.2.1
  refine ⟨bind₁ (readConjugate P⁻¹) (dualRead p),?_⟩
  intro z
  rw [eval_conjugate,show (P⁻¹)⁻¹ * adjRoot P u z * P⁻¹ = star (u (star z)) by
    unfold adjRoot; group,eval_dualRead,hp,star_star]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointRootRead


section SourceAdjointRootWeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J U : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b : Weight r} {u : ℂ → GLPoints m ℂ} (P : GLPoints m ℂ)

open Polynomial
theorem adjRoot_polynomial (h : RootMap T U b u) (i j : Fin m) :
    ∃ p : ℂ[X], ∀ z, (adjRoot P u z).val i j = p.eval z := by
  choose p hp using h.2.2.2.2.1
  refine ⟨∑ l, (∑ k, C ((P⁻¹).val i k) * (p l k).map (starRingEnd ℂ)) *
    C (P.val l j),?_⟩
  intro z
  have e (l k : Fin m) : ((p l k).map (starRingEnd ℂ)).eval z =
      star ((p l k).eval (star z)) := by
    simpa using Polynomial.eval_map_apply (p := p l k) (starRingEnd ℂ) (star z)
  simp only [adjRoot,Units.val_mul,Units.coe_star,Matrix.mul_apply,
    star_eq_conjTranspose,conjTranspose_apply,hp,eval_finsetSum,eval_mul,eval_C,e]

theorem adjRoot_weight (h : RootMap T U b u)
    (ht : ∀ i : Fin r, T.t (Pi.mulSingle i rotation) ∈ isometries P.val)
    (t : SplitPoints r ℂ) (x : ℂ) :
    T.t t * adjRoot P u x * (T.t t)⁻¹ = adjRoot P u ((wtEval (-b) t : ℂ) * x) := by
  refine weight_extension T _ (-b) (adjRoot_polynomial P h) ?_ t x
  intro s z
  let a := lattice rotation s
  have hw : star (wtEval (-b) a : ℂ) = (wtEval b a : ℂ) := by
    rw [Complex.star_def,← Complex.inv_eq_conj (rotation_weight (-b) s)]
    simp [a,wtEval,Finset.prod_inv_distrib]
  refine adjoint_transport P.isUnit _ _ _ _ _ (rotations_isometric P.val T ht s)
    (adjRoot_eq P u z) (adjRoot_eq P u ((wtEval (-b) a : ℂ)*z)) ?_
  rw [star_mul,hw,mul_comm (star z)]
  exact h.2.2.2.2.2.2 a (star z)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointRootWeight


section SourceAdjointRootMap
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J U : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b : Weight r} {u : ℂ → GLPoints m ℂ} (P : GLPoints m ℂ)

theorem orbit_inside (v : ℂ → GLPoints m ℂ) (ha : b ≠ 0) (hz : v 0 = 1)
    (hw : ∀ t z, T.t t * v z * (T.t t)⁻¹ = v ((wtEval b t : ℂ)*z))
    (L : Subgroup (GLPoints m ℂ)) (ht : T.t.range ≤ L) (h : v 1 ∈ L) (x : ℂ) : v x ∈ L := by
  by_cases hx : x = 0
  · rw [hx,hz]; exact L.one_mem
  obtain ⟨t,e⟩ := weight_onto ha (Units.mk0 x hx)
  have hs : T.t t ∈ L := ht ⟨_,rfl⟩
  have k := L.mul_mem (L.mul_mem hs h) (L.inv_mem hs)
  rwa [hw,e,Units.val_mk0,mul_one] at k

theorem adjRoot_map (h : RootMap T U b u)
    (ht : ∀ i : Fin r, T.t (Pi.mulSingle i rotation) ∈ isometries P.val)
    (hm : adjRoot P u 1 ∈ J) : RootMap T J (-b) (adjRoot P u) := by
  have hz : adjRoot P u 0 = 1 := by simp [adjRoot,h.2.1]
  have hw := adjRoot_weight P h ht
  refine ⟨neg_ne_zero.mpr h.1,hz,?_,orbit_inside _ (neg_ne_zero.mpr h.1) hz hw J T.inside hm,
    adjRoot_polynomial P h,adjRoot_inverse P h,hw⟩
  intro x y
  unfold adjRoot
  rw [add_comm,star_add,h.2.2.1,star_mul]
  group

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointRootMap


section SourceAdjointShift
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J U : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b : Weight r} {u : ℂ → GLPoints m ℂ} (P : GLPoints m ℂ)

def changeGram (g : GLPoints m ℂ) : GLPoints m ℂ := star g * P * g

theorem adjRoot_shift (h : RootMap T U b u)
    (ht : ∀ i : Fin r, T.t (Pi.mulSingle i rotation) ∈ isometries P.val)
    (t : SplitPoints r ℂ) (z : ℂ) :
    adjRoot (changeGram P (T.t t)) u z =
      adjRoot P u ((wtEval b t : ℂ) * star (wtEval b t : ℂ) * z) := by
  let w := (wtEval b t : ℂ)
  have e : adjRoot (changeGram P (T.t t)) u z =
      (T.t t)⁻¹ * adjRoot P u (star w * z) * T.t t := by
    have he : star (star w * z) = w * star z := by rw [star_mul,star_star,mul_comm]
    unfold adjRoot changeGram
    rw [he,← h.2.2.2.2.2.2 t (star z),star_mul,star_mul,star_inv]
    group
  rw [e]
  have hw := adjRoot_weight P h ht t⁻¹ (star w * z)
  rw [map_inv,inv_inv,show wtEval (-b) t⁻¹ = wtEval b t by simp [wtEval],← mul_assoc (wtEval b t : ℂ)] at hw
  exact hw

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointShift


section SourceRankOnePinnedForm
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

structure PinnedForm (C : PinnedAction D) where
  H : Square m
  positive : H.PosDef
  torus : ∀ i : Fin r, let g := D.target.t (Pi.mulSingle i rotation)
                      star g.val * H * g.val = H
  φ : SimpleIndex D → RankOne →* GLPoints m ℂ
  diagonal : ∀ b (g : RankOne), g.val 0 1 = 0 → g.val 1 0 = 0 → φ b g ∈ D.target.t.range
  pin : ∀ b z, φ b (elementary z) = C.pin b.val z
  inside : ∀ b, (φ b).range ≤ neutral B
  paired : ∀ b, adjointAt (φ b) H (elementary 1)
  generate : ∀ L : Subgroup (GLPoints m ℂ), D.target.t.range ≤ L →
    (∀ b, (φ b).range ≤ L) → neutral B ≤ L

variable {C} (A : PinnedForm C)

def PinnedForm.charts : PinnedCharts C where
  H := A.H
  positive := A.positive
  torus := A.torus
  φ := A.φ
  diagonal := A.diagonal
  pin := A.pin
  oppositeRoot := by
    intro b
    apply lower_root (A.φ b) (U := D.borel) _ (A.inside b) A.positive A.torus (A.paired b)
    simp_rw [A.pin]
    exact C.pinned b.val b.property
  paired := A.paired
  generate := A.generate

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOnePinnedForm


section SourceRankOneScale
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix

def scaleRoot (w : ℂˣ) (a : RankOne) : RankOne :=
  ⟨!![a 0 0,(w : ℂ)*a 0 1; (w⁻¹ : ℂˣ).val*a 1 0,a 1 1], by
    have h := a.property
    rw [det_fin_two] at h
    simp only [det_fin_two,of_apply,cons_val_zero,cons_val_one]
    rw [mul_mul_mul_comm (w : ℂ),Units.mul_inv,one_mul]
    exact h⟩

theorem scale_mul (w : ℂˣ) (a b : RankOne) :
    scaleRoot w (a*b) = scaleRoot w a * scaleRoot w b := by
  apply Subtype.ext
  change (scaleRoot w (a*b)).val = (scaleRoot w a).val * (scaleRoot w b).val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaleRoot,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp

def negative (z : ℂ) : RankOne :=
  SpecialLinearGroup.transvection (i := (1 : Fin 2)) (j := 0) one_ne_zero z

theorem scale_upper (w : ℂˣ) (x : ℂ) :
    scaleRoot w (elementary x) = elementary ((w : ℂ)*x) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaleRoot,elementary,
    SpecialLinearGroup.transvection_coe]

theorem scale_lower (w : ℂˣ) (x : ℂ) :
    scaleRoot w (negative x) = negative ((w⁻¹ : ℂˣ).val*x) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaleRoot,negative,
    SpecialLinearGroup.transvection_coe]

theorem scale_diagonal (w : ℂˣ) (a : RankOne) (h : a.val 0 1 = 0) (k : a.val 1 0 = 0) :
    scaleRoot w a = a := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaleRoot,h,k]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneScale


section SourceRankOnePair
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b : Weight r} {u v : ℂ → GLPoints m ℂ}
  (φ : RankOne →* GLPoints m ℂ)
  (hu : ∀ z, φ (elementary z) = u z) (hv : ∀ z, φ (negative z) = v z)

include hu hv in
theorem pair_range (L : Subgroup (GLPoints m ℂ)) (h : ∀ z, u z ∈ L) (k : ∀ z, v z ∈ L) :
    φ.range ≤ L := by
  rintro _ ⟨g,rfl⟩
  refine SL2.transvection_induction (fun a => φ a ∈ L) ?_ ?_ g
  · intro i j hij z
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change φ (elementary z) ∈ L
      rw [hu]; exact h z
    · change φ (negative z) ∈ L
      rw [hv]; exact k z
    · exact (hij rfl).elim
  · intro a b' ha hb
    rw [map_mul]
    exact L.mul_mem ha hb

include hu hv in
theorem pair_action (hp : RootMap T J b u) (hn : RootMap T J (-b) v)
    (t : SplitPoints r ℂ) (g : RankOne) :
    T.t t * φ g * (T.t t)⁻¹ = φ (scaleRoot (wtEval b t) g) := by
  refine SL2.transvection_induction
    (fun a => T.t t * φ a * (T.t t)⁻¹ = φ (scaleRoot (wtEval b t) a)) ?_ ?_ g
  · intro i j hij z
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change T.t t * φ (elementary z) * _ = φ (scaleRoot _ (elementary z))
      rw [scale_upper,hu,hu,hp.2.2.2.2.2.2]
    · change T.t t * φ (negative z) * _ = φ (scaleRoot _ (negative z))
      rw [scale_lower,hv,hv,hn.2.2.2.2.2.2]
      simp [wtEval,Finset.prod_inv_distrib]
    · exact (hij rfl).elim
  · intro a b' ha hb
    rw [scale_mul,map_mul,map_mul,← ha,← hb]
    group

include hu hv in
theorem pair_diagonal (hp : RootMap T J b u) (hn : RootMap T J (-b) v)
    (g : RankOne) (h : g.val 0 1 = 0) (k : g.val 1 0 = 0) :
    φ g ∈ T.t.range := by
  apply T.maximal _ (pair_range φ hu hv J hp.2.2.2.1 hn.2.2.2.1 ⟨g,rfl⟩)
  intro t
  have e := pair_action φ hu hv hp hn t g
  rw [scale_diagonal _ _ h k] at e
  exact (mul_inv_eq_iff_eq_mul.mp e).symm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOnePair


section SourceRankOnePairedForm
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

def PairIntegration : Prop :=
  ∀ (m : ℕ) (u v : ℂ → (Matrix (Fin m) (Fin m) ℂ)ˣ)
    (E H F : Matrix (Fin m) (Fin m) ℂ),
    u 0 = 1 → v 0 = 1 →
    (∀ x y, u (x + y) = u x * u y) → (∀ x y, v (x + y) = v x * v y) →
    HasDerivAt (fun z : ℂ => (u z).val) E 0 →
    HasDerivAt (fun z : ℂ => (v z).val) F 0 →
    E * F = F * E + H → E * H = H * E - (2 : ℂ) • E → H * F = F * H - (2 : ℂ) • F →
    ∃ φ : Matrix.SpecialLinearGroup (Fin 2) ℂ →* (Matrix (Fin m) (Fin m) ℂ)ˣ,
      (∀ z, φ (Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one z) = u z) ∧
      (∀ z, φ (Matrix.SpecialLinearGroup.transvection (i := (1 : Fin 2)) (j := 0) one_ne_zero z) = v z)

structure PairedForm (C : PinnedAction D) where
  H : Square m
  positive : H.PosDef
  torus : ∀ i : Fin r, D.target.t (Pi.mulSingle i rotation) ∈ isometries H
  v : SimpleIndex D → ℂ → GLPoints m ℂ
  lower : ∀ b, RootMap D.target (neutral B) (-b.val) (v b)
  paired : ∀ b : SimpleIndex D, star (C.pin b.val 1).val * H = H * (v b 1).val
  triple : ∀ b : SimpleIndex D, ∃ E A F : Square m,
    HasDerivAt (fun z : ℂ => (C.pin b.val z).val) E 0 ∧
    HasDerivAt (fun z : ℂ => (v b z).val) F 0 ∧
    E * F = F * E + A ∧ E * A = A * E - (2 : ℂ) • E ∧ A * F = F * A - (2 : ℂ) • F
  generate : ∀ L : Subgroup (GLPoints m ℂ), D.target.t.range ≤ L →
    (∀ (b : SimpleIndex D) z, C.pin b.val z ∈ L) → (∀ b z, v b z ∈ L) → neutral B ≤ L

variable {C} (A : PairedForm C)

theorem pinned_positive (b : SimpleIndex D) : RootMap D.target (neutral B) b.val (C.pin b.val) := by
  have hp := C.pinned b.val b.property
  exact ⟨hp.1,hp.2.1,hp.2.2.1,fun t => D.definedBorel.1 (hp.2.2.2.1 t),hp.2.2.2.2⟩

theorem PairedForm.integrate (gen : PairIntegration) (b : SimpleIndex D) :
    ∃ φ : RankOne →* GLPoints m ℂ, (∀ z, φ (elementary z) = C.pin b.val z) ∧
      ∀ z, φ (negative z) = A.v b z := by
  obtain ⟨E,Y,N,h,k,x,y,z⟩ := A.triple b
  have p := C.pinned b.val b.property
  have q := A.lower b
  exact gen m _ _ E Y N p.2.1 q.2.1 p.2.2.1 q.2.2.1 h k x y z

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOnePairedForm


section SourceRankOneVelocity
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {m r : ℕ} {J U : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b : Weight r} {u : ℂ → GLPoints m ℂ}

def velocity (u : ℂ → GLPoints m ℂ) : Square m :=
  Matrix.of fun i j => deriv (fun z => (u z).val i j) 0

theorem velocity_deriv (h : RootMap T U b u) :
    HasDerivAt (fun z => (u z).val) (velocity u) 0 := by
  change HasDerivAt (fun z i j => (u z).val i j)
    (fun i j => deriv (fun z => (u z).val i j) 0) 0
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  obtain ⟨p,hp⟩ := h.2.2.2.2.1 i j
  apply DifferentiableAt.hasDerivAt
  simp_rw [hp]
  exact p.differentiableAt

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneVelocity


section SourceAdjointShiftLaws
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J U : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b : Weight r} {u : ℂ → GLPoints m ℂ} (P : GLPoints m ℂ)

open scoped ComplexOrder
theorem shifted_positive (g : GLPoints m ℂ) (hp : P.val.PosDef) :
    (changeGram P g).val.PosDef :=
  hp.conjTranspose_mul_mul_same (B := g.val) (by
    intro x y e
    simpa [Matrix.mulVec_mulVec] using congrArg (fun z => (g⁻¹).val *ᵥ z) e)

theorem gram_comm (x y : GLPoints m ℂ) (e : Commute x y)
    (h : star x.val * P.val * x.val = P.val) :
    star x.val * (changeGram P y).val * x.val = (changeGram P y).val := by
  have he : x.val * y.val = y.val * x.val := congrArg Units.val e.eq
  have hs : star x.val * star y.val = star y.val * star x.val := by
    rw [← star_mul,← star_mul,he]
  change star x.val * (star y.val * P.val * y.val) * x.val = star y.val * P.val * y.val
  simp only [mul_assoc] at h ⊢
  rw [← mul_assoc,hs,mul_assoc,← he,← mul_assoc P.val,← mul_assoc (star x.val),h]

theorem shifted_rotation (ht : ∀ i : Fin r, T.t (Pi.mulSingle i rotation) ∈ isometries P.val)
    (t : SplitPoints r ℂ) (i : Fin r) :
    T.t (Pi.mulSingle i rotation) ∈ isometries (changeGram P (T.t t)).val := by
  exact gram_comm P (T.t (Pi.mulSingle i rotation)) (T.t t)
    ((Commute.all _ _).map T.t) (ht i)

theorem velocity_scale {v : ℂ → GLPoints m ℂ} (hv : RootMap T J b v)
    (w : ℂ) (e : ∀ z, u z = v (w*z)) :
    velocity u = w • velocity v := by
  ext i j
  have hu := velocity_deriv hv
  change HasDerivAt (fun z i j => (v z).val i j) (fun i j => velocity v i j) 0 at hu
  have ha : HasDerivAt (fun z => (v z).val i j) (velocity v i j) (w * 0) := by
    simpa using (hasDerivAt_pi.mp (hasDerivAt_pi.mp hu i) j)
  have hh := ha.comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).const_mul w)
  change deriv (fun z => (u z).val i j) 0 = w * velocity v i j
  simpa only [e,Function.comp_def,mul_one,mul_comm] using! hh.deriv

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointShiftLaws


section SourceRankOneRealVelocity
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open scoped Matrix.Norms.Operator
variable {m r : ℕ} {J U : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b : Weight r} {u : ℂ → GLPoints m ℂ}

theorem real_velocity (h : RootMap T U b u) :
    HasDerivAt (fun z : ℝ => (u z).val) (velocity u) 0 := by
  have hu := velocity_deriv h
  change HasDerivAt (fun z i j => (u z).val i j)
    (fun i j => velocity u i j) 0 at hu
  change HasDerivAt (fun (z : ℝ) i j => (u z).val i j)
    (fun i j => velocity u i j) 0
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hc := hasDerivAt_pi.mp (hasDerivAt_pi.mp hu i) j
  apply HasDerivAt.comp_ofReal (e := fun z => (u z).val i j)
  simpa using hc

theorem velocity_at (h : RootMap T U b u) (t : ℝ) :
    HasDerivAt (fun z : ℝ => (u z).val) (velocity u * (u t).val) t := by
  have a := (show HasDerivAt (fun z : ℝ => (u z).val) (velocity u) (t-t) by
    simpa using real_velocity h).comp_sub_const t t
  have e (x : ℝ) : (u (x-t : ℝ)).val * (u t).val = (u x).val := by
    rw [← Units.val_mul,← h.2.2.1,Complex.ofReal_sub,sub_add_cancel]
  simpa only [e] using! a.mul_const (u t).val

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneRealVelocity


section SourceAdjointVelocity
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J U : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b : Weight r} {u : ℂ → GLPoints m ℂ} (P : GLPoints m ℂ)

open scoped Matrix.Norms.Operator
theorem velocity_nonzero (h : RootMap T U b u) : velocity u ≠ 0 := by
  intro e
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => (u y).val) 0 x := by
    simpa [e] using velocity_at h x
  have eq : (u 1).val = (u 0).val := by
    simpa using is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv) 1 0
  obtain ⟨p,hp⟩ := h.2.2.2.2.2.1
  have he := hp 1
  rw [eq,hp] at he
  exact zero_ne_one he

theorem velocity_conjugate (h : RootMap T U b u) (g : GLPoints m ℂ) :
    g.val * velocity u * (g⁻¹).val = velocity (fun z => g * u z * g⁻¹) := by
  have hd : HasDerivAt (fun z => g.val * (u z).val * (g⁻¹).val)
      (g.val * velocity u * (g⁻¹).val) 0 :=
    ((velocity_deriv h).const_mul g.val).mul_const (g⁻¹).val
  change HasDerivAt (fun z i j => (g.val * (u z).val * (g⁻¹).val) i j)
    (fun i j => (g.val * velocity u * (g⁻¹).val) i j) 0 at hd
  exact Matrix.ext fun i j => (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j).deriv.symm

theorem velocity_weight (h : RootMap T J b u) (t : SplitPoints r ℂ) :
    (T.t t).val * velocity u * ((T.t t)⁻¹).val = (wtEval b t : ℂ) • velocity u := by
  rw [velocity_conjugate h]
  exact velocity_scale h (wtEval b t) (h.2.2.2.2.2.2 t)

theorem velocity_nilpotent (h : RootMap T J b u) : IsNilpotent (velocity u) := by
  obtain ⟨t,e⟩ := weight_onto h.1 (Units.mk0 (1/2 : ℂ) (by norm_num))
  have he := velocity_weight h t
  rw [e,Units.val_mk0] at he
  exact scaledNilpotent (T.t t) (velocity u) (1/2) (by norm_num) (by norm_num) he

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointVelocity


section SourceAdjointTangent
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

open scoped Matrix.Norms.Operator
abbrev lin (x : Square m) := Matrix.toLinAlgEquiv' x

theorem root_tangent (hu : RootMap T (neutral B) b u) :
    Tangent B.J (lin (velocity u)) := by
  apply UniCurve.velocity_tangent (fun z => asGL m (u z)) (fun z => hu.2.2.2.1 z)
  · rw [hu.2.1,map_one]; rfl
  intro l
  let f : Square m →ₗ[ℂ] ℂ := l.comp Matrix.toLinAlgEquiv'.toLinearMap
  let g : Square m →L[ℂ] ℂ := ⟨f,f.continuous_of_finiteDimensional⟩
  exact g.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (velocity_deriv hu)

theorem pair_tangent (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v) :
    Tangent B.J (lin (velocity u) * lin (velocity v) - lin (velocity v) * lin (velocity u)) :=
  Conjectures.GeneralizedRamanujan.TangentCommutator _ B.J _ _ (root_tangent hu) (root_tangent hv)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointTangent


section SourceAdjointFixed
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

theorem lin_weight (hu : RootMap T (neutral B) b u) (t : SplitPoints r ℂ) :
    conjMap (asGL m (T.t t)) (lin (velocity u)) = (wtEval b t : ℂ) • lin (velocity u) := by
  have h := congrArg (Matrix.toLinAlgEquiv' (R := ℂ)) (velocity_weight hu t)
  rw [map_mul,map_mul,map_smul] at h
  exact h

theorem commute_product {A : Type} [Monoid A] (g : Aˣ) (E N : A)
    (h : (g.val * E * (g⁻¹).val) * (g.val * N * (g⁻¹).val) = E * N) :
    Commute g.val (E*N) := by
  have k := congrArg (fun X => X * g.val) h
  change g.val * (E*N) = E*N*g.val
  simp only [mul_assoc,Units.inv_mul,mul_one] at k ⊢
  rwa [← mul_assoc (g⁻¹).val,Units.inv_mul,one_mul] at k

theorem fixed_product (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v)
    (t : SplitPoints r ℂ) :
    Commute (asGL m (T.t t)).val (lin (velocity u) * lin (velocity v)) := by
  let g := asGL m (T.t t)
  let E := lin (velocity u)
  let N := lin (velocity v)
  have h : (g.val * E * (g⁻¹).val) * (g.val * N * (g⁻¹).val) = E * N := by
    change conjMap g E * conjMap g N = _
    rw [lin_weight hu,lin_weight hv,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [show wtEval (-b) t = (wtEval b t)⁻¹ by simp [wtEval,Finset.prod_inv_distrib],
      Units.mul_inv,one_smul]
  exact commute_product g E N h

theorem fixed_bracket (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v)
    (t : SplitPoints r ℂ) :
    Commute (asGL m (T.t t)).val
      (lin (velocity u) * lin (velocity v) - lin (velocity v) * lin (velocity u)) :=
  (fixed_product hu hv t).sub_right (fixed_product hv (by simpa using hu) t)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointFixed


section SourceAdjointLine
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

theorem exp_in_torus {Y : Module.End ℂ (Fin m → ℂ)} (hy : Tangent B.J Y)
    (hc : ∀ t, Commute (asGL m (T.t t)).val Y) (z : ℂ) :
    ∃ t, asGL m (T.t t) = exponentialUnit Y z := by
  let g := (asGL m).symm (exponentialUnit Y z)
  have hg : asGL m g = exponentialUnit Y z := (asGL m).apply_symm_apply _
  have gj : g ∈ neutral B := by
    change asGL m g ∈ B.J
    rw [hg]
    exact exponential_mem B.closed hy z
  have h (t) : g * T.t t = T.t t * g := by
    apply (asGL m).injective
    rw [map_mul,map_mul,hg]
    exact (exponential_commutes _ (hc t) z).eq.symm
  obtain ⟨t,e⟩ := T.maximal g gj h
  exact ⟨t,by rw [e,hg]⟩

theorem tangent_preserves_line {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (Y X : Module.End ℂ V)
    (h : ∀ z, ∃ c : ℂ, conjMap (exponentialUnit Y z) X = c • X) :
    ∃ c : ℂ, Y * X - X * Y = c • X := by
  have hv := conjugation_velocity Y X
  let S := Submodule.span ℂ ({X} : Set (Module.End ℂ V))
  suffices Y*X-X*Y ∈ S by
    obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨c,e.symm⟩
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S),Submodule.mem_dualCoannihilator]
  intro l hl
  have hz : (fun z => l (conjMap (exponentialUnit Y z) X)) = fun _ => 0 := by
    funext z
    obtain ⟨c,e⟩ := h z
    have hx : l X = 0 := ((Submodule.mem_dualAnnihilator l).mp hl) X (Submodule.subset_span (Set.mem_singleton X))
    rw [e,map_smul,hx,smul_zero]
  have hd := hv l
  rw [hz] at hd
  exact hd.unique (hasDerivAt_const _ _)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointLine


section SourceAdjointRootPair
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J U : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b : Weight r} {u : ℂ → GLPoints m ℂ} (P : GLPoints m ℂ)

open scoped Matrix.Norms.Operator
theorem real_star_velocity (h : RootMap T U b u) :
    HasDerivAt (fun z : ℝ => star (u z).val) (star (velocity u)) 0 := by
  have hu := real_velocity h
  change HasDerivAt (fun (z : ℝ) i j => (u z).val i j)
    (fun i j => velocity u i j) 0 at hu
  change HasDerivAt (fun (z : ℝ) i j => star ((u z).val j i))
    (fun i j => star (velocity u j i)) 0
  exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hu j) i).star

theorem adjRoot_pair (h : RootMap T U b u) (k : RootMap T J (-b) (adjRoot P u)) :
    star (velocity u) * P.val = P.val * velocity (adjRoot P u) := by
  have a := (real_star_velocity h).mul_const P.val
  have d := (real_velocity k).const_mul P.val
  have he (z : ℝ) : star (u z).val * P.val = P.val * (adjRoot P u z).val := by
    simpa using adjRoot_eq P u z
  apply a.unique
  simpa only [he] using! d

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointRootPair


section SourceAdjointBracket
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J U : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b : Weight r} {u : ℂ → GLPoints m ℂ} (P : GLPoints m ℂ)

theorem self_bracket {E N : Square m} (hp : star P.val = P.val)
    (he : star E * P.val = P.val * N) :
    star (E*N-N*E) * P.val = P.val * (E*N-N*E) := by
  have hn := congrArg star he
  rw [star_mul,star_mul,hp,star_star] at hn
  rw [star_sub,star_mul,star_mul,sub_mul,mul_assoc,mul_assoc,he,← hn,
    ← mul_assoc,← mul_assoc,← hn,he,mul_sub,mul_assoc,mul_assoc]

theorem dual_bracket {E N Y : Square m} (he : star E * P.val = P.val * N)
    (hy : star Y * P.val = P.val * Y) (h : E * Y = Y * E - (2 : ℂ) • E) :
    Y * N = N * Y - (2 : ℂ) • N := by
  apply P.isUnit.mul_left_cancel
  have h' := congrArg (fun x : Square m => star x * P.val) h
  change star (E*Y) * P.val = star (Y*E - (2 : ℂ) • E) * P.val at h'
  rw [star_mul,star_sub,star_mul,star_smul,star_ofNat,sub_mul,
    smul_mul_assoc,mul_assoc,mul_assoc,he,hy,← mul_assoc,← mul_assoc,hy,he] at h'
  simpa only [mul_assoc,mul_sub,mul_smul_comm] using h'

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointBracket


section SourceRankOneVelocityPair
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open scoped Matrix.Norms.Operator
variable {m r : ℕ} {J U : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

theorem pair_of_velocity (h : RootMap T U b u) (k : RootMap T J (-b) v)
    (H : Square m) (e : star (velocity u) * H = H * velocity v) :
    star (u 1).val * H = H * (v 1).val := by
  let f := fun x : ℝ => star (u x).val * H * (v ((1-x : ℝ) : ℂ)).val
  have hd (x : ℝ) : HasDerivAt f 0 x := by
    have hs : HasDerivAt (fun z : ℝ => star (u z).val)
        (star (velocity u * (u x).val)) x := by
      have hu := velocity_at h x
      change HasDerivAt (fun (z : ℝ) i j => (u z).val i j)
        (fun i j => (velocity u * (u x).val) i j) x at hu
      change HasDerivAt (fun (z : ℝ) i j => star ((u z).val j i))
        (fun i j => star ((velocity u * (u x).val) j i)) x
      exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hu j) i).star
    have ha := hs.mul_const H
    have hb : HasDerivAt (fun y : ℝ => (v ((1-y : ℝ) : ℂ)).val)
        (-(velocity v * (v ((1-x : ℝ) : ℂ)).val)) x := by
      simpa [Function.comp_def] using! (velocity_at k (1-x)).scomp x
        ((hasDerivAt_id' x).const_sub 1)
    have hz := ha.mul hb
    simpa only [f,Pi.mul_def,star_mul,mul_neg,← mul_assoc,
      show star (u x).val * star (velocity u) * H = star (u x).val * H * velocity v by
        rw [mul_assoc,e,mul_assoc],add_neg_cancel] using! hz
  have eq := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) 1 0
  simpa [f,h.2.1,k.2.1] using! eq

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneVelocityPair


section SourceRankOneIntegrated
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} {C : PinnedAction D} (A : PairedForm C)

def PairedForm.form (gen : PairIntegration) : PinnedForm C := by
  choose φ hu hv using A.integrate gen
  refine ⟨A.H,A.positive,A.torus,φ,?_,hu,?_,?_,?_⟩
  · exact fun b => pair_diagonal _ (hu b) (hv b) (pinned_positive b) (A.lower b)
  · exact fun b => pair_range _ (hu b) (hv b) (neutral B)
      ((pinned_positive (C := C) b).2.2.2.1) (A.lower b).2.2.2.1
  · intro b
    unfold adjointAt
    have e : dagger (elementary 1) = negative 1 := by
      simpa only [star_one,negative] using dagger_elementary 1
    rw [e,hu,hv]
    exact A.paired b
  · intro L ht hi
    apply A.generate L ht
    · exact fun b z => hi b ⟨elementary z,hu b z⟩
    · exact fun b z => hi b ⟨negative z,hv b z⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneIntegrated


section SourceRankOneTangentForm
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

structure TangentForm (C : PinnedAction D) where
  H : Square m
  positive : H.PosDef
  torus : ∀ i : Fin r, D.target.t (Pi.mulSingle i rotation) ∈ isometries H
  v : SimpleIndex D → ℂ → GLPoints m ℂ
  lower : ∀ b, RootMap D.target (neutral B) (-b.val) (v b)
  paired : ∀ b : SimpleIndex D, star (velocity (C.pin b.val)) * H = H * velocity (v b)
  triple : ∀ b : SimpleIndex D, let E := velocity (C.pin b.val)
                              let N := velocity (v b)
                              let Y := E*N-N*E
                              E * Y = Y * E - (2 : ℂ) • E ∧ Y * N = N * Y - (2 : ℂ) • N
  generate : ∀ L : Subgroup (GLPoints m ℂ), D.target.t.range ≤ L →
    (∀ (b : SimpleIndex D) z, C.pin b.val z ∈ L) → (∀ b z, v b z ∈ L) → neutral B ≤ L

variable {C} (A : TangentForm C)

def TangentForm.pairedForm : PairedForm C where
  H := A.H
  positive := A.positive
  torus := A.torus
  v := A.v
  lower := A.lower
  paired := fun b => pair_of_velocity (C.pinned _ b.property) (A.lower b) A.H (A.paired b)
  triple := by
    intro b
    let E := velocity (C.pin b.val)
    let N := velocity (A.v b)
    exact ⟨E,E*N-N*E,N,velocity_deriv (C.pinned _ b.property),velocity_deriv (A.lower b),
      by abel,A.triple b⟩
  generate := A.generate

def TangentForm.form : PinnedForm C :=
  A.pairedForm.form Conjectures.GeneralizedRamanujan.PairedRootIntegration

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneTangentForm


section SourceAdjointForm
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

structure AdjointForm (C : PinnedAction D) where
  P : GLPoints m ℂ
  positive : P.val.PosDef
  torus : ∀ i : Fin r, D.target.t (Pi.mulSingle i rotation) ∈ isometries P.val
  inside : ∀ b : SimpleIndex D, adjRoot P (C.pin b.val) 1 ∈ neutral B
  bracket : ∀ b : SimpleIndex D, let E := velocity (C.pin b.val)
                               let N := (P⁻¹).val * star E * P.val
                               let Y := E*N-N*E
                               E * Y = Y * E - (2 : ℂ) • E
  generate : ∀ L : Subgroup (GLPoints m ℂ), D.target.t.range ≤ L →
    (∀ b : SimpleIndex D, C.pin b.val 1 ∈ L) →
    (∀ b : SimpleIndex D, adjRoot P (C.pin b.val) 1 ∈ L) → neutral B ≤ L

variable {C} (A : AdjointForm C)

theorem AdjointForm.lower (b : SimpleIndex D) :
    RootMap D.target (neutral B) (-b.val) (adjRoot A.P (C.pin b.val)) :=
  adjRoot_map A.P (C.pinned _ b.property) A.torus (A.inside b)

theorem AdjointForm.velocity_eq (b : SimpleIndex D) :
    velocity (adjRoot A.P (C.pin b.val)) =
      (A.P⁻¹).val * star (velocity (C.pin b.val)) * A.P.val := by
  have h := adjRoot_pair A.P (C.pinned _ b.property) (A.lower b)
  rw [mul_assoc,h,← mul_assoc,Units.inv_mul,one_mul]

def AdjointForm.tangent : TangentForm C where
  H := A.P.val
  positive := A.positive
  torus := A.torus
  v := fun b => adjRoot A.P (C.pin b.val)
  lower := A.lower
  paired := fun b => adjRoot_pair A.P (C.pinned _ b.property) (A.lower b)
  triple := by
    intro b
    have he := adjRoot_pair A.P (C.pinned _ b.property) (A.lower b)
    have hy := self_bracket A.P A.positive.isHermitian he
    dsimp only
    have h := A.bracket b
    dsimp only at h
    rw [← A.velocity_eq b] at h
    exact ⟨h,dual_bracket A.P he hy h⟩
  generate := fun L ht hu hv => A.generate L ht (fun b => hu b 1) (fun b => hv b 1)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointForm


section SourceAdjointVelocityShift
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J U : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b : Weight r} {u : ℂ → GLPoints m ℂ} (P : GLPoints m ℂ)

def negVelocity (u : ℂ → GLPoints m ℂ) : Square m :=
  (P⁻¹).val * star (velocity u) * P.val

theorem negVelocity_eq (h : RootMap T U b u) (k : RootMap T J (-b) (adjRoot P u)) :
    negVelocity P u = velocity (adjRoot P u) := by
  unfold negVelocity
  rw [mul_assoc,adjRoot_pair P h k,← mul_assoc,Units.inv_mul,one_mul]

theorem negVelocity_shift (h : RootMap T U b u)
    (ht : ∀ i : Fin r, T.t (Pi.mulSingle i rotation) ∈ isometries P.val)
    (hm : adjRoot P u 1 ∈ J) (t : SplitPoints r ℂ) :
    negVelocity (changeGram P (T.t t)) u =
      ((‖(wtEval b t : ℂ)‖ ^ 2 : ℝ) : ℂ) • negVelocity P u := by
  have hl := adjRoot_map P h ht hm
  have hm' : adjRoot (changeGram P (T.t t)) u 1 ∈ J := by
    rw [adjRoot_shift P h ht]; exact hl.2.2.2.1 _
  have hl' := adjRoot_map _ h (shifted_rotation P ht t) hm'
  rw [negVelocity_eq _ h hl',negVelocity_eq _ h hl]
  have e := velocity_scale hl _ (adjRoot_shift P h ht t)
  simpa only [Complex.star_def,Complex.mul_conj',Complex.ofReal_pow] using e

theorem bracket_rescale (E N : Square m) (c w : ℂ)
    (h : (E*N-N*E)*E-E*(E*N-N*E) = c • E) (hw : w*c = 2) :
    E*(E*(w • N)-(w • N)*E) = (E*(w • N)-(w • N)*E)*E - (2 : ℂ) • E := by
  apply eq_sub_iff_add_eq.mpr
  have h' := congrArg (fun X : Square m => w • X) h
  change w • ((E*N-N*E)*E-E*(E*N-N*E)) = w • c • E at h'
  rw [smul_smul,hw,smul_sub] at h'
  rw [← h',mul_smul_comm,smul_mul_assoc,← smul_sub,smul_mul_assoc,mul_smul_comm]
  abel

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointVelocityShift


section SourceAdjointNormalize
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

structure RootLineForm (C : PinnedAction D) where
  P : GLPoints m ℂ
  positive : P.val.PosDef
  torus : ∀ i : Fin r, D.target.t (Pi.mulSingle i rotation) ∈ isometries P.val
  inside : ∀ b : SimpleIndex D, adjRoot P (C.pin b.val) 1 ∈ neutral B
  line : ∀ b : SimpleIndex D, let E := velocity (C.pin b.val)
                            let N := negVelocity P (C.pin b.val)
                            let Y := E*N-N*E
                            ∃ c : ℂ, Y * E - E * Y = c • E
  generate : ∀ L : Subgroup (GLPoints m ℂ), D.target.t.range ≤ L →
    (∀ b : SimpleIndex D, C.pin b.val 1 ∈ L) →
    (∀ b : SimpleIndex D, adjRoot P (C.pin b.val) 1 ∈ L) → neutral B ≤ L

variable {C} (A : RootLineForm C)

def RootLineForm.normalize (t : SplitPoints r ℂ)
    (hs : ∀ b : SimpleIndex D, let E := velocity (C.pin b.val)
                              let N := negVelocity A.P (C.pin b.val)
                              let Y := E*N-N*E
                              ∃ c : ℂ, Y*E-E*Y = c • E ∧
                                ((‖(wtEval b.val t : ℂ)‖ ^ 2 : ℝ) : ℂ) * c = 2) :
    AdjointForm C where
  P := changeGram A.P (D.target.t t)
  positive := shifted_positive _ _ A.positive
  torus := shifted_rotation A.P A.torus t
  inside := by
    intro b
    rw [adjRoot_shift A.P (C.pinned _ b.property) A.torus]
    exact (adjRoot_map A.P (C.pinned _ b.property) A.torus (A.inside b)).2.2.2.1 _
  bracket := by
    intro b
    obtain ⟨c,h,e⟩ := hs b
    have he := bracket_rescale _ _ c _ h e
    rw [← negVelocity_shift A.P (C.pinned _ b.property) A.torus (A.inside b) t] at he
    exact he
  generate := by
    intro L ht hu hv
    apply A.generate L ht hu
    intro b
    have hl := adjRoot_map A.P (C.pinned _ b.property) A.torus (A.inside b)
    have h := hv b
    rw [adjRoot_shift A.P (C.pinned _ b.property) A.torus] at h
    exact root_line hl (fun s => ht ⟨_,rfl⟩) ⟨_,by
      exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (star_ne_zero.mpr (Units.ne_zero _))) one_ne_zero,h⟩ 1

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointNormalize


section SourceAdjointCoefficient
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} {C : PinnedAction D} (A : RootLineForm C)

def PositiveCoefficient : Prop :=
  ∀ (m : ℕ) (P : (Matrix (Fin m) (Fin m) ℂ)ˣ) (E N : Matrix (Fin m) (Fin m) ℂ) (c : ℂ),
    E ≠ 0 → IsNilpotent E →
    star E * (star P.val * P.val) = (star P.val * P.val) * N →
    (E * N - N * E) * E - E * (E * N - N * E) = c • E →
    ∃ a : ℝ, 0 < a ∧ (a : ℂ) = c

def PrescribeWeights : Prop :=
  ∀ (r : ℕ) (ι : Type) (a : ι → Fin r → ℤ),
    LinearIndependent ℚ (fun i j => (a i j : ℚ)) →
    ∀ c : ι → ℝ, (∀ i, 0 < c i) →
    ∃ t : Fin r → ℂˣ, ∀ i, ‖((∏ j, t j ^ a i j : ℂˣ) : ℂ)‖ ^ 2 = c i

def IndependentSimple (D : BasedDual G B r) :=
  LinearIndependent ℚ (fun (b : SimpleIndex D) (j : Fin r) => (b.val j : ℚ))

theorem RootLineForm.coefficient (hp : PositiveCoefficient) (b : SimpleIndex D) :
    let E := velocity (C.pin b.val)
    let N := negVelocity A.P (C.pin b.val)
    let Y := E*N-N*E
    ∃ a : ℝ, 0 < a ∧ Y * E - E * Y = (a : ℂ) • E := by
  obtain ⟨P,e⟩ := gram_basis A.positive
  obtain ⟨c,h⟩ := A.line b
  have hu := pinned_positive (C := C) b
  have ha : star (velocity (C.pin b.val)) * A.P.val =
      A.P.val * negVelocity A.P (C.pin b.val) := by
    simp [negVelocity,← mul_assoc]
  rw [e] at ha
  obtain ⟨a,ha',rfl⟩ := hp m P _ _ c (velocity_nonzero hu) (velocity_nilpotent hu) ha h
  exact ⟨a,ha',h⟩

def RootLineForm.adjoint (hp : PositiveCoefficient) (hw : PrescribeWeights)
    (hi : IndependentSimple D) : AdjointForm C := by
  choose a ha he using A.coefficient hp
  let c := fun b => 2 / a b
  have hc (b) : 0 < c b := div_pos (by norm_num) (ha b)
  let t := (hw r (SimpleIndex D) (fun b => b.val) hi c hc).choose
  have ht := (hw r (SimpleIndex D) (fun b => b.val) hi c hc).choose_spec
  apply A.normalize t
  intro b
  refine ⟨a b,he b,?_⟩
  have e : ‖(wtEval b.val t : ℂ)‖ ^ 2 = 2 / a b := ht b
  rw [e,Complex.ofReal_div,Complex.ofReal_ofNat,div_mul_cancel₀ _ (by exact_mod_cast (ha b).ne')]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointCoefficient


section SourceAdjointRootLine
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

theorem root_bracket_line (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v) :
    let E := velocity u
    let N := velocity v
    let Y := E*N-N*E
    ∃ c : ℂ, Y * E - E * Y = c • E := by
  let E := lin (velocity u)
  let N := lin (velocity v)
  let Y := E*N-N*E
  have h (z : ℂ) : ∃ c : ℂ, conjMap (exponentialUnit Y z) E = c • E := by
    obtain ⟨t,e⟩ := exp_in_torus (pair_tangent hu hv) (fixed_bracket hu hv) z
    refine ⟨(wtEval b t : ℂ),?_⟩
    change conjMap (exponentialUnit (lin (velocity u) * lin (velocity v) -
      lin (velocity v) * lin (velocity u)) z) E = _
    rw [← e]
    exact lin_weight hu t
  obtain ⟨c,hc⟩ := tangent_preserves_line Y E h
  refine ⟨c,?_⟩
  apply Matrix.toLinAlgEquiv'.injective
  simp only [map_sub,map_mul,map_smul]
  exact hc

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointRootLine


section SourceAdjointCompactPin
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

structure CompactPin (C : PinnedAction D) where
  P : GLPoints m ℂ
  positive : P.val.PosDef
  torus : ∀ i : Fin r, D.target.t (Pi.mulSingle i rotation) ∈ isometries P.val
  inside : ∀ b : SimpleIndex D, adjRoot P (C.pin b.val) 1 ∈ neutral B
  generate : ∀ L : Subgroup (GLPoints m ℂ), D.target.t.range ≤ L →
    (∀ b : SimpleIndex D, C.pin b.val 1 ∈ L) →
    (∀ b : SimpleIndex D, adjRoot P (C.pin b.val) 1 ∈ L) → neutral B ≤ L

variable {C} (A : CompactPin C)

def CompactPin.lines : RootLineForm C where
  P := A.P
  positive := A.positive
  torus := A.torus
  inside := A.inside
  line := by
    intro b
    have hu := pinned_positive (C := C) b
    have hv := adjRoot_map A.P hu A.torus (A.inside b)
    dsimp only
    rw [negVelocity_eq A.P hu hv]
    exact root_bracket_line hu hv
  generate := A.generate

def CompactPin.form (hp : PositiveCoefficient) (hw : PrescribeWeights)
    (hi : IndependentSimple D) : TangentForm C :=
  (A.lines.adjoint hp hw hi).tangent

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointCompactPin


section SourceAdjointUpper
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D) (P : GLPoints m ℂ)

def pinUpper : Subgroup (GLPoints m ℂ) :=
  Subgroup.closure {x | ∃ (b : SimpleIndex D) (z : ℂ), C.pin b.val z = x}

def gramAdj (g : GLPoints m ℂ) := P⁻¹ * star g * P

theorem gramAdj_mul (x y : GLPoints m ℂ) :
    gramAdj P (x*y) = gramAdj P y * gramAdj P x := by
  unfold gramAdj
  rw [star_mul]
  group

theorem gramAdj_inv (x : GLPoints m ℂ) : gramAdj P x⁻¹ = (gramAdj P x)⁻¹ := by
  simp [gramAdj,star_inv,mul_assoc]

theorem upper_in (L : Subgroup (GLPoints m ℂ)) (ht : D.target.t.range ≤ L)
    (hu : ∀ b : SimpleIndex D, C.pin b.val 1 ∈ L) : pinUpper C ≤ L := by
  unfold pinUpper
  rw [Subgroup.closure_le]
  rintro _ ⟨b,z,rfl⟩
  exact root_line (pinned_positive (C := C) b) (fun t => ht ⟨t,rfl⟩) ⟨1,one_ne_zero,hu b⟩ z

theorem adjoint_in (ht : ∀ i : Fin r, D.target.t (Pi.mulSingle i rotation) ∈ isometries P.val)
    (L : Subgroup (GLPoints m ℂ)) (hl : D.target.t.range ≤ L)
    (hv : ∀ b : SimpleIndex D, adjRoot P (C.pin b.val) 1 ∈ L)
    (x : GLPoints m ℂ) (h : x ∈ pinUpper C) : gramAdj P x ∈ L := by
  induction h using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨b,z,rfl⟩ := hy
    have hu := C.pinned _ b.property
    have hz : adjRoot P (C.pin b.val) 0 = 1 := by simp [adjRoot,hu.2.1]
    have hx := orbit_inside _ (neg_ne_zero.mpr hu.1) hz (adjRoot_weight P hu ht) L hl (hv b) (star z)
    simpa only [adjRoot,gramAdj,star_star] using hx
  | one => simp [gramAdj]
  | mul x y _ _ hx hy => rw [gramAdj_mul]; exact L.mul_mem hy hx
  | inv x _ hx => rw [gramAdj_inv]; exact L.inv_mem hx

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointUpper


section SourceAdjointSeparate
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} {C : PinnedAction D} (A : CompactPin C)

theorem CompactPin.lower (b : SimpleIndex D) :
    RootMap D.target (neutral B) (-b.val) (adjRoot A.P (C.pin b.val)) :=
  adjRoot_map A.P (C.pinned _ b.property) A.torus (A.inside b)

include A in
theorem CompactPin.hgen : neutral B ≤ Subgroup.closure D.simpleGenerators := by
  apply A.generate _ (fun _ h => Subgroup.subset_closure (Or.inl h))
  · exact fun b => Subgroup.subset_closure
      (Or.inr ⟨_,_,1,b.property,Or.inl (pinned_positive (C := C) b),rfl⟩)
  · exact fun b => Subgroup.subset_closure (Or.inr ⟨_,_,1,b.property,Or.inr (A.lower b),rfl⟩)

theorem CompactPin.shift_lower (b : SimpleIndex D) (t : SplitPoints r ℂ) :
    RootMap D.target (neutral B) (-b.val) (adjRoot (changeGram A.P (D.target.t t)) (C.pin b.val)) := by
  apply adjRoot_map _ (C.pinned _ b.property) (shifted_rotation A.P A.torus t)
  rw [adjRoot_shift A.P (C.pinned _ b.property) A.torus]
  exact (A.lower b).2.2.2.1 _

theorem norm_onto {b : Weight r} (hb : b ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∃ t : SplitPoints r ℂ, ‖(wtEval b t : ℂ)‖ ^ 2 = c := by
  have h : (Real.sqrt c : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  obtain ⟨t,e⟩ := weight_onto hb (Units.mk0 _ h)
  exact ⟨t,by rw [e,Units.val_mk0,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hc.le]⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointSeparate


section SourceAdjointSeparateIntegral
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} {C : PinnedAction D} (A : CompactPin C)

theorem CompactPin.integrate (hp : PositiveCoefficient) (b : SimpleIndex D) :
    ∃ (t : SplitPoints r ℂ) (φ : RankOne →* GLPoints m ℂ),
      (∀ z, φ (elementary z) = C.pin b.val z) ∧
      ∀ z, φ (negative z) = adjRoot (changeGram A.P (D.target.t t)) (C.pin b.val) z := by
  obtain ⟨a,ha,he⟩ := A.lines.coefficient hp b
  obtain ⟨t,ht⟩ := norm_onto (C.pinned _ b.property).1 (div_pos (show (0 : ℝ) < 2 by norm_num) ha)
  have hw : ((‖(wtEval b.val t : ℂ)‖ ^ 2 : ℝ) : ℂ) * (a : ℂ) = 2 := by
    rw [ht,Complex.ofReal_div,Complex.ofReal_ofNat,div_mul_cancel₀ _ (by exact_mod_cast ha.ne')]
  let P := changeGram A.P (D.target.t t)
  let u := C.pin b.val
  let v := adjRoot P u
  let E := velocity u
  let N := velocity v
  let Y := E*N-N*E
  have h := C.pinned _ b.property
  have k := A.shift_lower b t
  have hr : E*Y = Y*E - (2 : ℂ) • E := by
    have e := bracket_rescale _ _ _ _ he hw
    rw [show A.lines.P = A.P from rfl,← negVelocity_shift A.P h A.torus (A.inside b) t,negVelocity_eq _ h k] at e
    exact e
  have hx := adjRoot_pair P h k
  have hy := self_bracket P (shifted_positive _ _ A.positive).isHermitian hx
  refine ⟨t,?_⟩
  exact Conjectures.GeneralizedRamanujan.PairedRootIntegration m u v E Y N
    h.2.1 k.2.1 h.2.2.1 k.2.2.1 (velocity_deriv h) (velocity_deriv k)
    (by unfold Y; abel) hr (dual_bracket P hx hy hr)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointSeparateIntegral
