import Conjectures.LanglandsBridges.Assembly.ConstantTerm.Period

open MeasureTheory TopologicalSpace LiuSynthesis
open scoped ENNReal
namespace LiuAssembly
noncomputable section

private theorem compareOrbit {K D X : Type} [Group K] [Group D]
    [MeasurableSpace K] [MeasurableSpace D] [MeasurableSpace X]
    [MeasurableMul K] [MeasurableMul₂ D]
    (μ : Measure K) (ν : Measure D) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.IsMulRightInvariant] [ν.IsMulLeftInvariant]
    (φ : K → X) (ψ : D → X) (j : K → D)
    (hφ : Measurable φ) (hψ : Measurable ψ) (hj : Measurable j)
    (h : ∀ d, ∃ a, ∀ k, ψ (j k * d) = φ (k * a)) :
    μ.map φ = ν.map ψ := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hφ, lintegral_map hf hψ]
  let F (k : K) (d : D) := f (ψ (j k * d))
  have hF : Measurable (Function.uncurry F) :=
    hf.comp (hψ.comp ((hj.comp measurable_fst).mul measurable_snd))
  have hK (d : D) : ∫⁻ k, F k d ∂μ = ∫⁻ k, f (φ k) ∂μ := by
    obtain ⟨a,ha⟩ := h d
    simp only [F,ha]
    exact lintegral_mul_right_eq_self (fun k => f (φ k)) a
  have hD (k : K) : ∫⁻ d, F k d ∂ν = ∫⁻ d, f (ψ d) ∂ν :=
    lintegral_mul_left_eq_self (fun d => f (ψ d)) (j k)
  have e := lintegral_lintegral_swap (μ := μ) (ν := ν) (f := F) hF.aemeasurable
  simpa only [hK,hD,lintegral_const,measure_univ,mul_one] using e.symm

private def massOne (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] : Measure K :=
  Measure.haarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by
    change (interior (Set.univ : Set K)).Nonempty
    simp⟩ : PositiveCompacts K)

section
variable (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private instance prob : IsProbabilityMeasure (massOne K) := by
  constructor
  unfold massOne
  exact Measure.haarMeasure_self

private instance haar : (massOne K).IsHaarMeasure := by
  unfold massOne
  infer_instance

private instance right :
    (massOne K).IsMulRightInvariant := by
  constructor
  intro g
  have hm := (continuous_id (X := K)).mul (continuous_const (y := g))
  have := (Measure.isProbabilityMeasure_map_iff (μ := massOne K) hm.measurable.aemeasurable).mpr (prob K)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
end

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Every compact subset fits in a compact subgroup. Neither commutativity
nor normality of the arithmetic subgroup is imposed. -/
def CompactlyElliptic (H : Type) [Group H] [TopologicalSpace H] : Prop :=
  ∀ C : Set H, IsCompact C → ∃ K : Subgroup H, IsCompact (K : Set H) ∧ C ⊆ K

theorem compactCover [WeaklyLocallyCompactSpace H] (A : Subgroup H)
    [CompactSpace (H ⧸ A)] (he : CompactlyElliptic H) :
    ∃ K : Subgroup H, IsCompact (K : Set H) ∧
      Function.Surjective (fun k : K => (↑(k.val) : H ⧸ A)) := by
  obtain ⟨C,hC,h⟩ := compactLiftLeft A Set.univ isCompact_univ
  obtain ⟨K,hK,hsub⟩ := he C hC
  refine ⟨K,hK,?_⟩
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨a,ha,c,hc,hac⟩ := h y⁻¹ (Set.mem_univ _)
  have hy := congrArg (fun z => z⁻¹) hac
  simp only [inv_inv,mul_inv_rev] at hy
  refine ⟨⟨c⁻¹,K.inv_mem (hsub hc)⟩,?_⟩
  rw [hy,QuotientGroup.mk_mul_of_mem _ (A.inv_mem ha)]

def orbitProb (A K : Subgroup H) [CompactSpace K] [MeasurableSpace (H ⧸ A)] :
    Measure (H ⧸ A) := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  exact (massOne K).map (fun k : K => (↑(k.val) : H ⧸ A))

variable (A K : Subgroup H) [CompactSpace K] [MeasurableSpace (H ⧸ A)] [BorelSpace (H ⧸ A)]

theorem orbitProb_one : IsProbabilityMeasure (orbitProb A K) := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  have hm : Continuous (fun k : K => (↑(k.val) : H ⧸ A)) :=
    QuotientGroup.continuous_mk.comp continuous_subtype_val
  exact (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr (prob K)

theorem orbitProb_invariant [SecondCountableTopology H] (he : CompactlyElliptic H)
    (hs : Function.Surjective (fun k : K => (↑(k.val) : H ⧸ A))) (u : H) :
    MeasurePreserving (fun x : H ⧸ A => u • x) (orbitProb A K) (orbitProb A K) := by
  have hk : IsCompact (K : Set H) := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨D,hD,hsub⟩ := he (insert u (K : Set H)) (hk.insert u)
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  let φ (k : K) : H ⧸ A := ↑k.val
  let ψ (d : D) : H ⧸ A := ↑d.val
  let j (k : K) : D := ⟨k.val,hsub (Set.mem_insert_of_mem _ k.property)⟩
  have hφ : Continuous φ := QuotientGroup.continuous_mk.comp continuous_subtype_val
  have hψ : Continuous ψ := QuotientGroup.continuous_mk.comp continuous_subtype_val
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have : SecondCountableTopology D := secondCountableTopology_induced D H Subtype.val
  have : MeasurableMul₂ D := ⟨continuous_mul.measurable⟩
  have eq : orbitProb A K = (massOne D).map ψ := by
    apply compareOrbit (massOne K) (massOne D) φ ψ j hφ.measurable hψ.measurable hj.measurable
    intro d
    obtain ⟨a,ha⟩ := hs (ψ d)
    refine ⟨a,fun k => ?_⟩
    exact congrArg (fun x : H ⧸ A => k.val • x) ha.symm
  rw [eq]
  let v : D := ⟨u,hsub (Set.mem_insert _ _)⟩
  have hm : Measurable (fun x : H ⧸ A => u • x) := (continuous_const_smul u).measurable
  refine ⟨hm,?_⟩
  rw [Measure.map_map hm hψ.measurable]
  have hv := measurePreserving_mul_left (massOne D) v
  exact (Measure.map_map hψ.measurable hv.measurable).symm.trans (congrArg (Measure.map ψ) hv.map_eq)
/-- The index, representatives and averaging equation are obtained for each
locally constant function. This gives no uniform degree bound. -/
private theorem haar_mean {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (μ : Measure B) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (f : B → ℂ) (hf : IsLocallyConstant f) :
    ∃ (S : Subgroup B) (_ : IsOpen (S : Set B)) (_ : Fintype (B ⧸ S)),
      (∀ s ∈ S, ∀ k, f (k * s) = f k) ∧
      (Fintype.card (B ⧸ S) : ℂ) * (∫ k, f k ∂μ) = ∑ x : B ⧸ S, f x.out := by
  classical
  obtain ⟨S,hS,hfS⟩ := rightSmoothOfCompactSupport ⊥ f
    (by intro γ hγ g; simp [Subgroup.mem_bot.mp hγ]) hf Set.univ isCompact_univ
    (fun g _ => ⟨1,one_mem _,g,Set.mem_univ _,(one_mul g).symm⟩)
  have := S.quotient_finite_of_isOpen hS
  let := Fintype.ofFinite (B ⧸ S)
  refine ⟨S,hS,inferInstance,hfS,?_⟩
  have hval (k : B) : f (QuotientGroup.mk (s := S) k).out = f k := by
    obtain ⟨j,hj⟩ := QuotientGroup.mk_out_eq_mul S k
    rw [hj,hfS j j.property]
  have hsum (k : B) : ∑ x : B ⧸ S, f (k * x.out) = ∑ x : B ⧸ S, f x.out := by
    refine Eq.trans ?_ (Equiv.sum_comp (MulAction.toPerm k) (fun x : B ⧸ S => f x.out))
    apply Finset.sum_congr rfl
    intro x _
    have hq : (MulAction.toPerm k) x = (↑(k * x.out) : B ⧸ S) :=
      congrArg (fun a : B ⧸ S => k • a) (Quotient.out_eq x).symm
    rw [hq]
    exact (hval _).symm
  have hi (x : B ⧸ S) : Integrable (fun k => f (k * x.out)) μ :=
    (hf.continuous.comp (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e := integral_finsetSum (μ := μ) Finset.univ
    (f := fun (x : B ⧸ S) k => f (k * x.out)) (fun x _ => hi x)
  simp only [hsum,integral_mul_right_eq_self,integral_const,probReal_univ,one_smul,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  exact e.symm

theorem orbitProb_mean (f : H ⧸ A → ℂ) (hf : Continuous f)
    (hl : IsLocallyConstant (fun k : K => f ↑k.val)) :
    ∃ (S : Subgroup K) (_ : IsOpen (S : Set K)) (_ : Fintype (K ⧸ S)),
      (∀ s ∈ S, ∀ k : K, f ↑(k * s).val = f ↑k.val) ∧
      (Fintype.card (K ⧸ S) : ℂ) * (∫ x, f x ∂orbitProb A K) =
        ∑ x : K ⧸ S, f ↑x.out.val := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  have hm : Continuous (fun k : K => (↑(k.val) : H ⧸ A)) :=
    QuotientGroup.continuous_mk.comp continuous_subtype_val
  unfold orbitProb
  rw [integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable]
  exact haar_mean (massOne K) _ hl

/-- A specified open subgroup of the compact cover acting on the left
of the integrand gives a sum over inverses of right coset representatives. -/
private theorem left_mean {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (μ : Measure B) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (S : Subgroup B) [Fintype (B ⧸ S)] (f : B → ℂ) (hf : Continuous f)
    (hS : ∀ s ∈ S, ∀ k, f (s * k) = f k) :
    (Fintype.card (B ⧸ S) : ℂ) * (∫ k, f k ∂μ) = ∑ x : B ⧸ S, f x.out⁻¹ := by
  have hval (k : B) : f (QuotientGroup.mk (s := S) k).out⁻¹ = f k⁻¹ := by
    obtain ⟨j,hj⟩ := QuotientGroup.mk_out_eq_mul S k
    rw [hj,mul_inv_rev,hS _ (S.inv_mem j.property)]
  have hsum (k : B) : ∑ x : B ⧸ S, f (x.out⁻¹ * k) = ∑ x : B ⧸ S, f x.out⁻¹ := by
    refine Eq.trans ?_ (Equiv.sum_comp (MulAction.toPerm k⁻¹) (fun x : B ⧸ S => f x.out⁻¹))
    apply Finset.sum_congr rfl
    intro x _
    have hq : (MulAction.toPerm k⁻¹) x = (↑(k⁻¹ * x.out) : B ⧸ S) :=
      congrArg (fun a : B ⧸ S => k⁻¹ • a) (Quotient.out_eq x).symm
    rw [hq,hval,mul_inv_rev,inv_inv]
  have hi (x : B ⧸ S) : Integrable (fun k => f (x.out⁻¹ * k)) μ :=
    (hf.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e := integral_finsetSum (μ := μ) Finset.univ
    (f := fun (x : B ⧸ S) k => f (x.out⁻¹ * k)) (fun j _ => hi j)
  simp only [hsum,integral_mul_left_eq_self,integral_const,probReal_univ,one_smul,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  exact e.symm

theorem orbitProb_level (S : Subgroup K) [Fintype (K ⧸ S)]
    (f : H ⧸ A → ℂ) (hf : Continuous f)
    (hs : ∀ s ∈ S, ∀ k : K, f ↑(s * k).val = f ↑k.val) :
    (Fintype.card (K ⧸ S) : ℂ) * (∫ x, f x ∂orbitProb A K) =
      ∑ x : K ⧸ S, f ↑(x.out⁻¹).val := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  have hm : Continuous (fun k : K => (↑(k.val) : H ⧸ A)) :=
    QuotientGroup.continuous_mk.comp continuous_subtype_val
  unfold orbitProb
  rw [integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable]
  exact left_mean (massOne K) S _ (hf.comp hm) hs

end
end LiuAssembly

#print axioms LiuAssembly.compactCover
#print axioms LiuAssembly.orbitProb_invariant

#print axioms LiuAssembly.orbitProb_mean

#print axioms LiuAssembly.orbitProb_level
