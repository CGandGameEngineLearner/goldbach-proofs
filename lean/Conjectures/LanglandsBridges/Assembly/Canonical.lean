import Conjectures.LanglandsBridges.Assembly.AllInertia

noncomputable section
namespace DanusWeil.Places

variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]

-- Define the subgroup using *all* extensions to the chosen algebraic closure.
def inertiaOver (T : Set (ValuationSubring F)) : Set (G F) :=
  {g | ∃ R ∈ T, ∃ V : ValuationSubring (AlgebraicClosure F),
    (∀ x : F, algebraMap F (AlgebraicClosure F) x ∈ V ↔ x ∈ R) ∧
    ∀ x, V.valuation x ≤ 1 →
      V.valuation ((show Gal(AlgebraicClosure F/F) from g) x - x) < 1}

attribute [local instance] Subgroup.is_normal_topologicalClosure
def closedOver (T : Set (ValuationSubring F)) : Subgroup (G F) :=
  (Subgroup.normalClosure (inertiaOver F T)).topologicalClosure
instance normalOver (T : Set (ValuationSubring F)) : (closedOver F T).Normal := by
  unfold closedOver; infer_instance
instance isClosedOver (T : Set (ValuationSubring F)) : IsClosed (closedOver F T : Set (G F)) :=
  Subgroup.isClosed_topologicalClosure _

abbrev GaloisOver (T : Set (ValuationSubring F)) := G F ⧸ closedOver F T
def pairOver (T : Set (ValuationSubring F)) : W k F →* GaloisOver F T × Multiplicative ℤ :=
  ((QuotientGroup.mk' (closedOver F T)).comp (j k F)).prod (deg k F)
abbrev WeilOver (T : Set (ValuationSubring F)) := (pairOver k F T).range
def project (T : Set (ValuationSubring F)) : W k F →* WeilOver k F T :=
  (pairOver k F T).rangeRestrict
def degreeOver (T : Set (ValuationSubring F)) : WeilOver k F T →* Multiplicative ℤ :=
  (MonoidHom.snd _ _).comp (WeilOver k F T).subtype
def forgetOver (T : Set (ValuationSubring F)) : WeilOver k F T →* GaloisOver F T :=
  (MonoidHom.fst _ _).comp (WeilOver k F T).subtype

variable (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
variable {P : Type} (v : P → ValuationSubring (AlgebraicClosure F))
  (b : P → ValuationSubring F) (U : Set P)
  (hv : ∀ i (x : F), algebraMap F (AlgebraicClosure F) x ∈ v i ↔ x ∈ b i)
local notation "T" => (b '' U)
local notation "ν" => (fun i => ValuationSubring.valuation (v i))
local notation "J" => inertiaSet k F ν U

include hv in
theorem intrinsic_inertia :
    closedOver F T = NG k F J := by
  rw [closed_inertia]
  have he : inertiaOver F T = allGaloisInertia F ν U := by
    ext g
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,V,hV,hg⟩
      refine ⟨i,hi,V,Valuation.isEquiv_iff_val_le_one.mpr ?_,hg⟩
      intro x
      change V.valuation (algebraMap F _ x) ≤ 1 ↔ (v i).valuation (algebraMap F _ x) ≤ 1
      rw [ValuationSubring.valuation_le_one_iff,ValuationSubring.valuation_le_one_iff]
      exact (hV x).trans (hv i x).symm
    · rintro ⟨i,hi,V,hV,hg⟩
      refine ⟨b i,⟨i,hi,rfl⟩,V,fun x => ?_,hg⟩
      rw [← hv i x,← ValuationSubring.valuation_le_one_iff,
        ← ValuationSubring.valuation_le_one_iff]
      exact Valuation.isEquiv_iff_val_le_one.mp hV
  unfold closedOver
  rw [he]

include full hv in
theorem intrinsic_comparison :
    ∃ e : (W k F ⧸ NW k F J) ≃ₜ* ↥(WeilOver k F T),
      ∀ w : W k F, e (QuotientGroup.mk w) = project k F T w := by
  suffices h : ∀ (N : Subgroup (G F)) [N.Normal], N = NG k F J →
      let p := ((QuotientGroup.mk' N).comp (j k F)).prod (deg k F)
      ∃ e : (W k F ⧸ NW k F J) ≃ₜ* ↥p.range,
        ∀ w : W k F, e (QuotientGroup.mk w) = p.rangeRestrict w from
    h _ (intrinsic_inertia k F v b U hv)
  rintro _ _ rfl
  exact (identification k F full J (by rintro w ⟨i,_,hw⟩;exact hw.1)).2.2.2.2

#print axioms intrinsic_comparison

variable (D : Set (ValuationSubring F))
theorem closed_constants : closedOver F D ≤ (res k F).toMonoidHom.ker := by
  let : T2Space (G k) := inferInstanceAs (T2Space (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
  apply Subgroup.topologicalClosure_minimal
  · apply Subgroup.normalClosure_le_normal
    rintro g ⟨_,_,V,_,h⟩
    let σ : Gal(AlgebraicClosure F/F) := g
    have h' : ∀ x, V.valuation x ≤ 1 → V.valuation (σ x - x^1) < 1 := by simpa using h
    let z : ArithmeticLift k F V.valuation 0 :=
      ⟨σ,isometric F V.valuation 1 one_ne_zero σ h',by simpa using h⟩
    exact z.restriction.trans (pow_zero _)
  exact isClosed_eq (res k F).continuous continuous_const

def constantsOver : GaloisOver F D →* G k :=
  QuotientGroup.lift (closedOver F D) (res k F).toMonoidHom (closed_constants k F D)
theorem continuous_constants : Continuous (constantsOver k F D) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (res k F).continuous

theorem weil_iff (g : GaloisOver F D) (n : Multiplicative ℤ) :
    (g,n) ∈ WeilOver k F D ↔ constantsOver k F D g = phi k ^ n.toAdd := by
  constructor
  · rintro ⟨w,hw⟩
    have e₁ := congrArg Prod.fst hw
    have e₂ := congrArg Prod.snd hw
    change QuotientGroup.mk' (closedOver F D) w.val.1 = g at e₁
    change w.val.2 = n at e₂
    rw [← e₁,← e₂]
    exact w.property
  · refine QuotientGroup.induction_on g ?_
    intro a ha
    exact ⟨⟨(a,n),ha⟩,rfl⟩

theorem project_continuous : Continuous (project k F D) :=
  (((show Continuous (QuotientGroup.mk' (closedOver F D)) from continuous_quot_mk).comp
    (cj k F)).prodMk (cd k F)).subtype_mk _

theorem project_surjective : Function.Surjective (project k F D) :=
  (pairOver k F D).rangeRestrict_surjective

theorem forget_inj : Function.Injective (forgetOver k F D) := by
  rintro ⟨⟨x,n⟩,hx⟩ ⟨⟨y,m⟩,hy⟩ h
  change x = y at h
  subst y
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact Multiplicative.toAdd.injective (phi_injective k
    (((weil_iff k F D x n).mp hx).symm.trans ((weil_iff k F D x m).mp hy)))

include full in
theorem absolute_sequence :
    Function.Surjective (constantsOver k F D) ∧
    DenseRange (forgetOver k F D) ∧ Function.Injective (forgetOver k F D) ∧
    Continuous (degreeOver k F D) ∧ Function.Surjective (degreeOver k F D) ∧
    IsOpen ((degreeOver k F D).ker : Set (WeilOver k F D)) ∧
    IsCompact ((degreeOver k F D).ker : Set (WeilOver k F D)) ∧
    (degreeOver k F D).ker.map (forgetOver k F D) = (constantsOver k F D).ker := by
  have hc : Continuous (degreeOver k F D) := continuous_snd.comp continuous_subtype_val
  refine ⟨?_,?_,forget_inj k F D,hc,?_,isOpen_discrete ({1} : Set (Multiplicative ℤ))
    |>.preimage hc,?_,?_⟩
  · intro g
    obtain ⟨x,hx⟩ := restrict_surjective k F full g
    exact ⟨QuotientGroup.mk x,hx⟩
  · intro z
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective z
    have hd : (QuotientGroup.mk' (closedOver F D)) y ∈ closure ((QuotientGroup.mk' (closedOver F D)) '' (Set.range (j k F))) := image_closure_subset_closure_image
      (show Continuous (QuotientGroup.mk' (closedOver F D)) from continuous_quot_mk)
      ⟨y,dense_j k F full y,rfl⟩
    apply closure_mono _ hd
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨project k F D w,rfl⟩
  · intro n
    obtain ⟨x,hx⟩ := (weil_degree k F full).1 n
    exact ⟨project k F D x,hx⟩
  · have h : ((degreeOver k F D).ker : Set (WeilOver k F D)) =
        (project k F D) '' ((deg k F).ker : Set (W k F)) := by
      ext x
      obtain ⟨w,rfl⟩ := project_surjective k F D x
      constructor
      · exact fun hw => ⟨w,hw,rfl⟩
      · rintro ⟨y,hy,he⟩
        rw [← he]; exact hy
    rw [h]
    exact (compact_geo k F).image (project_continuous k F D)
  · ext x
    constructor
    · rintro ⟨⟨⟨g,n⟩,hg⟩,hn,rfl⟩
      change n = 1 at hn
      subst n
      exact ((weil_iff k F D g 1).mp hg).trans (zpow_zero _)
    · intro hx
      have h := (weil_iff k F D x 1).mpr ((show constantsOver k F D x = 1 from hx).trans
        (zpow_zero (phi k)).symm)
      exact ⟨⟨(x,1),h⟩,rfl,rfl⟩

#print axioms absolute_sequence
end DanusWeil.Places
