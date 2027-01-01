import Conjectures.LanglandsBridges.Assembly.Compare
noncomputable section
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
variable (S : Set (W k F)) (hs : S ⊆ (deg k F).ker)
include hs in
theorem ng_ker : NG k F S ≤ (res k F).toMonoidHom.ker := by
  let : T2Space (G k) := inferInstanceAs (T2Space (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
  apply Subgroup.topologicalClosure_minimal
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨w,hw,rfl⟩
    have e : w.val.2 = 1 := hs hw
    change res k F w.val.1 = 1
    exact w.property.trans (by rw [e];exact zpow_zero _)
  exact isClosed_eq (res k F).continuous continuous_const

def resU (hs : S ⊆ (deg k F).ker) : PiU k F S →* G k :=
  QuotientGroup.lift (NG k F S) (res k F).toMonoidHom (ng_ker k F S hs)

theorem continuous_resU : Continuous (resU k F S hs) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (res k F).continuous

theorem image_iff (g : PiU k F S) (n : Multiplicative ℤ) :
    (g,n) ∈ (pairU k F S).range ↔ resU k F S hs g = phi k ^ n.toAdd := by
  constructor
  · rintro ⟨w,hw⟩
    have e₁ := congrArg Prod.fst hw
    have e₂ := congrArg Prod.snd hw
    change QuotientGroup.mk' (NG k F S) w.val.1 = g at e₁
    change w.val.2 = n at e₂
    rw [← e₁,← e₂]
    exact w.property
  · refine QuotientGroup.induction_on g ?_
    intro a ha
    exact ⟨⟨(a,n),ha⟩,rfl⟩

abbrev WeilOpen := (pairU k F S).range

def toOpen : W k F →* WeilOpen k F S := (pairU k F S).rangeRestrict

include full hs in
theorem identification :
    (NW k F S).map (j k F) = NG k F S ∧
    Continuous (resU k F S hs) ∧ Function.Surjective (resU k F S hs) ∧
    (∀ g n, (g,n) ∈ WeilOpen k F S ↔ resU k F S hs g = phi k ^ n.toAdd) ∧
    ∃ e : (W k F ⧸ NW k F S) ≃ₜ* ↥(WeilOpen k F S),
      ∀ w : W k F, e (QuotientGroup.mk w) = toOpen k F S w := by
  obtain ⟨he,e,h⟩ := compare k F full S hs
  refine ⟨he,continuous_resU k F S hs,?_,image_iff k F S hs,e,fun w => Subtype.ext (h w)⟩
  intro g
  obtain ⟨x,hx⟩ := restrict_surjective k F full g
  exact ⟨QuotientGroup.mk x,hx⟩

include full hs in
theorem descends (H : Type) [Group H] [TopologicalSpace H] [T2Space H] (a : W k F →* H)
    (ha : Continuous a) (hS : ∀ w ∈ S, a w = 1) :
    ∃! c : WeilOpen k F S →* H, Continuous c ∧ c.comp (toOpen k F S) = a := by
  have hn : NW k F S ≤ a.ker :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal hS)
      (isClosed_eq ha continuous_const)
  let b := QuotientGroup.lift (NW k F S) a hn
  have hb : Continuous b := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr ha
  obtain ⟨_,_,_,_,e,he⟩ := identification k F full S hs
  let c := b.comp e.symm.toMulEquiv.toMonoidHom
  have hh : c.comp (toOpen k F S) = a := by
    ext w
    change b (e.symm (toOpen k F S w)) = _
    rw [← he,e.symm_apply_apply];rfl
  refine ⟨c,⟨hb.comp e.symm.continuous,hh⟩,?_⟩
  intro d hd
  ext x
  obtain ⟨w,rfl⟩ := (pairU k F S).rangeRestrict_surjective x
  exact DFunLike.congr_fun (hd.2.trans hh.symm) w
#print axioms identification
#print axioms descends
end DanusWeil.Places
