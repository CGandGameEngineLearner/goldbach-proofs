import Conjectures.LanglandsBridges.Assembly.Stage.Geometric
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace LiuStage
noncomputable section
universe u
variable {S A D : Scheme.{u}} (f : A ⟶ S) (q : D ⟶ A) (t : S ⟶ A) (ht : t ≫ f = 𝟙 S)

set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

lemma changeSquare {V W : Over S} (r : V ⟶ W) :
    IsPullback ((Over.pullback f).map r).left (pullback.fst V.hom f)
      (pullback.fst W.hom f) r.left := by
  apply IsPullback.of_right _ _ (IsPullback.of_hasPullback W.hom f).flip
  · simp
    exact (IsPullback.of_hasPullback V.hom f).flip
  · simp

variable [UniversallyClosed f] [Etale q]

lemma shrinkNear {V W : Over S} (r : V ⟶ W) (a c : Source f q W)
    (h : (Over.pullback f).map r ≫ a = (Over.pullback f).map r ≫ c) :
    ∃ U : W.left.Opens, Set.range r.left ⊆ U ∧
      ∀ {N : Over S} (k : N ⟶ W), Set.range k.left ⊆ U →
        (Over.pullback f).map k ≫ a = (Over.pullback f).map k ≫ c := by
  let d := pullback.diagonal q
  let l : pullback W.hom f ⟶ pullback q q :=
    pullback.lift a.left c.left ((Over.w a).trans (Over.w c).symm)
  let bad := (l ⁻¹' Set.range d)ᶜ
  have hb : IsClosed bad :=
    (d.isOpenEmbedding.isOpen_range.preimage l.continuous).isClosed_compl
  let pr := pullback.fst W.hom f
  let U : W.left.Opens := ⟨(pr '' bad)ᶜ, (pr.isClosedMap _ hb).isOpen_compl⟩
  refine ⟨U, ?_, ?_⟩
  · rintro _ ⟨v,rfl⟩
    change r.left v ∉ pr '' bad
    rintro ⟨w,hw,he⟩
    obtain ⟨y,hy,_⟩ := Scheme.exists_preimage_of_isPullback (changeSquare f r) w v he
    have eq : ((Over.pullback f).map r).left ≫ l =
        (((Over.pullback f).map r).left ≫ a.left) ≫ d := by
      have ha := congrArg Over.Hom.left h
      apply pullback.hom_ext <;> simp [d,l]
      exact ha.symm
    apply hw
    refine ⟨(((Over.pullback f).map r).left ≫ a.left) y, ?_⟩
    rw [← hy]
    exact congrArg (fun e : _ ⟶ pullback q q => e y) eq.symm
  · intro N k hk
    let j := ((Over.pullback f).map k).left
    have hs : Set.range (j ≫ l) ⊆ Set.range d := by
      rintro _ ⟨y,rfl⟩
      by_contra hn
      apply (show k.left (pullback.fst N.hom f y) ∉ pr '' bad from hk ⟨_,rfl⟩)
      refine ⟨j y,hn,?_⟩
      exact congrArg (fun e : _ ⟶ W.left => e y) (changeSquare f k).w
    have he := IsOpenImmersion.lift_fac d (j ≫ l) hs
    have h₁ := congrArg (fun e => e ≫ pullback.fst q q) he
    have h₂ := congrArg (fun e => e ≫ pullback.snd q q) he
    simp only [d,l,Category.assoc,pullback.diagonal_fst,pullback.diagonal_snd,
      Category.comp_id,pullback.lift_fst,pullback.lift_snd] at h₁ h₂
    exact Over.OverMorphism.ext (h₁.symm.trans h₂)

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

theorem stageComparison_injective :
    Function.Injective (stageComparison f q s) := by
  intro x y he
  obtain ⟨X,v,a,c,rfl,rfl⟩ := (Scheme.pointSmallEtale s).toPresheafFiber_jointly_surjective₂
    (P := pres q (Over.pullback f)) x y
  unfold stageComparison at he
  rw [evaluate_germ,evaluate_germ] at he
  obtain ⟨U,hU,hu⟩ := shrinkNear f q (V := Over.mk s) (W := (Scheme.Etale.forget S).obj X)
    v a c ((fiberSections f q s).injective he)
  let j : (U : Scheme) ⟶ X.left := U.ι
  have hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion U.ι)
  have hej : Etale j := inferInstance
  have : Etale X.hom := X.prop
  let W := (Scheme.Etale.forget S).obj X
  let Y := Scheme.Etale.mk (j ≫ X.hom)
  let k : (Scheme.Etale.forget S).obj Y ⟶ W := Over.homMk j rfl
  let i : Y ⟶ X := (Scheme.Etale.forget S).preimage k
  have hv : Set.range v.left ⊆ Set.range j := by
    change Set.range v.left ⊆ Set.range U.ι
    rw [Scheme.Opens.range_ι]
    exact hU
  let w₀ : Spec (.of Ω) ⟶ (U : Scheme) := IsOpenImmersion.lift j v.left hv
  have hw : w₀ ≫ j = v.left := IsOpenImmersion.lift_fac j v.left hv
  let w : Over.mk s ⟶ (Scheme.Etale.forget S).obj Y :=
    Over.homMk w₀ (by
      change _ ≫ j ≫ X.hom = s
      rw [← Category.assoc,hw]
      exact Over.w v)
  apply ((Scheme.pointSmallEtale s).toPresheafFiber_eq_iff'
    (P := pres q (Over.pullback f)) X v a c).mpr
  refine ⟨Y,i,w,?_,?_⟩
  · change w ≫ (Scheme.Etale.forget S).map i = v
    rw [Functor.map_preimage]
    exact Over.OverMorphism.ext hw
  · change (Over.pullback f).map ((Scheme.Etale.forget S).map i) ≫ a =
      (Over.pullback f).map ((Scheme.Etale.forget S).map i) ≫ c
    rw [Functor.map_preimage]
    apply hu k
    change Set.range U.ι ⊆ _
    rw [Scheme.Opens.range_ι]

#print axioms stageComparison_injective

variable {ι : Type*} {K : ι → Type u} [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]
  (b : ∀ i, Spec (.of (K i)) ⟶ S) [IsSeparated q]
  [∀ i, PreconnectedSpace ↥(pullback (b i) f : Scheme.{u})]

theorem properStageExtension (h : t ≫ f = 𝟙 S)
    (hb : ⋃ i, Set.range (b i) = Set.univ)
    (baseChange : ∀ i, Function.Surjective (stageComparison f q (b i)))
    (split : ∀ i (y : ↥(pullback q (pullback.snd (b i) f) : Scheme.{u})),
      ∃ a : Sections (fiberCover f q (b i)), y ∈ Set.range a.val)
    (z : S ⟶ D) (hz : z ≫ q = t) :
    ∃! a : Sections q, t ≫ a.val = z := by
  exact stageExtension f q t b h hb
    (fun i => ⟨stageComparison_injective f q (b i), baseChange i⟩) split z hz

#print axioms properStageExtension
