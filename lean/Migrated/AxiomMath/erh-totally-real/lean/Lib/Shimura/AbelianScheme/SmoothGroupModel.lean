import Lib.Shimura.AbelianScheme.CMOrderCoefficients
import Lib.General.Geometry.SmoothSchemeModel

/-! # Spreading a smooth separated commutative group over finitely many integral coefficients

The three structure maps descend simultaneously. Schematic dominance on flat powers
tests the group identities, including commutativity, on the original fibre.
Adapted to the native additive group objects from GrpObjDescendsToFgSubalgebra. -/

noncomputable section
open scoped CategoryTheory.AddMonObj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AddMonObj
namespace New.ModelDescent
namespace GroupCoefficients

section PointLaws

def pushPt {S S' : Scheme.{0}} {G' : Over S'} {G : Over S} {f : S' ⟶ S} {φ : G'.left ⟶ G.left}
    (w : φ ≫ G.hom = G'.hom ≫ f) {T : Over S'} (x : T ⟶ G') : Over.mk (T.hom ≫ f) ⟶ G :=
  Over.homMk (x.left ≫ φ) (by
    show (x.left ≫ φ) ≫ G.hom = T.hom ≫ f
    rw [Category.assoc, w, ← Category.assoc, Over.w x])

def IsSquare {S S' : Scheme.{0}} {G' : Over S'} {G : Over S} (φ : G'.left ⟶ G.left)
    (φ₂ : (G' ⊗ G').left ⟶ (G ⊗ G).left) : Prop :=
  φ₂ ≫ (fst G G).left = (fst G' G').left ≫ φ ∧ φ₂ ≫ (snd G G).left = (snd G' G').left ≫ φ

variable {Z U : Scheme.{0}} {j : U ⟶ Z}

variable {G : Over Z} {A : Over U} {φ : A.left ⟶ G.left}

theorem pushPt_surjective (h : IsPullback φ A.hom G.hom j) (T : Over U) (x₀ : Over.mk (T.hom ≫ j) ⟶ G) :
    ∃ x : T ⟶ A, pushPt h.w x = x₀ := by
  refine ⟨Over.homMk (h.lift x₀.left T.hom (by simp)) (h.lift_snd _ _ _), ?_⟩
  apply Over.OverMorphism.ext
  exact h.lift_fst _ _ _

variable [AddGrpObj A] (w : φ ≫ G.hom = A.hom ≫ j)

theorem pushPt_add {m : G ⊗ G ⟶ G}
    (hm : ∀ φ₂ : (A ⊗ A).left ⟶ (G ⊗ G).left, IsSquare φ φ₂ → φ₂ ≫ m.left = (σ[A]).left ≫ φ)
    {T : Over U} (x y : T ⟶ A) : lift (pushPt w x) (pushPt w y) ≫ m = pushPt w (x + y) := by
  have hsq : IsSquare φ (lift (pushPt w (fst A A)) (pushPt w (snd A A))).left := by
    unfold IsSquare
    constructor
    · rw [← Over.comp_left, lift_fst]
      rfl
    · rw [← Over.comp_left, lift_snd]
      rfl
  have key := hm _ hsq
  have hL : lift (pushPt w x) (pushPt w y) =
      Over.homMk (U := Over.mk (T.hom ≫ j)) (V := Over.mk ((A ⊗ A).hom ≫ j)) (lift x y).left
        (by
          show (lift x y).left ≫ ((A ⊗ A).hom ≫ j) = T.hom ≫ j
          rw [← Category.assoc, Over.w]) ≫
        lift (pushPt w (fst A A)) (pushPt w (snd A A)) := by
    apply hom_ext
    · rw [lift_fst, Category.assoc, lift_fst]
      apply Over.OverMorphism.ext
      change x.left ≫ φ = (lift x y).left ≫ (fst A A).left ≫ φ
      rw [← Category.assoc, ← Over.comp_left, lift_fst]
    · rw [lift_snd, Category.assoc, lift_snd]
      apply Over.OverMorphism.ext
      change y.left ≫ φ = (lift x y).left ≫ (snd A A).left ≫ φ
      rw [← Category.assoc, ← Over.comp_left, lift_snd]
  apply Over.OverMorphism.ext
  rw [hL, Over.comp_left, Over.comp_left, Category.assoc, key]
  change (lift x y).left ≫ (σ[A]).left ≫ φ = (x + y).left ≫ φ
  rw [Hom.add_def, Over.comp_left, Category.assoc]

theorem pushPt_neg {i : G ⟶ G} (hi : φ ≫ i.left = (AddGrpObj.neg (X := A)).left ≫ φ) {T : Over U} (x : T ⟶ A) :
    pushPt w x ≫ i = pushPt w (-x) := by
  apply Over.OverMorphism.ext
  change (x.left ≫ φ) ≫ i.left = (-x).left ≫ φ
  rw [Category.assoc, hi, Hom.neg_def, Over.comp_left, Category.assoc]

theorem pushPt_zero {e : 𝟙_ (Over Z) ⟶ G} (he : j ≫ e.left = (ζ[A]).left ≫ φ) (T : Over U) :
    toUnit _ ≫ e = pushPt w (0 : T ⟶ A) := by
  apply Over.OverMorphism.ext
  change (toUnit (Over.mk (T.hom ≫ j))).left ≫ e.left = (0 : T ⟶ A).left ≫ φ
  rw [Hom.zero_def, Over.comp_left, Category.assoc, ← he]
  have h1 : (toUnit (Over.mk (T.hom ≫ j))).left = T.hom ≫ j := by
    simp
  have h2 : (toUnit T).left = T.hom := by
    simp
  rw [h1, h2, Category.assoc]

end PointLaws

variable {Z U : Scheme.{0}} {j : U ⟶ Z}

private theorem hom_ext_of_points (j : U ⟶ Z) [QuasiCompact j] [IsSchemeTheoreticallyDominant j]
    {X Y : Over Z} [Flat X.hom] [IsSeparated Y.hom] {f g : X ⟶ Y}
    (h : ∀ (T : Over U) (t : Over.mk (T.hom ≫ j) ⟶ X), t ≫ f = t ≫ g) : f = g :=
  over_ext j f g (h _ _)

variable {G : Over Z} {A : Over U} {φ : A.left ⟶ G.left}

def sq (w : φ ≫ G.hom = A.hom ≫ j) : (A ⊗ A).left ⟶ (G ⊗ G).left :=
  (lift (pushPt w (fst A A)) (pushPt w (snd A A))).left

theorem isSquare_sq (w : φ ≫ G.hom = A.hom ≫ j) : IsSquare φ (sq w) := by
  constructor
  · simp only [sq]
    rw [← Over.comp_left, lift_fst]
    rfl
  · simp only [sq]
    rw [← Over.comp_left, lift_snd]
    rfl

theorem sq_ext {W : Scheme.{0}} {a b : W ⟶ (G ⊗ G).left} (h₁ : a ≫ (fst G G).left = b ≫ (fst G G).left)
    (h₂ : a ≫ (snd G G).left = b ≫ (snd G G).left) : a = b := by
  have hab : a ≫ (G ⊗ G).hom = b ≫ (G ⊗ G).hom := by
    rw [← Over.w (fst G G), ← Category.assoc, ← Category.assoc, h₁]
  let a' : Over.mk (a ≫ (G ⊗ G).hom) ⟶ G ⊗ G := Over.homMk a rfl
  let b' : Over.mk (a ≫ (G ⊗ G).hom) ⟶ G ⊗ G := Over.homMk b hab.symm
  have e : a' = b' := CartesianMonoidalCategory.hom_ext _ _
    (Over.OverMorphism.ext (by simpa [a', b'] using h₁))
    (Over.OverMorphism.ext (by simpa [a', b'] using h₂))
  exact congrArg CommaMorphism.left e

theorem eq_sq (w : φ ≫ G.hom = A.hom ≫ j) {φ₂ : (A ⊗ A).left ⟶ (G ⊗ G).left} (h : IsSquare φ φ₂) :
    φ₂ = sq w := sq_ext (h.1.trans (isSquare_sq w).1.symm) (h.2.trans (isSquare_sq w).2.symm)

theorem isPullback_sq (hA : IsPullback φ A.hom G.hom j) :
    IsPullback (sq hA.w) (A ⊗ A).hom (G ⊗ G).hom j := by
  have hs := isSquare_sq hA.w
  have comm : sq hA.w ≫ (G ⊗ G).hom = (A ⊗ A).hom ≫ j := by
    rw [← Over.w (fst G G), ← Category.assoc, hs.1, Category.assoc, hA.w, ← Category.assoc,
      Over.w (fst A A)]
  let u : ∀ (s : PullbackCone (G ⊗ G).hom j) (p : G ⊗ G ⟶ G), s.pt ⟶ A.left := fun s p =>
    hA.lift (s.fst ≫ p.left) s.snd (by rw [Category.assoc, Over.w p, s.condition])
  let L : ∀ s : PullbackCone (G ⊗ G).hom j, s.pt ⟶ (A ⊗ A).left := fun s =>
    (lift (Over.homMk (u s (fst G G)) (hA.lift_snd _ _ _) : Over.mk s.snd ⟶ A)
      (Over.homMk (u s (snd G G)) (hA.lift_snd _ _ _) : Over.mk s.snd ⟶ A)).left
  have L1 : ∀ s, L s ≫ (fst A A).left = u s (fst G G) := fun s => by
    simp only [L]
    rw [← Over.comp_left, lift_fst]
    rfl
  have L2 : ∀ s, L s ≫ (snd A A).left = u s (snd G G) := fun s => by
    simp only [L]
    rw [← Over.comp_left, lift_snd]
    rfl
  have fl : ∀ s : PullbackCone (G ⊗ G).hom j, L s ≫ sq hA.w = s.fst := fun s => by
    apply sq_ext
    · rw [Category.assoc, hs.1, ← Category.assoc, L1]
      exact hA.lift_fst _ _ _
    · rw [Category.assoc, hs.2, ← Category.assoc, L2]
      exact hA.lift_fst _ _ _
  have fr : ∀ s : PullbackCone (G ⊗ G).hom j, L s ≫ (A ⊗ A).hom = s.snd := fun s => by
    rw [← Over.w (fst A A), ← Category.assoc, L1]
    exact hA.lift_snd _ _ _
  have un : ∀ (s : PullbackCone (G ⊗ G).hom j) (m : s.pt ⟶ (A ⊗ A).left),
      m ≫ sq hA.w = s.fst → m ≫ (A ⊗ A).hom = s.snd → m = L s := fun s m h1 h2 => by
    apply sq_ext
    · rw [L1]
      apply hA.hom_ext
      · rw [hA.lift_fst, Category.assoc, ← hs.1, ← Category.assoc, h1]
      · rw [hA.lift_snd, Category.assoc, Over.w (fst A A), h2]
    · rw [L2]
      apply hA.hom_ext
      · rw [hA.lift_fst, Category.assoc, ← hs.2, ← Category.assoc, h1]
      · rw [hA.lift_snd, Category.assoc, Over.w (snd A A), h2]
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk comm L fl fr un)

private theorem flat_tensor_hom {S : Scheme.{0}} (X Y : Over S) [Flat X.hom] [Flat Y.hom] :
    Flat (X ⊗ Y).hom := by
  rw [Over.tensorObj_hom]
  infer_instance

private theorem flat_tensorUnit_hom {S : Scheme.{0}} : Flat (𝟙_ (Over S)).hom := by
  show Flat (𝟙 S)
  have : IsOpenImmersion (𝟙 S) := inferInstance
  infer_instance

theorem descend_group_laws (j : U ⟶ Z) [QuasiCompact j] [IsSchemeTheoreticallyDominant j] [Flat G.hom]
    [IsSeparated G.hom] [AddObj A] (h : IsPullback φ A.hom G.hom j)
    (m : G ⊗ G ⟶ G) (i : G ⟶ G) (e : 𝟙_ (Over Z) ⟶ G)
    (hm : sq h.w ≫ m.left = (σ[A]).left ≫ φ) (hi : φ ≫ i.left = (AddGrpObj.neg (X := A)).left ≫ φ)
    (he : j ≫ e.left = (ζ[A]).left ≫ φ) : ∃ (_ : AddObj G) (π : (Over.map j).obj A ⟶ G), π.left = φ ∧ AdditiveModelChange j π := by
  have hm' : ∀ φ₂ : (A ⊗ A).left ⟶ (G ⊗ G).left, IsSquare φ φ₂ → φ₂ ≫ m.left = (σ[A]).left ≫ φ :=
    fun φ₂ hφ => by rw [eq_sq h.w hφ, hm]
  have padd : ∀ {T : Over U} (x y : T ⟶ A),
      lift (pushPt h.w x) (pushPt h.w y) ≫ m = pushPt h.w (x + y) :=
    fun x y => pushPt_add h.w hm' x y
  have pneg : ∀ {T : Over U} (x : T ⟶ A), pushPt h.w x ≫ i = pushPt h.w (-x) :=
    fun x => pushPt_neg h.w hi x
  have pzero : ∀ (T : Over U), toUnit _ ≫ e = pushPt h.w (0 : T ⟶ A) :=
    fun T => pushPt_zero h.w he T
  have psurj : ∀ (T : Over U) (x₀ : Over.mk (T.hom ≫ j) ⟶ G), ∃ x : T ⟶ A, pushPt h.w x = x₀ :=
    pushPt_surjective h
  have : Flat (𝟙_ (Over Z)).hom := flat_tensorUnit_hom
  have : Flat (G ⊗ G).hom := flat_tensor_hom G G
  have : Flat ((G ⊗ G) ⊗ G).hom := flat_tensor_hom _ G
  have : Flat (𝟙_ (Over Z) ⊗ G).hom := flat_tensor_hom _ G
  have : Flat (G ⊗ 𝟙_ (Over Z)).hom := flat_tensor_hom G _
  let inst : AddGrpObj G :=
    { zero := e
      add := m
      neg := i
      zero_add := by
        apply hom_ext_of_points j
        intro T t
        obtain ⟨x, hx⟩ := psurj T (t ≫ snd _ _)
        have ht : t ≫ e ▷ G = lift (pushPt h.w 0) (pushPt h.w x) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, toUnit_unique (t ≫ fst _ _) (toUnit _),
              pzero, lift_fst]
          · rw [Category.assoc, whiskerRight_snd, hx, lift_snd]
        rw [← Category.assoc, ht, padd, _root_.zero_add, hx, leftUnitor_hom]
      add_zero := by
        apply hom_ext_of_points j
        intro T t
        obtain ⟨x, hx⟩ := psurj T (t ≫ fst _ _)
        have ht : t ≫ G ◁ e = lift (pushPt h.w x) (pushPt h.w 0) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, whiskerLeft_fst, hx, lift_fst]
          · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, toUnit_unique (t ≫ snd _ _) (toUnit _),
              pzero, lift_snd]
        rw [← Category.assoc, ht, padd, _root_.add_zero, hx, rightUnitor_hom]
      add_assoc := by
        apply hom_ext_of_points j
        intro T t
        obtain ⟨x, hx⟩ := psurj T (t ≫ fst _ _ ≫ fst _ _)
        obtain ⟨y, hy⟩ := psurj T (t ≫ fst _ _ ≫ snd _ _)
        obtain ⟨z, hz⟩ := psurj T (t ≫ snd _ _)
        have ht : t = lift (lift (pushPt h.w x) (pushPt h.w y)) (pushPt h.w z) := by
          apply CartesianMonoidalCategory.hom_ext
          · apply CartesianMonoidalCategory.hom_ext
            · simp only [Category.assoc, lift_fst]
              exact hx.symm
            · simp only [Category.assoc, lift_fst_assoc, lift_snd]
              exact hy.symm
          · simp only [lift_snd]
            exact hz.symm
        rw [ht, lift_whiskerRight_assoc, padd, padd, lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc,
          padd, padd, _root_.add_assoc]
      left_neg := by
        apply hom_ext_of_points j
        intro T t
        obtain ⟨x, hx⟩ := psurj T t
        rw [← hx, ← Category.assoc, comp_lift, pneg, Category.comp_id, padd, _root_.neg_add_cancel,
          ← Category.assoc, toUnit_unique (pushPt h.w x ≫ toUnit _) (toUnit _), pzero]
      right_neg := by
        apply hom_ext_of_points j
        intro T t
        obtain ⟨x, hx⟩ := psurj T t
        rw [← hx, ← Category.assoc, comp_lift, pneg, Category.comp_id, padd, _root_.add_neg_cancel,
          ← Category.assoc, toUnit_unique (pushPt h.w x ≫ toUnit _) (toUnit _), pzero] }
  have comm : IsCommAddMonObj G := ⟨by
    apply hom_ext_of_points j
    intro T t
    obtain ⟨x, hx⟩ := psurj T (t ≫ fst _ _)
    obtain ⟨y, hy⟩ := psurj T (t ≫ snd _ _)
    have ht : t = lift (pushPt h.w x) (pushPt h.w y) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [hx, lift_fst]
      · rw [hy, lift_snd]
    show t ≫ (β_ G G).hom ≫ m = t ≫ m
    rw [ht, lift_braiding_hom_assoc, padd, padd, _root_.add_comm]⟩
  let _ : AddObj G := { inst, comm with }
  let π : (Over.map j).obj A ⟶ G := Over.homMk φ h.w
  refine ⟨inferInstance, π, rfl, additiveChange_of_add h ?_⟩
  intro T x y
  exact (padd x y).symm

theorem exists_fg_descent {k V : Type} [CommRing k] [CommRing V] [Algebra k V] {B B' X : Scheme.{0}}
    (pB : B ⟶ (Spec (.of k))) [QuasiCompact pB] [QuasiSeparated pB] (p : X ⟶ (Spec (.of k))) [LocallyOfFinitePresentation p]
    {q' : B' ⟶ (Spec (.of V))} {b : B' ⟶ B} (hb : IsPullback b q' pB (specMap (algebraMap k V))) (f : B' ⟶ X)
    (hf : f ≫ p = b ≫ pB) :
    ∃ R : Subalgebra k V, R.FG ∧ ∀ (R' : Subalgebra k V), R ≤ R' → ∀ (B₁ : Scheme.{0}) (q₁ : B₁ ⟶ (Spec (.of R')))
      (b₁ : B₁ ⟶ B) (c : B' ⟶ B₁), b₁ ≫ pB = q₁ ≫ specMap (algebraMap k R') → c ≫ b₁ = b →
      c ≫ q₁ = q' ≫ specMap R'.val.toRingHom →
      ∃ g : B₁ ⟶ X, c ≫ g = f ∧ g ≫ p = q₁ ≫ specMap (algebraMap k R') := by
  let φ' : pullback pB (specMap (algebraMap k V)) ⟶ X := hb.isoPullback.inv ≫ f
  have hφ' : φ' ≫ p = pullback.fst _ _ ≫ pB := by
    simp only [φ', Category.assoc, hf, hb.isoPullback_inv_fst_assoc]
  obtain ⟨R, ψ, hR, hψp, hψ⟩ := exists_fg_comp_eq pB p φ' hφ'
  refine ⟨R, hR, fun R' hRR' B₁ q₁ b₁ c h1 h2 h3 => ?_⟩
  have cond : b₁ ≫ pB = (q₁ ≫ specMap (Subalgebra.inclusion hRR').toRingHom) ≫ specMap (algebraMap k R) := by
    rw [h1, Category.assoc, spMap_algHom_comp]
  refine ⟨pullback.lift b₁ _ cond ≫ ψ, ?_, ?_⟩
  · have e : (R'.val.toRingHom).comp (Subalgebra.inclusion hRR').toRingHom = R.val.toRingHom := by
      ext; rfl
    have key : c ≫ pullback.lift b₁ _ cond = hb.isoPullback.hom ≫ bcMap pB R.val := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, bcMap_fst, hb.isoPullback_hom_fst, h2]
      · simp only [Category.assoc, pullback.lift_snd, bcMap_snd, hb.isoPullback_hom_snd_assoc]
        rw [← Category.assoc, h3, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e]
    rw [← Category.assoc, key, Category.assoc, hψ, Iso.hom_inv_id_assoc]
  · rw [Category.assoc, hψp, pullback.lift_fst_assoc, h1]

theorem grpObj_descends_to_fg_subalgebra :
    ∀ (k V : Type) [CommRing k] [CommRing V] [Algebra k V] (A : Over ((Spec (.of V)))) [AddObj A] (X : Scheme.{0}) (p : X ⟶ (Spec (.of k))) (φ : A.left ⟶ X) (F : Finset V), Smooth p → IsSeparated p → QuasiCompact p → IsPullback φ A.hom p (specMap (algebraMap k V)) → ∃ (R : Subalgebra k V) (A₀ : Over ((Spec (.of R)))) (_ : AddObj A₀) (ψ : (Over.map (specMap R.val.toRingHom)).obj A ⟶ A₀), (F : Set V) ⊆ R ∧ R.FG ∧ Smooth A₀.hom ∧ IsSeparated A₀.hom ∧ QuasiCompact A₀.hom ∧ AdditiveModelChange (specMap R.val.toRingHom) ψ := by
  intro k V _ _ _ A _ X p φ F hsm hsep hqc hA
  let G : Over ((Spec (.of k))) := Over.mk p
  have hAG : IsPullback φ A.hom G.hom (specMap (algebraMap k V)) := hA
  have : QuasiCompact (G ⊗ G).hom := by
    rw [Over.tensorObj_hom]
    show QuasiCompact (pullback.fst p p ≫ p)
    infer_instance
  have : QuasiSeparated (G ⊗ G).hom := by
    rw [Over.tensorObj_hom]
    show QuasiSeparated (pullback.fst p p ≫ p)
    infer_instance
  have : LocallyOfFinitePresentation p := inferInstance
  have hf₁ : ((σ[A]).left ≫ φ) ≫ p = sq hAG.w ≫ (G ⊗ G).hom := by
    rw [Category.assoc, hA.w, ← Category.assoc, Over.w (σ[A]), (isPullback_sq hAG).w]
  obtain ⟨R₁, hR₁, H₁⟩ := exists_fg_descent (G ⊗ G).hom p (isPullback_sq hAG) _ hf₁
  have hf₂ : ((AddGrpObj.neg (X := A)).left ≫ φ) ≫ p = φ ≫ p := by
    rw [Category.assoc, hA.w, ← Category.assoc, Over.w (AddGrpObj.neg (X := A))]
  obtain ⟨R₂, hR₂, H₂⟩ := exists_fg_descent p p hA _ hf₂
  have hf₃ : ((ζ[A]).left ≫ φ) ≫ p = specMap (algebraMap k V) ≫ 𝟙 ((Spec (.of k))) := by
    rw [Category.assoc, hA.w, ← Category.assoc, Over.w (ζ[A]), Category.comp_id]
    exact Category.id_comp _
  obtain ⟨R₃, hR₃, H₃⟩ := exists_fg_descent (𝟙 ((Spec (.of k)))) p
    (IsPullback.id_vert (specMap (algebraMap k V))) ((ζ[A]).left ≫ φ) hf₃
  let R : Subalgebra k V := R₁ ⊔ R₂ ⊔ R₃ ⊔ Algebra.adjoin k (F : Set V)
  have hRfg : R.FG := ((hR₁.sup hR₂).sup hR₃).sup (Subalgebra.fg_adjoin_finset F)
  have le₁ : R₁ ≤ R := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have le₂ : R₂ ≤ R := le_sup_right.trans (le_sup_left.trans le_sup_left)
  have le₃ : R₃ ≤ R := le_sup_right.trans le_sup_left
  have hF : (F : Set V) ⊆ R := fun x hx => (le_sup_right : Algebra.adjoin k (F : Set V) ≤ R)
    (Algebra.subset_adjoin hx)
  obtain ⟨A₀, f₀, h₀, hsm₀, hse₀, hqc₀⟩ : ∃ (A₀ : Over ((Spec (.of R)))) (f₀ : A₀.left ⟶ X),
      IsPullback f₀ A₀.hom p (specMap (algebraMap k R)) ∧ Smooth A₀.hom ∧ IsSeparated A₀.hom ∧
        QuasiCompact A₀.hom :=
    ⟨Over.mk (pullback.snd p _), pullback.fst p _, IsPullback.of_hasPullback _ _,
      by dsimp; infer_instance, by dsimp; infer_instance, by dsimp; infer_instance⟩
  have h₀G : IsPullback f₀ A₀.hom G.hom (specMap (algebraMap k R)) := h₀
  have : IsSchemeTheoreticallyDominant (specMap R.val.toRingHom) :=
    isSchemeTheoreticallyDominant_specMap _ Subtype.val_injective
  have eV : specMap R.val.toRingHom ≫ specMap (algebraMap k R) = specMap (algebraMap k V) :=
    spMap_algHom_comp R.val
  obtain ⟨ψ, hψ₁, hψ₂⟩ : ∃ ψ : A.left ⟶ A₀.left, ψ ≫ f₀ = φ ∧ ψ ≫ A₀.hom = A.hom ≫ specMap R.val.toRingHom :=
    ⟨h₀.lift φ (A.hom ≫ specMap R.val.toRingHom) (by rw [hA.w, Category.assoc, eV]),
      h₀.lift_fst _ _ _, h₀.lift_snd _ _ _⟩
  have hψ : IsPullback ψ A.hom A₀.hom (specMap R.val.toRingHom) := by
    refine IsPullback.of_right ?_ hψ₂ h₀
    rw [hψ₁, eV]
    exact hA
  have c₂ : sq hψ.w ≫ sq h₀G.w = sq hAG.w := by
    apply sq_ext
    · rw [Category.assoc, (isSquare_sq h₀G.w).1, ← Category.assoc, (isSquare_sq hψ.w).1, Category.assoc,
        hψ₁, (isSquare_sq hAG.w).1]
    · rw [Category.assoc, (isSquare_sq h₀G.w).2, ← Category.assoc, (isSquare_sq hψ.w).2, Category.assoc,
        hψ₁, (isSquare_sq hAG.w).2]
  obtain ⟨g₁, hg₁, hg₁p⟩ := H₁ R le₁ (A₀ ⊗ A₀).left (A₀ ⊗ A₀).hom (sq h₀G.w) (sq hψ.w)
    (isPullback_sq h₀G).w c₂ (isPullback_sq hψ).w
  let m₀ : A₀ ⊗ A₀ ⟶ A₀ := Over.homMk (h₀.lift g₁ (A₀ ⊗ A₀).hom hg₁p) (h₀.lift_snd _ _ _)
  have hm : sq hψ.w ≫ m₀.left = (σ[A]).left ≫ ψ := by
    apply h₀.hom_ext
    · simp only [m₀, Over.homMk_left]
      rw [Category.assoc, h₀.lift_fst, hg₁, Category.assoc, hψ₁]
    · simp only [m₀, Over.homMk_left]
      rw [Category.assoc, h₀.lift_snd, (isPullback_sq hψ).w, Category.assoc, hψ₂,
        ← Category.assoc, Over.w (σ[A])]
  obtain ⟨g₂, hg₂, hg₂p⟩ := H₂ R le₂ A₀.left A₀.hom f₀ ψ h₀.w hψ₁ hψ₂
  let i₀ : A₀ ⟶ A₀ := Over.homMk (h₀.lift g₂ A₀.hom hg₂p) (h₀.lift_snd _ _ _)
  have hi : ψ ≫ i₀.left = (AddGrpObj.neg (X := A)).left ≫ ψ := by
    apply h₀.hom_ext
    · simp only [i₀, Over.homMk_left]
      rw [Category.assoc, h₀.lift_fst, hg₂, Category.assoc, hψ₁]
    · simp only [i₀, Over.homMk_left]
      rw [Category.assoc, h₀.lift_snd, hψ₂, Category.assoc, hψ₂, ← Category.assoc,
        Over.w (AddGrpObj.neg (X := A))]
  obtain ⟨g₃, hg₃, hg₃p⟩ := H₃ R le₃ ((Spec (.of R))) (𝟙 _) (specMap (algebraMap k R)) (specMap R.val.toRingHom)
    (by rw [Category.comp_id, Category.id_comp]) eV (by rw [Category.comp_id, Category.id_comp])
  let e₀ : 𝟙_ (Over ((Spec (.of R)))) ⟶ A₀ := Over.homMk (h₀.lift g₃ (𝟙 ((Spec (.of R)))) hg₃p) (h₀.lift_snd _ _ _)
  have he : specMap R.val.toRingHom ≫ e₀.left = (ζ[A]).left ≫ ψ := by
    apply h₀.hom_ext
    · simp only [e₀, Over.homMk_left]
      rw [Category.assoc, h₀.lift_fst, hg₃, Category.assoc, hψ₁]
    · simp only [e₀, Over.homMk_left]
      rw [Category.assoc, h₀.lift_snd, Category.comp_id, Category.assoc, hψ₂,
        ← Category.assoc, Over.w (ζ[A])]
      exact (Category.id_comp _).symm
  obtain ⟨inst, π, _, hgp⟩ := descend_group_laws (specMap R.val.toRingHom) hψ m₀ i₀ e₀ hm hi he
  exact ⟨R, A₀, inst, π, hF, hRfg, hsm₀, hse₀, hqc₀, hgp⟩


end GroupCoefficients

/-- A smooth quasi-compact separated additive group descends over a finite-type ring,
with its original group as the exact cartesian base change. -/
theorem exists_smooth_additive_model {V : Type} [CommRing V] (G : Over (Spec (.of V))) [AddObj G]
    [Smooth G.hom] [IsSeparated G.hom] [QuasiCompact G.hom] (F : Finset V) :
    ∃ (D : Subring V) (_ : Algebra.FiniteType ℤ D) (A : Over (Spec (.of D))) (_ : AddObj A)
      (π : (Over.map (specMap D.subtype)).obj G ⟶ A),
      (F : Set V) ⊆ D ∧ Smooth A.hom ∧ IsSeparated A.hom ∧ QuasiCompact A.hom ∧
        AdditiveModelChange _ π := by
  obtain ⟨k, _, f, X, p, φ, hk, sm, sep, qc, sq⟩ := SmoothModel.hasModel G.hom
  let := f.toAlgebra
  obtain ⟨R, A, act, π, hF, finiteR, hsm, hsep, hqc, hp⟩ :=
    GroupCoefficients.grpObj_descends_to_fg_subalgebra k V G X p φ F sm sep qc sq
  exact ⟨R.toSubring, SmoothModel.finiteType_of_fg hk finiteR, A, act, π, hF, hsm, hsep, hqc, hp⟩

end New.ModelDescent
