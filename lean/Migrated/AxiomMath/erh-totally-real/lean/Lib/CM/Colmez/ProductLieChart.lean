import Lib.CM.Colmez.ProductChart

/-!
# The product chart is a chart at the origin of the product

For commutative group schemes `A`, `B` over `S` with charts `z_A`, `z_B` at the origin over a
point `s` of `S` (`New.IsLieChart`, with the action of `ℤ`), the functions `prodChart z_A z_B`
are a chart at the origin of `A ⊗ B` over `s`, with block-diagonal matrices
(`IsLieChart.prod`): points of the product are pairs of points, so liftings along square-zero
extensions with prescribed coordinates exist and are unique (`IsEtaleChart.prod`), and the
coordinates of a tangent vector of the product are those of its two components
(`tangentCoords_prodChart`).
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat MonoidalCategory CartesianMonoidalCategory
  Matrix

variable {S : Scheme.{0}} {A B : Over S} [AddObj A] [AddObj B] {ιA ιB : Type}
  {VA : A.left.Opens} {VB : B.left.Opens} {zA : ιA → Γ(A.left, VA)} {zB : ιB → Γ(B.left, VB)}

omit [AddObj A] [AddObj B] in
/-- **Étale coordinates on a product.** -/
theorem _root_.New.IsEtaleChart.prod (hzA : IsEtaleChart A.hom VA zA)
    (hzB : IsEtaleChart B.hom VB zB) :
    IsEtaleChart (A ⊗ B).hom (prodOpen VA VB) (prodChart zA zB) := by
  intro C D ψ hψ t x l hx hw hl
  have hxA : LandsIn (x ≫ (fst A B).left) VA := (landsIn_prodOpen_iff.1 hx).1
  have hxB : LandsIn (x ≫ (snd A B).left) VB := (landsIn_prodOpen_iff.1 hx).2
  have hwA : (x ≫ (fst A B).left) ≫ A.hom = Spec.map ψ ≫ t := by
    rw [Category.assoc, Over.w (fst A B), hw]
  have hwB : (x ≫ (snd A B).left) ≫ B.hom = Spec.map ψ ≫ t := by
    rw [Category.assoc, Over.w (snd A B), hw]
  have hlA : ψ ∘ (l ∘ Sum.inl) =
      (fun s ↦ PointFn.ofSection s D (x ≫ (fst A B).left)) ∘ zA := by
    funext i
    have := congrFun hl (Sum.inl i)
    simp only [Function.comp_apply] at this ⊢
    rw [this]
    exact ofSection_prodChart_inl zA zB hx i
  have hlB : ψ ∘ (l ∘ Sum.inr) =
      (fun s ↦ PointFn.ofSection s D (x ≫ (snd A B).left)) ∘ zB := by
    funext j
    have := congrFun hl (Sum.inr j)
    simp only [Function.comp_apply] at this ⊢
    rw [this]
    exact ofSection_prodChart_inr zA zB hx j
  obtain ⟨yA, ⟨hyA1, hyA2⟩, hyA_uniq⟩ := hzA (x ≫ (fst A B).left) (l ∘ Sum.inl) hxA hwA hlA
  obtain ⟨yB, ⟨hyB1, hyB2⟩, hyB_uniq⟩ := hzB (x ≫ (snd A B).left) (l ∘ Sum.inr) hxB hwB hlB
  let y : Over.mk t ⟶ A ⊗ B := lift (yA : Over.mk t ⟶ A) (yB : Over.mk t ⟶ B)
  have hy_fst : y ≫ fst A B = yA := lift_fst _ _
  have hy_snd : y ≫ snd A B = yB := lift_snd _ _
  -- a point of the product with given components
  have h_ext {T : Over S} (u v : T ⟶ A ⊗ B) (h1 : u.left ≫ (fst A B).left = v.left ≫ (fst A B).left)
      (h2 : u.left ≫ (snd A B).left = v.left ≫ (snd A B).left) : u = v :=
    CartesianMonoidalCategory.hom_ext _ _ (Over.OverMorphism.ext h1) (Over.OverMorphism.ext h2)
  have hy_x : Spec.map ψ ≫ y.left = x := by
    have h := h_ext ((Over.homMk (Spec.map ψ) rfl : Over.mk (Spec.map ψ ≫ t) ⟶ Over.mk t) ≫ y)
      (Over.homMk x hw : Over.mk (Spec.map ψ ≫ t) ⟶ A ⊗ B)
      (by
        change (Spec.map ψ ≫ y.left) ≫ (fst A B).left = x ≫ (fst A B).left
        rw [Category.assoc, ← Over.comp_left, hy_fst]
        exact hyA1)
      (by
        change (Spec.map ψ ≫ y.left) ≫ (snd A B).left = x ≫ (snd A B).left
        rw [Category.assoc, ← Over.comp_left, hy_snd]
        exact hyB1)
    exact congrArg (fun u : Over.mk (Spec.map ψ ≫ t) ⟶ A ⊗ B ↦ u.left) h
  have hy_in : LandsIn y.left (prodOpen VA VB) :=
    hψ.landsIn_of_comp (by rw [hy_x]; exact hx)
  refine ⟨y, ⟨hy_x, ?_⟩, ?_⟩
  · funext s
    rcases s with i | j
    · have h1 := congrFun hyA2 i
      simp only [Function.comp_apply] at h1 ⊢
      rw [ofSection_prodChart_inl zA zB hy_in i, ← Over.comp_left, hy_fst]
      exact h1
    · have h1 := congrFun hyB2 j
      simp only [Function.comp_apply] at h1 ⊢
      rw [ofSection_prodChart_inr zA zB hy_in j, ← Over.comp_left, hy_snd]
      exact h1
  · rintro y' ⟨hy'1, hy'2⟩
    have hy'_in : LandsIn y'.left (prodOpen VA VB) :=
      hψ.landsIn_of_comp (by rw [hy'1]; exact hx)
    have hA' : (y' ≫ fst A B : Over.mk t ⟶ A) = yA := by
      refine hyA_uniq _ ⟨?_, ?_⟩
      · change Spec.map ψ ≫ y'.left ≫ (fst A B).left = x ≫ (fst A B).left
        rw [← Category.assoc, hy'1]
      · funext i
        have h1 := congrFun hy'2 (Sum.inl i)
        simp only [Function.comp_apply] at h1 ⊢
        rw [← h1, ofSection_prodChart_inl zA zB hy'_in i]
        rfl
    have hB' : (y' ≫ snd A B : Over.mk t ⟶ B) = yB := by
      refine hyB_uniq _ ⟨?_, ?_⟩
      · change Spec.map ψ ≫ y'.left ≫ (snd A B).left = x ≫ (snd A B).left
        rw [← Category.assoc, hy'1]
      · funext j
        have h1 := congrFun hy'2 (Sum.inr j)
        simp only [Function.comp_apply] at h1 ⊢
        rw [← h1, ofSection_prodChart_inr zA zB hy'_in j]
        rfl
    exact CartesianMonoidalCategory.hom_ext _ _ (hA'.trans hy_fst.symm) (hB'.trans hy_snd.symm)

section Tangent

variable {C D : CommRingCat} {t : Spec C ⟶ S} {ψ : C ⟶ D}

/-- The zero point of the product lies in the product open if the zero points of the factors
lie in the opens. -/
lemma zero_landsIn_prodOpen (hA : LandsIn (0 : Over.mk t ⟶ A).left VA)
    (hB : LandsIn (0 : Over.mk t ⟶ B).left VB) :
    LandsIn (0 : Over.mk t ⟶ A ⊗ B).left (prodOpen VA VB) := by
  refine landsIn_prodOpen_iff.2 ⟨?_, ?_⟩
  · rw [← Over.comp_left, AddMonObj.zero_comp]
    exact hA
  · rw [← Over.comp_left, AddMonObj.zero_comp]
    exact hB

/-- The components of an infinitesimal point of the product are infinitesimal. -/
lemma isInfinitesimal_comp_fst {y : Over.mk t ⟶ A ⊗ B} (hy : IsInfinitesimal ψ y) :
    IsInfinitesimal ψ (y ≫ fst A B) := by
  unfold IsInfinitesimal at hy ⊢
  rw [← Category.assoc, hy, AddMonObj.zero_comp]

lemma isInfinitesimal_comp_snd {y : Over.mk t ⟶ A ⊗ B} (hy : IsInfinitesimal ψ y) :
    IsInfinitesimal ψ (y ≫ snd A B) := by
  unfold IsInfinitesimal at hy ⊢
  rw [← Category.assoc, hy, AddMonObj.zero_comp]

/-- **The coordinates of a point of the product** in the product chart are the coordinates of
its two components. -/
lemma tangentCoords_prodChart {y : Over.mk t ⟶ A ⊗ B} (hy : LandsIn y.left (prodOpen VA VB))
    (h0 : LandsIn (0 : Over.mk t ⟶ A ⊗ B).left (prodOpen VA VB)) :
    tangentCoords (prodChart zA zB) y =
      Sum.elim (tangentCoords zA (y ≫ fst A B)) (tangentCoords zB (y ≫ snd A B)) := by
  funext s
  rcases s with i | j
  · simp only [tangentCoords, Sum.elim_inl]
    rw [ofSection_prodChart_inl zA zB hy i, ofSection_prodChart_inl zA zB h0 i,
      ← Over.comp_left, ← Over.comp_left, AddMonObj.zero_comp]
  · simp only [tangentCoords, Sum.elim_inr]
    rw [ofSection_prodChart_inr zA zB hy j, ofSection_prodChart_inr zA zB h0 j,
      ← Over.comp_left, ← Over.comp_left, AddMonObj.zero_comp]

end Tangent

variable [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB] {R : CommRingCat}
  {s : Spec R ⟶ S} {mA : ℤ → Matrix ιA ιA R} {mB : ℤ → Matrix ιB ιB R}

omit [DecidableEq ιA] [DecidableEq ιB] in
/-- **The product chart is a chart at the origin of the product.** -/
theorem _root_.New.IsLieChart.prod (hzA : IsLieChart A s VA zA mA)
    (hzB : IsLieChart B s VB zB mB) :
    IsLieChart (A ⊗ B) s (prodOpen VA VB) (prodChart zA zB)
      (fun a ↦ Matrix.fromBlocks (mA a) 0 0 (mB a)) := by
  have h_zero {C : CommRingCat} {φ : R ⟶ C} {t : Spec C ⟶ S} (ht : Spec.map φ ≫ s = t) :
      LandsIn (0 : Over.mk t ⟶ A ⊗ B).left (prodOpen VA VB) :=
    zero_landsIn_prodOpen (hzA.zero_landsIn ht) (hzB.zero_landsIn ht)
  have h_in {C : CommRingCat} {φ : R ⟶ C} {t : Spec C ⟶ S} (ht : Spec.map φ ≫ s = t)
      {D : CommRingCat} {ψ : C ⟶ D} [hψ : IsSqZeroExt ψ] {y : Over.mk t ⟶ A ⊗ B}
      (hy : IsInfinitesimal ψ y) : LandsIn y.left (prodOpen VA VB) :=
    hψ.landsIn_of_comp (by rw [hy.map_comp_left]; exact (h_zero ht).comp _)
  refine IsLieChart.of_isEtaleChart (hzA.isEtaleChart.prod hzB.isEtaleChart)
    (fun C φ t ht ↦ h_zero ht) (fun C φ t ht D ψ _ y hy a ↦ ?_)
    (fun C φ t ht D ψ _ y x hy hx ↦ ?_)
  · have hay : IsInfinitesimal ψ (a • y) := hy.smul a
    have h_fst : (a • y) ≫ fst A B = a • (y ≫ fst A B) :=
      map_zsmul (AddMonoidHom.mk' (fun w : Over.mk t ⟶ A ⊗ B ↦ w ≫ fst A B)
        fun u v ↦ add_comp u v (fst A B)) a y
    have h_snd : (a • y) ≫ snd A B = a • (y ≫ snd A B) :=
      map_zsmul (AddMonoidHom.mk' (fun w : Over.mk t ⟶ A ⊗ B ↦ w ≫ snd A B)
        fun u v ↦ add_comp u v (snd A B)) a y
    rw [tangentCoords_prodChart (h_in ht hay) (h_zero ht),
      tangentCoords_prodChart (h_in ht hy) (h_zero ht), h_fst, h_snd,
      hzA.tangentCoords_smul ht (isInfinitesimal_comp_fst hy) a,
      hzB.tangentCoords_smul ht (isInfinitesimal_comp_snd hy) a,
      Matrix.fromBlocks_map, Matrix.fromBlocks_mulVec]
    simp
  · have hyx : IsInfinitesimal ψ (y + x) := by
      unfold IsInfinitesimal at hy hx ⊢
      rw [comp_add, hy, hx, add_zero]
    rw [tangentCoords_prodChart (h_in ht hyx) (h_zero ht),
      tangentCoords_prodChart (h_in ht hy) (h_zero ht),
      tangentCoords_prodChart (h_in ht hx) (h_zero ht), add_comp, add_comp,
      hzA.tangentCoords_add ht (isInfinitesimal_comp_fst hy) (isInfinitesimal_comp_fst hx),
      hzB.tangentCoords_add ht (isInfinitesimal_comp_snd hy) (isInfinitesimal_comp_snd hx)]
    funext i
    rcases i with i | j <;> simp

end New.Arakelov
