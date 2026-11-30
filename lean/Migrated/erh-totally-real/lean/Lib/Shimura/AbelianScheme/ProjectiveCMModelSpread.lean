import Lib.General.Geometry.ProjectiveModelCoefficients
import Lib.Shimura.AbelianScheme.AbelianModelCoefficients

/-! # A projective arithmetic spread preserving the chosen order action and coordinates -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace New.ModelDescent

/-- Spread projective coordinates relative to a specified model. Both maps
are Cartesian, so even a different specialization of the coefficients
still gives the base change of that same model. -/
theorem exists_marked_projective_order_spread {D C O ι : Type} [CommRing D] [IsNoetherianRing D]
    [CommRing C] [Algebra D C] [CommRing O] [Finite ι]
    (A : Over (Spec (.of D))) [IsAbelianScheme A] [ModuleObj O A]
    (X : Over (Spec (.of C))) [IsAbelianScheme X] [ModuleObj O X]
    {π : (Over.map (specMap (algebraMap D C))).obj X ⟶ A}
    (hp : IsGroupBaseChange (R := O) _ π)
    (L : LineBundle X.left ι) (hL : L.IsProjEmbedding X.hom) :
    ∃ (S : Subalgebra D C) (_ : Algebra.FiniteType D S) (Y : Over (Spec (.of S)))
      (_ : IsAbelianScheme Y) (_ : ModuleObj O Y)
      (p : (Over.map (specMap S.val.toRingHom)).obj X ⟶ Y)
      (q : (Over.map (specMap (algebraMap D S))).obj Y ⟶ A) (N : LineBundle Y.left ι),
      IsGroupBaseChange (R := O) _ p ∧ IsGroupBaseChange (R := O) _ q ∧
      p.left ≫ q.left = π.left ∧ N.IsProjEmbedding Y.hom ∧ N.pull p.left = L := by
  classical
  let sq := hp.isPullback
  let inc := specMap (algebraMap D C)
  obtain ⟨j, closed, base, hcoords⟩ := hL.exists_isClosedImmersion
  let Q := ProjSpace ι
  let u : X.left ⟶ Q := j ≫ prod.fst
  let q := prod.snd (X := Q) (Y := Spec (.of D))
  have : IsProper q := isProjEmbedding_projSpace.isProper
  have : IsLocallyNoetherian (Spec (.of D)) := inferInstance
  have : LocallyOfFinitePresentation q := inferInstance
  let φ := sq.isoPullback.inv ≫ prod.lift u (X.hom ≫ inc)
  obtain ⟨R, ψ, fg, _, factor⟩ := exists_fg_comp_eq (A := C) A.hom q φ
    (by
      change (sq.isoPullback.inv ≫ prod.lift u (X.hom ≫ inc)) ≫ prod.snd = _
      rw [Category.assoc, prod.lift_snd, ← Category.assoc, sq.isoPullback_inv_snd]
      exact pullback.condition.symm)
  have : Algebra.FiniteType D R := (Subalgebra.fg_iff_finiteType R).mp fg
  let A₁ := (Over.pullback (specMap (algebraMap D R))).obj A
  obtain ⟨p, hp₁, p_fac⟩ := factor_linear_base_change (specMap R.val.toRingHom)
    (specMap (algebraMap D R)) (spMap_comp_eq rfl) hp
  let u₁ : A₁.left ⟶ Q := ψ ≫ prod.fst
  have pU : p.left ≫ u₁ = u := by
    have h := eq_comp_bcMap sq R p.left p_fac p.w
    change p.left ≫ ψ ≫ prod.fst = u
    rw [h, Category.assoc, ← Category.assoc (bcMap A.hom R.val), factor]
    change sq.isoPullback.hom ≫ (sq.isoPullback.inv ≫ prod.lift u (X.hom ≫ inc)) ≫ prod.fst = u
    rw [Category.assoc sq.isoPullback.inv, prod.lift_fst, Iso.hom_inv_id_assoc]
  let sq₁ := hp₁.isPullback
  let s₁ := specMap R.val.toRingHom
  let ℓ := pullback.fst A₁.hom s₁
  let v := pullback.snd A₁.hom s₁
  have eqj : prod.lift (ℓ ≫ u₁) v = sq₁.isoPullback.inv ≫ j := by
    apply prod.hom_ext
    · simp only [prod.lift_fst, Category.assoc]
      rw [← show u = j ≫ prod.fst from rfl, ← pU, ← Category.assoc]
      exact congrArg (· ≫ u₁) sq₁.isoPullback_inv_fst.symm
    · rw [prod.lift_snd, Category.assoc, base]
      exact sq₁.isoPullback_inv_snd.symm
  have monoC : Mono (prod.lift (ℓ ≫ u₁) v) := by rw [eqj]; infer_instance
  have qb : IsProper (prod.snd (X := Q) (Y := Spec (.of R))) := isProjEmbedding_projSpace.isProper
  have : IsProper (prod.lift u₁ A₁.hom) := by
    have : IsProper (prod.lift u₁ A₁.hom ≫ prod.snd) := by rw [prod.lift_snd]; infer_instance
    exact IsProper.of_comp _ prod.snd
  obtain ⟨S, fin, hm⟩ := exists_mono_coordinates A₁.hom u₁ monoC
  have : Algebra.FiniteType D S := (inferInstance : Algebra.FiniteType D R).trans
    ((Subalgebra.fg_iff_finiteType S).mp fin)
  let δ := specMap (algebraMap R S)
  let A₂ := (Over.pullback δ).obj A₁
  let j₂ := prod.lift (pullback.fst A₁.hom δ ≫ u₁) A₂.hom
  have : Mono j₂ := hm
  have : IsProper (prod.snd (X := Q) (Y := Spec (.of S))) := isProjEmbedding_projSpace.isProper
  have : IsProper j₂ := by
    have : IsProper (j₂ ≫ prod.snd) := by change IsProper (prod.lift _ _ ≫ prod.snd); rw [prod.lift_snd]; infer_instance
    exact IsProper.of_comp _ prod.snd
  have : IsClosedImmersion j₂ := (IsClosedImmersion.iff_isProper_and_mono j₂).mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨p₂, hp₂, p₂fac⟩ := factor_linear_base_change (specMap S.val.toRingHom) δ
    (spMap_comp_eq rfl) hp₁
  let N := ((ProjSpace.hyperplaneBundle ι).pull (prod.fst (X := Q) (Y := Spec (.of S)))).pull j₂
  have j₂s : j₂ ≫ prod.snd = A₂.hom := prod.lift_snd _ _
  have j₂f : j₂ ≫ prod.fst = pullback.fst A₁.hom δ ≫ u₁ := prod.lift_fst _ _
  have emb : N.IsProjEmbedding A₂.hom := j₂s ▸ isProjEmbedding_projSpace.comp j₂
  let ab₁ : IsAbelianScheme A₁ := inferInstanceAs (IsAbelianScheme ((Over.pullback (specMap (algebraMap D R))).obj A))
  let ab₂ : IsAbelianScheme A₂ := inferInstanceAs (IsAbelianScheme ((Over.pullback δ).obj A₁))
  let act₂ : ModuleObj O A₂ := inferInstanceAs (ModuleObj O ((Over.pullback δ).obj A₁))
  let c₁ := Variety.isGroupBaseChange_counit (O := O) (A := A) (specMap (algebraMap D R))
  let c₂ := Variety.isGroupBaseChange_counit (O := O) (A := A₁) δ
  obtain ⟨q₂,hq₂,hq₂fac⟩ := compose_linear_base_changes
    (spMap_comp_eq (show (algebraMap R S).comp (algebraMap D R) = algebraMap D S from (IsScalarTower.algebraMap_eq D R S).symm)) c₂ c₁
  have tie : p₂.left ≫ q₂.left = π.left := by
    rw [hq₂fac, ← Category.assoc]
    exact (congrArg (· ≫ pullback.fst A.hom (specMap (algebraMap D R))) p₂fac).trans p_fac
  refine ⟨S.restrictScalars D,inferInstanceAs (Algebra.FiniteType D S),A₂,ab₂,act₂,
    p₂,q₂,N,hp₂,hq₂,tie,emb,?_⟩
  have p₂u : p₂.left ≫ j₂ ≫ prod.fst = j ≫ prod.fst := by
    rw [j₂f, ← Category.assoc, p₂fac]; exact pU
  simpa only [N, ← LineBundle.pull_comp, Category.assoc, p₂u] using hcoords

/-- The projective coordinates spread relative to the prescribed model. -/
theorem exists_relative_projective_order_spread {D C O ι : Type} [CommRing D] [IsNoetherianRing D]
    [CommRing C] [Algebra D C] [CommRing O] [Finite ι]
    (A : Over (Spec (.of D))) [IsAbelianScheme A] [ModuleObj O A]
    (X : Over (Spec (.of C))) [IsAbelianScheme X] [ModuleObj O X]
    {π : (Over.map (specMap (algebraMap D C))).obj X ⟶ A}
    (hp : IsGroupBaseChange (R := O) _ π)
    (L : LineBundle X.left ι) (hL : L.IsProjEmbedding X.hom) :
    ∃ (S : Subalgebra D C) (_ : Algebra.FiniteType D S) (Y : Over (Spec (.of S)))
      (_ : IsAbelianScheme Y) (_ : ModuleObj O Y)
      (p : (Over.map (specMap S.val.toRingHom)).obj X ⟶ Y)
      (q : (Over.map (specMap (algebraMap D S))).obj Y ⟶ A) (N : LineBundle Y.left ι),
      IsGroupBaseChange (R := O) _ p ∧ IsGroupBaseChange (R := O) _ q ∧
      N.IsProjEmbedding Y.hom ∧ N.pull p.left = L := by
  obtain ⟨S, fg, Y, ab, act, p, q, N, hp, hq, _, emb, coords⟩ :=
    exists_marked_projective_order_spread A X hp L hL
  exact ⟨S, fg, Y, ab, act, p, q, N, hp, hq, emb, coords⟩

/-- Spread the original projective embedding and all order endomorphisms on
one abelian scheme. Pullback recovers the specified projective coordinates. -/
theorem exists_projective_order_spread {C O J ι : Type} [CommRing C] [CommRing O]
    [Fintype J] [Finite ι] (basis : Module.Basis J ℤ O)
    (X : Over (Spec (.of C))) [IsAbelianScheme X] [ModuleObj O X]
    (L : LineBundle X.left ι) (hL : L.IsProjEmbedding X.hom) :
    ∃ (D : Subring C) (_ : Algebra.FiniteType ℤ D) (A : Over (Spec (.of D)))
      (_ : IsAbelianScheme A) (_ : ModuleObj O A)
      (p : (Over.map (specMap D.subtype)).obj X ⟶ A) (N : LineBundle A.left ι),
      IsGroupBaseChange (R := O) _ p ∧ N.IsProjEmbedding A.hom ∧ N.pull p.left = L := by
  obtain ⟨D, _, A, _, _, π, hp⟩ := exists_order_abelian_model_coefficients basis X
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing ℤ D
  obtain ⟨S,_,Y,_,_,p,_,N,hp,_,emb,coords⟩ := exists_relative_projective_order_spread A X hp L hL
  have : Algebra.FiniteType ℤ S := (inferInstance : Algebra.FiniteType ℤ D).trans inferInstance
  exact ⟨S.toSubring,inferInstanceAs (Algebra.FiniteType ℤ S),Y,inferInstance,inferInstance,p,N,hp,emb,coords⟩

/-- Two prescribed embeddings spread on one group with the same comparison
to its original fibre. In particular the two projective systems can be
specialized simultaneously at a place. -/
theorem exists_two_projective_order_spread {C O J ι κ : Type} [CommRing C] [CommRing O]
    [Fintype J] [Finite ι] [Finite κ] (basis : Module.Basis J ℤ O)
    (X : Over (Spec (.of C))) [IsAbelianScheme X] [ModuleObj O X]
    (L : LineBundle X.left ι) (hL : L.IsProjEmbedding X.hom)
    (M : LineBundle X.left κ) (hM : M.IsProjEmbedding X.hom) :
    ∃ (D : Subring C) (_ : Algebra.FiniteType ℤ D) (A : Over (Spec (.of D)))
      (_ : IsAbelianScheme A) (_ : ModuleObj O A)
      (p : (Over.map (specMap D.subtype)).obj X ⟶ A)
      (N : LineBundle A.left ι) (H : LineBundle A.left κ),
      IsGroupBaseChange (R := O) _ p ∧ N.IsProjEmbedding A.hom ∧ N.pull p.left = L ∧
      H.IsProjEmbedding A.hom ∧ H.pull p.left = M := by
  obtain ⟨R, _, B, _, _, f, G, hf, emb, recover⟩ := exists_projective_order_spread basis X L hL
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  obtain ⟨D, _, A, _, _, p, q, H, hp, hq, tie, he, eq⟩ :=
    exists_marked_projective_order_spread B X hf M hM
  have : Algebra.FiniteType ℤ D := (inferInstance : Algebra.FiniteType ℤ R).trans inferInstance
  let q₀ : A.left ⟶ B.left := q.left
  refine ⟨D.toSubring, inferInstanceAs (Algebra.FiniteType ℤ D), A, inferInstance, inferInstance,
    p, G.pull q₀, H, hp, emb.of_isPullback hq.isPullback, ?_, he, eq⟩
  rw [← LineBundle.pull_comp]
  exact (congrArg G.pull tie).trans recover

end New.ModelDescent
