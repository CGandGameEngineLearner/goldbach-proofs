import New.Derivatives.Vacuum.SignedPlaceBaseChange
import New.Derivatives.Vacuum.MarkedStageIdealKernel

/-! # Transport of integral CM ideal isogenies over the valuation ring -/

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NumberField New New.Variety

namespace ERH.VacuumDescent.CubicalFibreModel

section Quotients

variable {S : Scheme} {O : Type} [CommRing O] {I : Ideal O}
    {A B Y Z : Over S} [AddObj A] [AddObj B] [AddObj Y] [AddObj Z]
    [ModuleObj O A] [ModuleObj O B] [ModuleObj O Y] [ModuleObj O Z]

private theorem idealQuotientFactor (f : A ⟶ B) [IsLinear (R := O) f]
    (q : A ⟶ Y) (u : B ⟶ Z) [IsIsogeny q] [IsLinear (R := O) q] [IsLinear (R := O) u]
    (hq : ∀ {T : Over S} (x : T ⟶ A), x ≫ q = 0 ↔ x ∈ Submodule.torsionBySet O _ I)
    (hu : ∀ {T : Over S} (x : T ⟶ B), x ≫ u = 0 ↔ x ∈ Submodule.torsionBySet O _ I) :
    ∃! v : Y ⟶ Z, IsLinear (R := O) v ∧ q ≫ v = f ≫ u := by
  have : IsLinear (R := O) (f ≫ u) :=
    { toIsAddMonHom := inferInstance
      smul_id_comp c := by rw [← Category.assoc, IsLinear.smul_id_comp, IsLinear.smul_comp] }
  apply existsUnique_linear_factor_of_isogeny q (f ≫ u)
  intro T x hx
  rw [← Category.assoc, hu, Submodule.mem_torsionBySet_iff]
  have tors := (Submodule.mem_torsionBySet_iff _ _).mp ((hq x).mp hx)
  intro a
  rw [← IsLinear.smul_comp, tors a, AddMonObj.zero_comp]

/-- Quotienting commutes with an order-linear isomorphism even when the ideal
is not principal. The isomorphism is unique on the specified quotient maps. -/
theorem existsUnique_idealQuotientIso (i : A ≅ B) [IsLinear (R := O) i.hom]
    (q : A ⟶ Y) (u : B ⟶ Z) [IsIsogeny q] [IsIsogeny u] [IsLinear (R := O) q] [IsLinear (R := O) u]
    (hq : ∀ {T : Over S} (x : T ⟶ A), x ≫ q = 0 ↔ x ∈ Submodule.torsionBySet O _ I)
    (hu : ∀ {T : Over S} (x : T ⟶ B), x ≫ u = 0 ↔ x ∈ Submodule.torsionBySet O _ I) :
    ∃! e : Y ≅ Z, IsLinear (R := O) e.hom ∧ q ≫ e.hom = i.hom ≫ u := by
  have : IsLinear (R := O) i.inv :=
    { toIsAddMonHom := inferInstance
      smul_id_comp c := by
        rw [← cancel_mono i.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          IsLinear.smul_comp, Iso.inv_hom_id] }
  obtain ⟨f, ⟨lin, hf⟩, unique⟩ := idealQuotientFactor i.hom q u hq hu
  obtain ⟨g, ⟨_, hg⟩, _⟩ := idealQuotientFactor i.inv u q hu hq
  have : Epi q.left := Flat.epi_of_flat_of_surjective _
  have : Epi u.left := Flat.epi_of_flat_of_surjective _
  have : Epi q := Over.epi_of_epi_left _
  have : Epi u := Over.epi_of_epi_left _
  let e : Y ≅ Z :=
    { hom := f
      inv := g
      hom_inv_id := by rw [← cancel_epi q, ← Category.assoc, hf, Category.assoc, hg]; simp
      inv_hom_id := by rw [← cancel_epi u, ← Category.assoc, hg, Category.assoc, hf]; simp }
  exact ⟨e, ⟨lin, hf⟩, fun e' prop ↦ Iso.ext (unique e'.hom prop)⟩

private theorem idealQuotientIso_with_reverse (i : A ≅ B) [IsLinear (R := O) i.hom]
    (q : A ⟶ Y) (r : Y ⟶ A) (u : B ⟶ Z) (v : Z ⟶ B)
    [IsIsogeny q] [IsIsogeny u] [IsLinear (R := O) q] [IsLinear (R := O) u]
    (hq : ∀ {T : Over S} (x : T ⟶ A), x ≫ q = 0 ↔ x ∈ Submodule.torsionBySet O _ I)
    (hu : ∀ {T : Over S} (x : T ⟶ B), x ≫ u = 0 ↔ x ∈ Submodule.torsionBySet O _ I)
    (n : ℕ) (qr : q ≫ r = n • 𝟙 A) (uv : u ≫ v = n • 𝟙 B) :
    ∃! e : Y ≅ Z, IsLinear (R := O) e.hom ∧ q ≫ e.hom = i.hom ≫ u ∧ e.hom ≫ v = r ≫ i.hom := by
  obtain ⟨e, ⟨lin, forward⟩, unique⟩ := existsUnique_idealQuotientIso i q u hq hu
  have : Epi q.left := Flat.epi_of_flat_of_surjective _
  have : Epi q := Over.epi_of_epi_left _
  refine ⟨e, ⟨lin, forward, ?_⟩, fun e' he ↦ unique e' ⟨he.1, he.2.1⟩⟩
  apply (cancel_epi q).1
  rw [← Category.assoc, forward, Category.assoc, uv, ← Category.assoc, qr,
    comp_nsmul, nsmul_comp, Category.comp_id, Category.id_comp]

end Quotients

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]

private theorem quotient_over_base (G : IntegralCMStage P s K) {J : Ideal (𝓞 (P.E s))}
    {Y : Over (Spec (.of (𝓞 K)))} [IsAbelianScheme Y] [ModuleObj (𝓞 (P.E s)) Y]
    {q : G.principal.group ⟶ Y} {r : Y ⟶ G.principal.group}
    (h : G.IsIntegralIdealQuotient J q r) {S : Scheme} (b : S ⟶ Spec (.of (𝓞 K))) :
    letI := G.action
    let q' := (Over.pullback b).map q
    IsLinear (R := 𝓞 (P.E s)) q' ∧ IsIsogeny q' ∧
      ∀ {U : Over S} (x : U ⟶ (Over.pullback b).obj G.principal.group),
        x ≫ q' = 0 ↔ x ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ J := by
  let := G.action
  obtain ⟨C, inc, lin, _, isog, _, _, _, _, _, _, rep, test, _⟩ := h
  exact idealQuotient_pullback q (fun x ↦ (test x).trans (rep x)) _

private theorem quotient_norm_over_base (G : IntegralCMStage P s K) {J : Ideal (𝓞 (P.E s))}
    {Y : Over (Spec (.of (𝓞 K)))} [IsAbelianScheme Y] [ModuleObj (𝓞 (P.E s)) Y]
    {q : G.principal.group ⟶ Y} {r : Y ⟶ G.principal.group}
    (h : G.IsIntegralIdealQuotient J q r) {S : Scheme} (b : S ⟶ Spec (.of (𝓞 K))) :
    (Over.pullback b).map q ≫ (Over.pullback b).map r = J.absNorm • 𝟙 ((Over.pullback b).obj G.principal.group) := by
  let := G.action
  obtain ⟨_, _, _, _, _, _, comp, _⟩ := h
  rw [← Functor.map_comp, comp]
  let base := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G.principal.group) b
  apply base.pointEquiv.injective
  have eqn := pointEquiv_pullback_map (O := 𝓞 (P.E s)) b (J.absNorm • 𝟙 G.principal.group)
    (𝟙 ((Over.pullback b).obj G.principal.group))
  rw [Category.id_comp, comp_nsmul, Category.comp_id] at eqn
  exact eqn.trans (map_nsmul base.pointEquiv _ _).symm

private theorem quotientIso_over_base (G : IntegralCMStage P s K) (W : IntegralCMStage P s T)
    {S : Scheme} (bW : S ⟶ Spec (.of (𝓞 T))) (bG : S ⟶ Spec (.of (𝓞 K)))
    (i : (Over.pullback bW).obj W.principal.group ≅ (Over.pullback bG).obj G.principal.group)
    (J : Ideal (𝓞 (P.E s)))
    {Y : Over (Spec (.of (𝓞 T)))} [IsAbelianScheme Y] [ModuleObj (𝓞 (P.E s)) Y]
    {Z : Over (Spec (.of (𝓞 K)))} [IsAbelianScheme Z] [ModuleObj (𝓞 (P.E s)) Z]
    (q : W.principal.group ⟶ Y) (r : Y ⟶ W.principal.group)
    (u : G.principal.group ⟶ Z) (v : Z ⟶ G.principal.group)
    (hW : W.IsIntegralIdealQuotient J q r) (hG : G.IsIntegralIdealQuotient J u v) :
    letI := W.action
    letI := G.action
    IsLinear (R := 𝓞 (P.E s)) i.hom →
    ∃! e : (Over.pullback bW).obj Y ≅ (Over.pullback bG).obj Z,
      IsLinear (R := 𝓞 (P.E s)) e.hom ∧
        (Over.pullback bW).map q ≫ e.hom = i.hom ≫ (Over.pullback bG).map u ∧
        e.hom ≫ (Over.pullback bG).map v = (Over.pullback bW).map r ≫ i.hom := by
  let := W.action
  let := G.action
  intro lin
  obtain ⟨ql, qi, qk⟩ := quotient_over_base W hW bW
  obtain ⟨ul, ui, uk⟩ := quotient_over_base G hG bG
  let qW := (Over.pullback bW).map q
  let qG := (Over.pullback bG).map u
  let : IsIsogeny qW := qi
  let : IsIsogeny qG := ui
  let : IsLinear (R := 𝓞 (P.E s)) qW := ql
  let : IsLinear (R := 𝓞 (P.E s)) qG := ul
  exact idealQuotientIso_with_reverse (I := J) i qW _ qG _ (fun x ↦ qk x) (fun x ↦ uk x)
    J.absNorm (quotient_norm_over_base W hW bW) (quotient_norm_over_base G hG bG)

/-- Both directions of the quotient comparison over the full ring of integers
use the specified source isomorphism. The same two maps are pulled back on
every further base, in particular on each completed DVR and its residue fibre. -/
def IntegralCMStage.DescendsIdealQuotient (G : IntegralCMStage P s K) (W : IntegralCMStage P s T)
    {j : K ≤ T}
    (i : W.principal.group ≅ (Over.pullback (specMap (ringOfIntegersIncl j))).obj G.principal.group)
    {Y : Over (Spec (.of (𝓞 T)))} [IsAbelianScheme Y] [ModuleObj (𝓞 (P.E s)) Y]
    {Z : Over (Spec (.of (𝓞 K)))} [IsAbelianScheme Z] [ModuleObj (𝓞 (P.E s)) Z]
    (q : W.principal.group ⟶ Y) (r : Y ⟶ W.principal.group)
    (u : G.principal.group ⟶ Z) (v : Z ⟶ G.principal.group) : Prop :=
  let B := Over.pullback (specMap (ringOfIntegersIncl j))
  ∃! e : Y ≅ B.obj Z, IsLinear (R := 𝓞 (P.E s)) e.hom ∧
    q ≫ e.hom = i.hom ≫ B.map u ∧ e.hom ≫ B.map v = r ≫ i.hom ∧
    ∀ {X : Scheme} (b : X ⟶ Spec (.of (𝓞 T))),
      let F := Over.pullback b
      F.map q ≫ (F.mapIso e).hom = (F.mapIso i).hom ≫ F.map (B.map u) ∧
      (F.mapIso e).hom ≫ F.map (B.map v) = F.map r ≫ (F.mapIso i).hom

theorem IntegralCMStage.descendsIdealQuotient (G : IntegralCMStage P s K) (W : IntegralCMStage P s T)
    {j : K ≤ T}
    (i : W.principal.group ≅ (Over.pullback (specMap (ringOfIntegersIncl j))).obj G.principal.group)
    {J : Ideal (𝓞 (P.E s))}
    {Y : Over (Spec (.of (𝓞 T)))} [IsAbelianScheme Y] [ModuleObj (𝓞 (P.E s)) Y]
    {Z : Over (Spec (.of (𝓞 K)))} [IsAbelianScheme Z] [ModuleObj (𝓞 (P.E s)) Z]
    {q : W.principal.group ⟶ Y} {r : Y ⟶ W.principal.group}
    {u : G.principal.group ⟶ Z} {v : Z ⟶ G.principal.group}
    (hW : W.IsIntegralIdealQuotient J q r) (hG : G.IsIntegralIdealQuotient J u v) :
    letI := W.action
    letI := G.action
    IsLinear (R := 𝓞 (P.E s)) i.hom → G.DescendsIdealQuotient W i q r u v := by
  let := W.action
  let := G.action
  intro lin
  let b := specMap (ringOfIntegersIncl j)
  obtain ⟨ul, ui, uk⟩ := quotient_over_base G hG b
  obtain ⟨_, _, lq, _, fq, _, norm, _, _, _, _, rep, test, _⟩ := hW
  obtain ⟨e, ⟨le, forward, reverse⟩, unique⟩ := idealQuotientIso_with_reverse (I := J) i q r _ _
    (fun x ↦ (test x).trans (rep x)) (fun x ↦ uk x) J.absNorm norm (quotient_norm_over_base G hG b)
  refine ⟨e, ⟨le, forward, reverse, fun {X} f ↦ ?_⟩, fun e' h ↦ unique e' ⟨h.1, h.2.1, h.2.2.1⟩⟩
  let F := Over.pullback f
  exact ⟨(F.map_comp _ _).symm.trans ((congrArg F.map forward).trans (F.map_comp _ _)),
    (F.map_comp _ _).symm.trans ((congrArg F.map reverse).trans (F.map_comp _ _))⟩

/-- Every pair of global quotient choices for the same ideal induces one
comparison on the valuation-ring models, over the given signed group isomorphism. -/
theorem IntegralCMStage.IsSignedPlaceComparison.idealQuotients
    (G : IntegralCMStage P s K) (W : IntegralCMStage P s T)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    {i : placeModel T.val.toRingHom (W.principal.model W.parallelogram) p ≅
      placeModel K.val.toRingHom (G.principal.model G.parallelogram) p}
    (same : G.IsSignedPlaceComparison P s W p i) (J : Ideal (𝓞 (P.E s)))
    {Y : Over (Spec (.of (𝓞 T)))} [IsAbelianScheme Y] [ModuleObj (𝓞 (P.E s)) Y]
    {Z : Over (Spec (.of (𝓞 K)))} [IsAbelianScheme Z] [ModuleObj (𝓞 (P.E s)) Z]
    (q : W.principal.group ⟶ Y) (r : Y ⟶ W.principal.group)
    (u : G.principal.group ⟶ Z) (v : Z ⟶ G.principal.group)
    (hW : W.IsIntegralIdealQuotient J q r) (hG : G.IsIntegralIdealQuotient J u v) :
    let bW := integralBase T.val.toRingHom p
    let bG := integralBase K.val.toRingHom p
    ∃! e : (Over.pullback bW).obj Y ≅ (Over.pullback bG).obj Z,
      IsLinear (R := 𝓞 (P.E s)) e.hom ∧
        (Over.pullback bW).map q ≫ e.hom = i.hom ≫ (Over.pullback bG).map u ∧
        e.hom ≫ (Over.pullback bG).map v = (Over.pullback bW).map r ≫ i.hom :=
  quotientIso_over_base G W _ _ i J q r u v hW hG same.1

/-- Both quotient isogenies are defined on their global arithmetic groups.
The unique isomorphism compares their base changes over the fixed valuation ring. -/
def IntegralCMStage.HasCompatiblePlaceIdealQuotients (G : IntegralCMStage P s K)
    (W : IntegralCMStage P s T) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (i : placeModel T.val.toRingHom (W.principal.model W.parallelogram) p ≅
      placeModel K.val.toRingHom (G.principal.model G.parallelogram) p) : Prop :=
  ∀ J : Ideal (𝓞 (P.E s)), J ≠ ⊥ →
    ∃ (Y : Over (Spec (.of (𝓞 T)))) (_ : IsAbelianScheme Y) (_ : ModuleObj (𝓞 (P.E s)) Y)
      (q : W.principal.group ⟶ Y) (r : Y ⟶ W.principal.group)
      (Z : Over (Spec (.of (𝓞 K)))) (_ : IsAbelianScheme Z) (_ : ModuleObj (𝓞 (P.E s)) Z)
      (u : G.principal.group ⟶ Z) (v : Z ⟶ G.principal.group),
      W.IsIntegralIdealQuotient J q r ∧ G.IsIntegralIdealQuotient J u v ∧
      ∃! e : (Over.pullback (integralBase T.val.toRingHom p)).obj Y ≅
        (Over.pullback (integralBase K.val.toRingHom p)).obj Z,
        IsLinear (R := 𝓞 (P.E s)) e.hom ∧
        (Over.pullback (integralBase T.val.toRingHom p)).map q ≫ e.hom =
          i.hom ≫ (Over.pullback (integralBase K.val.toRingHom p)).map u ∧
        e.hom ≫ (Over.pullback (integralBase K.val.toRingHom p)).map v =
          (Over.pullback (integralBase T.val.toRingHom p)).map r ≫ i.hom

theorem IntegralCMStage.IsSignedPlaceComparison.compatibleIdealQuotients
    (G : IntegralCMStage P s K) (W : IntegralCMStage P s T)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    {i : placeModel T.val.toRingHom (W.principal.model W.parallelogram) p ≅
      placeModel K.val.toRingHom (G.principal.model G.parallelogram) p}
    (same : G.IsSignedPlaceComparison P s W p i) :
    G.HasCompatiblePlaceIdealQuotients W p i := by
  intro J hJ
  obtain ⟨Y, abY, modY, q, r, hW⟩ := W.integralIdealQuotients J hJ
  obtain ⟨Z, abZ, modZ, u, v, hG⟩ := G.integralIdealQuotients J hJ
  exact ⟨Y, abY, modY, q, r, Z, abZ, modZ, u, v, hW, hG, same.idealQuotients G W p J q r u v hW hG⟩

/-- For each ideal one pair of global quotient isogenies works at all
completions of the overfield. Any order-linear comparison of the completed
source models induces a unique compatible comparison of these quotients. -/
def IntegralCMStage.HasCompletedIdealQuotientComparison (G : IntegralCMStage P s K)
    (W : IntegralCMStage P s T) (j : K ≤ T) : Prop :=
  ∀ J : Ideal (𝓞 (P.E s)), J ≠ ⊥ →
    ∃ (Y : Over (Spec (.of (𝓞 T)))) (_ : IsAbelianScheme Y) (_ : ModuleObj (𝓞 (P.E s)) Y)
      (q : W.principal.group ⟶ Y) (r : Y ⟶ W.principal.group)
      (Z : Over (Spec (.of (𝓞 K)))) (_ : IsAbelianScheme Z) (_ : ModuleObj (𝓞 (P.E s)) Z)
      (u : G.principal.group ⟶ Z) (v : Z ⟶ G.principal.group),
      W.IsIntegralIdealQuotient J q r ∧ G.IsIntegralIdealQuotient J u v ∧
      (letI := W.action
       letI := G.action
       ∀ i : W.principal.group ≅ (Over.pullback (specMap (ringOfIntegersIncl j))).obj G.principal.group,
         IsLinear (R := 𝓞 (P.E s)) i.hom → G.DescendsIdealQuotient W i q r u v) ∧
      ∀ w : FinPlace T,
        let bW := specMap (algebraMap (𝓞 T) (w.adicCompletionIntegers T))
        let bG := bW ≫ specMap (ringOfIntegersIncl j)
        letI := W.action
        letI := G.action
        ∀ i : (Over.pullback bW).obj W.principal.group ≅ (Over.pullback bG).obj G.principal.group,
          IsLinear (R := 𝓞 (P.E s)) i.hom →
          ∃! e : (Over.pullback bW).obj Y ≅ (Over.pullback bG).obj Z, IsLinear (R := 𝓞 (P.E s)) e.hom ∧
            (Over.pullback bW).map q ≫ e.hom = i.hom ≫ (Over.pullback bG).map u ∧
            e.hom ≫ (Over.pullback bG).map v = (Over.pullback bW).map r ≫ i.hom

theorem IntegralCMStage.completedIdealQuotientComparison (G : IntegralCMStage P s K)
    (W : IntegralCMStage P s T) (j : K ≤ T) : G.HasCompletedIdealQuotientComparison W j := by
  intro J hJ
  obtain ⟨Y, abY, modY, q, r, hW⟩ := W.integralIdealQuotients J hJ
  obtain ⟨Z, abZ, modZ, u, v, hG⟩ := G.integralIdealQuotients J hJ
  exact ⟨Y, abY, modY, q, r, Z, abZ, modZ, u, v, hW, hG, fun i ↦ G.descendsIdealQuotient W i hW hG,
    fun _ i ↦ quotientIso_over_base G W _ _ i J q r u v hW hG⟩

/-- One quotient over the smaller number field compares with the specified isogenies at
every finite completion. The same comparison of sources identifies the signed divisor
on all test schemes and intertwines the forward and reverse maps. -/
def IntegralCMStage.HasSignedQuotientDescent (G : IntegralCMStage P s K)
    (W : IntegralCMStage P s T) (j : K ≤ T) (J : Ideal (𝓞 (P.E s)))
    {Y : Over (Spec (.of (𝓞 T)))} [IsAbelianScheme Y] [ModuleObj (𝓞 (P.E s)) Y]
    (q : W.principal.group ⟶ Y) (r : Y ⟶ W.principal.group) : Prop :=
  ∃ (Z : Over (Spec (.of (𝓞 K)))) (_ : IsAbelianScheme Z) (_ : ModuleObj (𝓞 (P.E s)) Z)
    (u : G.principal.group ⟶ Z) (v : Z ⟶ G.principal.group),
    G.IsIntegralIdealQuotient J u v ∧ ∀ w : FinPlace T,
      let bW := specMap (algebraMap (𝓞 T) (w.adicCompletionIntegers T))
      let bG := bW ≫ specMap (ringOfIntegersIncl j)
      let πW := pullback.fst W.principal.group.hom bW
      let πG := pullback.fst G.principal.group.hom bG
      letI := W.action
      letI := G.action
      ∃ i : (Over.pullback bW).obj W.principal.group ≅ (Over.pullback bG).obj G.principal.group,
        IsLinear (R := 𝓞 (P.E s)) i.hom ∧
        (∀ {R : Type} [CommRing R] (X : Over (Spec (.of R)))
          (f : X.left ⟶ ((Over.pullback bW).obj W.principal.group).left) (U : X.left.Opens),
            CartierDescent.vanishingIdeal U (W.principal.generatorOver X (f ≫ πW)) =
              CartierDescent.vanishingIdeal U (G.principal.generatorOver X (f ≫ i.hom.left ≫ πG))) ∧
        ∃! e : (Over.pullback bW).obj Y ≅ (Over.pullback bG).obj Z,
          IsLinear (R := 𝓞 (P.E s)) e.hom ∧
          (Over.pullback bW).map q ≫ e.hom = i.hom ≫ (Over.pullback bG).map u ∧
          e.hom ≫ (Over.pullback bG).map v = (Over.pullback bW).map r ≫ i.hom

theorem IntegralCMStage.signedQuotientDescent (G : IntegralCMStage P s K)
    (W : IntegralCMStage P s T) {j : K ≤ T} (signed : G.HasSignedCompletedModels P s W j)
    {J : Ideal (𝓞 (P.E s))} (nz : J ≠ ⊥)
    {Y : Over (Spec (.of (𝓞 T)))} [IsAbelianScheme Y] [ModuleObj (𝓞 (P.E s)) Y]
    {q : W.principal.group ⟶ Y} {r : Y ⟶ W.principal.group}
    (full : W.IsIntegralIdealQuotient J q r) : G.HasSignedQuotientDescent W j J q r := by
  let := W.action
  let := G.action
  obtain ⟨Z, ab, ord, u, v, base⟩ := G.integralIdealQuotients J nz
  refine ⟨Z, ab, ord, u, v, base, fun w ↦ ?_⟩
  obtain ⟨i, linear, _, _, _, _, _, divisor⟩ := signed w
  exact ⟨i, linear, divisor, quotientIso_over_base G W _ _ i J q r u v full base linear⟩

end ERH.VacuumDescent.CubicalFibreModel
