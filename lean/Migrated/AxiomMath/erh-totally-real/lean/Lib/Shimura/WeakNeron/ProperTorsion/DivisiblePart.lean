import Lib.Shimura.AbelianScheme.TotalSpaceIntegral
import Lib.Shimura.WeakNeron.ProperTorsion.ClosedDimension
import Lib.Shimura.WeakNeron.ProperTorsion.StableImage
import Lib.Shimura.WeakNeron.ProperTorsion.ReducedSubgroup

/-! # The smooth connected divisible subgroup and its prime-to-p torsion -/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace New.WeakNeron.ProperTorsion

open RationalPoint

theorem surjective_of_rationalPoints {k : Type} [Field k] [IsAlgClosed k] {X Y : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [LocallyOfFiniteType Y.hom]
    [QuasiCompact Y.hom] (f : X ⟶ Y)
    (h : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ Y, ∃ x : 𝟙_ (Over (Spec (.of k))) ⟶ X, x ≫ f = y) :
    Surjective f.left := by
  refine ⟨fun y => ?_⟩
  by_contra hy
  have hC := (isConstructible_image_of_isClosed f isClosed_univ).compl
  obtain ⟨V, hV, h1, h2⟩ := exists_isOpen_inter_closure_subset_of_isConstructible
    continuous_id hC
  rw [Set.preimage_id] at h1 h2
  have hne : (V ∩ closure (f.left '' Set.univ)ᶜ).Nonempty := by
    rw [← closure_nonempty_iff, h2, closure_nonempty_iff]
    exact ⟨y, fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩⟩
  have : JacobsonSpace Y.left := LocallyOfFiniteType.jacobsonSpace Y.hom
  obtain ⟨c, hcZ, hc⟩ := nonempty_inter_closedPoints hne
    (hV.isLocallyClosed.inter isClosed_closure.isLocallyClosed)
  obtain ⟨z, hz⟩ := exists_pt_mem (X := Y) (Z := {c}) hc ⟨c, rfl⟩
  obtain ⟨x, rfl⟩ := h z
  exact h1 hcZ ⟨pt x, trivial, hz⟩

theorem geometricallyConnected_of_surjective {X Y S : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ S)
    [Surjective f] [GeometricallyConnected (f ≫ g)] : GeometricallyConnected g := by
  refine ⟨fun K _ y W fst snd hW => ?_⟩
  have h1 := (IsPullback.of_hasPullback f fst).paste_vert hW
  have : ConnectedSpace ↥(pullback f fst) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ h1
  exact (pullback.snd f fst).surjective.connectedSpace (pullback.snd f fst).continuous


theorem isReduced_of_smooth_field {X : Scheme.{0}} {k : Type} [Field k]
    (f : X ⟶ Spec (.of k)) [Smooth f] : IsReduced X := by
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    have := RegularLocal.isDomain_stalk_of_smooth_field f x
    infer_instance
  exact isReduced_of_isReduced_stalk X

abbrev SmConn {S : Scheme.{0}} (G : Over S) [GrpObj G] : Prop :=
  IsCommMonObj G ∧ Smooth G.hom ∧ IsSeparated G.hom ∧ QuasiCompact G.hom ∧
    GeometricallyConnected G.hom

theorem exists_divisiblePart : ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) (G : Over (Spec (.of k))) [GrpObj G], SmConn G → ∃ (N : Over (Spec (.of k))) (_ : GrpObj N) (ν : N ⟶ G), SmConn N ∧ IsMonHom ν ∧ IsClosedImmersion ν.left ∧ (∀ y : (𝟙_ (Over (Spec (.of k))) ⟶ N), ∃ x : (𝟙_ (Over (Spec (.of k))) ⟶ N), x ^ p = y) ∧ (∀ (x : (𝟙_ (Over (Spec (.of k))) ⟶ G)) (n : ℕ), n.Coprime p → n ≠ 0 → x ^ n = 1 → ∃ y, y ≫ ν = x) ∧ (∀ F : G ⟶ G, IsMonHom F → ∃ F' : N ⟶ N, IsMonHom F' ∧ F' ≫ ν = ν ≫ F) ∧ ∀ g, SmoothOfRelativeDimension g G.hom → ∃ g', SmoothOfRelativeDimension g' N.hom ∧ (g ≤ g' → IsIso ν) := by
  intro k _ _ p G _ ⟨hc, hs, hsep, hqc, hgc⟩
  obtain ⟨a, ha⟩ := exists_pow_stable G p ⊤ Set.univ isClosed_univ (by simp)
  have hpow : ∀ n : ℕ, IsMonHom (𝟙 G ^ n) := fun n => by
    induction n with
    | zero =>
      rw [pow_zero]
      exact inferInstanceAs (IsMonHom (toUnit G ≫ η[G]))
    | succ n ih =>
      rw [pow_succ]
      exact inferInstanceAs (IsMonHom (lift (𝟙 G ^ n) (𝟙 G) ≫ μ[G]))
  obtain ⟨Z, hZ, h⟩ := exists_isClosed_image_of_isClosed_subgroup k G G (𝟙 G ^ (p ^ a))
    (hpow _) inferInstance inferInstance inferInstance inferInstance ⊤ Set.univ isClosed_univ
    (by simp)
  replace h : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ G, (∃ x, x ^ (p ^ a) = y) ↔ Set.range y.left ⊆ Z := by
    intro y
    rw [← h]
    simp only [MonObj.comp_pow, Category.comp_id, Subgroup.mem_top, true_and]
  let φ : (𝟙_ (Over (Spec (.of k))) ⟶ G) →* (𝟙_ (Over (Spec (.of k))) ⟶ G) :=
    have := hpow (p ^ a)
    MonoidHom.mk' (fun x => x ≫ 𝟙 G ^ (p ^ a)) fun x y => MonObj.mul_comp x y _
  obtain ⟨N, _, ν, hν, hνc, hNs, hr⟩ :=
    exists_smooth_closed_subgroup k G inferInstance φ.range Z hZ (fun x => by
      rw [← h, MonoidHom.mem_range]
      simp only [φ, MonoidHom.mk'_apply, MonObj.comp_pow, Category.comp_id])
  have : Mono ν := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono ν.left))
  have hw : N.hom = ν.left ≫ G.hom := (Over.w ν).symm
  have hNsep : IsSeparated N.hom := by rw [hw]; infer_instance
  have hNqc : QuasiCompact N.hom := by rw [hw]; infer_instance
  have hNr : IsReduced N.left := by
    exact isReduced_of_smooth_field N.hom
  have hGr : IsReduced G.left := isReduced_of_smooth_field G.hom
  have hlift : ∀ {T : Over (Spec (.of k))} [IsReduced T.left] [LocallyOfFiniteType T.hom] (g : T ⟶ G),
      (∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ T, ∃ y, y ^ (p ^ a) = x ≫ g) → ∃ l : T ⟶ N, l ≫ ν = g := by
    intro T _ _ g hg
    obtain ⟨l, hl⟩ := exists_lift_of_range_subset g.left ν.left
      (hr ▸ range_subset_of_points g hZ fun x => (h _).1 (hg x))
    refine ⟨Over.homMk l ?_, Over.OverMorphism.ext hl⟩
    rw [← ν.w, ← Category.assoc, hl, g.w]
  have hmem : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ N, ∃ y, y ^ (p ^ a) = x ≫ ν := fun x => by
    rw [h, ← hr]
    rintro _ ⟨t, rfl⟩
    exact ⟨x.left t, rfl⟩
  obtain ⟨l, hl⟩ := hlift (𝟙 G ^ (p ^ a)) fun x => ⟨x, by rw [MonObj.comp_pow, Category.comp_id]⟩
  have hl' : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ G, (x ≫ l) ≫ ν = x ^ (p ^ a) := fun x => by
    rw [Category.assoc, hl, MonObj.comp_pow, Category.comp_id]
  have : Surjective l.left := surjective_of_rationalPoints l fun y => by
    obtain ⟨x, hx⟩ := hmem y
    exact ⟨x, by rw [← cancel_mono ν, hl', hx]⟩
  have hNgc : GeometricallyConnected N.hom := by
    have : GeometricallyConnected (l.left ≫ N.hom) := by rw [Over.w l]; exact hgc
    exact geometricallyConnected_of_surjective l.left N.hom
  refine ⟨N, _, ν, ⟨isCommMonObj_of_mono ν, hNs, hNsep, hNqc, hNgc⟩, hν, hνc,
    fun y => ?_, fun x n hn hn0 hx => ?_, fun F hF => ?_, fun g hg => ?_⟩
  · obtain ⟨x, hx⟩ := hmem y
    obtain ⟨z, -, hz⟩ := ha x trivial
    refine ⟨z ≫ l, ?_⟩
    rw [← cancel_mono ν, MonObj.pow_comp, hl', ← pow_mul, ← pow_succ, hz, hx]
  · have hco : (p ^ a).Coprime (orderOf x) :=
      (Nat.Coprime.pow_left a hn.symm).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hx)
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hco
    exact ⟨(x ^ m) ≫ l, by rw [hl', ← pow_mul, mul_comm, pow_mul, hm]⟩
  · obtain ⟨F', hF'⟩ := hlift (ν ≫ F) fun x => by
      obtain ⟨y, hy⟩ := hmem x
      exact ⟨y ≫ F, by rw [← MonObj.pow_comp, hy, Category.assoc]⟩
    refine ⟨F', ⟨?_, ?_⟩, hF'⟩
    · rw [← cancel_mono ν, Category.assoc, hF', IsMonHom.one_hom, IsMonHom.one_hom]
    · rw [← cancel_mono ν, Category.assoc, hF', IsMonHom.mul_hom, Category.assoc,
        IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc, hF']

  · have : ConnectedSpace G.left := GeometricallyConnected.connectedSpace_of_subsingleton G.hom
    have : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
    have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
    have : IsNoetherian G.left := {}
    have : IrreducibleSpace G.left :=
      irreducibleSpace_of_isDomain_stalk _ (RegularLocal.isDomain_stalk_of_smooth_field G.hom)
    have : IsIntegral G.left := isIntegral_of_irreducibleSpace_of_isReduced _
    have : ConnectedSpace N.left := GeometricallyConnected.connectedSpace_of_subsingleton N.hom
    obtain ⟨g', hg'⟩ := exists_dim_of_preconnected N.hom (Classical.arbitrary _)
    refine ⟨g', hg', fun hle => ?_⟩
    have : IsIso ν.left := isIso_of_dim_le ν.left G.hom hg (hw ▸ hg') hle
    have : IsIso ((Over.forget _).map ν) := this
    exact isIso_of_reflects_iso ν (Over.forget _)

end New.WeakNeron.ProperTorsion
