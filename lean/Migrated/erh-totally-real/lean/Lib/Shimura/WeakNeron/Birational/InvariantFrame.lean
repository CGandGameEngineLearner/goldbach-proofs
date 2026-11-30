import Lib.Shimura.WeakNeron.Birational.InvariantField
import Lib.Shimura.WeakNeron.Birational.ModelDimension
import Lib.Shimura.AbelianScheme.TotalSpaceIntegral

/-! # A global algebraic frame for the tangent bundle of a smooth commutative group -/

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory CommRingCat
open TrivSqZeroExt New.PointFn
namespace New.WeakNeron.InfTranslation
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {A : Over (Spec (.of K))} [AddObj A] {n : ℕ} {V : A.left.Opens}
  {z : Fin n → Γ(A.left, V)} (hz : IsEtaleChart A.hom V z)
  (h0 : LandsIn (0 : 𝟙_ (Over (Spec (.of K))) ⟶ A).left V)
  {F : Type} [Field F] (x : Spec (.of F) ⟶ A.left)

abbrev vectorExt (n : ℕ) (F : Type) [Field F] := TrivSqZeroExt F (Fin n → F)

def contraction (c : Fin n → F) : (Fin n → F) →ₗ[F] F :=
  ∑ j, c j • LinearMap.proj j

theorem contraction_apply (c a : Fin n → F) : contraction c a = ∑ j, c j * a j := by
  simp [contraction, LinearMap.sum_apply]

/-- The universal translated point, whose infinitesimal part has one component per direction. -/
def universal : Spec (.of (vectorExt n F)) ⟶ A.left :=
  (step hz h0 (ofHom (inlHom F (Fin n → F))) (ofHom (fstHom F F (Fin n → F)).toRingHom) x
    (fun j => inr (Pi.single j 1)) (fun _ => rfl)).left

def displaced (c : Fin n → F) :=
  step hz h0 (inc (.of F)) (red (.of F)) x (fun j => inr (c j)) (fun _ => rfl)

theorem universal_spec (c : Fin n → F) :
    Spec.map (ofHom (TrivSqZeroExt.map (contraction c)).toRingHom) ≫ universal hz h0 x =
      (displaced hz h0 x c).left := by
  apply step_natural hz h0 _ _ _ _ _ _ _ _ _ _ (𝟙 (.of F)) _
  · apply CommRingCat.hom_ext
    ext a : 1
    exact TrivSqZeroExt.map_inl _ a
  · ext
    simp [red]
  · simp
  · intro i
    change TrivSqZeroExt.map (contraction c) (inr (Pi.single i 1)) = inr (c i)
    rw [TrivSqZeroExt.map_inr, contraction_apply]
    simp [Pi.single_apply]

theorem displaced_injective : Function.Injective (displaced hz h0 x) := by
  intro a b h
  unfold displaced step at h
  have ht := add_right_cancel h
  have eq := congrArg (tangentCoords z) ht
  rw [(tangent_spec hz h0 _ _ _ _ _).2, (tangent_spec hz h0 _ _ _ _ _).2] at eq
  exact funext fun i => congrArg snd (congrFun eq i)

theorem eval_displaced (c : Fin n → F) {U : A.left.Opens} (hx : LandsIn x U) (s : Γ(A.left, U)) :
    (PointFn.ofSection s _ (displaced hz h0 x c).left).snd =
      ∑ j, c j * PointFn.ofSection ((field hz h0 j).D U s) (.of F) x := by
  have hu : LandsIn (universal hz h0 x) U :=
    step_landsIn hz h0 _ _ _ _ _ rfl hx
  have e (d : Fin n → F) := PointFn.isRegularOn_ofSection s
    (ofHom (TrivSqZeroExt.map (contraction d)).toRingHom) (universal hz h0 x) hu
  have ev (d : Fin n → F) :
      (PointFn.ofSection s _ (displaced hz h0 x d).left).snd =
        ∑ j, d j * (PointFn.ofSection s _ (universal hz h0 x)).snd j := by
    rw [← universal_spec, e]
    exact (TrivSqZeroExt.snd_map _ _).trans (contraction_apply _ _)
  rw [ev]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have h := ev (Pi.single i 1)
  simp [Pi.single_apply] at h
  rw [eval_field hz h0 i s (.of F) x hx, ← h]
  have eqv : (fun j => (inr ((Pi.single i 1 : Fin n → F) j) : DualNumber F)) = dir i (.of F) := by
    funext j
    by_cases hji : i = j <;> simp [dir, hji, Ne.symm]
  have hpt : (displaced hz h0 x (Pi.single i 1)).left = moved hz h0 i (.of F) x := by
    unfold displaced moved
    simp only [eqv]
  rw [hpt]

theorem independent_at {U : A.left.Opens} (hU : IsAffineOpen U) (hx : LandsIn x U) :
    LinearIndependent F (fun i : Fin n => fun s : Γ(A.left, U) => PointFn.ofSection ((field hz h0 i).D U s) (.of F) x) := by
  apply Fintype.linearIndependent_iff.2
  intro c hc i
  suffices he : displaced hz h0 x c = displaced hz h0 x 0 from congrFun (displaced_injective hz h0 x he) i
  apply Over.OverMorphism.ext
  apply PointFn.point_eq_of_ofSection_eq hU (step_landsIn hz h0 _ _ _ _ _ rfl hx)
    (step_landsIn hz h0 _ _ _ _ _ rfl hx)
  intro s
  apply TrivSqZeroExt.ext
  · have he (d : Fin n → F) := PointFn.isRegularOn_ofSection s (red (.of F))
      (displaced hz h0 x d).left (step_landsIn hz h0 _ _ _ _ _ rfl hx)
    have red_eq (d : Fin n → F) : Spec.map (red (.of F)) ≫ (displaced hz h0 x d).left = x :=
      step_reduces hz h0 _ _ _ _ _ rfl
    exact ((he c).symm.trans (congrArg (PointFn.ofSection s (.of F)) ((red_eq c).trans (red_eq 0).symm))).trans (he 0)
  · refine (eval_displaced hz h0 x c hx s).trans (Eq.trans ?_ (eval_displaced hz h0 x 0 hx s).symm)
    simpa [Finset.sum_apply] using congrFun hc s

theorem exists_det_ne_zero {F S : Type} [Field F] {n : ℕ} (D : Fin n → S → F) (h : LinearIndependent F D) :
    ∃ t : Fin n → S, (Matrix.of fun i j => D i (t j)).det ≠ 0 := by
  have hs := span_flip_eq_top_iff_linearIndependent.2 h
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range (flip D))
  have e : Module.finrank F (Submodule.span F (Set.range (flip D))) = n := by
    rw [hs, finrank_top, Module.finrank_fin_fun]
  choose t ht using hf
  refine ⟨fun j => t (j.cast e.symm), ?_⟩
  have h2 := hli.comp (Fin.cast e.symm) (Fin.cast_injective _)
  refine ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_col_iff_isUnit.1 ?_)).ne_zero
  have e2 : (Matrix.of fun i j : Fin n => D i (t (j.cast e.symm))).col = f ∘ Fin.cast e.symm :=
    funext fun j => ht _
  rw [e2]
  exact h2


theorem isFrame_field (hd : SmoothOfRelativeDimension n A.hom) :
    IsFrame (field hz h0) := by
  refine ⟨by simpa using hd, fun q => ?_⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hq, -⟩ := A.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ q) isOpen_univ
  obtain ⟨p, rfl⟩ := hU.range_fromSpec.ge hq
  let F := p.asIdeal.ResidueField
  let e : Γ(A.left, U) ⟶ CommRingCat.of F := ofHom (algebraMap Γ(A.left, U) F)
  let x := Spec.map e ≫ hU.fromSpec
  have hx : LandsIn x U := landsIn_fromSpec hU _
  obtain ⟨t, ht⟩ := exists_det_ne_zero _ (independent_at hz h0 x hU hx)
  let D := field hz h0
  have hdet : e (jac D U t) ≠ 0 := by
    have ht' : (Matrix.of fun i j => e ((D i).D U (t j))).det ≠ 0 := by
      simpa only [x, D, PointFn.ofSection_map_fromSpec] using ht
    rw [jac, RingHom.map_det]
    exact ht'
  have hmem : hU.fromSpec p ∈ A.left.basicOpen (jac D U t) := by
    apply (hU.fromSpec_preimage_basicOpen _).ge
    exact fun h => hdet (Ideal.algebraMap_residueField_eq_zero.2 h)
  let hle := A.left.basicOpen_le (jac D U t)
  refine ⟨_, fun i => Ord.rs _ hle (t i), hmem, ?_⟩
  rw [← Ord.rs_jac]
  exact A.left.toRingedSpace.isUnit_res_basicOpen _

end New.WeakNeron.InfTranslation

namespace New.WeakNeron

/-- Étale coordinates at zero give a frame of invariant vector fields on the entire group. -/
theorem exists_vectorFieldFrame (K : Type) [Field K] (A : Over (Spec (.of K))) [AddObj A]
    (g : ℕ) (hd : SmoothOfRelativeDimension g A.hom) : ∃ D : Fin g → VF A, IsFrame D := by
  let o := (0 : 𝟙_ (Over (Spec (.of K))) ⟶ A).left
  obtain ⟨V, z, h0, hz⟩ := exists_isEtaleChart (o (IsLocalRing.closedPoint K)) hd
  have hzero : LandsIn o V := (landsIn_iff_mem).2 h0
  exact ⟨_, InfTranslation.isFrame_field hz hzero hd⟩

theorem exists_dim_of_preconnected {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] [PreconnectedSpace X] (x₀ : X) :
    ∃ n, SmoothOfRelativeDimension n f := by
  choose n W hW hd using Ord.exists_dim f
  have loc : ∀ x y, y ∈ W x → n y = n x := fun x y hy => by
    have := hd x
    have := hd y
    have e₁ : SmoothOfRelativeDimension (0 + n y) ((W y ⊓ W x).ι ≫ f) := by
      rw [← Scheme.homOfLE_ι _ (inf_le_left : W y ⊓ W x ≤ W y), Category.assoc]; infer_instance
    have e₂ : SmoothOfRelativeDimension (0 + n x) ((W y ⊓ W x).ι ≫ f) := by
      rw [← Scheme.homOfLE_ι _ (inf_le_right : W y ⊓ W x ≤ W x), Category.assoc]; infer_instance
    simpa using Ord.dim_unique _ e₁ e₂ ⟨y, hW y, hy⟩
  have hc : IsLocallyConstant n := (IsLocallyConstant.iff_exists_open n).2 fun x => ⟨W x, (W x).isOpen, hW x, loc x⟩
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension (n x₀)) := HasRingHomProperty.instIsZariskiLocalAtSource
  refine ⟨n x₀, IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension (n x₀)) W
    (top_le_iff.1 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hW x⟩) fun x => ?_⟩
  rw [hc.apply_eq_of_preconnectedSpace x₀ x]; exact hd x

end New.WeakNeron
