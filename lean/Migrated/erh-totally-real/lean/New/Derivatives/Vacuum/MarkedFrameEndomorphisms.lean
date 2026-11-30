import New.Derivatives.Vacuum.MarkedFrameDescent

/-! # Rationality of the transported frame on division points

An algebraic endomorphism of a marked complex fibre has a rational reading
on the line through the period coordinate 1. Its values at 1/N all come
from the same rational reading. This detects the *finite idele*, including
every unit factor, by shrinking the period lattice through all N.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety NumberField
open scoped MonoidalCategory
namespace ERH.VacuumDescent.CubicalFibreModel

variable {E K : Type} [Field E] [CMType E] [W : WeilData E] [Field K]
    {η : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

/-- Division point in the original fractional ideal coordinates. -/
def GeometricFibreChart.idealPoint (C : GeometricFibreChart η M E) (x : 𝔸f E) :
    ComplexPoint ((Over.pullback (complexBase η)).obj M.group) :=
  (complexPointEquiv (M := M) (Variety.isGroupBaseChange_counit (complexBase η))).symm
    (markedTorsionPoint C.uniformization C.lattice_eq (torsionClass (fun _ : Unit ↦ W.α.inv * x)))

theorem GeometricFibreChart.idealPoint_rat (C : GeometricFibreChart η M E) (r : E) :
    C.idealPoint (algebraMap E (𝔸f E) r) = C.uniformization.expMap (realImage (fun _ : Unit ↦ r)) := by
  apply (complexPointEquiv (M := M) (Variety.isGroupBaseChange_counit (complexBase η))).injective
  rw [GeometricFibreChart.idealPoint, AddEquiv.apply_symm_apply]
  exact markedTorsionPoint_apply C.uniformization C.lattice_eq (fun _ ↦ r)

private def inverseLevel (E : Type) [Field E] [NumberField E] (n : ℕ) : 𝔸f E :=
  algebraMap E (𝔸f E) ((n : E)⁻¹)

omit W in
private theorem clear_inverseLevel {n : ℕ} (hn : n ≠ 0) :
    (n : 𝔸f E) * inverseLevel E n = 1 := by
  rw [inverseLevel, ← map_natCast (algebraMap E (𝔸f E)) n, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), map_one]

/-- One compatible system of division labels detects the raw finite coordinate. -/
theorem GeometricFibreChart.eq_of_idealPoint_division (C : GeometricFibreChart η M E)
    {x y : 𝔸f E} (h : ∀ n : ℕ, n ≠ 0 → C.idealPoint (x * inverseLevel E n) =
      C.idealPoint (y * inverseLevel E n)) : x = y := by
  have hr (n : ℕ) (hn : n ≠ 0) := (complexPointEquiv (M := M)
    (Variety.isGroupBaseChange_counit (complexBase η))).symm.injective (h n hn)
  have hint (n : ℕ) (hn : n ≠ 0) := torsionClass_eq_iff.mp
    (markedTorsionPoint_injective C.uniformization C.lattice_eq (hr n hn)) ()
  apply eq_of_sub_eq_zero
  apply W.α⁻¹.isUnit.mul_left_cancel
  rw [mul_zero]
  apply eq_zero_of_forall_mul_integral
  intro t
  obtain ⟨n,hn,hnt⟩ := exists_forall_mul_mem_Ô (fun _ : Unit ↦ t)
  have hv : W.α.inv * (x * inverseLevel E n) - W.α.inv * (y * inverseLevel E n) ∈ Ô E := hint n hn
  have hm := (Ô E).mul_mem (hnt ()) hv
  convert hm using 1
  change t * (W.α.inv * (x-y)) = _
  linear_combination (norm := ring) (-(t * W.α.inv * (x-y))) * clear_inverseLevel (E := E) hn

/-- Additivity and algebraicity on the target fibre supply the rational
coefficient at every division of 1, through a single lift of the endomorphism. -/
theorem GeometricFibreChart.exists_scalar_on_rational_ray (D : GeometricFibreChart η M E)
    (φ : (Over.pullback (complexBase η)).obj M.group ⟶ (Over.pullback (complexBase η)).obj M.group) [IsAdditive φ] :
    ∃ c : E, ∀ n : ℕ, n ≠ 0 → D.idealPoint (inverseLevel E n) ≫ φ =
      D.idealPoint (algebraMap E (𝔸f E) c * inverseLevel E n) := by
  let u := D.uniformization
  obtain ⟨T,hT : ∀ z, u.expMap (T z) = u.expMap z ≫ φ⟩ :=
    u.universal ((IsAddMonHom.addMonoidHom φ _).comp u.expMap)
      ((u.immersive 0).1.comp_hom φ.left)
  let oneVec := realImage (E := E) (fun _ : Unit ↦ (1 : E))
  obtain ⟨m, hm, ht⟩ := exists_nsmul_adelicTorsion_eq_zero (torsionClass (finiteImage (E := E) (fun _ : Unit ↦ (1 : E))))
  have hzero : m • u.expMap oneVec = 0 := by
    rw [← map_nsmul, ← u.eq_zero_iff, D.lattice_eq]
    have hlat := (ERH.CMReciprocity.nsmul_torsionClass_finiteImage_eq_zero_iff m
      (fun _ : Unit ↦ (1 : E))).mp ht
    refine mem_realLattice.mpr ⟨_, hlat, ?_⟩
    rw [Nat.cast_smul_eq_nsmul]; exact (realImageHom (E := E) (n := Unit)).map_nsmul _ _
  have hmem : m • T oneVec ∈ realLattice E Unit := by
    rw [← D.lattice_eq]
    exact (u.eq_zero_iff _).2 (by rw [map_nsmul,hT,← nsmul_comp,hzero,AddMonObj.zero_comp])
  obtain ⟨δ,_,hδ⟩ := mem_realLattice.mp hmem
  let c := δ () / (m : E)
  have hmul : m • realImage (E := E) (fun _ : Unit ↦ c) = m • T oneVec := by
    rw [← hδ]
    change m • realImageHom (fun _ : Unit ↦ c) = _
    rw [← map_nsmul]
    apply congrArg (realImage (E := E))
    funext i
    change m • c = δ i
    rw [nsmul_eq_mul]
    simp [c, mul_comm (m : E), Nat.cast_ne_zero.mpr hm]
  have hc := nsmul_right_injective hm hmul
  refine ⟨c,fun n hn ↦ ?_⟩
  rw [inverseLevel, ← map_mul, D.idealPoint_rat, D.idealPoint_rat, ← hT]
  apply congrArg u.expMap
  apply nsmul_right_injective hn
  change n • T _ = n • realImage _
  rw [← map_nsmul]
  have divclear (v : E) : n • realImage (E := E) (fun _ : Unit ↦ v * (n : E)⁻¹) =
      realImage (fun _ : Unit ↦ v) := by
    change n • realImageHom _ = _
    rw [← map_nsmul]
    apply congrArg (realImage (E := E))
    funext i
    change n • (v * (n : E)⁻¹) = v
    rw [nsmul_eq_mul]
    simp [mul_left_comm, Nat.cast_ne_zero.mpr hn]
  rw [divclear, ← one_mul ((n : E)⁻¹), divclear]
  exact hc.symm


variable (σ : ℂ ≃+* ℂ) {pe : PlaceEmbedding E} [W' : WeilData (WithPlaceEmbedding E pe)]
    (C : GeometricFibreChart η M E)
    (D : GeometricFibreChart (σ.toRingHom.comp η) M (WithPlaceEmbedding E pe))

private theorem exists_frame_projection (f : (𝔸f E)ˣ)
    (square : ∀ y : 𝔸f E, specMap σ.toRingHom ≫
      (markedTorsionPoint C.uniformization C.lattice_eq (torsionClass (fun _ : Unit ↦ W.α.inv * y))).left =
      (markedTorsionPoint D.uniformization D.lattice_eq
        (torsionClass (fun _ : Unit ↦ (show 𝔸f E from W'.α.inv) * (f.val * y)))).left) :
    ∃ (p : (Over.map (specMap σ.toRingHom)).obj
        ((Over.pullback (complexBase (σ.toRingHom.comp η))).obj M.group) ⟶
        (Over.pullback (complexBase η)).obj M.group)
      (H : IsGroupBaseChange (R := ℤ) (specMap σ.toRingHom) p),
      ∀ y : 𝔸f E, H.pullSection (C.idealPoint y) = D.idealPoint (f.val * y) := by
  obtain ⟨p,H,_,onPoints⟩ := exists_conjugateFibreProjection (M := M) (η := η) σ
  refine ⟨p,H,fun y ↦ (onPoints _ _).2 ?_⟩
  simp only [GeometricFibreChart.idealPoint, AddEquiv.apply_symm_apply]
  exact square y

/-- If the stage automorphisms are algebraic on the source chart, its
calibrated conjugate frame descends. No comparison on the conjugate chart
and no coherent choice of morphisms is required. -/
private theorem frame_descent (f : (𝔸f E)ˣ)
    (square : ∀ y : 𝔸f E, specMap σ.toRingHom ≫
      (markedTorsionPoint C.uniformization C.lattice_eq (torsionClass (fun _ : Unit ↦ W.α.inv * y))).left =
      (markedTorsionPoint D.uniformization D.lattice_eq
        (torsionClass (fun _ : Unit ↦ (show 𝔸f E from W'.α.inv) * (f.val * y)))).left)
    {F : Type} [Field F] [NumberField F] [Algebra F E] [IsGalois F E]
    (source : ∀ g : Gal(E/F), ∃ φ : (Over.pullback (complexBase η)).obj M.group ⟶
      (Over.pullback (complexBase η)).obj M.group, IsAdditive φ ∧
      ∀ y : 𝔸f E, C.idealPoint y ≫ φ = C.idealPoint (adeleMap g.toRingHom y)) :
    ∃ (q : Eˣ) (b : (𝔸f F)ˣ), f = principalIdele q * b.map (finAdeleIncl F E).toMonoidHom := by
  obtain ⟨p,H,read⟩ := exists_frame_projection σ C D f square
  apply ERH.CMReciprocity.exists_bottom_of_principal_conjugates
  intro g
  obtain ⟨φ,hφ,hsource⟩ := source g
  let : IsAdditive φ := hφ
  let : IsLinear (R := ℤ) φ := by
    refine { hφ with smul_id_comp := ?_ }
    intro i
    let Y := (Over.pullback (complexBase η)).obj M.group
    let m : Module ℤ (Y ⟶ Y) := ModuleObj.homModule (O := ℤ) Y
    change (m.smul i (𝟙 Y)) ≫ φ = m.smul i φ
    rw [int_smul_eq_zsmul m, int_smul_eq_zsmul m]
    simpa only [IsAddMonHom.addMonoidHom_apply,Category.id_comp] using
      (IsAddMonHom.addMonoidHom φ Y).map_zsmul i (𝟙 Y)
  obtain ⟨ψ,_,hψ,hsq⟩ := H.exists_hom_baseChange H (𝟙 _) φ
  let : IsLinear (R := ℤ) ψ := hψ
  obtain ⟨c,hc⟩ := D.exists_scalar_on_rational_ray ψ
  let T := adeleMap g.toRingHom
  have val : f.val * T f.inv = algebraMap E (𝔸f E) c := by
    apply D.eq_of_idealPoint_division
    intro n hn
    let z := f.inv * inverseLevel E n
    have straight : f.val * z = inverseLevel E n := by rw [show z = f.inv * _ from rfl, ← mul_assoc, f.val_inv, one_mul]
    have hg : T (inverseLevel E n) = inverseLevel E n := by
      rw [inverseLevel, adeleMap_algebraMap]
      simp
    have hz : (f.val * T f.inv) * inverseLevel E n = f.val * T z := by
      rw [mul_assoc, ← hg, ← map_mul]
    change D.idealPoint ((f.val * T f.inv) * inverseLevel E n) = _
    rw [hz, ← read, ← hsource, ← hsq, read, straight]
    exact hc n hn
  let z := f * (f⁻¹.map T.toMonoidHom)
  have hn : c ≠ 0 := fun hc0 ↦ z.ne_zero (by change f.val * T f.inv = 0; exact val.trans ((congrArg (algebraMap E (𝔸f E)) hc0).trans (map_zero _)))
  let q : Eˣ := Units.mk0 c hn
  have he : principalIdele q = f / f.map T.toMonoidHom := Units.ext (by
    change algebraMap E (𝔸f E) c = f.val * _
    exact val.symm)
  refine ⟨q⁻¹,?_⟩
  change f.map T.toMonoidHom = f * principalIdele (K := E) q⁻¹
  rw [map_inv (principalIdele (K := E)) q, he, inv_div]
  simp [div_eq_mul_inv]

/-- The action of algebraic stage symmetries on the physical period lattice
supplies the bottom representative of the marked finite frame. -/
theorem exists_bottomFrame_of_periodEndomorphisms
    [ModuleObj (𝓞 E) M.group] (hC : C.IsCMMarked) (hD : D.IsCMMarked)
    {F : Type} [Field F] [NumberField F] [Algebra F E] [IsGalois F E]
    (source : ∀ g : Gal(E/F), ∃ φ : (Over.pullback (complexBase η)).obj M.group ⟶
      (Over.pullback (complexBase η)).obj M.group, IsAdditive φ ∧
      ∀ y : 𝔸f E, C.idealPoint y ≫ φ = C.idealPoint (adeleMap g.toRingHom y)) :
    let f := markedPairFrame pe (existsUnique_conjugateTorsionUnit σ C D hC hD).choose
    ∃ (q : Eˣ) (b : (𝔸f F)ˣ), f = principalIdele q * b.map (finAdeleIncl F E).toMonoidHom := by
  intro f
  refine frame_descent σ C D f ?_ source
  intro y
  let a := (existsUnique_conjugateTorsionUnit σ C D hC hD).choose
  have eq := (existsUnique_conjugateTorsionUnit σ C D hC hD).choose_spec.1 (fun _ : Unit ↦ W.α.inv * y)
  have hs : (fun _ : Unit ↦ (show 𝔸f E from W'.α.inv) * (f.val * y)) = a.val.val • (fun _ : Unit ↦ W.α.inv * y) := by
    funext i
    change (show 𝔸f E from W'.α.inv) * (((show 𝔸f E from W'.α.val) * a.val.val * W.α.inv) * y) = a.val.val * (W.α.inv * y)
    let β : (𝔸f E)ˣ := W'.α
    change β.inv * ((β.val * a.val.val * W.α.inv) * y) = _
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, β.inv_val, one_mul, mul_assoc]
  rw [hs]
  exact eq

end ERH.VacuumDescent.CubicalFibreModel
