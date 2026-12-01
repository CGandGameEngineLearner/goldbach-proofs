import Lib.Shimura.AbelianScheme.CartierDivisorDescent
import New.Derivatives.Vacuum.PhysicalCMVariety
import New.Derivatives.Vacuum.PhysicalThetaCube
import New.Derivatives.Vacuum.PowerSectionRank

/-!
# Unconditional number-field descent of the signed theta line bundle on `P.cmVariety s`

Given any number-field model `X / K` of the physical CM abelian variety `P.cmVariety s`
(equipped with an `𝓞 (P.E s)`-group base change `p : (P.cmVariety s) ⟶ X`), this file proves
unconditionally that the signed cubical theta line bundle `L_cm` on `P.cmVariety s` descends to a
line bundle `N_{K'}` on `X_{K'}` over a finite extension `K' / K` in `ℂ`, with
`(N_{K'}.pull p').picClass = L_cm.picClass` and `L_cm.picClass.CubeLaw`.

The proof combines:
1. **Dimension-1 global sections (`H⁰(P.cmVariety s, L_cm) = ℂ · t`):**
   every global section reads through the cover frame `F` as an entire theta function in
   `RealComplexForm.thetaSpace (L := realLattice (P.E s) Unit) ψ H`, which has dimension `1` by
   `PowerSectionRank.finrank_thetaPower` at `N = 1`.
2. **Countable `Aut(ℂ/K)`-orbit in `Pic (P.cmVariety s)`:**
   on any uniformised complex abelian variety `Q`, the set `SymProjPar Q` of symmetric
   projective-embedding parallelogram classes is countable (each class is uniquely determined by
   its integral Riemann form on a `ℤ`-basis of `v.lattice` and its `{±1}`-valued Appell–Humbert
   character on that basis, via `v.appell_humbert`, `riemannForm_eq_of_isFrame`,
   `thetaSpace_le_range_of_parallelogram`, `IsAppellHumbert.exp_mul_mem_thetaSpace`, and
   `class_eq_of_complete`). Since `L_cm.picClass = M₁.picClass - M₂.picClass` with
   `M₁, M₂ ∈ SymProjPar (P.cmVariety s)` and every `baseChangeAut hp σ` preserves `SymProjPar`,
   the `Aut(ℂ/K)`-orbit of `L_cm.picClass` is countable.
3. **Cartier divisor descent (`CartierDivisorDescent.exists_lineBundle_descent_of_dim_one_countable_orbit`).**

## Main theorem

* `ERH.VacuumDescent.CubicalFibreModel.exists_signedCubicalVacuum_numberField_descent`:
  unconditionally produces `K' ≥ K`, `L_cm` on `P.cmVariety s` (with `CubeLaw`, `ParallelogramLaw`,
  `HasPolarizedProjectivePower 2`, symmetry, and the Weil vacuum section `t`), and a descended line
  bundle `N_{K'}` on `X_{K'}` whose complex-fibre pullback matches `L_cm.picClass`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry NumberField Complex New New.Space New.Variety New.ThetaTori
  New.CartierDescent ERH.VacuumDescent.AppellHumbertLine

namespace ERH.VacuumDescent.CubicalFibreModel

/-! ### Section 1: Projective embeddings twisted by a linear system -/

/-- Tensoring a projective embedding over `S` with any linear system on the same scheme remains a
projective embedding over `S`. -/
lemma isProjEmbedding_mul_isLinearSystem {X S : Scheme.{0}} {s : X ⟶ S} {ι κ : Type}
    {L : LineBundle X ι} {N : LineBundle X κ}
    (hL : L.IsProjEmbedding s) (hN : N.IsLinearSystem) :
    (L.mul N).IsProjEmbedding s := by
  refine ⟨hL.isLinearSystem.mul hN, hL.isProper, ?_⟩
  rintro ⟨i, k⟩ A x y hx hy h_coord h_over
  obtain ⟨hxL, hxN⟩ := landsIn_inf.mp hx
  obtain ⟨hyL, hyN⟩ := landsIn_inf.mp hy
  refine hL.eq_of_transition_eq hxL hyL (fun j ↦ ?_) h_over
  have hc : L.transition i j A x * N.transition k k A x =
      L.transition i j A y * N.transition k k A y := h_coord (j, k)
  rw [N.transition_self k A x hxN, N.transition_self k A y hyN, mul_one, mul_one] at hc
  exact hc

/-- Pullback of a projective embedding along a scheme isomorphism over `specMap σ` (a pullback
square) is again a projective embedding. -/
lemma isProjEmbedding_pull_of_isPullback {X Y S T : Scheme.{0}} {s : X ⟶ S} {t : Y ⟶ T}
    {p : Y ⟶ X} {b : T ⟶ S} (hp : IsPullback p t s b) {ι : Type} {L : LineBundle X ι}
    (hL : L.IsProjEmbedding s) : (L.pull p).IsProjEmbedding t :=
  hL.of_isPullback hp

/-! ### Section 2: Countability of symmetric projective-embedding parallelogram classes -/

/-- The set of Picard classes on a complex abelian variety `Q` represented by a finite symmetric
projective-embedding line bundle satisfying the parallelogram law. -/
def SymProjPar (Q : Over (Spec (CommRingCat.of ℂ))) [IsAbelianScheme Q] : Set (Pic Q.left) :=
  {c : Pic Q.left | ∃ (I : Type) (_ : Finite I) (M : LineBundle Q.left I),
    M.picClass = c ∧ M.IsProjEmbedding Q.hom ∧ M.picClass.ParallelogramLaw ∧
    (M.pull (-𝟙 Q).left).picClass = M.picClass}

private lemma appellHumbert_char_zero {V : Type} [FinComplexSpace V] {L : Submodule ℤ V}
    {B : LatticeForm L} {χ : V → ℂ} (h : IsAppellHumbert B χ) : χ 0 = 1 := by
  have h0 := h.semicharacter 0 L.zero_mem 0 L.zero_mem
  simp only [add_zero, riemannForm_self, ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
  have hne : χ 0 ≠ 0 := h.ne_zero L.zero_mem
  exact mul_left_cancel₀ hne (by rw [mul_one]; exact h0.symm)

private lemma appellHumbert_char_mul_neg {V : Type} [FinComplexSpace V] {L : Submodule ℤ V}
    {B : LatticeForm L} {χ : V → ℂ} (h : IsAppellHumbert B χ) {l : V} (hl : l ∈ L) :
    χ l * χ (-l) = 1 := by
  have h0 := h.semicharacter l hl (-l) (L.neg_mem hl)
  have hE : B.riemannForm (-l) l = 0 := by simp [map_neg]
  rw [add_neg_cancel, appellHumbert_char_zero h, hE, ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one] at h0
  exact h0.symm

private lemma appellHumbert_char_eq_on_lattice {V : Type} [FinComplexSpace V] {L : Submodule ℤ V}
    {B₁ B₂ : LatticeForm L} {χ₁ χ₂ : V → ℂ}
    (h₁ : IsAppellHumbert B₁ χ₁) (h₂ : IsAppellHumbert B₂ χ₂)
    (hE : B₁.riemannForm = B₂.riemannForm)
    {d : ℕ} (b : Module.Basis (Fin d) ℤ L)
    (hb : ∀ i : Fin d, χ₁ (b i).1 = χ₂ (b i).1) :
    ∀ l ∈ L, χ₁ l = χ₂ l := by
  let S : AddSubgroup L :=
    { carrier := {x : L | χ₁ x.1 = χ₂ x.1}
      zero_mem' := by change χ₁ 0 = χ₂ 0; rw [appellHumbert_char_zero h₁, appellHumbert_char_zero h₂]
      add_mem' := fun {x y} hx hy ↦ by
        change χ₁ (x.1 + y.1) = χ₂ (x.1 + y.1)
        rw [h₁.semicharacter x.1 x.2 y.1 y.2, h₂.semicharacter x.1 x.2 y.1 y.2, hE, hx, hy]
      neg_mem' := fun {x} hx ↦ by
        change χ₁ (-x.1) = χ₂ (-x.1)
        have h1 := appellHumbert_char_mul_neg h₁ x.2
        have h2 := appellHumbert_char_mul_neg h₂ x.2
        rw [hx] at h1
        exact mul_left_cancel₀ (h₂.ne_zero x.2) (h1.trans h2.symm) }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hrep := b.sum_repr x
    rw [← hrep]
    exact S.sum_mem fun i _ ↦ S.zsmul_mem (hb i) _
  intro l hl
  have : (⟨l, hl⟩ : L) ∈ S := hS_top ▸ trivial
  exact this

private lemma riemannForm_eq_of_basis_eq {V : Type} [FinComplexSpace V] {L : Submodule ℤ V}
    [IsFullRankLattice L] {B₁ B₂ : RealComplexForm V}
    {d : ℕ} (b : Module.Basis (Fin d) ℤ L)
    (h : ∀ i j : Fin d, B₁.riemannForm (b i).1 (b j).1 = B₂.riemannForm (b i).1 (b j).1) :
    B₁.riemannForm = B₂.riemannForm := by
  have hspan_L : Submodule.span ℤ (Set.range fun i : Fin d ↦ (b i).1) = L := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (b i).2
    · intro x hx
      have hrep := b.sum_repr ⟨x, hx⟩
      have hx_eq : x = ∑ i : Fin d, (b.repr ⟨x, hx⟩ i) • (b i).1 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hrep.symm
      rw [hx_eq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hspan_R : Submodule.span ℝ (Set.range fun i : Fin d ↦ (b i).1) = ⊤ := by
    rw [eq_top_iff]
    have hL_span : Submodule.span ℝ (L : Set V) = ⊤ := IsZLattice.span_top (K := ℝ) (L := L)
    rw [← hL_span, Submodule.span_le]
    intro x hx
    have hx' : x ∈ Submodule.span ℤ (Set.range fun i : Fin d ↦ (b i).1) := hspan_L.symm ▸ hx
    refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun y z _ _ hy hz ↦ Submodule.add_mem _ hy hz)
      (fun a y _ hy ↦ by
        rw [← Int.cast_smul_eq_zsmul ℝ a y]
        exact Submodule.smul_mem _ _ hy) hx'
  ext u v
  have hu : u ∈ Submodule.span ℝ (Set.range fun i : Fin d ↦ (b i).1) := hspan_R ▸ trivial
  have hv : v ∈ Submodule.span ℝ (Set.range fun i : Fin d ↦ (b i).1) := hspan_R ▸ trivial
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy])
    (fun a x _ hx ↦ by simp [hx]) hu
  rintro _ ⟨i, rfl⟩
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy])
    (fun a x _ hx ↦ by simp [hx]) hv
  rintro _ ⟨j, rfl⟩
  exact h i j

/-- **Countability of `SymProjPar Q`:** on any uniformised complex abelian variety `Q`, there are
only countably many Picard classes of finite symmetric projective-embedding line bundles satisfying
the parallelogram law. -/
theorem countable_symProjPar {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q]
    {V : Type} [FinComplexSpace V] (v : Uniformisation Q V) :
    (SymProjPar Q).Countable := by
  classical
  have : IsFullRankLattice v.lattice := v.isFullRankLattice
  have : Module.Free ℤ v.lattice := inferInstance
  have : Module.Finite ℤ v.lattice := inferInstance
  let d : ℕ := Module.finrank ℤ v.lattice
  let b : Module.Basis (Fin d) ℤ v.lattice := Module.finBasis ℤ v.lattice
  -- For each `c ∈ SymProjPar Q`, extract Appell–Humbert data `(B, χ)` and verify `χ l ∈ {1, -1}`:
  have hex_data (c : SymProjPar Q) :
      ∃ (I : Type) (_ : Finite I) (M : LineBundle Q.left I)
        (B : LatticeForm v.lattice) (χ : V → ℂ) (θ : V → I → ℂ),
        M.picClass = c.1 ∧ M.picClass.ParallelogramLaw ∧
        HasThetaCoords v.lattice (atGeneric (O := ℂ) v.expMap) M B χ θ ∧
        IsPosRiemann B ∧
        (∀ i j : Fin d, ∃ k : ℤ, B.riemannForm (b i).1 (b j).1 = k) ∧
        (∀ i : Fin d, χ (b i).1 = 1 ∨ χ (b i).1 = -1) := by
    obtain ⟨I, hIfin, M, hMc, hMemb, hMpar, hMsym⟩ := c.2
    obtain ⟨B, χ, θ, hc, hpos⟩ := v.appell_humbert hMemb hMpar
    -- Integrality of `B.riemannForm` on `v.lattice`:
    have hint (i j : Fin d) : ∃ k : ℤ, B.riemannForm (b i).1 (b j).1 = k :=
      hc.isAppellHumbert.le_dualLattice (b i).2 (b j).1 (b j).2
    -- Symmetry `(M.pull (-𝟙 Q).left).picClass = M.picClass` forces `χ (-l) = χ l` on `v.lattice`:
    have heven : ∀ l ∈ v.lattice, χ (-l) = χ l := by
      obtain ⟨w, hw⟩ := LineBundle.picClass_eq_iff.mp hMsym
      let negL : V →L[ℂ] V := -ContinuousLinearMap.id ℂ V
      have hneg_exp (z : V) : atGeneric (O := ℂ) v.expMap (negL z) =
          atGeneric (O := ℂ) v.expMap z ≫ (-𝟙 Q).left := by
        change (v.expMap (-z)).left = (v.expMap z ≫ (-𝟙 Q)).left
        rw [AddGrpObj.comp_neg, Category.comp_id, map_neg]
      have hneg_mem (l : V) (hl : l ∈ v.lattice) : negL l ∈ v.lattice := v.lattice.neg_mem hl
      have hc_neg := hc.pull negL hneg_exp hneg_mem
      have hchars := (hc_neg.riemannForm_eq_of_isFrame hc hw v.holomorphicAt
        v.atGeneric_add_of_mem).2.1
      intro l hl
      exact hchars l hl
    have hsign (i : Fin d) : χ (b i).1 = 1 ∨ χ (b i).1 = -1 := by
      have hsq : χ (b i).1 * χ (b i).1 = 1 := by
        rw [← heven (b i).1 (b i).2]
        exact (congrArg (· * χ (-(b i).1)) (heven (b i).1 (b i).2)).trans
          (appellHumbert_char_mul_neg hc.isAppellHumbert (b i).2)
      exact mul_self_eq_one_iff.mp hsq
    exact ⟨I, hIfin, M, B, χ, θ, hMc, hMpar, hc, hpos, hint, hsign⟩
  choose I_c hIfin_c M_c B_c χ_c θ_c hMc hMpar_c hc_c hpos_c hint_c hsign_c using hex_data
  choose E_int hE_int using fun (c : SymProjPar Q) (i j : Fin d) ↦ hint_c c i j
  let inv : SymProjPar Q → (Fin d → Fin d → ℤ) × (Fin d → Bool) :=
    fun c ↦ (E_int c, fun i ↦ decide (χ_c c (b i).1 = 1))
  have hinv_inj : Function.Injective inv := by
    intro c₁ c₂ heq
    have hE_eq : E_int c₁ = E_int c₂ := congrArg Prod.fst heq
    have hs_eq : (fun i ↦ decide (χ_c c₁ (b i).1 = 1)) = (fun i ↦ decide (χ_c c₂ (b i).1 = 1)) :=
      congrArg Prod.snd heq
    have hriem : (B_c c₁).riemannForm = (B_c c₂).riemannForm :=
      riemannForm_eq_of_basis_eq b fun i j ↦ by
        rw [hE_int c₁ i j, hE_int c₂ i j, congrFun (congrFun hE_eq i) j]
    have hχ_b (i : Fin d) : χ_c c₁ (b i).1 = χ_c c₂ (b i).1 := by
      have hdec := congrFun hs_eq i
      rcases hsign_c c₁ i with h1 | h1 <;> rcases hsign_c c₂ i with h2 | h2
      · rw [h1, h2]
      · rw [h1, h2] at hdec
        norm_num at hdec
      · rw [h1, h2] at hdec
        norm_num at hdec
      · rw [h1, h2]
    have hχ_eq : ∀ l ∈ v.lattice, χ_c c₁ l = χ_c c₂ l :=
      appellHumbert_char_eq_on_lattice (hc_c c₁).isAppellHumbert (hc_c c₂).isAppellHumbert
        hriem b hχ_b
    have : Finite (I_c c₂) := hIfin_c c₂
    have : IsPosRiemann (B_c c₁) := hpos_c c₁
    have hran := thetaSpace_le_range_of_parallelogram v (hc_c c₁) (hMpar_c c₁)
    have hcls : (M_c c₂).picClass = (M_c c₁).picClass :=
      class_eq_of_complete v (hc_c c₁) hran (hc_c c₂).isLinearSystem
        (f := fun z j ↦ Complex.exp ((B_c c₁ z z - B_c c₂ z z) / 2) * θ_c c₂ z j)
        (fun z ↦ ((hc_c c₂).hasFieldCoords z).smul (Complex.exp_ne_zero _).isUnit)
        (fun j ↦ (hc_c c₂).isAppellHumbert.exp_mul_mem_thetaSpace (hc_c c₁).isAppellHumbert
          hriem.symm (fun l hl ↦ (hχ_eq l hl).symm) ((hc_c c₂).mem_thetaSpace j))
    apply Subtype.ext
    rw [← hMc c₁, ← hMc c₂, hcls]
  exact Set.countable_coe_iff.mp (Function.Injective.countable hinv_inj)

/-! ### Section 3: Galois base-change automorphisms preserve `SymProjPar` -/

section GaloisCompatibility

variable {K : IntermediateField ℚ ℂ} {R : Type} [Ring R]
  {X : Over (Spec (CommRingCat.of K))} [IsAbelianScheme X] [ModuleObj R X]
  {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] [ModuleObj R Q]
  {p : (Over.map (specMap K.val.toRingHom)).obj Q ⟶ X}

omit [IsAbelianScheme X] [IsAbelianScheme Q] in
lemma baseChangeAut_isPullback (hp : IsPullback p.left Q.hom X.hom (specMap K.val.toRingHom))
    (σ : ℂ ≃ₐ[K] ℂ) :
    IsPullback (baseChangeAut hp σ).hom Q.hom Q.hom (specMap σ.toRingHom) := by
  have hcomp : specMap σ.toRingHom ≫ specMap K.val.toRingHom = specMap K.val.toRingHom := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x ↦ σ.commutes x)
  have hpb_comp : IsPullback ((baseChangeAut hp σ).hom ≫ p.left) Q.hom X.hom
      (specMap σ.toRingHom ≫ specMap K.val.toRingHom) := by
    rw [baseChangeAut_hom_comp_p, hcomp]
    exact hp
  exact IsPullback.of_right hpb_comp (baseChangeAut_hom_comp_hom hp σ) hp

lemma baseChangeAut_comm_neg (hp : IsGroupBaseChange (R := R) (specMap K.val.toRingHom) p)
    (σ : ℂ ≃ₐ[K] ℂ) :
    (-𝟙 Q).left ≫ (baseChangeAut hp.isPullback σ).hom =
      (baseChangeAut hp.isPullback σ).hom ≫ (-𝟙 Q).left := by
  have hneg_p : (-𝟙 Q).left ≫ p.left = p.left ≫ (-𝟙 X).left := by
    have h1 : (Over.map (specMap K.val.toRingHom)).map (-𝟙 Q) ≫ p =
        -((Over.map (specMap K.val.toRingHom)).map (𝟙 Q) ≫ p) :=
      hp.linear.map_neg (𝟙 Q)
    have h2 : -(p : (Over.map (specMap K.val.toRingHom)).obj Q ⟶ X) = p ≫ (-𝟙 X) := by
      rw [AddGrpObj.comp_neg, Category.comp_id]
    have h3 : (Over.map (specMap K.val.toRingHom)).map (-𝟙 Q) ≫ p = p ≫ (-𝟙 X) := by
      rw [h1, (Over.map (specMap K.val.toRingHom)).map_id, Category.id_comp, h2]
    exact congrArg CommaMorphism.left h3
  apply hp.isPullback.hom_ext
  · rw [Category.assoc, baseChangeAut_hom_comp_p, hneg_p,
        Category.assoc, hneg_p, ← Category.assoc, baseChangeAut_hom_comp_p]
  · rw [Category.assoc, baseChangeAut_hom_comp_hom, ← Category.assoc, Over.w,
        Category.assoc, Over.w, baseChangeAut_hom_comp_hom]

lemma parallelogramLaw_pull_baseChangeAut
    (hp : IsGroupBaseChange (R := R) (specMap K.val.toRingHom) p)
    (σ : ℂ ≃ₐ[K] ℂ) {I : Type} {M : LineBundle Q.left I}
    (hpar : M.picClass.ParallelogramLaw) :
    (M.pull (baseChangeAut hp.isPullback σ).hom).picClass.ParallelogramLaw := by
  let α : Q.left ⟶ Q.left := (baseChangeAut hp.isPullback σ).hom
  have hα_p : α ≫ p.left = p.left := baseChangeAut_hom_comp_p hp.isPullback σ
  have hα_hom : α ≫ Q.hom = Q.hom ≫ specMap σ.toRingHom := baseChangeAut_hom_comp_hom hp.isPullback σ
  -- Construct `β : (Q ⊗ Q).left ⟶ (Q ⊗ Q).left` acting as `α` on both factors:
  have hpbQ : IsPullback (fst Q Q).left (snd Q Q).left Q.hom Q.hom := IsPullback.of_hasPullback ..
  have hpbX : IsPullback (fst X X).left (snd X X).left X.hom X.hom := IsPullback.of_hasPullback ..
  let β : (Q ⊗ Q).left ⟶ (Q ⊗ Q).left :=
    hpbQ.lift ((fst Q Q).left ≫ α) ((snd Q Q).left ≫ α) (by
      rw [Category.assoc, Category.assoc, hα_hom, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ specMap σ.toRingHom) hpbQ.w)
  have hβ_fst : β ≫ (fst Q Q).left = (fst Q Q).left ≫ α := hpbQ.lift_fst _ _ _
  have hβ_snd : β ≫ (snd Q Q).left = (snd Q Q).left ≫ α := hpbQ.lift_snd _ _ _
  have hβ_hom : β ≫ (Q ⊗ Q).hom = (Q ⊗ Q).hom ≫ specMap σ.toRingHom := by
    have hQ2 : (Q ⊗ Q).hom = (fst Q Q).left ≫ Q.hom := (Over.w (fst Q Q)).symm
    rw [hQ2, ← Category.assoc, hβ_fst, Category.assoc, hα_hom, ← Category.assoc]
  -- Base-change projection `p2 : (Over.map b).obj (Q ⊗ Q) ⟶ X ⊗ X`:
  let p2 : (Over.map (specMap K.val.toRingHom)).obj (Q ⊗ Q) ⟶ X ⊗ X :=
    lift ((Over.map (specMap K.val.toRingHom)).map (fst Q Q) ≫ p)
         ((Over.map (specMap K.val.toRingHom)).map (snd Q Q) ≫ p)
  have hp2_fst : p2.left ≫ (fst X X).left = (fst Q Q).left ≫ p.left :=
    congrArg CommaMorphism.left
      (lift_fst ((Over.map (specMap K.val.toRingHom)).map (fst Q Q) ≫ p)
                ((Over.map (specMap K.val.toRingHom)).map (snd Q Q) ≫ p))
  have hp2_snd : p2.left ≫ (snd X X).left = (snd Q Q).left ≫ p.left :=
    congrArg CommaMorphism.left
      (lift_snd ((Over.map (specMap K.val.toRingHom)).map (fst Q Q) ≫ p)
                ((Over.map (specMap K.val.toRingHom)).map (snd Q Q) ≫ p))
  have hβ_p2 : β ≫ p2.left = p2.left := by
    apply hpbX.hom_ext
    · rw [Category.assoc, hp2_fst, ← Category.assoc, hβ_fst, Category.assoc, hα_p]
    · rw [Category.assoc, hp2_snd, ← Category.assoc, hβ_snd, Category.assoc, hα_p]
  have hadd_p : (fst Q Q + snd Q Q).left ≫ p.left = p2.left ≫ (fst X X + snd X X).left := by
    have h1 : (Over.map (specMap K.val.toRingHom)).map (fst Q Q + snd Q Q) ≫ p =
        ((Over.map (specMap K.val.toRingHom)).map (fst Q Q) ≫ p) +
        ((Over.map (specMap K.val.toRingHom)).map (snd Q Q) ≫ p) :=
      hp.linear.map_add (fst Q Q) (snd Q Q)
    have h2 : p2 ≫ (fst X X + snd X X) =
        ((Over.map (specMap K.val.toRingHom)).map (fst Q Q) ≫ p) +
        ((Over.map (specMap K.val.toRingHom)).map (snd Q Q) ≫ p) := by
      rw [comp_add, lift_fst, lift_snd]
    exact congrArg CommaMorphism.left (h1.trans h2.symm)
  have hsub_p : (fst Q Q - snd Q Q).left ≫ p.left = p2.left ≫ (fst X X - snd X X).left := by
    have h1 : (Over.map (specMap K.val.toRingHom)).map (fst Q Q - snd Q Q) ≫ p =
        ((Over.map (specMap K.val.toRingHom)).map (fst Q Q) ≫ p) -
        ((Over.map (specMap K.val.toRingHom)).map (snd Q Q) ≫ p) :=
      hp.linear.map_sub (fst Q Q) (snd Q Q)
    have h2 : p2 ≫ (fst X X - snd X X) =
        ((Over.map (specMap K.val.toRingHom)).map (fst Q Q) ≫ p) -
        ((Over.map (specMap K.val.toRingHom)).map (snd Q Q) ≫ p) := by
      rw [AddGrpObj.comp_sub, lift_fst, lift_snd]
    exact congrArg CommaMorphism.left (h1.trans h2.symm)
  have hzero_p : (0 : Q ⊗ Q ⟶ Q).left ≫ p.left = p2.left ≫ (0 : X ⊗ X ⟶ X).left := by
    have h1 : (Over.map (specMap K.val.toRingHom)).map (0 : Q ⊗ Q ⟶ Q) ≫ p = 0 :=
      hp.linear.map_zero
    have h2 : p2 ≫ (0 : X ⊗ X ⟶ X) = 0 := AddMonObj.comp_zero p2
    exact congrArg CommaMorphism.left (h1.trans h2.symm)
  have hβ_add : β ≫ (fst Q Q + snd Q Q).left = (fst Q Q + snd Q Q).left ≫ α := by
    apply hp.isPullback.hom_ext
    · rw [Category.assoc, hadd_p, ← Category.assoc, hβ_p2, Category.assoc, hα_p, hadd_p]
    · rw [Category.assoc, Over.w, hβ_hom, Category.assoc, hα_hom, ← Category.assoc, Over.w]
  have hβ_sub : β ≫ (fst Q Q - snd Q Q).left = (fst Q Q - snd Q Q).left ≫ α := by
    apply hp.isPullback.hom_ext
    · rw [Category.assoc, hsub_p, ← Category.assoc, hβ_p2, Category.assoc, hα_p, hsub_p]
    · rw [Category.assoc, Over.w, hβ_hom, Category.assoc, hα_hom, ← Category.assoc, Over.w]
  have hβ_zero : β ≫ (0 : Q ⊗ Q ⟶ Q).left = (0 : Q ⊗ Q ⟶ Q).left ≫ α := by
    apply hp.isPullback.hom_ext
    · rw [Category.assoc, hzero_p, ← Category.assoc, hβ_p2, Category.assoc, hα_p, hzero_p]
    · rw [Category.assoc, Over.w, hβ_hom, Category.assoc, hα_hom, ← Category.assoc, Over.w]
  -- Pull back the universal parallelogram identity of `M` on `Q ⊗ Q` along `β`:
  have hpull_β (f : Q ⊗ Q ⟶ Q) (hf : β ≫ f.left = f.left ≫ α) :
      (M.picClass.atPoint f).pull β = (M.pull α).picClass.atPoint f := by
    rw [Pic.atPoint, Pic.atPoint, ← Pic.pull_comp, hf, Pic.pull_comp, Pic.pull_picClass]
  have huniv := congrArg (Pic.pull β) (hpar (fst Q Q) (snd Q Q))
  rw [map_add, map_add, map_nsmul, map_nsmul, map_add,
      hpull_β (fst Q Q + snd Q Q) hβ_add, hpull_β (fst Q Q - snd Q Q) hβ_sub,
      hpull_β (0 : Q ⊗ Q ⟶ Q) hβ_zero,
      hpull_β (fst Q Q) hβ_fst, hpull_β (snd Q Q) hβ_snd] at huniv
  intro T x y
  have hxy := congrArg (Pic.pull (lift x y).left) huniv
  have hpull_xy (f : Q ⊗ Q ⟶ Q) :
      ((M.pull α).picClass.atPoint f).pull (lift x y).left =
        (M.pull α).picClass.atPoint (lift x y ≫ f) := by
    rw [Pic.atPoint, Pic.atPoint, ← Pic.pull_comp, ← Over.comp_left]
  rw [map_add, map_add, map_nsmul, map_nsmul, map_add,
      hpull_xy (fst Q Q + snd Q Q), hpull_xy (fst Q Q - snd Q Q),
      hpull_xy (0 : Q ⊗ Q ⟶ Q),
      hpull_xy (fst Q Q), hpull_xy (snd Q Q),
      comp_add, AddGrpObj.comp_sub, AddMonObj.comp_zero, lift_fst, lift_snd] at hxy
  exact hxy

/-- Every Galois base-change automorphism `baseChangeAut hp σ` maps `SymProjPar Q` into itself. -/
lemma mem_symProjPar_pull_baseChangeAut
    (hp : IsGroupBaseChange (R := R) (specMap K.val.toRingHom) p)
    (σ : ℂ ≃ₐ[K] ℂ) {c : Pic Q.left} (hc : c ∈ SymProjPar Q) :
    c.pull (baseChangeAut hp.isPullback σ).hom ∈ SymProjPar Q := by
  obtain ⟨I, hIfin, M, hMc, hMemb, hMpar, hMsym⟩ := hc
  refine ⟨I, hIfin, M.pull (baseChangeAut hp.isPullback σ).hom, ?_, ?_, ?_, ?_⟩
  · rw [← Pic.pull_picClass, hMc]
  · exact isProjEmbedding_pull_of_isPullback (baseChangeAut_isPullback hp.isPullback σ) hMemb
  · exact parallelogramLaw_pull_baseChangeAut hp σ hMpar
  · rw [← LineBundle.pull_comp, baseChangeAut_comm_neg hp σ, LineBundle.pull_comp,
        ← Pic.pull_picClass, hMsym, Pic.pull_picClass]

/-- Any line bundle `L` on `Q` whose Picard class is a difference `c₁ - c₂` of two classes in
`SymProjPar Q` has countable `Aut(ℂ/K)`-orbit in `Pic Q.left`. -/
theorem countable_orbit_of_symProjPar_sub
    (hp : IsGroupBaseChange (R := R) (specMap K.val.toRingHom) p)
    {V : Type} [FinComplexSpace V] (v : Uniformisation Q V)
    {I : Type} {L : LineBundle Q.left I}
    {c₁ c₂ : Pic Q.left} (hc₁ : c₁ ∈ SymProjPar Q) (hc₂ : c₂ ∈ SymProjPar Q)
    (hL : L.picClass = c₁ - c₂) :
    (Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦
      (L.pull (baseChangeAut hp.isPullback σ).hom).picClass).Countable := by
  have hsub : (Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦
      (L.pull (baseChangeAut hp.isPullback σ).hom).picClass) ⊆
      (fun ab : Pic Q.left × Pic Q.left ↦ ab.1 - ab.2) '' (SymProjPar Q ×ˢ SymProjPar Q) := by
    rintro _ ⟨σ, rfl⟩
    refine ⟨(c₁.pull (baseChangeAut hp.isPullback σ).hom,
             c₂.pull (baseChangeAut hp.isPullback σ).hom),
      ⟨mem_symProjPar_pull_baseChangeAut hp σ hc₁, mem_symProjPar_pull_baseChangeAut hp σ hc₂⟩, ?_⟩
    dsimp only
    rw [← Pic.pull_picClass, hL, map_sub]
  exact (((countable_symProjPar v).prod (countable_symProjPar v)).image _).mono hsub

end GaloisCompatibility

/-! ### Section 4: Dimension 1 of `H⁰(P.cmVariety s, L_cm)` and unconditional descent -/

/-- If `L` on `P.cmVariety s` carries a cover frame `F` along `P.cmVarietyUniformisation s` with
automorphy factor `ahMultiplier` and a nonzero section `t` reading as `entireTheta vacElem`, then
`H⁰(P.cmVariety s, L)` is one-dimensional, spanned by `t`. -/
theorem h0_dim_one_of_signedVacuum
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ)
    {I : Type} {L : LineBundle (P.cmVariety s).left I}
    (F : CoverFrame (atGeneric (O := ℂ) (P.cmVarietyUniformisation s).expMap) L)
    (t : L.H0 ℂ)
    (haut : ∀ l ∈ idealLattice (P.E s) Unit, ∀ z i,
      F.value (z + realImage l) i = ahMultiplier l z * F.value z i)
    (hread : ∀ z i, LandsIn ((P.cmVarietyUniformisation s).expMap z).left (L.opens i) →
      F.value z i * t.val i (.of ℂ) ((P.cmVarietyUniformisation s).expMap z).left =
        entireTheta (stdSpace (P.E s) Unit).vacElem z) :
    ∀ u : L.H0 ℂ, ∃ c : ℂ, u = c • t := by
  classical
  let Q := P.cmVariety s
  let v := P.cmVarietyUniformisation s
  let H := fockForm (InfinitePlace (P.E s) × Unit)
  let ψ := canonicalMultiplier H (cmActionFock (P.E s) Unit (traceOneStarInt (P.E s)))
  have target : IsAppellHumbert (L := realLattice (P.E s) Unit) H ψ :=
    isAppellHumbert_realLattice (cmActionFock_traceOneStarInt (P.E s) Unit)
  have hfin1 : Module.finrank ℂ
      (RealComplexForm.thetaSpace (L := realLattice (P.E s) Unit) ψ H) = 1 := by
    have h := finrank_thetaPower (E := P.E s) 1 target
    have hψ1 : ψ ^ 1 = ψ := pow_one ψ
    have hH1 : (1 : ℕ) • H = H := one_nsmul H
    rw [hψ1, hH1, one_pow] at h
    exact h
  have hvac_mem : entireTheta (stdSpace (P.E s) Unit).vacElem ∈
      RealComplexForm.thetaSpace (L := realLattice (P.E s) Unit) ψ H :=
    (mem_thetaSpace_iff_isThetaFunction (cmActionFock_traceOneStarInt (P.E s) Unit)).2
      (stdSpace (P.E s) Unit).isThetaFunction_vacElem
  have hvac_ne : (⟨entireTheta (stdSpace (P.E s) Unit).vacElem, hvac_mem⟩ :
      RealComplexForm.thetaSpace (L := realLattice (P.E s) Unit) ψ H) ≠ 0 := fun h0 ↦
    (stdSpace (P.E s) Unit).entireTheta_vacElem_ne_zero (congrArg Subtype.val h0)
  intro u
  choose idx hidx using fun z : P.Φ s × Unit → ℂ ↦ L.exists_landsIn (v.expMap z).left
  let f (z : P.Φ s × Unit → ℂ) : ℂ :=
    F.value z (idx z) * u.val (idx z) (.of ℂ) (v.expMap z).left
  have hf_eq (z : P.Φ s × Unit → ℂ) (i : I) (hi : LandsIn (v.expMap z).left (L.opens i)) :
      f z = F.value z i * u.val i (.of ℂ) (v.expMap z).left := by
    have htr := F.transition z (idx z) i (by simpa [atGeneric_eq] using hidx z)
      (by simpa [atGeneric_eq] using hi)
    have hu := u.property.1.2 (idx z) i (.of ℂ) (v.expMap z).left (hidx z) hi
    dsimp only [f]
    rw [hu, ← mul_assoc]
    simpa only [atGeneric_eq] using congrArg (· * u.val i (.of ℂ) (v.expMap z).left) htr
  have hf_mem : f ∈ RealComplexForm.thetaSpace (L := realLattice (P.E s) Unit) ψ H := by
    refine ⟨fun z₀ ↦ ?_, fun l hl z ↦ ?_⟩
    · let i := idx z₀
      have hi : LandsIn (v.expMap z₀).left (L.opens i) := hidx z₀
      have hhol := v.holomorphicAt z₀ (u.property.1.1 i) hi
      have hanF : AnalyticAt ℂ (F.value · i) z₀ := F.analytic z₀ i (by simpa [atGeneric_eq] using hi)
      have han : AnalyticAt ℂ f z₀ :=
        (hanF.mul hhol.2).congr (hhol.1.mono fun w hw ↦ (hf_eq w i hw).symm)
      exact han.differentiableAt
    · obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp hl
      have hper : v.expMap (z + realImage γ) = v.expMap z := by
        rw [map_add, (v.eq_zero_iff (realImage γ)).mp
          ((P.lattice_cmVarietyUniformisation s).symm ▸ hl), add_zero]
      let i := idx z
      have hi : LandsIn (v.expMap z).left (L.opens i) := hidx z
      have hi' : LandsIn (v.expMap (z + realImage γ)).left (L.opens i) := hper ▸ hi
      rw [hf_eq (z + realImage γ) i hi', hf_eq z i hi, hper, haut γ hγ z i, mul_assoc]
      simp only [ahMultiplier, canonicalMultiplier_realImage (cmActionFock_traceOneStarInt (P.E s) Unit),
        H, ψ]
  -- Since `thetaSpace ψ H` has dimension 1 and `entireTheta vacElem ≠ 0`, `f = c • entireTheta vacElem`:
  let v₀ : RealComplexForm.thetaSpace (L := realLattice (P.E s) Unit) ψ H :=
    ⟨entireTheta (stdSpace (P.E s) Unit).vacElem, hvac_mem⟩
  let vf : RealComplexForm.thetaSpace (L := realLattice (P.E s) Unit) ψ H := ⟨f, hf_mem⟩
  have hspan : Submodule.span ℂ ({v₀} : Set _) = ⊤ := by
    have : FiniteDimensional ℂ
        (RealComplexForm.thetaSpace (L := realLattice (P.E s) Unit) ψ H) :=
      Module.finite_of_finrank_pos (by omega)
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hvac_ne, hfin1]
  have hv_mem : vf ∈ Submodule.span ℂ ({v₀} : Set _) := hspan ▸ trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem
  have hfc : ∀ z, f z = c * entireTheta (stdSpace (P.E s) Unit).vacElem z := fun z ↦
    congrFun (congrArg Subtype.val hc.symm) z
  refine ⟨c, ?_⟩
  apply Subtype.ext
  funext i R x
  by_cases hx : LandsIn x (L.opens i)
  · have sep := isSeparatingFamily_atGeneric_of_surjective v.surjective
    have hreg_u : (u.val i).IsRegularOn (L.opens i) := u.property.1.1 i
    have hreg_ct : ((c • t).val i).IsRegularOn (L.opens i) := (c • t).property.1.1 i
    refine sep.pointFn_ext hreg_u hreg_ct (fun z hz ↦ ?_) R x hx
    have hz' : LandsIn (v.expMap z).left (L.opens i) := by simpa [atGeneric_eq] using hz
    have hF_ne : F.value z i ≠ 0 := F.nonzero z i hz
    apply mul_left_cancel₀ hF_ne
    have h1 : F.value z i * u.val i (.of ℂ) (v.expMap z).left =
        c * (F.value z i * t.val i (.of ℂ) (v.expMap z).left) := by
      rw [← hf_eq z i hz', hfc z, hread z i hz']
    have hsmul : (c • t).val i (.of ℂ) (atGeneric (O := ℂ) v.expMap z) =
        c * t.val i (.of ℂ) (v.expMap z).left := by
      simp [H0_smul, atGeneric_eq]
    rw [hsmul, congrFun (atGeneric_eq _) z]
    linear_combination h1
  · rw [u.property.2 i R x hx, (c • t).property.2 i R x hx]

/-- **Unconditional number-field descent of the signed cubical theta line bundle on `P.cmVariety s`:**
for any number-field model `X / K` of `P.cmVariety s` (with `𝓞 (P.E s)`-group base change `p`),
produces:
* a finite extension `K' / K` inside `ℂ`,
* the signed cubical theta line bundle `L_cm` on `P.cmVariety s` (with `CubeLaw`,
  `ParallelogramLaw`, `HasPolarizedProjectivePower 2`, symmetry, and the Weil vacuum section `t`),
* a line bundle `N_{K'}` on `X_{K'}` whose complex-fibre pullback along `p' : P.cmVariety s ⟶ X_{K'}`
  has the exact same Picard class as `L_cm` (no translation needed!). -/
theorem exists_signedCubicalVacuum_numberField_descent
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {K : IntermediateField ℚ ℂ} [NumberField K] (P : Parameters k) (s : ℕ)
    (X : Over (Spec (CommRingCat.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p) :
    ∃ (I : Type) (_ : Fintype I) (L_cm : LineBundle (P.cmVariety s).left I)
      (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (hKK' : K ≤ K')
      (J : Type)
      (N : LineBundle ((Over.pullback (specMap (IntermediateField.inclusion hKK').toRingHom)).obj X).left J)
      (p' : (P.cmVariety s).left ⟶
        ((Over.pullback (specMap (IntermediateField.inclusion hKK').toRingHom)).obj X).left),
      L_cm.picClass.CubeLaw ∧
      L_cm.picClass.ParallelogramLaw ∧
      HasPolarizedProjectivePower (E := P.E s) L_cm
        (atGeneric (O := ℂ) (P.cmVarietyUniformisation s).expMap) 2 ∧
      (L_cm.pull (-𝟙 (P.cmVariety s)).left).IsIsomorphic L_cm ∧
      p' ≫ ((Over.mapPullbackAdj (specMap (IntermediateField.inclusion hKK').toRingHom)).counit.app X).left = p.left ∧
      p' ≫ ((Over.pullback (specMap (IntermediateField.inclusion hKK').toRingHom)).obj X).hom =
        (P.cmVariety s).hom ≫ specMap K'.val.toRingHom ∧
      (N.pull p').picClass = L_cm.picClass := by
  let Q := P.cmVariety s
  let v := P.cmVarietyUniformisation s
  let lat := P.lattice_cmVarietyUniformisation s
  let emb := P.isProjEmbedding_cmVarietyBundle s
  let par := P.parallelogramLaw_cmVarietyBundle s
  obtain ⟨I, hIfin, L_cm, F, t, hquot, hpow, hsym, -, ht_ne, haut, hread⟩ :=
    exists_signedThetaQuotient_on_projective_halfIdeal v lat emb par
  have hcube : L_cm.picClass.CubeLaw := hquot.cubeLaw v emb par
  have hL_sym : (L_cm.pull (-𝟙 Q).left).picClass = L_cm.picClass :=
    LineBundle.picClass_eq_iff.mpr hsym
  have hpar : L_cm.picClass.ParallelogramLaw :=
    .of_cubeLaw_of_isSymmetric hcube (Pic.isSymmetric_of_pull_neg hL_sym)
  -- Express `L_cm.picClass` as `M₁.picClass - M₂.picClass` with `M₁, M₂ ∈ SymProjPar Q`:
  obtain ⟨J_u, K_d, hJu_fin, hKd_fin, U, D, a₃, a₂, ⟨c₃⟩, ⟨c₂⟩, hL_sub⟩ := hquot
  -- Prove `D.picClass = 2 • L_cm.picClass` (so `U.picClass = 3 • L_cm.picClass`) via degree 6:
  have hD_cls : D.picClass = 2 • L_cm.picClass := by
    obtain ⟨B₀, χ₀, a₀, aux, hpos₀⟩ := v.appell_humbert emb par
    let H := fockForm (InfinitePlace (P.E s) × Unit)
    let ψ := canonicalMultiplier H (cmActionFock (P.E s) Unit (traceOneStarInt (P.E s)))
    have target : IsAppellHumbert (L := v.lattice) H ψ :=
      lat ▸ isAppellHumbert_realLattice (cmActionFock_traceOneStarInt (P.E s) Unit)
    have : IsPosRiemann H := isPosRiemann_fockForm
    obtain ⟨_, _, S₆, _, c₆, ran₆⟩ := exists_algebraic_theta_power v aux par target 6 (by decide)
    have upper : (U.pow 2).picClass = S₆.picClass :=
      class_eq_of_complete v c₆ ran₆ (c₃.pow 2).isLinearSystem (c₃.pow 2).hasFieldCoords
        (fun i ↦ by simpa only [← pow_mul, ← mul_smul, Nat.reduceMul] using (c₃.pow 2).mem_thetaSpace i)
    have lower : (D.pow 3).picClass = S₆.picClass :=
      class_eq_of_complete v c₆ ran₆ (c₂.pow 3).isLinearSystem (c₂.pow 3).hasFieldCoords
        (fun i ↦ by simpa only [← pow_mul, ← mul_smul, Nat.reduceMul] using (c₂.pow 3).mem_thetaSpace i)
    have equal := lower.trans upper.symm
    rw [LineBundle.picClass_pow, LineBundle.picClass_pow] at equal
    rw [hL_sub]
    linear_combination (norm := module) equal
  have hU_cls : U.picClass = 3 • L_cm.picClass := by
    have : U.picClass = L_cm.picClass + D.picClass := by
      rw [hL_sub]; abel
    rw [this, hD_cls]
    module
  -- Symmetrize the projective embedding `P.cmVarietyBundle s`:
  let N₀ := P.cmVarietyBundle s
  have hneg_pb : IsPullback (-𝟙 Q).left Q.hom Q.hom (𝟙 (Spec (CommRingCat.of ℂ))) := by
    have hiso : IsIso (-𝟙 Q).left := by
      refine ⟨⟨(-𝟙 Q).left, ?_, ?_⟩⟩
      · rw [← Over.comp_left, AddGrpObj.comp_neg, AddGrpObj.neg_comp, neg_neg, Category.id_comp]; rfl
      · rw [← Over.comp_left, AddGrpObj.comp_neg, AddGrpObj.neg_comp, neg_neg, Category.id_comp]; rfl
    exact IsPullback.of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
  have hN₀_neg_emb : (N₀.pull (-𝟙 Q).left).IsProjEmbedding Q.hom :=
    isProjEmbedding_pull_of_isPullback hneg_pb emb
  let N_sym := N₀.mul (N₀.pull (-𝟙 Q).left)
  have hN_sym_emb : N_sym.IsProjEmbedding Q.hom :=
    isProjEmbedding_mul_isLinearSystem emb hN₀_neg_emb.isLinearSystem
  have hN_sym_par : N_sym.picClass.ParallelogramLaw := by
    intro T x y
    have h1 := par x y
    have h2 := par (-x) (-y)
    have hpull_neg (z : T ⟶ Q) :
        (N₀.pull (-𝟙 Q).left).picClass.pull z.left = N₀.picClass.pull (-z).left := by
      rw [← Pic.pull_picClass, ← Pic.pull_comp, ← Over.comp_left,
          AddGrpObj.comp_neg, Category.comp_id]
    have hneg_add : -(x + y) = -x + -y := neg_add x y
    have hneg_sub : -(x - y) = -x - -y := by abel
    dsimp only [Pic.atPoint] at h1 h2 ⊢
    simp only [N_sym, LineBundle.picClass_mul, map_add, hpull_neg, hneg_add, hneg_sub, neg_zero]
    linear_combination (norm := module) h1 + h2
  have hN_sym_sym : (N_sym.pull (-𝟙 Q).left).picClass = N_sym.picClass := by
    have hinv : (-𝟙 Q).left ≫ (-𝟙 Q).left = 𝟙 Q.left := by
      rw [← Over.comp_left, AddGrpObj.comp_neg, AddGrpObj.neg_comp, neg_neg, Category.id_comp]; rfl
    change ((N₀.pull (-𝟙 Q).left).mul ((N₀.pull (-𝟙 Q).left).pull (-𝟙 Q).left)).picClass =
      (N₀.mul (N₀.pull (-𝟙 Q).left)).picClass
    rw [LineBundle.picClass_mul, LineBundle.picClass_mul, ← LineBundle.pull_comp, hinv,
        LineBundle.pull_id, add_comm]
  have hpar_nsmul (n : ℕ) : (n • L_cm.picClass).ParallelogramLaw := by
    intro T x y
    have h := congrArg (n • ·) (hpar x y)
    simpa only [Pic.atPoint, map_nsmul, smul_add, smul_comm n 2] using h
  have hsym_nsmul (n : ℕ) : (n • L_cm.picClass).pull (-𝟙 Q).left = n • L_cm.picClass := by
    rw [map_nsmul, Pic.pull_picClass, hL_sym]
  let M₁ := N_sym.mul U
  let M₂ := N_sym.mul D
  have hM₁_mem : M₁.picClass ∈ SymProjPar Q := by
    refine ⟨_, inferInstance, M₁, rfl, isProjEmbedding_mul_isLinearSystem hN_sym_emb c₃.isLinearSystem,
      ?_, ?_⟩
    · intro T x y
      have h1 := hN_sym_par x y
      have h2 := hU_cls ▸ hpar_nsmul 3 x y
      simp only [M₁, LineBundle.picClass_mul, Pic.atPoint, map_add] at h1 h2 ⊢
      linear_combination (norm := module) h1 + h2
    · rw [← Pic.pull_picClass, LineBundle.picClass_mul, map_add, Pic.pull_picClass, hN_sym_sym,
          hU_cls, hsym_nsmul 3]
  have hM₂_mem : M₂.picClass ∈ SymProjPar Q := by
    refine ⟨_, inferInstance, M₂, rfl, isProjEmbedding_mul_isLinearSystem hN_sym_emb c₂.isLinearSystem,
      ?_, ?_⟩
    · intro T x y
      have h1 := hN_sym_par x y
      have h2 := hD_cls ▸ hpar_nsmul 2 x y
      simp only [M₂, LineBundle.picClass_mul, Pic.atPoint, map_add] at h1 h2 ⊢
      linear_combination (norm := module) h1 + h2
    · rw [← Pic.pull_picClass, LineBundle.picClass_mul, map_add, Pic.pull_picClass, hN_sym_sym,
          hD_cls, hsym_nsmul 2]
  have hL_diff : L_cm.picClass = M₁.picClass - M₂.picClass := by
    simp only [M₁, M₂, LineBundle.picClass_mul, hL_sub]
    abel
  have h_orb : (Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦
      (L_cm.pull (baseChangeAut hp.isPullback σ).hom).picClass).Countable :=
    countable_orbit_of_symProjPar_sub hp v hM₁_mem hM₂_mem hL_diff
  have hdim1 : ∀ u : L_cm.H0 ℂ, ∃ c : ℂ, u = c • t :=
    h0_dim_one_of_signedVacuum P s F t haut hread
  -- Apply `CartierDivisorDescent.exists_lineBundle_descent_of_dim_one_countable_orbit`:
  let _ : (P.cmVariety s).left.Over (Spec (CommRingCat.of ℂ)) := ⟨(P.cmVariety s).hom⟩
  obtain ⟨K', hK'_nf, hKK', J, N, p', hp'_π, hp'_hom, hN_pic⟩ :=
    exists_lineBundle_descent_of_dim_one_countable_orbit X p hp.isPullback rfl L_cm t ht_ne hdim1 h_orb
  exact ⟨I, hIfin, L_cm, K', hK'_nf, hKK', J, N, p', hcube, hpar, hpow, hsym, hp'_π, hp'_hom, hN_pic⟩

end ERH.VacuumDescent.CubicalFibreModel
