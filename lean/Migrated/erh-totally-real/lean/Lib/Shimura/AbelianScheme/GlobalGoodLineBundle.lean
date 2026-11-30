import Lib.Shimura.AbelianScheme.GlobalGoodReduction
import Mathlib.RingTheory.Invariant.Galois

/-!
# Gluing line bundles, rigidifications, symmetries, and Galois-equivariant local models

This file builds two direct extensions on top of `Lib.Shimura.AbelianScheme.GlobalGoodReduction`:

1. **Zariski gluing of line bundles, rigidifications, and symmetries (`New.LineBundleGlueData`):**
   Given `D : OverGlueData S U` (or `AbelianGlueData S U`), local line bundles
   `L i : New.LineBundle (D.A i).left (I i)`, and compatible overlap frames `c i j` on `D.V i j`
   satisfying the triple cocycle on `U i ⊓ U j ⊓ U k`, constructs:
   * `LineBundleGlueData.glued : New.LineBundle D.glued.left (Σ i, I i)` with
     `(glued.pull (D.ι i).left).IsIsomorphic (L i)` for every `i`;
   * `LineBundleGlueData.exists_gluedRigidification`: global zero-section rigidification
     `(glued.pull (0 : 𝟙_ (Over S) ⟶ D.glued).left).IsFrame` from compatible local rigidifications;
   * `LineBundleGlueData.exists_gluedSymmetric`: global symmetry isomorphism
     `(glued.pull (-𝟙 D.glued).left).IsIsomorphic glued` from compatible local symmetry frames.

2. **Galois single-prime-per-bad-place global good reduction
   (`New.exists_global_abelianScheme_of_invariant_local_models` &
   `New.exists_global_abelianScheme_of_galois_local_models`):**
   Given a ring extension `A → B` with `[IsDedekindDomain B]` and a finite group `Γ` of `A`-algebra
   automorphisms of `B` satisfying `[Algebra.IsInvariant A B Γ]` (in particular `A = 𝓞 K`,
   `B = 𝓞 L`, `Γ = (L ≃ₐ[K] L)` for any finite Galois extension of number fields `L / K`), a
   generic open abelian scheme `A₀ / U₀` over `Spec A`, and for each bad prime `v ∉ U₀` of `Spec A`
   a **single** prime `w_v` of `Spec B` lying over `v` where `A₀ ×_{Spec A} Spec B` admits a local
   good-reduction model matching on a nonempty open, transports that local model by `Γ`-transitivity
   (`Algebra.IsInvariant.exists_smul_of_under_eq`) to **every** prime of `Spec B` above `v` and
   glues into ONE global abelian scheme `G : Over (Spec (CommRingCat.of B))` with
   `[IsAbelianScheme G]` and `[ModuleObj O G]`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme Over
open scoped Pointwise

namespace New

/-! ## Section 1: Open-immersion lifting of affine points -/

section PointLift

variable {X Y : Scheme.{0}}

/-- If `f : X ⟶ Y` is an open immersion and `t : Spec A ⟶ Y` lands in `f ''ᵁ V` (`V : X.Opens`),
then `t` factors uniquely through `f` as a point `Spec A ⟶ X` landing in `V`. -/
def liftOpenPoint {A : CommRingCat.{0}} (f : X ⟶ Y) [IsOpenImmersion f] {V : X.Opens}
    (t : Spec A ⟶ Y) (ht : LandsIn t (f ''ᵁ V)) : Spec A ⟶ X :=
  IsOpenImmersion.lift f t (by
    rintro _ ⟨x, rfl⟩
    have hx : t x ∈ f ''ᵁ V := ht (Set.mem_univ x)
    rcases hx with ⟨z, _, hz⟩
    exact ⟨z, hz⟩)

@[simp, reassoc]
lemma liftOpenPoint_comp {A : CommRingCat.{0}} (f : X ⟶ Y) [IsOpenImmersion f] {V : X.Opens}
    (t : Spec A ⟶ Y) (ht : LandsIn t (f ''ᵁ V)) :
    liftOpenPoint f t ht ≫ f = t :=
  IsOpenImmersion.lift_fac _ _ _

lemma landsIn_liftOpenPoint {A : CommRingCat.{0}} (f : X ⟶ Y) [IsOpenImmersion f] {V : X.Opens}
    (t : Spec A ⟶ Y) (ht : LandsIn t (f ''ᵁ V)) :
    LandsIn (liftOpenPoint f t ht) V := by
  intro x _
  have hx : t x ∈ f ''ᵁ V := ht (Set.mem_univ x)
  rcases hx with ⟨z, hzV, hfz⟩
  have hcomp : f (liftOpenPoint f t ht x) = f z := by
    rw [← Scheme.Hom.comp_apply, liftOpenPoint_comp]
    exact hfz.symm
  have heq : liftOpenPoint f t ht x = z := f.isOpenEmbedding.injective hcomp
  simpa [heq] using hzV

lemma liftOpenPoint_natural {A B : CommRingCat.{0}} (φ : A ⟶ B) (f : X ⟶ Y) [IsOpenImmersion f]
    {V : X.Opens} (t : Spec A ⟶ Y) (ht : LandsIn t (f ''ᵁ V)) :
    liftOpenPoint f (Spec.map φ ≫ t) (ht.comp (Spec.map φ)) =
      Spec.map φ ≫ liftOpenPoint f t ht := by
  rw [← cancel_mono f, liftOpenPoint_comp, Category.assoc, liftOpenPoint_comp]

lemma liftOpenPoint_eq_of_comp {A : CommRingCat.{0}} (f : X ⟶ Y) [IsOpenImmersion f] {V : X.Opens}
    {t : Spec A ⟶ Y} (ht : LandsIn t (f ''ᵁ V)) {s : Spec A ⟶ X} (hs : s ≫ f = t) :
    liftOpenPoint f t ht = s := by
  rw [← cancel_mono f, liftOpenPoint_comp, hs]

end PointLift

/-! ## Section 2: Zariski gluing of `New.LineBundle`, rigidifications, and symmetries -/

/-- Gluing data for `New.LineBundle` over `D : OverGlueData S U`. -/
structure LineBundleGlueData {S : Scheme.{0}} {J : Type} {U : J → S.Opens}
    (D : OverGlueData S U) where
  I : J → Type
  L : ∀ i : J, LineBundle (D.A i).left (I i)
  /-- Transition frames on overlaps `D.V i j`: an isomorphism
  `(L i)|_{V i j} ≅ (L j)|_{V i j}` given by a nowhere-vanishing section of
  `((L i).pull (D.f i j)).mul ((L j).pull (D.t i j ≫ D.f j i)).inv`. -/
  c : ∀ i j : J, I i × I j → PointFn (D.V i j)
  c_frame : ∀ i j : J,
    (((L i).pull (D.f i j)).mul ((L j).pull (D.t i j ≫ D.f j i)).inv).IsFrame (c i j)
  /-- On the diagonal `i = j`, `c i i` agrees with `(L i).transition` pulled back along `D.f i i`. -/
  c_self : ∀ (i : J) (α β : I i) (A : CommRingCat.{0}) (t : Spec A ⟶ D.V i i),
    LandsIn t (D.f i i ⁻¹ᵁ (L i).opens α) → LandsIn t (D.f i i ⁻¹ᵁ (L i).opens β) →
    c i i (α, β) A t = (L i).transition α β A (t ≫ D.f i i)
  /-- Triple cocycle on `pullback (D.f i j) (D.f i k)`:
  `c i j (α, β) * c j k (β, γ) = c i k (α, γ)`. -/
  c_cocycle : ∀ (i j k : J) (α : I i) (β : I j) (γ : I k) (A : CommRingCat.{0})
    (t : Spec A ⟶ pullback (D.f i j) (D.f i k)),
    LandsIn (t ≫ pullback.fst (D.f i j) (D.f i k) ≫ D.f i j) ((L i).opens α) →
    LandsIn (t ≫ pullback.fst (D.f i j) (D.f i k) ≫ D.t i j ≫ D.f j i) ((L j).opens β) →
    LandsIn (t ≫ pullback.snd (D.f i j) (D.f i k) ≫ D.t i k ≫ D.f k i) ((L k).opens γ) →
    c i j (α, β) A (t ≫ pullback.fst (D.f i j) (D.f i k)) *
      c j k (β, γ) A (t ≫ D.t' i j k ≫ pullback.fst (D.f j k) (D.f j i)) =
    c i k (α, γ) A (t ≫ pullback.snd (D.f i j) (D.f i k))

namespace LineBundleGlueData

variable {S : Scheme.{0}} {J : Type} {U : J → S.Opens} {D : OverGlueData S U}
  (LD : LineBundleGlueData D)

/-- The open chart `⟨i, α⟩` on `D.glued.left` is the open image of `(LD.L i).opens α` under `D.ι i`. -/
abbrev gluedOpen (p : Σ i : J, LD.I i) : D.glued.left.Opens :=
  (D.ι p.1).left ''ᵁ (LD.L p.1).opens p.2

/-- If a point `t : Spec A ⟶ D.glued.left` lands in both `gluedOpen ⟨i, α⟩` and `gluedOpen ⟨j, β⟩`,
then it lifts uniquely to `D.V i j` via `D.toSchemeGlueData.vPullbackConeIsLimit i j`. -/
def liftOverlap {A : CommRingCat.{0}} {i j : J} {α : LD.I i} {β : LD.I j}
    (t : Spec A ⟶ D.glued.left)
    (hi : LandsIn t (LD.gluedOpen ⟨i, α⟩)) (hj : LandsIn t (LD.gluedOpen ⟨j, β⟩)) :
    Spec A ⟶ D.V i j :=
  let li : Spec A ⟶ (D.A i).left := liftOpenPoint (D.ι i).left t hi
  let lj : Spec A ⟶ (D.A j).left := liftOpenPoint (D.ι j).left t hj
  (D.toSchemeGlueData.vPullbackConeIsLimit i j).lift
    (PullbackCone.mk li lj
      (by
        change li ≫ (D.ι i).left = lj ≫ (D.ι j).left
        rw [liftOpenPoint_comp, liftOpenPoint_comp]))

@[simp, reassoc]
lemma liftOverlap_f {A : CommRingCat.{0}} {i j : J} {α : LD.I i} {β : LD.I j}
    (t : Spec A ⟶ D.glued.left)
    (hi : LandsIn t (LD.gluedOpen ⟨i, α⟩)) (hj : LandsIn t (LD.gluedOpen ⟨j, β⟩)) :
    LD.liftOverlap t hi hj ≫ D.f i j = liftOpenPoint (D.ι i).left t hi :=
  (D.toSchemeGlueData.vPullbackConeIsLimit i j).fac _ WalkingCospan.left

@[simp, reassoc]
lemma liftOverlap_t_f {A : CommRingCat.{0}} {i j : J} {α : LD.I i} {β : LD.I j}
    (t : Spec A ⟶ D.glued.left)
    (hi : LandsIn t (LD.gluedOpen ⟨i, α⟩)) (hj : LandsIn t (LD.gluedOpen ⟨j, β⟩)) :
    LD.liftOverlap t hi hj ≫ D.t i j ≫ D.f j i = liftOpenPoint (D.ι j).left t hj :=
  (D.toSchemeGlueData.vPullbackConeIsLimit i j).fac _ WalkingCospan.right

lemma liftOverlap_comp_vIncl {A : CommRingCat.{0}} {i j : J} {α : LD.I i} {β : LD.I j}
    (t : Spec A ⟶ D.glued.left)
    (hi : LandsIn t (LD.gluedOpen ⟨i, α⟩)) (hj : LandsIn t (LD.gluedOpen ⟨j, β⟩)) :
    LD.liftOverlap t hi hj ≫ D.f i j ≫ (D.ι i).left = t := by
  rw [← Category.assoc, LD.liftOverlap_f, liftOpenPoint_comp]

lemma liftOverlap_natural {A B : CommRingCat.{0}} (φ : A ⟶ B) {i j : J} {α : LD.I i} {β : LD.I j}
    (t : Spec A ⟶ D.glued.left)
    (hi : LandsIn t (LD.gluedOpen ⟨i, α⟩)) (hj : LandsIn t (LD.gluedOpen ⟨j, β⟩)) :
    LD.liftOverlap (Spec.map φ ≫ t) (hi.comp (Spec.map φ)) (hj.comp (Spec.map φ)) =
      Spec.map φ ≫ LD.liftOverlap t hi hj := by
  rw [← cancel_mono (D.f i j), ← cancel_mono (D.ι i).left]
  simp only [Category.assoc, LD.liftOverlap_comp_vIncl]

lemma landsIn_liftOverlap_left {A : CommRingCat.{0}} {i j : J} {α : LD.I i} {β : LD.I j}
    (t : Spec A ⟶ D.glued.left)
    (hi : LandsIn t (LD.gluedOpen ⟨i, α⟩)) (hj : LandsIn t (LD.gluedOpen ⟨j, β⟩)) :
    LandsIn (LD.liftOverlap t hi hj) (D.f i j ⁻¹ᵁ (LD.L i).opens α) := by
  rw [landsIn_preimage, LD.liftOverlap_f]
  exact landsIn_liftOpenPoint (D.ι i).left t hi

lemma landsIn_liftOverlap_right {A : CommRingCat.{0}} {i j : J} {α : LD.I i} {β : LD.I j}
    (t : Spec A ⟶ D.glued.left)
    (hi : LandsIn t (LD.gluedOpen ⟨i, α⟩)) (hj : LandsIn t (LD.gluedOpen ⟨j, β⟩)) :
    LandsIn (LD.liftOverlap t hi hj) ((D.t i j ≫ D.f j i) ⁻¹ᵁ (LD.L j).opens β) := by
  rw [landsIn_preimage, ← Category.assoc, Category.assoc (LD.liftOverlap t hi hj), LD.liftOverlap_t_f]
  exact landsIn_liftOpenPoint (D.ι j).left t hj

/-- Transition function between glued charts `⟨i, α⟩` and `⟨j, β⟩`. -/
def gluedTransition (p q : Σ i : J, LD.I i) : PointFn D.glued.left :=
  fun A t ↦
    open scoped Classical in
    if h : LandsIn t (LD.gluedOpen p ⊓ LD.gluedOpen q) then
      LD.c p.1 q.1 (p.2, q.2) A (LD.liftOverlap t (landsIn_inf.mp h).1 (landsIn_inf.mp h).2)
    else 0

/-- **Zariski Gluing of Line Bundles:** the glued line bundle on `D.glued.left`. -/
def glued : LineBundle D.glued.left (Σ i : J, LD.I i) where
  opens := LD.gluedOpen
  transition := LD.gluedTransition
  cover := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨(i : J), y, rfl⟩ := D.toSchemeGlueData.ι_jointly_surjective x
    have hy : y ∈ ⨆ α : LD.I i, (LD.L i).opens α := (LD.L i).cover ▸ Set.mem_univ y
    obtain ⟨α, hα⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, α⟩, ⟨y, hα, rfl⟩⟩
  regular p q A B φ t ht := by
    have ht' : LandsIn (Spec.map φ ≫ t) (LD.gluedOpen p ⊓ LD.gluedOpen q) := ht.comp (Spec.map φ)
    simp only [gluedTransition, dite_eq_left, ht, ht']
    rw [LD.liftOverlap_natural φ t (landsIn_inf.mp ht).1 (landsIn_inf.mp ht).2]
    have hreg := (LD.c_frame p.1 q.1).1.1 (p.2, q.2)
    refine hreg φ (LD.liftOverlap t (landsIn_inf.mp ht).1 (landsIn_inf.mp ht).2) ?_
    exact landsIn_inf.mpr ⟨LD.landsIn_liftOverlap_left t _ _, LD.landsIn_liftOverlap_right t _ _⟩
  transition_self p A t ht := by
    have ht' : LandsIn t (LD.gluedOpen p ⊓ LD.gluedOpen p) := landsIn_inf.mpr ⟨ht, ht⟩
    simp only [gluedTransition, dite_eq_left, ht']
    rw [LD.c_self p.1 p.2 p.2 A _ (LD.landsIn_liftOverlap_left t ht ht)
        (LD.landsIn_liftOverlap_left t ht ht), LD.liftOverlap_f]
    exact (LD.L p.1).transition_self p.2 A _ (landsIn_liftOpenPoint (D.ι p.1).left t ht)
  transition_trans p q r A t hp hq hr := by
    have hpq : LandsIn t (LD.gluedOpen p ⊓ LD.gluedOpen q) := landsIn_inf.mpr ⟨hp, hq⟩
    have hqr : LandsIn t (LD.gluedOpen q ⊓ LD.gluedOpen r) := landsIn_inf.mpr ⟨hq, hr⟩
    have hpr : LandsIn t (LD.gluedOpen p ⊓ LD.gluedOpen r) := landsIn_inf.mpr ⟨hp, hr⟩
    simp only [gluedTransition, dite_eq_left, hpq, hqr, hpr]
    let t_triple : Spec A ⟶ pullback (D.f p.1 q.1) (D.f p.1 r.1) :=
      pullback.lift (LD.liftOverlap t hp hq) (LD.liftOverlap t hp hr)
        (by rw [LD.liftOverlap_f, LD.liftOverlap_f])
    have h1 : t_triple ≫ pullback.fst (D.f p.1 q.1) (D.f p.1 r.1) = LD.liftOverlap t hp hq :=
      pullback.lift_fst _ _ _
    have h2 : t_triple ≫ pullback.snd (D.f p.1 q.1) (D.f p.1 r.1) = LD.liftOverlap t hp hr :=
      pullback.lift_snd _ _ _
    have h3 : t_triple ≫ D.t' p.1 q.1 r.1 ≫ pullback.fst (D.f q.1 r.1) (D.f q.1 p.1) =
        LD.liftOverlap t hq hr := by
      rw [← cancel_mono (D.f q.1 r.1), ← cancel_mono (D.ι q.1).left]
      simp only [Category.assoc, OverGlueData.t'_fst_fst_assoc, LD.liftOverlap_comp_vIncl]
      rw [← Category.assoc t_triple, h1]
      change LD.liftOverlap t hp hq ≫ (D.t p.1 q.1 ≫ D.f q.1 p.1) ≫ (D.ι q.1).left = t
      rw [← Category.assoc, LD.liftOverlap_t_f, liftOpenPoint_comp]
    have hp_in : LandsIn (t_triple ≫ pullback.fst (D.f p.1 q.1) (D.f p.1 r.1) ≫ D.f p.1 q.1)
        ((LD.L p.1).opens p.2) := by
      rw [← Category.assoc, h1, LD.liftOverlap_f]
      exact landsIn_liftOpenPoint (D.ι p.1).left t hp
    have hq_in : LandsIn (t_triple ≫ pullback.fst (D.f p.1 q.1) (D.f p.1 r.1) ≫ D.t p.1 q.1 ≫ D.f q.1 p.1)
        ((LD.L q.1).opens q.2) := by
      rw [← Category.assoc, h1, LD.liftOverlap_t_f]
      exact landsIn_liftOpenPoint (D.ι q.1).left t hq
    have hr_in : LandsIn (t_triple ≫ pullback.snd (D.f p.1 q.1) (D.f p.1 r.1) ≫ D.t p.1 r.1 ≫ D.f r.1 p.1)
        ((LD.L r.1).opens r.2) := by
      rw [← Category.assoc, h2, LD.liftOverlap_t_f]
      exact landsIn_liftOpenPoint (D.ι r.1).left t hr
    have hcoc := LD.c_cocycle p.1 q.1 r.1 p.2 q.2 r.2 A t_triple hp_in hq_in hr_in
    rwa [h1, h2, h3] at hcoc

/-- Pulling `LD.glued` back along `D.ι i` recovers `LD.L i` up to isomorphism. -/
theorem pull_ι_isIsomorphic (i : J) :
    (LD.glued.pull (D.ι i).left).IsIsomorphic (LD.L i) := by
  refine ⟨fun ⟨p, β⟩ A t ↦ LD.glued.transition p ⟨i, β⟩ A (t ≫ (D.ι i).left), ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro ⟨p, β⟩ A B φ t ht
    have ht1 : LandsIn (t ≫ (D.ι i).left) (LD.gluedOpen p) := (landsIn_inf.mp ht).1
    have ht2 : LandsIn (t ≫ (D.ι i).left) (LD.gluedOpen ⟨i, β⟩) := by
      intro x _
      exact ⟨t x, (landsIn_inf.mp ht).2 (Set.mem_univ x), rfl⟩
    have hreg := LD.glued.regular p ⟨i, β⟩ φ (t ≫ (D.ι i).left) (landsIn_inf.mpr ⟨ht1, ht2⟩)
    simpa [Category.assoc] using hreg
  · intro ⟨p, β⟩ ⟨q, γ⟩ A t ht₁ ht₂
    have hp : LandsIn (t ≫ (D.ι i).left) (LD.gluedOpen p) := (landsIn_inf.mp ht₁).1
    have hβ : LandsIn (t ≫ (D.ι i).left) (LD.gluedOpen ⟨i, β⟩) := by
      intro x _; exact ⟨t x, (landsIn_inf.mp ht₁).2 (Set.mem_univ x), rfl⟩
    have hq : LandsIn (t ≫ (D.ι i).left) (LD.gluedOpen q) := (landsIn_inf.mp ht₂).1
    have hγ : LandsIn (t ≫ (D.ι i).left) (LD.gluedOpen ⟨i, γ⟩) := by
      intro x _; exact ⟨t x, (landsIn_inf.mp ht₂).2 (Set.mem_univ x), rfl⟩
    have h1 := LD.glued.transition_trans p q ⟨i, γ⟩ A (t ≫ (D.ι i).left) hp hq hγ
    have h2 := LD.glued.transition_trans p ⟨i, β⟩ ⟨i, γ⟩ A (t ≫ (D.ι i).left) hp hβ hγ
    have hβγ : LD.glued.transition ⟨i, β⟩ ⟨i, γ⟩ A (t ≫ (D.ι i).left) = (LD.L i).transition β γ A t := by
      have hinf : LandsIn (t ≫ (D.ι i).left) (LD.gluedOpen ⟨i, β⟩ ⊓ LD.gluedOpen ⟨i, γ⟩) :=
        landsIn_inf.mpr ⟨hβ, hγ⟩
      change LD.gluedTransition ⟨i, β⟩ ⟨i, γ⟩ A (t ≫ (D.ι i).left) = _
      simp only [gluedTransition, dite_eq_left, hinf]
      have hright : LandsIn (LD.liftOverlap (t ≫ (D.ι i).left) hβ hγ) (D.f i i ⁻¹ᵁ (LD.L i).opens γ) := by
        have hr := LD.landsIn_liftOverlap_right (t ≫ (D.ι i).left) hβ hγ
        rw [D.t_id i, Category.id_comp] at hr
        exact hr
      rw [LD.c_self i β γ A _ (LD.landsIn_liftOverlap_left _ hβ hγ) hright]
      have hl : LD.liftOverlap (t ≫ (D.ι i).left) hβ hγ ≫ D.f i i = t := by
        rw [LD.liftOverlap_f]
        exact liftOpenPoint_eq_of_comp (D.ι i).left hβ rfl
      rw [hl]
    have hγβ : (LD.L i).transition γ β A t * (LD.L i).transition β γ A t = 1 := by
      rw [(LD.L i).transition_trans γ β γ A t (landsIn_inf.mp ht₂).2 (landsIn_inf.mp ht₁).2
          (landsIn_inf.mp ht₂).2, (LD.L i).transition_self γ A t (landsIn_inf.mp ht₂).2]
    change LD.glued.transition p ⟨i, β⟩ A (t ≫ (D.ι i).left) =
      (LD.glued.transition p q A (t ≫ (D.ι i).left) * (LD.L i).transition γ β A t) *
        LD.glued.transition q ⟨i, γ⟩ A (t ≫ (D.ι i).left)
    calc LD.glued.transition p ⟨i, β⟩ A (t ≫ (D.ι i).left)
        = LD.glued.transition p ⟨i, β⟩ A (t ≫ (D.ι i).left) * 1 := (mul_one _).symm
      _ = LD.glued.transition p ⟨i, β⟩ A (t ≫ (D.ι i).left) *
            ((LD.L i).transition β γ A t * (LD.L i).transition γ β A t) := by
          rw [mul_comm ((LD.L i).transition β γ A t), hγβ]
      _ = (LD.glued.transition p ⟨i, β⟩ A (t ≫ (D.ι i).left) *
            LD.glued.transition ⟨i, β⟩ ⟨i, γ⟩ A (t ≫ (D.ι i).left)) *
            (LD.L i).transition γ β A t := by rw [hβγ, mul_assoc]
      _ = LD.glued.transition p ⟨i, γ⟩ A (t ≫ (D.ι i).left) * (LD.L i).transition γ β A t := by
          rw [h2]
      _ = (LD.glued.transition p q A (t ≫ (D.ι i).left) *
            LD.glued.transition q ⟨i, γ⟩ A (t ≫ (D.ι i).left)) * (LD.L i).transition γ β A t := by
          rw [← h1]
      _ = (LD.glued.transition p q A (t ≫ (D.ι i).left) * (LD.L i).transition γ β A t) *
            LD.glued.transition q ⟨i, γ⟩ A (t ≫ (D.ι i).left) := by ring
  · intro ⟨p, β⟩ A t ht
    have hp : LandsIn (t ≫ (D.ι i).left) (LD.gluedOpen p) := (landsIn_inf.mp ht).1
    have hβ : LandsIn (t ≫ (D.ι i).left) (LD.gluedOpen ⟨i, β⟩) := by
      intro x _; exact ⟨t x, (landsIn_inf.mp ht).2 (Set.mem_univ x), rfl⟩
    have hinf : LandsIn (t ≫ (D.ι i).left) (LD.gluedOpen p ⊓ LD.gluedOpen ⟨i, β⟩) :=
      landsIn_inf.mpr ⟨hp, hβ⟩
    change IsUnit (LD.gluedTransition p ⟨i, β⟩ A (t ≫ (D.ι i).left))
    simp only [gluedTransition, dite_eq_left, hinf]
    exact (LD.c_frame p.1 i).2 (p.2, β) A _
      (landsIn_inf.mpr ⟨LD.landsIn_liftOverlap_left _ hp hβ, LD.landsIn_liftOverlap_right _ hp hβ⟩)

/-- **Gluing a zero-section rigidification** on an `AbelianGlueData`: if each `LD.L i` has a
rigidification `r i` along the zero section of `D.A i` compatible with `LD.c i j`, they glue to a
global rigidification of `LD.glued` along the zero section of `D.glued`. -/
theorem exists_gluedRigidification {D : AbelianGlueData S U} (LD : LineBundleGlueData D.toOverGlueData)
    (r : ∀ i : J, LD.I i → PointFn (U i : Scheme.{0}))
    (hr : ∀ i : J, ((LD.L i).pull (0 : 𝟙_ (Over (U i : Scheme.{0})) ⟶ D.A i).left).IsFrame (r i))
    (hr_compat : ∀ (i j : J) (α : LD.I i) (β : LD.I j) (A : CommRingCat.{0})
      (t : Spec A ⟶ ((U i ⊓ U j : S.Opens) : Scheme.{0})),
      LandsIn (t ≫ S.homOfLE inf_le_left ≫ (0 : 𝟙_ _ ⟶ D.A i).left) ((LD.L i).opens α) →
      LandsIn (t ≫ S.homOfLE inf_le_right ≫ (0 : 𝟙_ _ ⟶ D.A j).left) ((LD.L j).opens β) →
      r i α A (t ≫ S.homOfLE inf_le_left) =
        LD.c i j (α, β) A (pullback.lift (t ≫ S.homOfLE inf_le_left ≫ (0 : 𝟙_ _ ⟶ D.A i).left) t
          (by
            rw [Category.assoc, Category.assoc]
            have hz : (0 : 𝟙_ (Over (U i : Scheme.{0})) ⟶ D.A i).left ≫ (D.A i).hom = 𝟙 _ :=
              (0 : 𝟙_ (Over (U i : Scheme.{0})) ⟶ D.A i).w
            rw [hz]
            exact Category.comp_id (t ≫ S.homOfLE inf_le_left))) *
        r j β A (t ≫ S.homOfLE inf_le_right)) :
    ∃ rg : (Σ i : J, LD.I i) → PointFn S,
      (LD.glued.pull (0 : 𝟙_ (Over S) ⟶ D.glued).left).IsFrame rg := by
  classical
  let zeroG : S ⟶ D.glued.left := (0 : 𝟙_ (Over S) ⟶ D.glued).left
  have hzero_comp (i : J) : (0 : 𝟙_ (Over (U i : Scheme.{0})) ⟶ D.A i).left ≫ (D.ι i).left =
      (U i).ι ≫ zeroG := by
    have h0 := (D.isGroupBaseChange i).pullSection_comp (0 : 𝟙_ (Over S) ⟶ D.glued)
    simpa [map_zero, zeroG] using h0
  let rg : (Σ i : J, LD.I i) → PointFn S := fun p A t ↦
    if ht : LandsIn t (zeroG ⁻¹ᵁ LD.gluedOpen p) then
      have htU : LandsIn t ((U p.1).ι ''ᵁ ⊤) := by
        intro x _
        have hx : zeroG (t x) ∈ LD.gluedOpen p := ht (Set.mem_univ x)
        rcases hx with ⟨y, _, hy⟩
        have hS : (U p.1).ι ((D.A p.1).hom y) = t x := by
          have hw1 : D.glued.hom (zeroG (t x)) = t x := by
            rw [← Scheme.Hom.comp_apply]
            have hw : zeroG ≫ D.glued.hom = 𝟙 S := (0 : 𝟙_ (Over S) ⟶ D.glued).w
            rw [hw]; rfl
          have hw2 : D.glued.hom ((D.ι p.1).left y) = (U p.1).ι ((D.A p.1).hom y) := by
            rw [← Scheme.Hom.comp_apply, (D.ι p.1).w]; rfl
          exact hw2.symm.trans ((congrArg D.glued.hom hy).trans hw1)
        exact ⟨(D.A p.1).hom y, Set.mem_univ _, hS⟩
      r p.1 p.2 A (liftOpenPoint (U p.1).ι t htU)
    else 0
  have h_lift_zero {A : CommRingCat.{0}} (p : Σ i : J, LD.I i) (t : Spec A ⟶ S)
      (ht : LandsIn t (zeroG ⁻¹ᵁ LD.gluedOpen p)) (htU : LandsIn t ((U p.1).ι ''ᵁ ⊤)) :
      liftOpenPoint (U p.1).ι t htU ≫ (0 : 𝟙_ _ ⟶ D.A p.1).left =
        liftOpenPoint (D.ι p.1).left (t ≫ zeroG) (landsIn_preimage.mp ht) := by
    rw [← cancel_mono (D.ι p.1).left, Category.assoc, hzero_comp, ← Category.assoc,
        liftOpenPoint_comp, liftOpenPoint_comp]
  have h_lands_loc {A : CommRingCat.{0}} (p : Σ i : J, LD.I i) (t : Spec A ⟶ S)
      (ht : LandsIn t (zeroG ⁻¹ᵁ LD.gluedOpen p)) (htU : LandsIn t ((U p.1).ι ''ᵁ ⊤)) :
      LandsIn (liftOpenPoint (U p.1).ι t htU)
        ((0 : 𝟙_ _ ⟶ D.A p.1).left ⁻¹ᵁ (LD.L p.1).opens p.2) := by
    rw [landsIn_preimage, h_lift_zero p t ht htU]
    exact landsIn_liftOpenPoint (D.ι p.1).left (t ≫ zeroG) (landsIn_preimage.mp ht)
  refine ⟨rg, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro p A B φ t ht
    change LandsIn t (zeroG ⁻¹ᵁ LD.gluedOpen p) at ht
    have ht' : LandsIn (Spec.map φ ≫ t) (zeroG ⁻¹ᵁ LD.gluedOpen p) := ht.comp (Spec.map φ)
    dsimp only [rg]
    rw [dite_eq_left ht', dite_eq_left ht, liftOpenPoint_natural]
    exact (hr p.1).1.1 p.2 φ _ (h_lands_loc p t ht _)
  · intro p q A t hp hq
    change LandsIn t (zeroG ⁻¹ᵁ LD.gluedOpen p) at hp
    change LandsIn t (zeroG ⁻¹ᵁ LD.gluedOpen q) at hq
    dsimp only [rg]
    rw [dite_eq_left hp, dite_eq_left hq]
    have hpq : LandsIn (t ≫ zeroG) (LD.gluedOpen p ⊓ LD.gluedOpen q) := landsIn_inf.mpr ⟨hp, hq⟩
    change r p.1 p.2 A _ = LD.gluedTransition p q A (t ≫ zeroG) * r q.1 q.2 A _
    dsimp only [gluedTransition]
    rw [dite_eq_left hpq]
    have ht_in_U (r' : Σ i : J, LD.I i) (hr' : LandsIn t (zeroG ⁻¹ᵁ LD.gluedOpen r')) :
        ∀ x : Spec A, t x ∈ U r'.1 := by
      intro x
      have hx : zeroG (t x) ∈ LD.gluedOpen r' := hr' (Set.mem_univ x)
      rcases hx with ⟨y, _, hy⟩
      have hw1 : D.glued.hom (zeroG (t x)) = t x := by
        rw [← Scheme.Hom.comp_apply, (0 : 𝟙_ (Over S) ⟶ D.glued).w]; rfl
      have hw2 : D.glued.hom ((D.ι r'.1).left y) = (U r'.1).ι ((D.A r'.1).hom y) := by
        rw [← Scheme.Hom.comp_apply, (D.ι r'.1).w]; rfl
      have heq : (U r'.1).ι ((D.A r'.1).hom y) = t x :=
        hw2.symm.trans ((congrArg D.glued.hom hy).trans hw1)
      rw [← heq]
      exact ((D.A r'.1).hom y).2
    have ht_inter : Set.range t ⊆ Set.range (U p.1 ⊓ U q.1).ι := by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨t x, ⟨ht_in_U p hp x, ht_in_U q hq x⟩⟩, rfl⟩
    let t_ij : Spec A ⟶ ((U p.1 ⊓ U q.1 : S.Opens) : Scheme.{0}) :=
      IsOpenImmersion.lift (U p.1 ⊓ U q.1).ι t ht_inter
    have ht_ij_comp : t_ij ≫ (U p.1 ⊓ U q.1).ι = t := IsOpenImmersion.lift_fac _ _ _
    have h_l_eq {k : J} (hk : U p.1 ⊓ U q.1 ≤ U k) (htU : LandsIn t ((U k).ι ''ᵁ ⊤)) :
        liftOpenPoint (U k).ι t htU = t_ij ≫ S.homOfLE hk := by
      rw [← cancel_mono (U k).ι, liftOpenPoint_comp, Category.assoc, Scheme.homOfLE_ι, ht_ij_comp]
    have htU_p : LandsIn t ((U p.1).ι ''ᵁ ⊤) := fun x _ ↦ ⟨⟨t x, ht_in_U p hp x⟩, Set.mem_univ _, rfl⟩
    have htU_q : LandsIn t ((U q.1).ι ''ᵁ ⊤) := fun x _ ↦ ⟨⟨t x, ht_in_U q hq x⟩, Set.mem_univ _, rfl⟩
    have hcompat := hr_compat p.1 q.1 p.2 q.2 A t_ij
      (by rw [← Category.assoc, ← h_l_eq inf_le_left htU_p]; exact h_lands_loc p t hp htU_p)
      (by rw [← Category.assoc, ← h_l_eq inf_le_right htU_q]; exact h_lands_loc q t hq htU_q)
    have hV_eq : pullback.lift (t_ij ≫ S.homOfLE inf_le_left ≫ (0 : 𝟙_ _ ⟶ D.A p.1).left) t_ij
        (by
          rw [Category.assoc, Category.assoc]
          have hz : (0 : 𝟙_ (Over (U p.1 : Scheme.{0})) ⟶ D.A p.1).left ≫ (D.A p.1).hom = 𝟙 _ :=
            (0 : 𝟙_ (Over (U p.1 : Scheme.{0})) ⟶ D.A p.1).w
          rw [hz, ← Category.assoc]
          exact Category.comp_id (t_ij ≫ S.homOfLE inf_le_left)) =
        LD.liftOverlap (t ≫ zeroG) (landsIn_preimage.mp hp) (landsIn_preimage.mp hq) := by
      rw [← cancel_mono (D.f p.1 q.1), ← cancel_mono (D.ι p.1).left]
      rw [Category.assoc, Category.assoc (LD.liftOverlap _ _ _), LD.liftOverlap_comp_vIncl]
      change (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ (D.ι p.1).left = t ≫ zeroG
      rw [pullback.lift_fst, Category.assoc, Category.assoc, hzero_comp, ← Category.assoc,
          ← Category.assoc, Category.assoc t_ij, Scheme.homOfLE_ι, ht_ij_comp]
    rw [hV_eq] at hcompat
    exact (congrArg (r p.1 p.2 A) (h_l_eq inf_le_left _)).trans
      (hcompat.trans (congrArg (fun z ↦ _ * r q.1 q.2 A z) (h_l_eq inf_le_right _).symm))
  · intro p A t hp
    change LandsIn t (zeroG ⁻¹ᵁ LD.gluedOpen p) at hp
    dsimp only [rg]
    rw [dite_eq_left hp]
    exact (hr p.1).2 p.2 A _ (h_lands_loc p t hp _)

/-- **Gluing a symmetry isomorphism `[-1]^* L ≅ L`** on an `AbelianGlueData` using Zariski sheaf
gluing (`New.PointFn.exists_ofSection_glue (𝟙 D.glued.left)`): if each `LD.L i` has a symmetry
frame `sym i` compatible with `LD.c i j` on overlaps, they glue to a global symmetry isomorphism
`(LD.glued.pull (-𝟙 D.glued).left).IsIsomorphic LD.glued`. -/
theorem exists_gluedSymmetric {D : AbelianGlueData S U} (LD : LineBundleGlueData D.toOverGlueData)
    (sym : ∀ i : J, LD.I i × LD.I i → PointFn (D.A i).left)
    (hsym : ∀ i : J, (((LD.L i).pull (-𝟙 (D.A i)).left).mul (LD.L i).inv).IsFrame (sym i))
    (hsym_compat : ∀ (i j : J) (α : LD.I i) (β : LD.I j) (γ : LD.I i) (δ : LD.I j)
      (A : CommRingCat.{0}) (t : Spec A ⟶ D.V i j),
      LandsIn (t ≫ D.f i j ≫ (-𝟙 (D.A i)).left) ((LD.L i).opens α) →
      LandsIn (t ≫ D.t i j ≫ D.f j i ≫ (-𝟙 (D.A j)).left) ((LD.L j).opens β) →
      LandsIn (t ≫ D.f i j) ((LD.L i).opens γ) →
      LandsIn (t ≫ D.t i j ≫ D.f j i) ((LD.L j).opens δ) →
      sym i (α, γ) A (t ≫ D.f i j) * LD.c i j (γ, δ) A t =
        LD.c i j (α, β) A (t ≫ (-𝟙 (overRestrict (D.A i) inf_le_left)).left) *
          sym j (β, δ) A (t ≫ D.t i j ≫ D.f j i)) :
    (LD.glued.pull (-𝟙 D.glued).left).IsIsomorphic LD.glued := by
  classical
  let negG : D.glued.left ⟶ D.glued.left := (-𝟙 D.glued).left
  have hneg_comp (i : J) : (-𝟙 (D.A i)).left ≫ (D.ι i).left = (D.ι i).left ≫ negG := by
    have h1 := (D.isGroupBaseChange i).smul_id_comp (-1 : ℤ)
    simpa [negG] using h1
  have hcover_same : TopologicalSpace.IsOpenCover (fun x : Σ i : J, LD.I i × LD.I i ↦
      (negG ⁻¹ᵁ LD.gluedOpen ⟨x.1, x.2.1⟩) ⊓ LD.gluedOpen ⟨x.1, x.2.2⟩) := by
    rw [TopologicalSpace.IsOpenCover, eq_top_iff]
    intro x _
    obtain ⟨(i : J), y, rfl⟩ := D.toSchemeGlueData.ι_jointly_surjective x
    let y' : (D.A i).left := y
    have hy2 : y' ∈ ⨆ β : LD.I i, (LD.L i).opens β := (LD.L i).cover ▸ Set.mem_univ y'
    obtain ⟨β, hβ⟩ := TopologicalSpace.Opens.mem_iSup.mp hy2
    have hy1 : (-𝟙 (D.A i)).left y' ∈ ⨆ α : LD.I i, (LD.L i).opens α := (LD.L i).cover ▸ Set.mem_univ _
    obtain ⟨α, hα⟩ := TopologicalSpace.Opens.mem_iSup.mp hy1
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, (α, β)⟩, ?_, ⟨y', hβ, rfl⟩⟩
    change negG ((D.ι i).left y') ∈ LD.gluedOpen ⟨i, α⟩
    have heq : negG ((D.ι i).left y') = (D.ι i).left ((-𝟙 (D.A i)).left y') := by
      rw [← Scheme.Hom.comp_apply, ← hneg_comp i, Scheme.Hom.comp_apply]
    rw [heq]
    exact ⟨(-𝟙 (D.A i)).left y', hα, rfl⟩
  let V (p q : Σ i : J, LD.I i) : D.glued.left.Opens :=
    (negG ⁻¹ᵁ LD.gluedOpen p) ⊓ LD.gluedOpen q
  let locVal (p q : Σ i : J, LD.I i) (x : Σ i : J, LD.I i × LD.I i) : PointFn D.glued.left :=
    fun A t ↦
      if h : LandsIn t (V p q ⊓ ((negG ⁻¹ᵁ LD.gluedOpen ⟨x.1, x.2.1⟩) ⊓ LD.gluedOpen ⟨x.1, x.2.2⟩)) then
        let ht_x2 : LandsIn t (LD.gluedOpen ⟨x.1, x.2.2⟩) := (landsIn_inf.mp (landsIn_inf.mp h).2).2
        LD.glued.transition p ⟨x.1, x.2.1⟩ A (t ≫ negG) *
          sym x.1 x.2 A (liftOpenPoint (D.ι x.1).left t ht_x2) *
          LD.glued.transition ⟨x.1, x.2.2⟩ q A t
      else 0
  have hloc_reg (p q : Σ i : J, LD.I i) (x : Σ i : J, LD.I i × LD.I i) :
      (locVal p q x).IsRegularOn (𝟙 D.glued.left ⁻¹ᵁ V p q ⊓
        ((negG ⁻¹ᵁ LD.gluedOpen ⟨x.1, x.2.1⟩) ⊓ LD.gluedOpen ⟨x.1, x.2.2⟩)) := by
    intro A B φ t ht
    have ht0 : LandsIn t (V p q ⊓ ((negG ⁻¹ᵁ LD.gluedOpen ⟨x.1, x.2.1⟩) ⊓
        LD.gluedOpen ⟨x.1, x.2.2⟩)) :=
      landsIn_inf.mpr ⟨(landsIn_inf.mp ht).1, (landsIn_inf.mp ht).2⟩
    have ht' : LandsIn (Spec.map φ ≫ t) (V p q ⊓ ((negG ⁻¹ᵁ LD.gluedOpen ⟨x.1, x.2.1⟩) ⊓
        LD.gluedOpen ⟨x.1, x.2.2⟩)) := ht0.comp (Spec.map φ)
    dsimp only [locVal]
    rw [dite_eq_left_of_eq_true (eq_true ht'), dite_eq_left_of_eq_true (eq_true ht0)]
    simp only [map_mul]
    have h1 := LD.glued.regular p ⟨x.1, x.2.1⟩ φ (t ≫ negG)
      (landsIn_inf.mpr ⟨(landsIn_inf.mp (landsIn_inf.mp ht0).1).1,
        (landsIn_inf.mp (landsIn_inf.mp ht0).2).1⟩)
    have h3 := LD.glued.regular ⟨x.1, x.2.2⟩ q φ t
      (landsIn_inf.mpr ⟨(landsIn_inf.mp (landsIn_inf.mp ht0).2).2,
        (landsIn_inf.mp (landsIn_inf.mp ht0).1).2⟩)
    have h_sym_in : LandsIn (liftOpenPoint (D.ι x.1).left t (landsIn_inf.mp (landsIn_inf.mp ht0).2).2)
        (((-𝟙 (D.A x.1)).left ⁻¹ᵁ (LD.L x.1).opens x.2.1) ⊓ (LD.L x.1).opens x.2.2) := by
      refine landsIn_inf.mpr ⟨?_, landsIn_liftOpenPoint _ _ _⟩
      rw [landsIn_preimage]
      have hx1 : LandsIn (t ≫ negG) (LD.gluedOpen ⟨x.1, x.2.1⟩) :=
        landsIn_preimage.mp (landsIn_inf.mp (landsIn_inf.mp ht0).2).1
      have hl : liftOpenPoint (D.ι x.1).left t (landsIn_inf.mp (landsIn_inf.mp ht0).2).2 ≫
          (-𝟙 (D.A x.1)).left =
          liftOpenPoint (D.ι x.1).left (t ≫ negG) hx1 := by
        rw [← cancel_mono (D.ι x.1).left, Category.assoc, hneg_comp, ← Category.assoc,
            liftOpenPoint_comp, liftOpenPoint_comp]
      rw [hl]
      exact landsIn_liftOpenPoint _ _ _
    have h2 := (hsym x.1).1.1 x.2 φ _ h_sym_in
    rw [liftOpenPoint_natural φ (D.ι x.1).left t (landsIn_inf.mp (landsIn_inf.mp ht0).2).2, h2]
    simp only [Category.assoc, ← h1, ← h3]
  have hloc_agree (p q : Σ i : J, LD.I i) (x y : Σ i : J, LD.I i × LD.I i)
      (A : CommRingCat.{0}) (t : Spec A ⟶ D.glued.left)
      (htV : LandsIn t (V p q))
      (hx : LandsIn t ((negG ⁻¹ᵁ LD.gluedOpen ⟨x.1, x.2.1⟩) ⊓ LD.gluedOpen ⟨x.1, x.2.2⟩))
      (hy : LandsIn t ((negG ⁻¹ᵁ LD.gluedOpen ⟨y.1, y.2.1⟩) ⊓ LD.gluedOpen ⟨y.1, y.2.2⟩)) :
      locVal p q x A t = locVal p q y A t := by
    have htx : LandsIn t (V p q ⊓ ((negG ⁻¹ᵁ LD.gluedOpen ⟨x.1, x.2.1⟩) ⊓ LD.gluedOpen ⟨x.1, x.2.2⟩)) :=
      landsIn_inf.mpr ⟨htV, hx⟩
    have hty : LandsIn t (V p q ⊓ ((negG ⁻¹ᵁ LD.gluedOpen ⟨y.1, y.2.1⟩) ⊓ LD.gluedOpen ⟨y.1, y.2.2⟩)) :=
      landsIn_inf.mpr ⟨htV, hy⟩
    simp only [locVal, dite_eq_left, htx, hty]
    have hx1 : LandsIn (t ≫ negG) (LD.gluedOpen ⟨x.1, x.2.1⟩) := (landsIn_inf.mp hx).1
    have hx2 : LandsIn t (LD.gluedOpen ⟨x.1, x.2.2⟩) := (landsIn_inf.mp hx).2
    have hy1 : LandsIn (t ≫ negG) (LD.gluedOpen ⟨y.1, y.2.1⟩) := (landsIn_inf.mp hy).1
    have hy2 : LandsIn t (LD.gluedOpen ⟨y.1, y.2.2⟩) := (landsIn_inf.mp hy).2
    have hp : LandsIn (t ≫ negG) (LD.gluedOpen p) := (landsIn_inf.mp htV).1
    have hq : LandsIn t (LD.gluedOpen q) := (landsIn_inf.mp htV).2
    let t_xy : Spec A ⟶ D.V x.1 y.1 := LD.liftOverlap t hx2 hy2
    have ht_xy_f : t_xy ≫ D.f x.1 y.1 = liftOpenPoint (D.ι x.1).left t hx2 := LD.liftOverlap_f t hx2 hy2
    have ht_xy_tf : t_xy ≫ D.t x.1 y.1 ≫ D.f y.1 x.1 = liftOpenPoint (D.ι y.1).left t hy2 :=
      LD.liftOverlap_t_f t hx2 hy2
    have ht_xy_neg : t_xy ≫ (-𝟙 (overRestrict (D.A x.1) inf_le_left)).left =
        LD.liftOverlap (t ≫ negG) hx1 hy1 := by
      rw [← cancel_mono (D.f x.1 y.1), ← cancel_mono (D.ι x.1).left]
      have h_neg_res : (-𝟙 (overRestrict (D.A x.1) (inf_le_left : U x.1 ⊓ U y.1 ≤ U x.1))).left ≫
          D.f x.1 y.1 = D.f x.1 y.1 ≫ (-𝟙 (D.A x.1)).left := by
        have hc := New.Variety.isGroupBaseChange_counit (O := ℤ) (A := D.A x.1)
          (S.homOfLE (inf_le_left : U x.1 ⊓ U y.1 ≤ U x.1))
        have hcomp : -hc.pointEquiv (𝟙 (overRestrict (D.A x.1) (inf_le_left : U x.1 ⊓ U y.1 ≤ U x.1))) =
            hc.pointEquiv (𝟙 (overRestrict (D.A x.1) (inf_le_left : U x.1 ⊓ U y.1 ≤ U x.1))) ≫
              (-𝟙 (D.A x.1)) := by
          rw [AddGrpObj.comp_neg, Category.comp_id]
        have hneg := congrArg CommaMorphism.left
          ((hc.pointEquiv.map_neg (𝟙 (overRestrict (D.A x.1) (inf_le_left : U x.1 ⊓ U y.1 ≤ U x.1)))).trans hcomp)
        simpa [OverGlueData.f, IsGroupBaseChange.pointEquiv_apply, Over.mapPullbackAdj] using hneg
      simp only [Category.assoc, reassoc_of% h_neg_res, hneg_comp, LD.liftOverlap_comp_vIncl]
      rw [← Category.assoc t_xy, ht_xy_f, ← Category.assoc, liftOpenPoint_comp]
    have h_c2 : LD.glued.transition ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩ A t = LD.c x.1 y.1 (x.2.2, y.2.2) A t_xy := by
      have hinf : LandsIn t (LD.gluedOpen ⟨x.1, x.2.2⟩ ⊓ LD.gluedOpen ⟨y.1, y.2.2⟩) :=
        landsIn_inf.mpr ⟨hx2, hy2⟩
      change LD.gluedTransition ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩ A t = _
      dsimp only [gluedTransition]
      rw [dite_eq_left_of_eq_true (eq_true hinf)]
    have h_c1 : LD.glued.transition ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ A (t ≫ negG) =
        LD.c x.1 y.1 (x.2.1, y.2.1) A (t_xy ≫ (-𝟙 (overRestrict (D.A x.1) inf_le_left)).left) := by
      have hinf : LandsIn (t ≫ negG) (LD.gluedOpen ⟨x.1, x.2.1⟩ ⊓ LD.gluedOpen ⟨y.1, y.2.1⟩) :=
        landsIn_inf.mpr ⟨hx1, hy1⟩
      change LD.gluedTransition ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ A (t ≫ negG) = _
      dsimp only [gluedTransition]
      rw [dite_eq_left_of_eq_true (eq_true hinf), ht_xy_neg]
    have hcompat := hsym_compat x.1 y.1 x.2.1 y.2.1 x.2.2 y.2.2 A t_xy
      (by
        rw [← Category.assoc, ht_xy_f]
        have hl : liftOpenPoint (D.ι x.1).left t hx2 ≫ (-𝟙 (D.A x.1)).left =
            liftOpenPoint (D.ι x.1).left (t ≫ negG) hx1 := by
          rw [← cancel_mono (D.ι x.1).left, Category.assoc, hneg_comp, ← Category.assoc,
              liftOpenPoint_comp, liftOpenPoint_comp]
        rw [hl]; exact landsIn_liftOpenPoint _ _ hx1)
      (by
        rw [← Category.assoc t_xy, ← Category.assoc (t_xy ≫ D.t x.1 y.1),
            Category.assoc t_xy, ht_xy_tf]
        have hl : liftOpenPoint (D.ι y.1).left t hy2 ≫ (-𝟙 (D.A y.1)).left =
            liftOpenPoint (D.ι y.1).left (t ≫ negG) hy1 := by
          rw [← cancel_mono (D.ι y.1).left, Category.assoc, hneg_comp, ← Category.assoc,
              liftOpenPoint_comp, liftOpenPoint_comp]
        rw [hl]; exact landsIn_liftOpenPoint _ _ hy1)
      (by rw [ht_xy_f]; exact landsIn_liftOpenPoint _ _ hx2)
      (by rw [ht_xy_tf]; exact landsIn_liftOpenPoint _ _ hy2)
    rw [ht_xy_f, ht_xy_tf, ← h_c2, ← h_c1] at hcompat
    have htr1 := LD.glued.transition_trans p ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ A (t ≫ negG) hp hx1 hy1
    have htr2 := LD.glued.transition_trans ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩ q A t hx2 hy2 hq
    calc LD.glued.transition p ⟨x.1, x.2.1⟩ A (t ≫ negG) *
          sym x.1 x.2 A (liftOpenPoint (D.ι x.1).left t hx2) *
          LD.glued.transition ⟨x.1, x.2.2⟩ q A t
        = LD.glued.transition p ⟨x.1, x.2.1⟩ A (t ≫ negG) *
          (sym x.1 x.2 A (liftOpenPoint (D.ι x.1).left t hx2) *
            LD.glued.transition ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩ A t) *
          LD.glued.transition ⟨y.1, y.2.2⟩ q A t := by rw [← htr2]; ring
      _ = (LD.glued.transition p ⟨x.1, x.2.1⟩ A (t ≫ negG) *
            LD.glued.transition ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ A (t ≫ negG)) *
          sym y.1 y.2 A (liftOpenPoint (D.ι y.1).left t hy2) *
          LD.glued.transition ⟨y.1, y.2.2⟩ q A t := by rw [hcompat]; ring
      _ = LD.glued.transition p ⟨y.1, y.2.1⟩ A (t ≫ negG) *
          sym y.1 y.2 A (liftOpenPoint (D.ι y.1).left t hy2) *
          LD.glued.transition ⟨y.1, y.2.2⟩ q A t := by rw [htr1]
  have hex_sec (p q : Σ i : J, LD.I i) :
      ∃ s : Γ(D.glued.left, V p q),
        ∀ (x : Σ i : J, LD.I i × LD.I i) (A : CommRingCat.{0}) (t : Spec A ⟶ D.glued.left),
          LandsIn t (V p q) →
          LandsIn t ((negG ⁻¹ᵁ LD.gluedOpen ⟨x.1, x.2.1⟩) ⊓ LD.gluedOpen ⟨x.1, x.2.2⟩) →
          PointFn.ofSection s A t = locVal p q x A t := by
    have hglue := PointFn.exists_ofSection_glue (U := V p q) (𝟙 D.glued.left) hcover_same
      (locVal p q) (hloc_reg p q) (by
        intro a b A t s hts ht ha hb
        simp only [Category.comp_id] at hts ht
        subst hts
        exact hloc_agree p q a b A t ht ha hb)
    simpa only [Category.comp_id] using hglue
  choose sec hsec using hex_sec
  refine ⟨fun pq ↦ PointFn.ofSection (sec pq.1 pq.2), ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro ⟨p, q⟩
    exact PointFn.isRegularOn_ofSection (sec p q)
  · intro ⟨p, q⟩ ⟨p', q'⟩ A t ht₁ ht₂
    have hregL : (PointFn.ofSection (sec p q)).IsRegularOn (V p q ⊓ V p' q') :=
      (PointFn.isRegularOn_ofSection (sec p q)).mono inf_le_left
    have hregR : (((LD.glued.pull negG).mul LD.glued.inv).transition (p, q) (p', q') *
        PointFn.ofSection (sec p' q')).IsRegularOn (V p q ⊓ V p' q') := by
      have h1 := ((LD.glued.pull negG).mul LD.glued.inv).regular (p, q) (p', q')
      have h2 : (PointFn.ofSection (sec p' q')).IsRegularOn (V p q ⊓ V p' q') :=
        (PointFn.isRegularOn_ofSection (sec p' q')).mono inf_le_right
      exact (h1.mul h2).mono (le_inf le_rfl le_rfl)
    refine hregL.ext_of_dominant_of_isOpenCover (𝟙 D.glued.left) hregR hcover_same
      (fun x B s hs hx ↦ ?_) A t (landsIn_inf.mpr ⟨ht₁, ht₂⟩)
    simp only [Category.comp_id] at hs ⊢
    obtain ⟨hs1, hs2⟩ := landsIn_inf.mp hs
    rw [hsec p q x B s hs1 hx]
    change locVal p q x B s =
      (LD.glued.transition p p' B (s ≫ negG) * LD.glued.transition q' q B s) *
        PointFn.ofSection (sec p' q') B s
    rw [hsec p' q' x B s hs2 hx]
    have htx1 : LandsIn s (V p q ⊓ ((negG ⁻¹ᵁ LD.gluedOpen ⟨x.1, x.2.1⟩) ⊓ LD.gluedOpen ⟨x.1, x.2.2⟩)) :=
      landsIn_inf.mpr ⟨hs1, hx⟩
    have htx2 : LandsIn s (V p' q' ⊓ ((negG ⁻¹ᵁ LD.gluedOpen ⟨x.1, x.2.1⟩) ⊓ LD.gluedOpen ⟨x.1, x.2.2⟩)) :=
      landsIn_inf.mpr ⟨hs2, hx⟩
    simp only [locVal, dite_eq_left, htx1, htx2]
    have htr1 := LD.glued.transition_trans p p' ⟨x.1, x.2.1⟩ B (s ≫ negG)
      (landsIn_inf.mp hs1).1 (landsIn_inf.mp hs2).1 (landsIn_inf.mp hx).1
    have htr2 := LD.glued.transition_trans ⟨x.1, x.2.2⟩ q' q B s
      (landsIn_inf.mp hx).2 (landsIn_inf.mp hs2).2 (landsIn_inf.mp hs1).2
    rw [← htr1, ← htr2]
    ring
  · intro ⟨p, q⟩ A t ht
    have htV : LandsIn t (V p q) := ht
    change IsUnit (PointFn.ofSection (sec p q) A t)
    rw [← PointFn.landsIn_basicOpen htV (sec p q)]
    refine htV.mono (le_of_cover hcover_same fun x B s hx hs ↦ ?_)
    rw [PointFn.landsIn_basicOpen hs (sec p q), hsec p q x B s hs hx]
    have htx : LandsIn s (V p q ⊓ ((negG ⁻¹ᵁ LD.gluedOpen ⟨x.1, x.2.1⟩) ⊓ LD.gluedOpen ⟨x.1, x.2.2⟩)) :=
      landsIn_inf.mpr ⟨hs, hx⟩
    dsimp only [locVal]
    rw [dite_eq_left_of_eq_true (eq_true htx)]
    refine ((LD.glued.isUnit_transition (landsIn_inf.mp hs).1 (landsIn_inf.mp hx).1).mul ?_).mul
      (LD.glued.isUnit_transition (landsIn_inf.mp hx).2 (landsIn_inf.mp hs).2)
    have h_sym_in : LandsIn (liftOpenPoint (D.ι x.1).left s (landsIn_inf.mp hx).2)
        (((-𝟙 (D.A x.1)).left ⁻¹ᵁ (LD.L x.1).opens x.2.1) ⊓ (LD.L x.1).opens x.2.2) := by
      refine landsIn_inf.mpr ⟨?_, landsIn_liftOpenPoint _ _ _⟩
      rw [landsIn_preimage]
      have hx1 : LandsIn (s ≫ negG) (LD.gluedOpen ⟨x.1, x.2.1⟩) :=
        landsIn_preimage.mp (landsIn_inf.mp hx).1
      have hl : liftOpenPoint (D.ι x.1).left s (landsIn_inf.mp hx).2 ≫ (-𝟙 (D.A x.1)).left =
          liftOpenPoint (D.ι x.1).left (s ≫ negG) hx1 := by
        rw [← cancel_mono (D.ι x.1).left, Category.assoc, hneg_comp, ← Category.assoc,
            liftOpenPoint_comp, liftOpenPoint_comp]
      rw [hl]
      exact landsIn_liftOpenPoint _ _ _
    exact (hsym x.1).2 x.2 B _ h_sym_in

end LineBundleGlueData

/-! ## Section 3: Galois single-prime-per-bad-place global good reduction -/

section GaloisGlobalGoodReduction

/-- Pullback of an `IsAbelianScheme` along any base morphism `b : S₁ ⟶ S₂` is an `IsAbelianScheme`. -/
@[instance_reducible]
def isAbelianScheme_pullback {S₁ S₂ : Scheme.{0}} (b : S₁ ⟶ S₂) (A : Over S₂)
    [IsAbelianScheme A] : IsAbelianScheme ((Over.pullback b).obj A) where
  toAddObj := pullbackAddObj b
  toSmooth := inferInstance
  toIsProper := inferInstance
  nsmul_surjective m hm := by
    let A₁ := (Over.pullback b).obj A
    have hc := New.Variety.isGroupBaseChange_counit (O := ℤ) (A := A) b
    have h_nsmul : pullback.fst A.hom b ≫ (m • 𝟙 A).left =
        (m • 𝟙 A₁).left ≫ pullback.fst A.hom b := (hc.nsmul_id_comp m).symm
    have hsurj : Surjective (m • 𝟙 A).left := IsAbelianScheme.nsmul_surjective m hm
    have hbot : IsPullback (pullback.fst A.hom b) (pullback.snd A.hom b) A.hom b :=
      IsPullback.of_hasPullback A.hom b
    have houter : IsPullback (pullback.fst A.hom b) ((m • 𝟙 A₁).left ≫ pullback.snd A.hom b)
        ((m • 𝟙 A).left ≫ A.hom) b := by
      have hw1 : (m • 𝟙 A₁).left ≫ pullback.snd A.hom b = pullback.snd A.hom b := (m • 𝟙 A₁).w
      have hw2 : (m • 𝟙 A).left ≫ A.hom = A.hom := (m • 𝟙 A).w
      rw [hw1, hw2]
      exact hbot
    have hpb : IsPullback (pullback.fst A.hom b) (m • 𝟙 A₁).left
        (m • 𝟙 A).left (pullback.fst A.hom b) :=
      IsPullback.of_bot houter h_nsmul hbot
    exact MorphismProperty.of_isPullback hpb hsurj

/-- Helper: `Over.pullback b` preserves `IsLinear` for any base morphism `b`. -/
private lemma pullback_map_isLinear' {S₁ S₂ : Scheme.{0}} {O : Type} [Ring O] (b : S₁ ⟶ S₂)
    {A B : Over S₂} [AddObj A] [AddObj B] [ModuleObj O A] [ModuleObj O B]
    (f : A ⟶ B) [IsLinear (R := O) f] :
    IsLinear (R := O) ((Over.pullback b).map f) := by
  have hA := New.Variety.isGroupBaseChange_counit (O := O) (A := A) b
  have hB := New.Variety.isGroupBaseChange_counit (O := O) (A := B) b
  let counitA : (Over.map b).obj ((Over.pullback b).obj A) ⟶ A := (Over.mapPullbackAdj b).counit.app A
  let counitB : (Over.map b).obj ((Over.pullback b).obj B) ⟶ B := (Over.mapPullbackAdj b).counit.app B
  have h_pt {T : Over S₁} (x : T ⟶ (Over.pullback b).obj A) :
      hB.pointEquiv (x ≫ (Over.pullback b).map f) = hA.pointEquiv x ≫ f := by
    change (Over.map b).map (x ≫ (Over.pullback b).map f) ≫ counitB =
      ((Over.map b).map x ≫ counitA) ≫ f
    rw [Functor.map_comp, Category.assoc]
    have hnat : (Over.map b).map ((Over.pullback b).map f) ≫ counitB = counitA ≫ f :=
      (Over.mapPullbackAdj b).counit.naturality f
    rw [hnat, Category.assoc]
  have h_add : IsAdditive ((Over.pullback b).map f) := by
    apply isAdditive_of_universal
    apply hB.pointEquiv.injective
    rw [hB.pointEquiv.map_add, h_pt, h_pt, h_pt, hA.pointEquiv.map_add, add_comp]
  refine { toIsAddMonHom := h_add, smul_id_comp := fun c ↦ ?_ }
  apply hB.pointEquiv.injective
  rw [hB.pointEquiv.map_smul, h_pt, ← Category.id_comp ((Over.pullback b).map f), h_pt,
      hA.pointEquiv.map_smul, IsLinear.smul_comp]

/-- Canonical pullback-compatibility isomorphism `b₁^* (b₂^* A) ≅ c^* A` when `b₁ ≫ b₂ = c`. -/
private def pullbackCompIso {S₁ S₂ S₃ : Scheme.{0}} {O : Type} [Ring O]
    (b₁ : S₁ ⟶ S₂) (b₂ : S₂ ⟶ S₃) (c : S₁ ⟶ S₃) (h : b₁ ≫ b₂ = c)
    (A : Over S₃) [AddObj A] [ModuleObj O A] :
    (Over.pullback b₁).obj ((Over.pullback b₂).obj A) ≅ (Over.pullback c).obj A where
  hom := Over.homMk
    (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
      (by
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        change (pullback.fst (pullback.snd A.hom b₂) b₁ ≫ pullback.snd A.hom b₂) ≫ b₂ = _
        rw [pullback.condition, Category.assoc, h]
        rfl))
    (by simp)
  inv := Over.homMk
    (pullback.lift
      (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ b₁)
        (by rw [Category.assoc, h, pullback.condition]))
      (pullback.snd _ _) (by simp))
    (by simp)
  hom_inv_id := by
    ext1
    apply pullback.hom_ext
    · apply pullback.hom_ext <;> simp [pullback.condition]
    · simp
  inv_hom_id := by
    ext1
    apply pullback.hom_ext <;> simp

private lemma pullbackCompIso_isLinear {S₁ S₂ S₃ : Scheme.{0}} {O : Type} [Ring O]
    (b₁ : S₁ ⟶ S₂) (b₂ : S₂ ⟶ S₃) (c : S₁ ⟶ S₃) (h : b₁ ≫ b₂ = c)
    (A : Over S₃) [AddObj A] [ModuleObj O A] :
    IsLinear (R := O) (pullbackCompIso (O := O) b₁ b₂ c h A).hom := by
  have h1 := New.Variety.isGroupBaseChange_counit (O := O) (A := A) c
  have h2 := New.Variety.isGroupBaseChange_counit (O := O) (A := A) b₂
  have h3 := New.Variety.isGroupBaseChange_counit (O := O) (A := (Over.pullback b₂).obj A) b₁
  let i_eq (T : Over S₁) : (Over.map c).obj T ⟶ (Over.map b₂).obj ((Over.map b₁).obj T) :=
    Over.homMk (𝟙 T.left) (by simp [Over.map, h])
  have h_pt (T : Over S₁) (x : T ⟶ (Over.pullback b₁).obj ((Over.pullback b₂).obj A)) :
      h1.pointEquiv (x ≫ (pullbackCompIso (O := O) b₁ b₂ c h A).hom) =
        i_eq T ≫ h2.pointEquiv (h3.pointEquiv x) := by
    ext1
    simp [i_eq, IsGroupBaseChange.pointEquiv_apply, pullbackCompIso, Over.mapPullbackAdj]
  have h_add : IsAdditive (pullbackCompIso (O := O) b₁ b₂ c h A).hom := by
    apply isAdditive_of_universal
    apply h1.pointEquiv.injective
    rw [h1.pointEquiv.map_add, h_pt, h_pt, h_pt, h3.pointEquiv.map_add, h2.pointEquiv.map_add,
        comp_add]
  refine { toIsAddMonHom := h_add, smul_id_comp := fun r ↦ ?_ }
  apply h1.pointEquiv.injective
  rw [h1.pointEquiv.map_smul, h_pt, ← Category.id_comp (pullbackCompIso (O := O) b₁ b₂ c h A).hom,
      h_pt, h3.pointEquiv.map_smul, h2.pointEquiv.map_smul, ModuleObj.comp_smul]

private lemma isLinear_comp {S : Scheme.{0}} {O : Type} [Ring O] {A B C : Over S}
    [AddObj A] [AddObj B] [AddObj C] [ModuleObj O A] [ModuleObj O B] [ModuleObj O C]
    (f : A ⟶ B) (g : B ⟶ C) [IsLinear (R := O) f] [IsLinear (R := O) g] :
    IsLinear (R := O) (f ≫ g) where
  zero_hom := by rw [← Category.assoc, IsAddMonHom.zero_hom, IsAddMonHom.zero_hom]
  add_hom := by
    rw [← Category.assoc, IsAddMonHom.add_hom, Category.assoc, IsAddMonHom.add_hom,
        ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
  smul_id_comp c := by rw [← Category.assoc, IsLinear.smul_id_comp, IsLinear.smul_comp]

private lemma isLinear_iso_inv {S : Scheme.{0}} {O : Type} [Ring O] {A B : Over S}
    [AddObj A] [AddObj B] [ModuleObj O A] [ModuleObj O B]
    (e : A ≅ B) [IsLinear (R := O) e.hom] :
    IsLinear (R := O) e.inv := by
  have hadd : IsAdditive e.inv := inferInstance
  refine { toIsAddMonHom := hadd, smul_id_comp := fun c ↦ ?_ }
  rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      IsLinear.smul_comp, Iso.inv_hom_id]

/-- **Galois Single-Prime-Per-Bad-Place Global Good Reduction:**
Let `R_base → R_ext` be a ring extension with `[IsDedekindDomain R_ext]` and a finite group `Γ` of
`R_base`-algebra automorphisms of `R_ext` satisfying `[Algebra.IsInvariant R_base R_ext Γ]`
(e.g. `R_base = 𝓞 K`, `R_ext = 𝓞 L`, `Γ = (L ≃ₐ[K] L)` for any finite Galois extension of number
fields `L / K`). Let `π : Spec R_ext ⟶ Spec R_base` be the induced morphism, `U₀ ⊆ Spec R_base` an
open with an abelian scheme `A₀ / U₀` (`[IsAbelianScheme A₀]`, `[ModuleObj O A₀]`), and
`A₀_ext / (π ⁻¹ᵁ U₀)` its base change to `Spec R_ext`.

Suppose that for every bad prime `v ∉ U₀` of `Spec R_base` that has a prime above it in `Spec R_ext`,
there exists **at least ONE** prime `w₀` of `Spec R_ext` lying over `v` at which `A₀_ext` admits a
local good-reduction model `(U_w, A_w, W_w, ψ_w)` matching `A₀_ext` on a nonempty open `W_w`.

Then by `Γ`-transitivity (`Algebra.IsInvariant.exists_smul_of_under_eq`), there exists **ONE global
abelian scheme** `G : Over (Spec (CommRingCat.of R_ext))` with `[IsAbelianScheme G]` and
`[ModuleObj O G]` together with an `O`-linear group-scheme isomorphism
`(Over.pullback (π ⁻¹ᵁ U₀).ι).obj G ≅ A₀_ext`! -/
theorem exists_global_abelianScheme_of_invariant_local_models
    {R_base R_ext : Type} [CommRing R_base] [CommRing R_ext] [Algebra R_base R_ext]
    [IsDedekindDomain R_ext]
    (Γ : Type*) [Group Γ] [Finite Γ] [MulSemiringAction Γ R_ext]
    [SMulCommClass Γ R_base R_ext] [Algebra.IsInvariant R_base R_ext Γ]
    {O : Type} [Ring O]
    (U₀ : (Spec (CommRingCat.of R_base)).Opens)
    (A₀ : Over (U₀ : Scheme.{0})) [IsAbelianScheme A₀] [ModuleObj O A₀]
    (h_one_prime : ∀ v : {x : Spec (CommRingCat.of R_base) // x ∉ U₀},
      (∃ w : Spec (CommRingCat.of R_ext), (specMap (algebraMap R_base R_ext)) w = v.1) →
      ∃ (w₀ : Spec (CommRingCat.of R_ext)) (_ : (specMap (algebraMap R_base R_ext)) w₀ = v.1)
        (U_w : (Spec (CommRingCat.of R_ext)).Opens) (_ : w₀ ∈ U_w)
        (A_w : Over (U_w : Scheme.{0})) (_ : IsAbelianScheme A_w) (_ : ModuleObj O A_w)
        (W_w : (Spec (CommRingCat.of R_ext)).Opens)
        (_ : (W_w : Set (Spec (CommRingCat.of R_ext))).Nonempty)
        (hW_U : W_w ≤ U_w)
        (hW_0 : W_w ≤ (specMap (algebraMap R_base R_ext)) ⁻¹ᵁ U₀),
        let π_U₀ : (((specMap (algebraMap R_base R_ext)) ⁻¹ᵁ U₀ : (Spec (CommRingCat.of R_ext)).Opens) : Scheme.{0}) ⟶
            (U₀ : Scheme.{0}) :=
          IsOpenImmersion.lift U₀.ι (((specMap (algebraMap R_base R_ext)) ⁻¹ᵁ U₀).ι ≫
            specMap (algebraMap R_base R_ext)) (by rintro _ ⟨x, rfl⟩; exact ⟨⟨_, x.2⟩, rfl⟩)
        ∃ (ψ : overRestrict A_w hW_U ≅ overRestrict ((Over.pullback π_U₀).obj A₀) hW_0),
          IsLinear (R := O) ψ.hom) :
    let π := specMap (algebraMap R_base R_ext)
    let U₀_ext := π ⁻¹ᵁ U₀
    let π_U₀ : (U₀_ext : Scheme.{0}) ⟶ (U₀ : Scheme.{0}) :=
      IsOpenImmersion.lift U₀.ι (U₀_ext.ι ≫ π) (by rintro _ ⟨x, rfl⟩; exact ⟨⟨_, x.2⟩, rfl⟩)
    ∃ (G : Over (Spec (CommRingCat.of R_ext))) (_ : IsAbelianScheme G) (_ : ModuleObj O G),
      ∃ (e₀ : (Over.pullback U₀_ext.ι).obj G ≅ (Over.pullback π_U₀).obj A₀),
        IsLinear (R := O) e₀.hom := by
  classical
  let S_base : Scheme.{0} := Spec (CommRingCat.of R_base)
  let S_ext : Scheme.{0} := Spec (CommRingCat.of R_ext)
  let π : S_ext ⟶ S_base := specMap (algebraMap R_base R_ext)
  let U₀_ext : S_ext.Opens := π ⁻¹ᵁ U₀
  let π_U₀ : (U₀_ext : Scheme.{0}) ⟶ (U₀ : Scheme.{0}) :=
    IsOpenImmersion.lift U₀.ι (U₀_ext.ι ≫ π) (by rintro _ ⟨x, rfl⟩; exact ⟨⟨_, x.2⟩, rfl⟩)
  have hπ_U₀ : π_U₀ ≫ U₀.ι = U₀_ext.ι ≫ π := IsOpenImmersion.lift_fac _ _ _
  let A₀_ext : Over (U₀_ext : Scheme.{0}) := (Over.pullback π_U₀).obj A₀
  let instAb0 : IsAbelianScheme A₀_ext := isAbelianScheme_pullback π_U₀ A₀
  let instMod0 : ModuleObj O A₀_ext := show ModuleObj O ((Over.pullback π_U₀).obj A₀) from inferInstance
  -- For every bad prime `w : {x : S_ext // x ∉ U₀_ext}`, transport the chosen model at `w₀` via `g : Γ`!
  have h_loc_all : ∀ w : {x : S_ext // x ∉ U₀_ext},
      ∃ (U_w : S_ext.Opens) (_ : w.1 ∈ U_w)
        (A_w : Over (U_w : Scheme.{0})) (_ : IsAbelianScheme A_w) (_ : ModuleObj O A_w)
        (W_w : S_ext.Opens) (_ : (W_w : Set S_ext).Nonempty)
        (hW_U : W_w ≤ U_w) (hW_0 : W_w ≤ U₀_ext)
        (ψ : overRestrict A_w hW_U ≅ overRestrict A₀_ext hW_0),
        IsLinear (R := O) ψ.hom := by
    intro w
    have hv_not : π w.1 ∉ U₀ := w.2
    obtain ⟨w₀, hw₀_eq, U_w, hw₀_mem, A_w, hAb_w, hMod_w, W_w, hW_ne, hW_U, hW_0, ψ, hψ_lin⟩ :=
      h_one_prime ⟨π w.1, hv_not⟩ ⟨w.1, rfl⟩
    let _ : ModuleObj O A_w := hMod_w
    have hunder : w₀.asIdeal.under R_base = w.1.asIdeal.under R_base := by
      have h1 : (π w₀).asIdeal = (π w.1).asIdeal := congrArg PrimeSpectrum.asIdeal hw₀_eq
      exact h1
    have : w₀.asIdeal.IsPrime := w₀.isPrime
    have : w.1.asIdeal.IsPrime := w.1.isPrime
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq R_base R_ext Γ w₀.asIdeal w.1.asIdeal hunder
    let e_g : R_ext ≃+* R_ext := MulSemiringAction.toRingEquiv Γ R_ext g
    have he_g_base (a : R_base) : e_g (algebraMap R_base R_ext a) = algebraMap R_base R_ext a := by
      change g • (algebraMap R_base R_ext a) = algebraMap R_base R_ext a
      rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
    let σ_g : S_ext ≅ S_ext :=
      { hom := specMap e_g.toRingHom
        inv := specMap e_g.symm.toRingHom
        hom_inv_id := by
          change Spec.map (CommRingCat.ofHom e_g.toRingHom) ≫
            Spec.map (CommRingCat.ofHom e_g.symm.toRingHom) = 𝟙 _
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
          have : e_g.toRingHom.comp e_g.symm.toRingHom = RingHom.id R_ext := by
            ext x; simp
          rw [this, CommRingCat.ofHom_id, Spec.map_id]
        inv_hom_id := by
          change Spec.map (CommRingCat.ofHom e_g.symm.toRingHom) ≫
            Spec.map (CommRingCat.ofHom e_g.toRingHom) = 𝟙 _
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
          have : e_g.symm.toRingHom.comp e_g.toRingHom = RingHom.id R_ext := by
            ext x; simp
          rw [this, CommRingCat.ofHom_id, Spec.map_id] }
    have hσ_π : σ_g.hom ≫ π = π := by
      change Spec.map (CommRingCat.ofHom e_g.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R_base R_ext)) = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1; apply CommRingCat.hom_ext; ext a; exact he_g_base a
    have hσ_w : σ_g.hom w.1 = w₀ := by
      apply PrimeSpectrum.ext
      change Ideal.comap e_g.toRingHom w.1.asIdeal = w₀.asIdeal
      ext x
      simp only [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      let p₀ : Ideal R_ext := w₀.asIdeal
      let p₁ : Ideal R_ext := w.1.asIdeal
      have hg' : p₁ = g • p₀ := hg
      change g • x ∈ p₁ ↔ x ∈ p₀
      rw [hg']
      exact Ideal.smul_mem_pointwise_smul_iff
    -- Transport `(U_w, A_w, W_w, ψ)` along `σ_g`:
    let U_w' : S_ext.Opens := σ_g.hom ⁻¹ᵁ U_w
    let W_w' : S_ext.Opens := σ_g.hom ⁻¹ᵁ W_w
    have hw_in' : w.1 ∈ U_w' := by change σ_g.hom w.1 ∈ U_w; rwa [hσ_w]
    have hW_ne' : (W_w' : Set S_ext).Nonempty := by
      obtain ⟨y, hy⟩ := hW_ne
      refine ⟨σ_g.inv y, ?_⟩
      change σ_g.hom (σ_g.inv y) ∈ W_w
      rw [← Scheme.Hom.comp_apply, σ_g.inv_hom_id]; exact hy
    have hW_U' : W_w' ≤ U_w' := fun x hx ↦ hW_U hx
    have hW_0' : W_w' ≤ U₀_ext := fun x hx ↦ by
      have h1 : σ_g.hom x ∈ U₀_ext := hW_0 hx
      change π x ∈ U₀
      have h2 : π (σ_g.hom x) = π x := by
        rw [← Scheme.Hom.comp_apply, hσ_π]
      rwa [← h2]
    -- Restrict `σ_g` to isomorphisms `σ_U : U_w' ≅ U_w` and `σ_W : W_w' ≅ W_w`
    let σ_U_hom : (U_w' : Scheme.{0}) ⟶ (U_w : Scheme.{0}) :=
      IsOpenImmersion.lift U_w.ι (U_w'.ι ≫ σ_g.hom)
        (by rintro _ ⟨x, rfl⟩; exact ⟨⟨_, x.2⟩, rfl⟩)
    let σ_U_inv : (U_w : Scheme.{0}) ⟶ (U_w' : Scheme.{0}) :=
      IsOpenImmersion.lift U_w'.ι (U_w.ι ≫ σ_g.inv)
        (by
          rintro _ ⟨x, rfl⟩
          refine ⟨⟨σ_g.inv x.1, ?_⟩, rfl⟩
          change σ_g.hom (σ_g.inv x.1) ∈ U_w
          rw [← Scheme.Hom.comp_apply, σ_g.inv_hom_id]; exact x.2)
    have hσU_hom : σ_U_hom ≫ U_w.ι = U_w'.ι ≫ σ_g.hom := IsOpenImmersion.lift_fac _ _ _
    have hσU_inv : σ_U_inv ≫ U_w'.ι = U_w.ι ≫ σ_g.inv := IsOpenImmersion.lift_fac _ _ _
    let σ_U : (U_w' : Scheme.{0}) ≅ (U_w : Scheme.{0}) :=
      { hom := σ_U_hom
        inv := σ_U_inv
        hom_inv_id := by
          rw [← cancel_mono U_w'.ι, Category.assoc, hσU_inv, ← Category.assoc, hσU_hom,
              Category.assoc, σ_g.hom_inv_id, Category.comp_id, Category.id_comp]
        inv_hom_id := by
          rw [← cancel_mono U_w.ι, Category.assoc, hσU_hom, ← Category.assoc, hσU_inv,
              Category.assoc, σ_g.inv_hom_id, Category.comp_id, Category.id_comp] }
    let σ_W_hom : (W_w' : Scheme.{0}) ⟶ (W_w : Scheme.{0}) :=
      IsOpenImmersion.lift W_w.ι (W_w'.ι ≫ σ_g.hom)
        (by rintro _ ⟨x, rfl⟩; exact ⟨⟨_, x.2⟩, rfl⟩)
    let σ_W_inv : (W_w : Scheme.{0}) ⟶ (W_w' : Scheme.{0}) :=
      IsOpenImmersion.lift W_w'.ι (W_w.ι ≫ σ_g.inv)
        (by
          rintro _ ⟨x, rfl⟩
          refine ⟨⟨σ_g.inv x.1, ?_⟩, rfl⟩
          change σ_g.hom (σ_g.inv x.1) ∈ W_w
          rw [← Scheme.Hom.comp_apply, σ_g.inv_hom_id]; exact x.2)
    have hσW_hom : σ_W_hom ≫ W_w.ι = W_w'.ι ≫ σ_g.hom := IsOpenImmersion.lift_fac _ _ _
    have hσW_inv : σ_W_inv ≫ W_w'.ι = W_w.ι ≫ σ_g.inv := IsOpenImmersion.lift_fac _ _ _
    let σ_W : (W_w' : Scheme.{0}) ≅ (W_w : Scheme.{0}) :=
      { hom := σ_W_hom
        inv := σ_W_inv
        hom_inv_id := by
          rw [← cancel_mono W_w'.ι, Category.assoc, hσW_inv, ← Category.assoc, hσW_hom,
              Category.assoc, σ_g.hom_inv_id, Category.comp_id, Category.id_comp]
        inv_hom_id := by
          rw [← cancel_mono W_w.ι, Category.assoc, hσW_hom, ← Category.assoc, hσW_inv,
              Category.assoc, σ_g.inv_hom_id, Category.comp_id, Category.id_comp] }
    have hσ_comm_U : S_ext.homOfLE hW_U' ≫ σ_U.hom = σ_W.hom ≫ S_ext.homOfLE hW_U := by
      rw [← cancel_mono U_w.ι, Category.assoc, hσU_hom, Category.assoc, Scheme.homOfLE_ι,
          hσW_hom, Scheme.homOfLE_ι_assoc]
    have hσ_comm_0 : S_ext.homOfLE hW_0' ≫ π_U₀ = σ_W.hom ≫ S_ext.homOfLE hW_0 ≫ π_U₀ := by
      rw [← cancel_mono U₀.ι, Category.assoc, hπ_U₀, Category.assoc, Category.assoc, hπ_U₀,
          Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc, ← Category.assoc σ_W.hom, hσW_hom,
          Category.assoc, hσ_π]
    let A_w' : Over (U_w' : Scheme.{0}) := (Over.pullback σ_U.hom).obj A_w
    let hAb_w' : IsAbelianScheme A_w' := isAbelianScheme_pullback σ_U.hom A_w
    let hMod_w' : ModuleObj O A_w' := show ModuleObj O ((Over.pullback σ_U.hom).obj A_w) from inferInstance
    -- Build the transported isomorphism `ψ' : overRestrict A_w' hW_U' ≅ overRestrict A₀_ext hW_0'`
    let e1a := pullbackCompIso (O := O) (S_ext.homOfLE hW_U') σ_U.hom (σ_W.hom ≫ S_ext.homOfLE hW_U)
      hσ_comm_U A_w
    let e1b := pullbackCompIso (O := O) σ_W.hom (S_ext.homOfLE hW_U) (σ_W.hom ≫ S_ext.homOfLE hW_U)
      rfl A_w
    let e1 : overRestrict A_w' hW_U' ≅ (Over.pullback σ_W.hom).obj (overRestrict A_w hW_U) :=
      e1a ≪≫ e1b.symm
    let e2 : (Over.pullback σ_W.hom).obj (overRestrict A_w hW_U) ≅
        (Over.pullback σ_W.hom).obj (overRestrict A₀_ext hW_0) :=
      (Over.pullback σ_W.hom).mapIso ψ
    let e3a := pullbackCompIso (O := O) (S_ext.homOfLE hW_0) π_U₀ (S_ext.homOfLE hW_0 ≫ π_U₀) rfl A₀
    let e3b := pullbackCompIso (O := O) σ_W.hom (S_ext.homOfLE hW_0 ≫ π_U₀) (S_ext.homOfLE hW_0' ≫ π_U₀)
      hσ_comm_0.symm A₀
    let e3c := pullbackCompIso (O := O) (S_ext.homOfLE hW_0') π_U₀ (S_ext.homOfLE hW_0' ≫ π_U₀) rfl A₀
    let e3 : (Over.pullback σ_W.hom).obj (overRestrict A₀_ext hW_0) ≅
        overRestrict A₀_ext hW_0' :=
      (Over.pullback σ_W.hom).mapIso e3a ≪≫ e3b ≪≫ e3c.symm
    have : IsLinear (R := O) e1a.hom := pullbackCompIso_isLinear ..
    have : IsLinear (R := O) e1b.hom := pullbackCompIso_isLinear ..
    have : IsLinear (R := O) e1b.inv := isLinear_iso_inv (O := O) e1b
    have : IsLinear (R := O) e1.hom := isLinear_comp (O := O) e1a.hom e1b.inv
    have : IsLinear (R := O) e2.hom := pullback_map_isLinear' (O := O) σ_W.hom ψ.hom
    have : IsLinear (R := O) e3a.hom := pullbackCompIso_isLinear ..
    have : IsLinear (R := O) ((Over.pullback σ_W.hom).mapIso e3a).hom :=
      pullback_map_isLinear' (O := O) σ_W.hom e3a.hom
    have : IsLinear (R := O) e3b.hom := pullbackCompIso_isLinear ..
    have : IsLinear (R := O) e3c.hom := pullbackCompIso_isLinear ..
    have : IsLinear (R := O) e3c.inv := isLinear_iso_inv (O := O) e3c
    have : IsLinear (R := O) (e3b.hom ≫ e3c.inv) := isLinear_comp (O := O) e3b.hom e3c.inv
    have : IsLinear (R := O) e3.hom :=
      isLinear_comp (O := O) ((Over.pullback σ_W.hom).mapIso e3a).hom (e3b.hom ≫ e3c.inv)
    have : IsLinear (R := O) (e2 ≪≫ e3).hom := isLinear_comp (O := O) e2.hom e3.hom
    have hψ'_lin : IsLinear (R := O) (e1 ≪≫ e2 ≪≫ e3).hom :=
      isLinear_comp (O := O) e1.hom (e2 ≪≫ e3).hom
    exact ⟨U_w', hw_in', A_w', hAb_w', hMod_w', W_w', hW_ne', hW_U', hW_0',
      e1 ≪≫ e2 ≪≫ e3, hψ'_lin⟩
  choose U_loc hw_mem A_loc hAb_loc hMod_loc W_loc hW_ne hW_le_loc hW_le_zero ψ hψ_lin using h_loc_all
  let _ : ∀ w, ModuleObj O (A_loc w) := hMod_loc
  exact exists_global_abelianScheme_of_local_models (O := O) U₀_ext A₀_ext U_loc hw_mem A_loc
    W_loc hW_ne hW_le_loc hW_le_zero ψ hψ_lin

/-- **Number-Field Galois Single-Prime-Per-Bad-Place Global Good Reduction:**
For any finite Galois extension of number fields `L / K`, an open `U₀ ⊆ Spec (𝓞 K)` carrying an
abelian scheme `A₀ / U₀` with `O`-action (`[IsAbelianScheme A₀]`, `[ModuleObj O A₀]`), suppose that
for every bad prime `v ∉ U₀` of `Spec (𝓞 K)` there is **at least ONE** prime `w₀` of `Spec (𝓞 L)`
lying over `v` where `A₀ ×_{Spec (𝓞 K)} Spec (𝓞 L)` admits a local good-reduction model matching on
a nonempty open.

Then there exists **ONE global abelian scheme** `G : Over (Spec (CommRingCat.of (𝓞 L)))` with
`[IsAbelianScheme G]` and `[ModuleObj O G]` extending `A₀ ×_{Spec (𝓞 K)} Spec (𝓞 L)` over
`(specMap (algebraMap (𝓞 K) (𝓞 L))) ⁻¹ᵁ U₀`! -/
theorem exists_global_abelianScheme_of_galois_local_models
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L]
    {O : Type} [Ring O]
    (U₀ : (Spec (CommRingCat.of (NumberField.RingOfIntegers K))).Opens)
    (A₀ : Over (U₀ : Scheme.{0})) [IsAbelianScheme A₀] [ModuleObj O A₀]
    (h_one_prime : ∀ v : {x : Spec (CommRingCat.of (NumberField.RingOfIntegers K)) // x ∉ U₀},
      ∃ (w₀ : Spec (CommRingCat.of (NumberField.RingOfIntegers L)))
        (_ : (specMap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))) w₀ = v.1)
        (U_w : (Spec (CommRingCat.of (NumberField.RingOfIntegers L))).Opens) (_ : w₀ ∈ U_w)
        (A_w : Over (U_w : Scheme.{0})) (_ : IsAbelianScheme A_w) (_ : ModuleObj O A_w)
        (W_w : (Spec (CommRingCat.of (NumberField.RingOfIntegers L))).Opens)
        (_ : (W_w : Set (Spec (CommRingCat.of (NumberField.RingOfIntegers L)))).Nonempty)
        (hW_U : W_w ≤ U_w)
        (hW_0 : W_w ≤ (specMap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))) ⁻¹ᵁ U₀),
        let π_U₀ : (((specMap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))) ⁻¹ᵁ U₀ :
            (Spec (CommRingCat.of (NumberField.RingOfIntegers L))).Opens) : Scheme.{0}) ⟶
            (U₀ : Scheme.{0}) :=
          IsOpenImmersion.lift U₀.ι
            (((specMap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))) ⁻¹ᵁ U₀).ι ≫
              specMap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L)))
            (by rintro _ ⟨x, rfl⟩; exact ⟨⟨_, x.2⟩, rfl⟩)
        ∃ (ψ : overRestrict A_w hW_U ≅ overRestrict ((Over.pullback π_U₀).obj A₀) hW_0),
          IsLinear (R := O) ψ.hom) :
    let π := specMap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))
    let U₀_ext := π ⁻¹ᵁ U₀
    let π_U₀ : (U₀_ext : Scheme.{0}) ⟶ (U₀ : Scheme.{0}) :=
      IsOpenImmersion.lift U₀.ι (U₀_ext.ι ≫ π) (by rintro _ ⟨x, rfl⟩; exact ⟨⟨_, x.2⟩, rfl⟩)
    ∃ (G : Over (Spec (CommRingCat.of (NumberField.RingOfIntegers L))))
      (_ : IsAbelianScheme G) (_ : ModuleObj O G),
      ∃ (e₀ : (Over.pullback U₀_ext.ι).obj G ≅ (Over.pullback π_U₀).obj A₀),
        IsLinear (R := O) e₀.hom := by
  let _ : Algebra (NumberField.RingOfIntegers K) L :=
    (algebraMap K L).comp (algebraMap (NumberField.RingOfIntegers K) K) |>.toAlgebra
  have _ : IsScalarTower (NumberField.RingOfIntegers K) K L :=
    IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) L :=
    IsScalarTower.of_algebraMap_eq' (by ext x; rfl)
  have _ : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  let _ : MulSemiringAction (L ≃ₐ[K] L) (NumberField.RingOfIntegers L) :=
    IsIntegralClosure.MulSemiringAction (NumberField.RingOfIntegers K) K L
      (NumberField.RingOfIntegers L)
  have _ : Algebra.IsInvariant (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) (L ≃ₐ[K] L) :=
    Algebra.isInvariant_of_isGalois (NumberField.RingOfIntegers K) K L
      (NumberField.RingOfIntegers L)
  have _ : SMulCommClass (L ≃ₐ[K] L) (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) := by
    refine ⟨fun g a b ↦ ?_⟩
    apply NumberField.RingOfIntegers.coe_injective (K := L)
    change algebraMap (NumberField.RingOfIntegers L) L
      ((galRestrict (NumberField.RingOfIntegers K) K L (NumberField.RingOfIntegers L) g) (a • b)) =
      algebraMap (NumberField.RingOfIntegers L) L
        (a • (galRestrict (NumberField.RingOfIntegers K) K L (NumberField.RingOfIntegers L) g) b)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_mul,
        algebraMap_galRestrict_apply, algebraMap_galRestrict_apply]
    have ha : algebraMap (NumberField.RingOfIntegers L) L
        (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) a) =
        algebraMap K L (a : K) := rfl
    rw [ha, AlgEquiv.commutes]
  exact exists_global_abelianScheme_of_invariant_local_models (O := O) (L ≃ₐ[K] L) U₀ A₀
    (fun v _ ↦ h_one_prime v)

/-- **Generic-Fibre Number-Field Galois Global Good Reduction:**
Under the hypotheses of `exists_global_abelianScheme_of_galois_local_models` with `U₀` nonempty,
the glued global abelian scheme `G : Over (Spec (CommRingCat.of (𝓞 L)))` has its generic fibre
`G_L` `O`-linearly isomorphic to the base change `(A₀_K) ×_{Spec K} Spec L` of the generic fibre
of `A₀`! -/
theorem exists_global_abelianScheme_of_galois_local_models_genericFibre
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L]
    {O : Type} [Ring O]
    (U₀ : (Spec (CommRingCat.of (NumberField.RingOfIntegers K))).Opens)
    (hU₀ : (U₀ : Set (Spec (CommRingCat.of (NumberField.RingOfIntegers K)))).Nonempty)
    (A₀ : Over (U₀ : Scheme.{0})) [IsAbelianScheme A₀] [ModuleObj O A₀]
    (h_one_prime : ∀ v : {x : Spec (CommRingCat.of (NumberField.RingOfIntegers K)) // x ∉ U₀},
      ∃ (w₀ : Spec (CommRingCat.of (NumberField.RingOfIntegers L)))
        (_ : (specMap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))) w₀ = v.1)
        (U_w : (Spec (CommRingCat.of (NumberField.RingOfIntegers L))).Opens) (_ : w₀ ∈ U_w)
        (A_w : Over (U_w : Scheme.{0})) (_ : IsAbelianScheme A_w) (_ : ModuleObj O A_w)
        (W_w : (Spec (CommRingCat.of (NumberField.RingOfIntegers L))).Opens)
        (_ : (W_w : Set (Spec (CommRingCat.of (NumberField.RingOfIntegers L)))).Nonempty)
        (hW_U : W_w ≤ U_w)
        (hW_0 : W_w ≤ (specMap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))) ⁻¹ᵁ U₀),
        let π_U₀ : (((specMap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))) ⁻¹ᵁ U₀ :
            (Spec (CommRingCat.of (NumberField.RingOfIntegers L))).Opens) : Scheme.{0}) ⟶
            (U₀ : Scheme.{0}) :=
          IsOpenImmersion.lift U₀.ι
            (((specMap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))) ⁻¹ᵁ U₀).ι ≫
              specMap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L)))
            (by rintro _ ⟨x, rfl⟩; exact ⟨⟨_, x.2⟩, rfl⟩)
        ∃ (ψ : overRestrict A_w hW_U ≅ overRestrict ((Over.pullback π_U₀).obj A₀) hW_0),
          IsLinear (R := O) ψ.hom) :
    ∃ (G : Over (Spec (CommRingCat.of (NumberField.RingOfIntegers L))))
      (_ : IsAbelianScheme G) (_ : ModuleObj O G),
      ∃ (eL : (Over.pullback (specMap (algebraMap (NumberField.RingOfIntegers L) L))).obj G ≅
          (Over.pullback (specMap (algebraMap K L))).obj
            ((Over.pullback (genericInclOfNonempty (K := K) U₀ hU₀)).obj A₀)),
        IsLinear (R := O) eL.hom := by
  let π := specMap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))
  let U₀_ext := π ⁻¹ᵁ U₀
  let π_U₀ : (U₀_ext : Scheme.{0}) ⟶ (U₀ : Scheme.{0}) :=
    IsOpenImmersion.lift U₀.ι (U₀_ext.ι ≫ π) (by rintro _ ⟨x, rfl⟩; exact ⟨⟨_, x.2⟩, rfl⟩)
  have hπ_U₀ : π_U₀ ≫ U₀.ι = U₀_ext.ι ≫ π := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨G, hG_ab, hG_mod, e₀, he₀_lin⟩ :=
    exists_global_abelianScheme_of_galois_local_models (K := K) (L := L) (O := O) U₀ A₀ h_one_prime
  -- Show `U₀_ext` is nonempty (the generic point `⊥` of `Spec (𝓞 L)` maps to `⊥ ∈ U₀`).
  have hU₀_ext : (U₀_ext : Set (Spec (CommRingCat.of (NumberField.RingOfIntegers L)))).Nonempty := by
    let botK : PrimeSpectrum (NumberField.RingOfIntegers K) := ⟨⊥, Ideal.isPrime_bot⟩
    let botL : PrimeSpectrum (NumberField.RingOfIntegers L) := ⟨⊥, Ideal.isPrime_bot⟩
    have hbotK : botK ∈ U₀ := by
      by_contra hnot
      obtain ⟨_, hcl⟩ := DedekindSpec.finite_compl_and_closed_of_isOpen_nonempty U₀ hU₀
      have hmax : (⊥ : Ideal (NumberField.RingOfIntegers K)).IsMaximal :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal botK).mp (hcl botK hnot)
      obtain ⟨y, hy⟩ := hU₀
      have hy_bot : y = botK := by
        apply PrimeSpectrum.ext
        exact (hmax.eq_of_le y.isPrime.ne_top bot_le).symm
      exact hnot (hy_bot ▸ hy)
    refine ⟨botL, ?_⟩
    change π botL ∈ U₀
    have hπ_bot : π botL = botK := by
      apply PrimeSpectrum.ext
      change Ideal.comap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L)) ⊥ = ⊥
      rw [← RingHom.ker_eq_comap_bot]
      exact NumberField.RingOfIntegers.ker_algebraMap_eq_bot K L
    rwa [hπ_bot]
  let gL := genericInclOfNonempty (K := L) U₀_ext hU₀_ext
  let gK := genericInclOfNonempty (K := K) U₀ hU₀
  have h_gen_comm : gL ≫ π_U₀ = specMap (algebraMap K L) ≫ gK := by
    rw [← cancel_mono U₀.ι, Category.assoc, hπ_U₀, ← Category.assoc, genericInclOfNonempty_comp,
        Category.assoc, genericInclOfNonempty_comp]
    change Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers L) L)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))) =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers K) K))
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 1
  let e1 := (pullbackCompIso (O := O) gL U₀_ext.ι
    (specMap (algebraMap (NumberField.RingOfIntegers L) L))
    (genericInclOfNonempty_comp (K := L) U₀_ext hU₀_ext) G).symm
  let e2 := (Over.pullback gL).mapIso e₀
  let e3 := pullbackCompIso (O := O) gL π_U₀ (specMap (algebraMap K L) ≫ gK) h_gen_comm A₀
  let e4 := (pullbackCompIso (O := O) (specMap (algebraMap K L)) gK
    (specMap (algebraMap K L) ≫ gK) rfl A₀).symm
  have : IsLinear (R := O) (pullbackCompIso (O := O) gL U₀_ext.ι
      (specMap (algebraMap (NumberField.RingOfIntegers L) L))
      (genericInclOfNonempty_comp (K := L) U₀_ext hU₀_ext) G).hom :=
    pullbackCompIso_isLinear ..
  have : IsLinear (R := O) e1.hom := isLinear_iso_inv (O := O) _
  have : IsLinear (R := O) e2.hom := pullback_map_isLinear' (O := O) gL e₀.hom
  have : IsLinear (R := O) e3.hom := pullbackCompIso_isLinear ..
  have : IsLinear (R := O) (pullbackCompIso (O := O) (specMap (algebraMap K L)) gK
      (specMap (algebraMap K L) ≫ gK) rfl A₀).hom :=
    pullbackCompIso_isLinear ..
  have : IsLinear (R := O) e4.hom := isLinear_iso_inv (O := O) _
  have : IsLinear (R := O) (e3 ≪≫ e4).hom := isLinear_comp (O := O) e3.hom e4.hom
  have : IsLinear (R := O) (e2 ≪≫ e3 ≪≫ e4).hom := isLinear_comp (O := O) e2.hom (e3 ≪≫ e4).hom
  exact ⟨G, hG_ab, hG_mod, e1 ≪≫ e2 ≪≫ e3 ≪≫ e4, isLinear_comp (O := O) e1.hom (e2 ≪≫ e3 ≪≫ e4).hom⟩

end GaloisGlobalGoodReduction

end New
