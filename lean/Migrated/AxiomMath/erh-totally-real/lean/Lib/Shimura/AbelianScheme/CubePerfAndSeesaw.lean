import Lib.Shimura.AbelianScheme.CubeAbelianGeometry

/-!
# Perfect-complex representations of line bundles, closedness of the trivial locus, and Seesaw

Ports the matrix-complex (`Perf`), closed triviality locus (`isClosed_trivLocus`), and Seesaw
criterion (`seesaw`) natively onto `New.LineBundle` (`grh/src/Lib/General/Geometry/LineBundles.lean`).

## Main definitions and results

* `New.LineBundle.Sec`, `New.LineBundle.HasFrame`, `New.LineBundle.FirstCohomologyVanishes`,
  `New.LineBundle.Perf`: sheaf-section, frame, `H¹ = 0`, and 2-step finite free matrix-complex
  representations of a `New.LineBundle` over `Spec R`.
* `New.CubePerf.isClosed_trivLocus`: for a proper morphism with geometrically integral fibres over
  `Spec R` and a line bundle `L` whose `L` and `L.inv` admit `Perf`, the fibre-trivial locus is
  closed in `Spec R`.
* `New.CubePerf.seesaw`: near a fibre where `L` is trivial and global sections equal the base
  field, triviality of pullbacks of `L` is cut out by a finitely generated ideal `I` of `R`.

## Next consumer

Consumed by `CubeSmallExt.lean` and `CubeFromPerf.lean` → `CubeLaw.lean`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace

namespace New.CubePerf

variable {X X' Y : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']

/-- Restriction map on sections of a scheme along an inclusion of opens `V ≤ U`. -/
abbrev rs (X : Scheme.{0}) {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- Pullback of a scalar `r : R` to a section over an open `W` of a scheme `f : X ⟶ Spec R`. -/
def cst (f : X ⟶ Spec (CommRingCat.of R)) (W : X.Opens) : R →+* Γ(X, W) :=
  (rs X le_top).comp (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)

lemma rs_rs {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (x : Γ(X, U)) :
    rs X h₂ (rs X h₁ x) = rs X (h₂.trans h₁) x := by
  change ((X.presheaf.map (homOfLE h₁).op ≫ X.presheaf.map (homOfLE h₂).op).hom) x = _
  rw [← Functor.map_comp]
  rfl

lemma rs_self {U : X.Opens} (h : U ≤ U) (x : Γ(X, U)) : rs X h x = x := by
  change (X.presheaf.map (𝟙 (Opposite.op U))).hom x = x
  rw [X.presheaf.map_id]
  rfl

lemma rs_cst (f : X ⟶ Spec (CommRingCat.of R)) {U V : X.Opens} (h : V ≤ U) (r : R) :
    rs X h (cst f U r) = cst f V r :=
  rs_rs le_top h _

lemma mem_basicOpen_rs {U V : Y.Opens} (h : V ≤ U) (a : Γ(Y, U)) {y : Y} (hy : y ∈ V) :
    y ∈ Y.basicOpen (rs Y h a) ↔ y ∈ Y.basicOpen a := by
  have := Y.basicOpen_res a (homOfLE h).op
  exact (congrArg (y ∈ ·) this).to_iff.trans ⟨fun h ↦ h.2, fun h ↦ ⟨hy, h⟩⟩

lemma isUnit_of_basicOpen {U : Y.Opens} (a : Γ(Y, U)) (h : ∀ y ∈ U, y ∈ Y.basicOpen a) :
    IsUnit a :=
  Y.toRingedSpace.isUnit_of_isUnit_germ U a fun y hy ↦ (Y.mem_basicOpen a y hy).1 (h y hy)

lemma mem_of_isUnit {U : Y.Opens} {a : Γ(Y, U)} (h : IsUnit a) {y : Y} (hy : y ∈ U) :
    y ∈ Y.basicOpen a := by
  rwa [Y.basicOpen_of_isUnit h]

lemma app_cst {f : X ⟶ Spec (CommRingCat.of R)} {g : R →+* R'} {π : X' ⟶ X}
    {f' : X' ⟶ Spec (CommRingCat.of R')}
    (w : π ≫ f = f' ≫ Spec.map (CommRingCat.ofHom g)) (W : X.Opens) (r : R) :
    (π.app W).hom (cst f W r) = cst f' (π ⁻¹ᵁ W) (g r) := by
  have e₁ := congrArg (fun q ↦ q.hom r) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g))
  have e₂ := congrArg (fun q ↦ q.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) w
  have e₃ := congrArg (fun q ↦ q.hom (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)))
    (π.naturality (homOfLE (le_top : W ≤ ⊤)).op)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
    CommRingCat.hom_ofHom] at e₁ e₂ e₃
  refine e₃.trans ?_
  change rs X' le_top (π.appTop.hom _) = rs X' le_top (f'.appTop.hom _)
  rw [e₂, ← e₁]

lemma mem_basicOpen_cst (f : X ⟶ Spec (CommRingCat.of R)) (W : X.Opens) (r : R) {x : X}
    (hx : x ∈ W) : x ∈ X.basicOpen (cst f W r) ↔ r ∉ (f x).asIdeal := by
  refine (mem_basicOpen_rs le_top _ hx).trans ?_
  have e₁ := f.preimage_basicOpen_top ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)
  have e₂ : (Spec (CommRingCat.of R)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r) =
      PrimeSpectrum.basicOpen r := by
    simpa using AlgebraicGeometry.basicOpen_eq_of_affine'
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)
  change x ∈ X.basicOpen (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) ↔ _
  rw [← e₁, e₂]
  rfl

/-! ## Transition units, sections, frames, and `Perf` for `New.LineBundle` -/

section Bundle

variable {ι : Type}

/-- Two sections over `U` with equal values at every ring-valued point landing in `U` are equal. -/
lemma eq_of_ofSection_eq {U : X.Opens} {s s' : Γ(X, U)}
    (h : ∀ (A : CommRingCat.{0}) (t : Spec A ⟶ X), LandsIn t U →
      PointFn.ofSection s A t = PointFn.ofSection s' A t) : s = s' := by
  refine TopCat.Presheaf.section_ext X.sheaf U s s' fun x hx ↦ ?_
  exact (PointFn.ofSection_fromSpecStalk hx s).symm.trans
    ((h _ _ (PointFn.landsIn_fromSpecStalk hx)).trans (PointFn.ofSection_fromSpecStalk hx s'))

/-- Every transition function `L.transition i j` of a `New.LineBundle` is represented by a unique
unit section in `Γ(X, L.opens i ⊓ L.opens j)ˣ`. -/
lemma exists_transUnit (L : LineBundle X ι) (i j : ι) :
    ∃ u : Γ(X, L.opens i ⊓ L.opens j)ˣ, ∀ (A : CommRingCat.{0}) (t : Spec A ⟶ X),
      LandsIn t (L.opens i ⊓ L.opens j) →
        PointFn.ofSection u.val A t = L.transition i j A t := by
  obtain ⟨s, hs⟩ := (L.regular i j).exists_ofSection
  obtain ⟨s', hs'⟩ := ((L.regular j i).mono (le_of_eq (inf_comm _ _))).exists_ofSection
  have h_mul : s * s' = 1 := by
    refine eq_of_ofSection_eq fun A t ht ↦ ?_
    obtain ⟨hi, hj⟩ := landsIn_inf.1 ht
    rw [map_mul, Pi.mul_apply, Pi.mul_apply, hs A t ht, hs' A t ht,
      L.transition_trans i j i A t hi hj hi, L.transition_self i A t hi,
      PointFn.ofSection_eq ht, map_one]
  exact ⟨⟨s, s', h_mul, by rw [mul_comm, h_mul]⟩, hs⟩

/-- The unit section in `Γ(X, L.opens i ⊓ L.opens j)ˣ` representing `L.transition i j`. -/
def transUnit (L : LineBundle X ι) (i j : ι) : Γ(X, L.opens i ⊓ L.opens j)ˣ :=
  (exists_transUnit L i j).choose

lemma ofSection_transUnit (L : LineBundle X ι) (i j : ι) {A : CommRingCat.{0}}
    {t : Spec A ⟶ X} (ht : LandsIn t (L.opens i ⊓ L.opens j)) :
    PointFn.ofSection (transUnit L i j).val A t = L.transition i j A t :=
  (exists_transUnit L i j).choose_spec A t ht

lemma transUnit_inv_val (L : LineBundle X ι) (i j : ι) :
    (transUnit L.inv i j).val = (transUnit L i j)⁻¹.val := by
  refine eq_of_ofSection_eq fun A t ht ↦ ?_
  have ht' : LandsIn t (L.opens i ⊓ L.opens j) := ht
  obtain ⟨hi, hj⟩ := landsIn_inf.1 ht'
  have h1 : PointFn.ofSection (transUnit L i j).val A t *
      PointFn.ofSection (transUnit L i j)⁻¹.val A t = 1 := by
    have hm : PointFn.ofSection ((transUnit L i j).val * (transUnit L i j)⁻¹.val) A t = 1 := by
      have hmul : (transUnit L i j).val * (transUnit L i j)⁻¹.val = 1 := Units.mul_inv _
      rw [hmul, PointFn.ofSection_eq ht', map_one]
    simpa only [map_mul, Pi.mul_apply] using hm
  have h2 : PointFn.ofSection (transUnit L i j).val A t *
      PointFn.ofSection (transUnit L.inv i j).val A t = 1 := by
    rw [ofSection_transUnit L i j ht, ofSection_transUnit L.inv i j ht]
    change L.transition i j A t * L.transition j i A t = 1
    rw [L.transition_trans i j i A t hi hj hi, L.transition_self i A t hi]
  have hu : IsUnit (PointFn.ofSection (transUnit L i j).val A t) :=
    IsUnit.of_mul_eq_one _ h1
  exact hu.mul_left_cancel (h2.trans h1.symm)

/-- Sheaf-level global section of a `New.LineBundle`: a family of sections `f i ∈ Γ(X, L.opens i)`
gluing via `transUnit L i j`. -/
structure Sec (L : LineBundle X ι) where
  f : ∀ i : ι, Γ(X, L.opens i)
  compat : ∀ i j, rs X inf_le_left (f i) = (transUnit L i j).val * rs X inf_le_right (f j)

/-- Zero sheaf section of `L`. -/
def zeroSec (L : LineBundle X ι) : Sec L where
  f _ := 0
  compat _ _ := by rw [map_zero, map_zero, mul_zero]

lemma nontrivial_sec_iff (L : LineBundle X ι) :
    Nontrivial (Sec L) ↔ ∃ (s : Sec L) (i : ι), s.f i ≠ 0 := by
  rw [nontrivial_iff_exists_ne (zeroSec L)]
  refine exists_congr fun s ↦ ?_
  obtain ⟨sf, hs⟩ := s
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have : sf = fun _ ↦ 0 := funext hn
    subst this
    exact h rfl
  · rintro ⟨i, hi⟩ h
    exact hi (congrArg (fun s ↦ s.f i) h)

/-- Triviality of a `New.LineBundle`: existence of a global frame (`L.IsFrame u`). -/
def HasFrame (L : LineBundle X ι) : Prop := ∃ u : ι → PointFn X, L.IsFrame u

/-- Sheaf-unit characterization of `HasFrame`: a family of units `t i ∈ Γ(X, L.opens i)ˣ`
satisfying the cocycle law. -/
lemma hasFrame_iff_exists_unitSec (L : LineBundle X ι) :
    HasFrame L ↔ ∃ t : ∀ i : ι, Γ(X, L.opens i)ˣ,
      ∀ i j, rs X inf_le_left (t i).val = (transUnit L i j).val * rs X inf_le_right (t j).val := by
  constructor
  · classical
    rintro ⟨u, hu⟩
    have hex (i : ι) : ∃ v : Γ(X, L.opens i)ˣ,
        ∀ (A : CommRingCat.{0}) (x : Spec A ⟶ X), LandsIn x (L.opens i) →
          PointFn.ofSection v.val A x = u i A x := by
      obtain ⟨s, hs⟩ := (hu.1.1 i).exists_ofSection
      have hu_inv : PointFn.IsRegularOn
          (fun (A : CommRingCat.{0}) (x : Spec A ⟶ X) ↦
            if hx : LandsIn x (L.opens i) then ((hu.2 i A x hx).unit⁻¹).val else 0)
          (L.opens i) := by
        intro A B φ x hx
        have hx' := hx.comp (Spec.map φ)
        simp only [dite_eq_left hx, dite_eq_left hx']
        have hmul : φ (u i A x) * φ ((hu.2 i A x hx).unit⁻¹).val = 1 := by
          rw [← map_mul, IsUnit.mul_val_inv, map_one]
        have hmul' : φ (u i A x) * ((hu.2 i B (Spec.map φ ≫ x) hx').unit⁻¹).val = 1 := by
          have h := IsUnit.mul_val_inv (hu.2 i B (Spec.map φ ≫ x) hx')
          have heq := hu.1.1 i φ x hx
          exact (congrArg (· * _) heq).symm.trans h
        exact ((hu.2 i A x hx).map φ.hom).mul_left_cancel (hmul'.trans hmul.symm)
      obtain ⟨s', hs'⟩ := hu_inv.exists_ofSection
      have hmul : s * s' = 1 := by
        refine eq_of_ofSection_eq fun A x hx ↦ ?_
        rw [map_mul, Pi.mul_apply, Pi.mul_apply, hs A x hx, hs' A x hx, dite_eq_left hx,
          IsUnit.mul_val_inv, PointFn.ofSection_eq hx, map_one]
      exact ⟨⟨s, s', hmul, by rw [mul_comm, hmul]⟩, hs⟩
    choose t ht using hex
    refine ⟨t, fun i j ↦ eq_of_ofSection_eq fun A x hx ↦ ?_⟩
    obtain ⟨hi, hj⟩ := landsIn_inf.1 hx
    dsimp only [rs]
    rw [PointFn.ofSection_map _ (homOfLE inf_le_left).op hx, map_mul, Pi.mul_apply, Pi.mul_apply,
      PointFn.ofSection_map _ (homOfLE inf_le_right).op hx,
      ofSection_transUnit L i j hx, ht i A x hi, ht j A x hj]
    exact hu.1.2 i j A x hi hj
  · rintro ⟨t, ht⟩
    refine ⟨fun i ↦ PointFn.ofSection (t i).val, ⟨fun i ↦ PointFn.isRegularOn_ofSection _, ?_⟩, ?_⟩
    · intro i j A x hi hj
      have hx : LandsIn x (L.opens i ⊓ L.opens j) := landsIn_inf.2 ⟨hi, hj⟩
      have hval := congrArg (fun s ↦ PointFn.ofSection s A x) (ht i j)
      dsimp only [rs] at hval
      rw [PointFn.ofSection_map _ (homOfLE inf_le_left).op hx, map_mul, Pi.mul_apply, Pi.mul_apply,
        PointFn.ofSection_map _ (homOfLE inf_le_right).op hx, ofSection_transUnit L i j hx] at hval
      exact hval
    · intro i A x hi
      dsimp only
      rw [PointFn.ofSection_eq hi]
      exact (t i).isUnit.map (PointFn.evalSection x hi).hom

/-- Vanishing of Čech `H¹` for a `New.LineBundle`. -/
def FirstCohomologyVanishes (L : LineBundle X ι) : Prop :=
  ∀ (I : Type) (V : I → X.Opens) (c : I → ι) (hV : ∀ a, V a ≤ L.opens (c a)),
    ⨆ a, V a = ⊤ →
    ∀ φ : ∀ a b, Γ(X, V a ⊓ V b),
      (∀ a b d,
        rs X (inf_le_left : V a ⊓ V b ⊓ V d ≤ V a ⊓ V b) (φ a b) +
          rs X (le_inf ((inf_le_left.trans inf_le_left).trans (hV a))
              ((inf_le_left.trans inf_le_right).trans (hV b)) :
            V a ⊓ V b ⊓ V d ≤ L.opens (c a) ⊓ L.opens (c b)) (transUnit L (c a) (c b)).val *
          rs X (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
            V a ⊓ V b ⊓ V d ≤ V b ⊓ V d) (φ b d) =
        rs X (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
          V a ⊓ V b ⊓ V d ≤ V a ⊓ V d) (φ a d)) →
      ∃ ψ : ∀ a, Γ(X, V a), ∀ a b,
        φ a b = rs X inf_le_left (ψ a) -
          rs X (inf_le_inf (hV a) (hV b) : V a ⊓ V b ≤ L.opens (c a) ⊓ L.opens (c b))
            (transUnit L (c a) (c b)).val * rs X inf_le_right (ψ b)

/-- A 2-step finite free matrix complex computing `H⁰` (and exactness on `H¹ = 0`) of a
`New.LineBundle` universally under base change over `Spec R`. -/
structure Perf (f : X ⟶ Spec (CommRingCat.of R)) (L : LineBundle X ι) where
  a : ℕ
  b : ℕ
  c : ℕ
  D₀ : Matrix (Fin b) (Fin a) R
  D₁ : Matrix (Fin c) (Fin b) R
  comp : D₁ * D₀ = 0
  I : Type
  W : I → X.Opens
  ch : I → ι
  le : ∀ i, W i ≤ L.opens (ch i)
  cover : ⨆ i, W i = ⊤
  u : Fin a → ∀ i, Γ(X, W i)
  sec : ∀ (R' : Type) [CommRing R'] (g : R →+* R') (X' : Scheme.{0}) (π : X' ⟶ X)
    (f' : X' ⟶ Spec (CommRingCat.of R')),
    IsPullback π f' f (Spec.map (CommRingCat.ofHom g)) →
    ∃ E : {v : Fin a → R' // (D₀.map g).mulVec v = 0} ≃ Sec (L.pull π),
      ∀ v i, rs X' (π.preimage_mono (le i)) ((E v).f (ch i)) =
        ∑ k, cst f' (π ⁻¹ᵁ W i) (v.1 k) * (π.app (W i)).hom (u k i)
  exact : ∀ (R' : Type) [CommRing R'] (g : R →+* R') (X' : Scheme.{0}) (π : X' ⟶ X)
    (f' : X' ⟶ Spec (CommRingCat.of R')),
    IsPullback π f' f (Spec.map (CommRingCat.ofHom g)) → FirstCohomologyVanishes (L.pull π) →
    ∀ w : Fin b → R', (D₁.map g).mulVec w = 0 → ∃ v, (D₀.map g).mulVec v = w

/-- A finite matrix whose kernel universally describes the global sections, with
local coordinates for the map from kernel vectors to sections. -/
structure SectionMatrix (f : X ⟶ Spec (CommRingCat.of R)) (L : LineBundle X ι) where
  a : ℕ
  b : ℕ
  D₀ : Matrix (Fin b) (Fin a) R
  I : Type
  W : I → X.Opens
  ch : I → ι
  le : ∀ i, W i ≤ L.opens (ch i)
  cover : ⨆ i, W i = ⊤
  u : Fin a → ∀ i, Γ(X, W i)
  sec : ∀ (R' : Type) [CommRing R'] (g : R →+* R') (X' : Scheme.{0}) (π : X' ⟶ X)
    (f' : X' ⟶ Spec (CommRingCat.of R')),
    IsPullback π f' f (Spec.map (CommRingCat.ofHom g)) →
    ∃ E : {v : Fin a → R' // (D₀.map g).mulVec v = 0} ≃ Sec (L.pull π),
      ∀ v i, rs X' (π.preimage_mono (le i)) ((E v).f (ch i)) =
        ∑ k, cst f' (π ⁻¹ᵁ W i) (v.1 k) * (π.app (W i)).hom (u k i)

/-- Forget the second differential and its cohomology condition. -/
def Perf.toSectionMatrix {f : X ⟶ Spec (.of R)} {L : LineBundle X ι} (P : Perf f L) :
    SectionMatrix f L := { P with }

end Bundle

/-! ## Closedness of the fibre-trivial locus (`isClosed_trivLocus`) -/

section TrivLocus

lemma exists_ker_iff_minors {K : Type} [Field K] {a b : ℕ} (D : Matrix (Fin b) (Fin a) K) :
    (∃ v : Fin a → K, v ≠ 0 ∧ D.mulVec v = 0) ↔
      ∀ σ : Fin a → Fin b, (D.submatrix σ id).det = 0 := by
  classical
  constructor
  · rintro ⟨v, hv, h⟩ σ
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
    funext i
    exact congrFun h (σ i)
  · intro h
    by_contra hn
    have hinj : Function.Injective D.mulVec := by
      intro v w e
      by_contra hvw
      exact hn ⟨v - w, sub_ne_zero.2 hvw, by rw [Matrix.mulVec_sub, e, sub_self]⟩
    have hcol : LinearIndependent K D.col := Matrix.mulVec_injective_iff.1 hinj
    have hrank : D.rank = a := by
      rw [← Matrix.rank_transpose]
      simpa using LinearIndependent.rank_matrix (M := D.transpose) hcol
    obtain ⟨κ, e, -, hspan, hli⟩ := exists_linearIndependent' K D.row
    have : Finite κ := hli.finite
    let _ : Fintype κ := Fintype.ofFinite κ
    have hcard : Fintype.card κ = a := by
      rw [← finrank_span_eq_card hli, hspan, ← Matrix.rank_eq_finrank_span_row, hrank]
    let ε : Fin a ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
    have hli' : LinearIndependent K (D.submatrix (e ∘ ε) id).row := hli.comp ε ε.injective
    have hu := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hli')
    exact hu.ne_zero (h _)

lemma nontrivial_ker_iff {K : Type} [Field K] (g : R →+* K) {a b : ℕ}
    (D : Matrix (Fin b) (Fin a) R) :
    Nontrivial {v : Fin a → K // (D.map g).mulVec v = 0} ↔
      ∀ σ : Fin a → Fin b, (D.submatrix σ id).det ∈ RingHom.ker g := by
  have h := exists_ker_iff_minors (D.map g)
  have h' : ∀ σ : Fin a → Fin b, ((D.map g).submatrix σ id).det = g (D.submatrix σ id).det :=
    fun σ ↦ by rw [RingHom.map_det]; rfl
  simp only [h'] at h
  simp only [RingHom.mem_ker]
  rw [← h, nontrivial_iff_exists_ne ⟨0, Matrix.mulVec_zero _⟩]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v.1, fun e ↦ hv (Subtype.ext e), v.2⟩,
    fun ⟨v, hv, e⟩ ↦ ⟨⟨v, e⟩, fun e' ↦ hv (congrArg Subtype.val e')⟩⟩

private lemma rs_ne_zero [IsIntegral X] {U V : X.Opens} (h : V ≤ U) (hV : (V : Set X).Nonempty)
    {x : Γ(X, U)} (hx : x ≠ 0) : rs X h x ≠ 0 := by
  have : Nonempty V := hV.to_subtype
  intro e
  exact hx (map_injective_of_isIntegral X (homOfLE h) (e.trans (map_zero _).symm))

private lemma nonempty_of_ne_zero {U : X.Opens} {x : Γ(X, U)} (hx : x ≠ 0) :
    (U : Set X).Nonempty := by
  by_contra h
  have : U = ⊥ := TopologicalSpace.Opens.ext (Set.not_nonempty_iff_eq_empty.1 h)
  subst this
  exact hx (Subsingleton.elim _ _)

/-- On an integral scheme whose global sections form a field, a line bundle is trivial iff both
`L` and `L.inv` have nonzero global sections. -/
theorem hasFrame_iff_nontrivial_sec {ι : Type} [IsIntegral X] (hX : IsField Γ(X, ⊤))
    (L : LineBundle X ι) : HasFrame L ↔ Nontrivial (Sec L) ∧ Nontrivial (Sec L.inv) := by
  rw [hasFrame_iff_exists_unitSec, nontrivial_sec_iff, nontrivial_sec_iff]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨x⟩ : Nonempty X := inferInstance
    have hx : x ∈ ⨆ i, L.opens i := by rw [L.cover]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    have : Nonempty (L.opens i) := ⟨⟨x, hi⟩⟩
    refine ⟨⟨⟨fun k ↦ (t k).val, ht⟩, i, (t i).ne_zero⟩,
      ⟨⟨fun k ↦ (t k)⁻¹.val, fun k l ↦ ?_⟩, i, (t i)⁻¹.ne_zero⟩⟩
    have h := congrArg (·⁻¹) (Units.ext (ht k l) :
      Units.map (rs X inf_le_left).toMonoidHom (t k) =
        transUnit L k l * Units.map (rs X inf_le_right).toMonoidHom (t l))
    rw [mul_inv, ← map_inv, ← map_inv] at h
    have hv := congrArg Units.val h
    rw [Units.val_mul, ← transUnit_inv_val] at hv
    exact hv
  · rintro ⟨⟨s, i, hi⟩, ⟨s', j, hj⟩⟩
    let f' : ∀ k : ι, Γ(X, L.opens k) := fun k ↦ s'.f k
    have hc : ∀ k l, rs X (inf_le_left : L.opens k ⊓ L.opens l ≤ L.opens k) (s.f k * f' k) =
        rs X (inf_le_right : L.opens k ⊓ L.opens l ≤ L.opens l) (s.f l * f' l) := by
      intro k l
      have h₁ := s.compat k l
      have h₂ : rs X (inf_le_left : L.opens k ⊓ L.opens l ≤ L.opens k) (f' k) =
          (transUnit L k l)⁻¹.val * rs X (inf_le_right : L.opens k ⊓ L.opens l ≤ L.opens l) (f' l) := by
        have h' := s'.compat k l
        rw [transUnit_inv_val] at h'
        exact h'
      rw [map_mul, map_mul, h₁, h₂, mul_mul_mul_comm, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, one_mul]
    obtain ⟨h, hh, -⟩ := X.sheaf.existsUnique_gluing' L.opens ⊤ (fun _ ↦ homOfLE le_top)
      L.cover.ge (fun k ↦ s.f k * f' k) hc
    have hne : ((L.opens i ⊓ L.opens j : X.Opens) : Set X).Nonempty :=
      nonempty_preirreducible_inter (L.opens i).isOpen (L.opens j).isOpen
        (nonempty_of_ne_zero hi) (nonempty_of_ne_zero hj)
    have hsj : s.f j ≠ 0 := by
      intro e
      have h₁ := s.compat i j
      rw [e, map_zero, mul_zero] at h₁
      exact rs_ne_zero _ hne hi h₁
    have : Nonempty (L.opens j) := (nonempty_of_ne_zero hsj).to_subtype
    have h0 : h ≠ 0 := by
      intro e
      have := hh j
      rw [e, map_zero] at this
      exact mul_ne_zero hsj hj this.symm
    have hu : IsUnit h := by
      obtain ⟨c, hc⟩ := hX.mul_inv_cancel h0
      exact IsUnit.of_mul_eq_one c hc
    have hs : ∀ k, IsUnit (s.f k) := fun k ↦
      isUnit_of_mul_isUnit_left ((hh k).symm ▸ hu.map (rs X (le_top : L.opens k ≤ ⊤)))
    exact ⟨fun k ↦ (hs k).unit, s.compat⟩

lemma hasFrame_fibre_iff_of_sectionMatrix {ι : Type} {f : X ⟶ Spec (CommRingCat.of R)} {L : LineBundle X ι}
    (P : SectionMatrix f L) (Q : SectionMatrix f L.inv) [IsProper f] [GeometricallyIntegral f]
    {K : Type} [Field K] (g : R →+* K) {X' : Scheme.{0}} {π : X' ⟶ X}
    {f' : X' ⟶ Spec (CommRingCat.of K)}
    (h : IsPullback π f' f (Spec.map (CommRingCat.ofHom g))) :
    HasFrame (L.pull π) ↔
      (∀ σ : Fin P.a → Fin P.b, (P.D₀.submatrix σ id).det ∈ RingHom.ker g) ∧
      ∀ σ : Fin Q.a → Fin Q.b, (Q.D₀.submatrix σ id).det ∈ RingHom.ker g := by
  have : IsIntegral X' := GeometricallyIntegral.geometrically_isIntegral _ _ _ h
  have : IsProper f' := MorphismProperty.of_isPullback (P := @IsProper) h inferInstance
  obtain ⟨E, -⟩ := P.sec K g X' π f' h
  obtain ⟨E', -⟩ := Q.sec K g X' π f' h
  have hinv : (L.pull π).inv = L.inv.pull π := rfl
  rw [hasFrame_iff_nontrivial_sec (isField_of_universallyClosed K f'), hinv,
    ← nontrivial_ker_iff, ← nontrivial_ker_iff, E.nontrivial_congr, E'.nontrivial_congr]

lemma hasFrame_fibre_iff {ι : Type} {f : X ⟶ Spec (CommRingCat.of R)} {L : LineBundle X ι}
    (P : Perf f L) (Q : Perf f L.inv) [IsProper f] [GeometricallyIntegral f]
    {K : Type} [Field K] (g : R →+* K) {X' : Scheme.{0}} {π : X' ⟶ X}
    {f' : X' ⟶ Spec (CommRingCat.of K)}
    (h : IsPullback π f' f (Spec.map (CommRingCat.ofHom g))) :
    HasFrame (L.pull π) ↔
      (∀ σ : Fin P.a → Fin P.b, (P.D₀.submatrix σ id).det ∈ RingHom.ker g) ∧
      ∀ σ : Fin Q.a → Fin Q.b, (Q.D₀.submatrix σ id).det ∈ RingHom.ker g :=
  hasFrame_fibre_iff_of_sectionMatrix P.toSectionMatrix Q.toSectionMatrix g h

/-- **Closedness of the fibre-trivial locus:** for a proper morphism with geometrically integral
fibres over `Spec R` and a line bundle `L` such that both `L` and `L.inv` admit section matrices, the set
of points of `Spec R` over which `L` is fibrewise trivial is closed. -/
theorem isClosed_trivLocus_of_sectionMatrix {ι : Type} (f : X ⟶ Spec (CommRingCat.of R)) (L : LineBundle X ι)
    (hP : Nonempty (SectionMatrix f L)) (hQ : Nonempty (SectionMatrix f L.inv))
    [IsProper f] [GeometricallyIntegral f] :
    IsClosed {p : PrimeSpectrum R |
      ∃ (K : Type) (_ : Field K) (g : R →+* K) (X' : Scheme.{0}) (π : X' ⟶ X)
        (f' : X' ⟶ Spec (CommRingCat.of K)),
        RingHom.ker g = p.asIdeal ∧
        IsPullback π f' f (Spec.map (CommRingCat.ofHom g)) ∧
        HasFrame (L.pull π)} := by
  obtain ⟨P⟩ := hP
  obtain ⟨Q⟩ := hQ
  convert PrimeSpectrum.isClosed_zeroLocus
    ((Set.range fun σ : Fin P.a → Fin P.b ↦ (P.D₀.submatrix σ id).det) ∪
      Set.range fun σ : Fin Q.a → Fin Q.b ↦ (Q.D₀.submatrix σ id).det)
  rename_i p
  change _ ↔ p ∈ PrimeSpectrum.zeroLocus _
  rw [PrimeSpectrum.mem_zeroLocus, Set.union_subset_iff, Set.range_subset_iff,
    Set.range_subset_iff]
  constructor
  · rintro ⟨K, _, g, X', π, f', hg, h, ht⟩
    rw [← hg]
    exact (hasFrame_fibre_iff_of_sectionMatrix P Q g h).1 ht
  · intro hp
    have hk : RingHom.ker (algebraMap R p.asIdeal.ResidueField) = p.asIdeal :=
      Ideal.ker_algebraMap_residueField _
    refine ⟨p.asIdeal.ResidueField, inferInstance, algebraMap R _, _, _, _, hk,
      IsPullback.of_hasPullback _ _, ?_⟩
    refine (hasFrame_fibre_iff_of_sectionMatrix P Q _ (IsPullback.of_hasPullback _ _)).2 ?_
    rw [hk]
    exact hp

/-- Closedness of the trivial locus from perfect-complex presentations. -/
theorem isClosed_trivLocus {ι : Type} (f : X ⟶ Spec (CommRingCat.of R)) (L : LineBundle X ι)
    (hP : Nonempty (Perf f L)) (hQ : Nonempty (Perf f L.inv))
    [IsProper f] [GeometricallyIntegral f] :
    IsClosed {p : PrimeSpectrum R |
      ∃ (K : Type) (_ : Field K) (g : R →+* K) (X' : Scheme.{0}) (π : X' ⟶ X)
        (f' : X' ⟶ Spec (CommRingCat.of K)),
        RingHom.ker g = p.asIdeal ∧
        IsPullback π f' f (Spec.map (CommRingCat.ofHom g)) ∧
        HasFrame (L.pull π)} :=
  isClosed_trivLocus_of_sectionMatrix f L (hP.map Perf.toSectionMatrix) (hQ.map Perf.toSectionMatrix)

end TrivLocus

/-! ## Seesaw criterion from `Perf` (`seesaw`) -/

section Seesaw

private lemma exists_minor {K m n : Type} [Field K] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) (hA : ∀ w, A.mulVec w = 0 → w = 0) :
    ∃ ρ : n → m, (A.submatrix ρ id).det ≠ 0 := by
  classical
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' A)
    (LinearMap.ker_eq_bot'.2 fun w hw ↦ hA w (by simpa using hw))
  have h1 : LinearMap.toMatrix' L * A = 1 := by
    have := congrArg LinearMap.toMatrix' hL
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
  by_contra hne
  push Not at hne
  set B := LinearMap.toMatrix' L
  have h2 : (B * A).det = ∑ ρ : n → m, (∏ i, B i (ρ i)) * (A.submatrix ρ id).det := by
    have e : B * A = fun i ↦ ∑ j, B i j • A j := by
      ext i k
      simp [Matrix.mul_apply, Finset.sum_apply]
    have := (Matrix.detRowAlternating (n := n) (R := K)).toMultilinearMap.map_sum
      (fun i j ↦ B i j • A j)
    rw [e]
    refine this.trans (Finset.sum_congr rfl fun ρ _ ↦ ?_)
    exact (Matrix.detRowAlternating (n := n) (R := K)).toMultilinearMap.map_smul_univ _ _
  rw [h1, Matrix.det_one] at h2
  simp [hne] at h2

private lemma exists_kernel_vector {K : Type} [Field K] (g₀ : R →+* K) {a b : ℕ}
    (D : Matrix (Fin b) (Fin a) R) (v : Fin a → K) (hv : v ≠ 0)
    (hker : ∀ w, (D.map g₀).mulVec w = 0 → ∃ c : K, w = c • v) :
    ∃ (δ : R) (v₀ : Fin a → R), g₀ δ ≠ 0 ∧
      ∀ (R' : Type) [CommRing R'] (g : R →+* R'), IsUnit (g δ) →
        ∀ w, (D.map g).mulVec w = 0 → ∃ c : R', w = c • (g ∘ v₀) := by
  classical
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
  let D' : Matrix (Option (Fin b)) (Fin a) R := fun i ↦ i.elim (Pi.single k 1) D
  have key : ∀ (R' : Type) [CommRing R'] (g : R →+* R') (w : Fin a → R'),
      (D.map g).mulVec w = 0 →
      (D'.map g).mulVec w = fun i ↦ w k * g (i.elim 1 fun _ ↦ 0) := by
    intro R' _ g w hw
    funext i
    cases i with
    | none =>
      change ∑ x, g ((Pi.single k 1 : Fin a → R) x) * w x = w k * g 1
      simp [Pi.single_apply, apply_ite g]
    | some i =>
      exact (congrFun hw i).trans ((congrArg (w k * ·) (map_zero g)).trans (mul_zero _)).symm
  obtain ⟨ρ, hρ⟩ := exists_minor (D'.map g₀) (fun w hw ↦ by
    have h₁ : (D.map g₀).mulVec w = 0 := funext fun i ↦ congrFun hw (some i)
    have h₂ := congrFun ((key K g₀ w h₁).symm.trans hw) none
    obtain ⟨c, rfl⟩ := hker w h₁
    have : c = 0 := by simpa [show v k ≠ 0 from hk] using h₂
    simp [this])
  let N := D'.submatrix ρ id
  let e : Fin a → R := fun j ↦ (ρ j).elim 1 fun _ ↦ 0
  refine ⟨N.det, N.adjugate.mulVec e, by rwa [RingHom.map_det], fun R' _ g hδ w hw ↦ ?_⟩
  obtain ⟨u, hu⟩ := hδ
  have h₁ : (N.map g).mulVec w = w k • (g ∘ e) := funext fun j ↦ congrFun (key R' g w hw) (ρ j)
  have h₂ : g ∘ N.adjugate.mulVec e = (N.map g).adjugate.mulVec (g ∘ e) := by
    funext j
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
    exact RingHom.map_mulVec g _ _ j
  have h₃ := congrArg (N.map g).adjugate.mulVec h₁
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_smul, ← h₂, Matrix.smul_mulVec,
    Matrix.one_mulVec, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← hu] at h₃
  refine ⟨u⁻¹.val * w k, ?_⟩
  rw [mul_smul, ← h₃, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

private lemma sec_basicOpen {ι : Type} {L : LineBundle Y ι} (s : Sec L) {i j : ι} {y : Y}
    (hi : y ∈ L.opens i) (h : y ∈ Y.basicOpen (s.f j)) : y ∈ Y.basicOpen (s.f i) := by
  have hj : y ∈ L.opens j := Y.basicOpen_le _ h
  have hij : y ∈ L.opens i ⊓ L.opens j := ⟨hi, hj⟩
  rw [← mem_basicOpen_rs inf_le_left _ hij, s.compat i j, Scheme.basicOpen_mul]
  exact ⟨mem_of_isUnit (Units.isUnit _) hij, (mem_basicOpen_rs inf_le_right _ hij).2 h⟩

private lemma sec_ext {ι : Type} {L : LineBundle Y ι} (s s' : Sec L) {I : Type}
    (V : I → Y.Opens) (c : I → ι) (le : ∀ i, V i ≤ L.opens (c i)) (hV : ∀ y, ∃ i, y ∈ V i)
    (h : ∀ i, rs Y (le i) (s.f (c i)) = rs Y (le i) (s'.f (c i))) : s = s' := by
  have hf : s.f = s'.f := funext fun j ↦ by
    refine Y.sheaf.eq_of_locally_eq' (fun i ↦ L.opens j ⊓ V i) (L.opens j)
      (fun _ ↦ homOfLE inf_le_left) (fun y hy ↦ ?_) _ _ fun i ↦ ?_
    · obtain ⟨i, hi⟩ := hV y
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hy, hi⟩
    · have l : L.opens j ⊓ V i ≤ L.opens j ⊓ L.opens (c i) := inf_le_inf_left _ (le i)
      have e₁ := congrArg (rs Y l) (s.compat j (c i))
      have e₂ := congrArg (rs Y l) (s'.compat j (c i))
      have e₃ := congrArg (rs Y (inf_le_right : L.opens j ⊓ V i ≤ V i)) (h i)
      simp only [map_mul, rs_rs] at e₁ e₂ e₃
      change rs Y _ (s.f j) = rs Y _ (s'.f j)
      rw [e₁, e₂, e₃]
  cases s
  cases s'
  cases hf
  rfl

private lemma sec_ratio {ι : Type} {L : LineBundle Y ι} (s : Sec L)
    (t : ∀ i : ι, Γ(Y, L.opens i)ˣ)
    (ht : ∀ i j, rs Y inf_le_left (t i).val = (transUnit L i j).val * rs Y inf_le_right (t j).val) :
    ∃ ρ : Γ(Y, ⊤), ∀ j, s.f j = rs Y le_top ρ * (t j).val := by
  obtain ⟨ρ, hρ, -⟩ := Y.sheaf.existsUnique_gluing' L.opens ⊤ (fun _ ↦ homOfLE le_top)
    L.cover.ge (fun j ↦ s.f j * (t j)⁻¹.val) (fun i j ↦ by
      change rs Y (inf_le_left : L.opens i ⊓ L.opens j ≤ L.opens i) (s.f i * (t i)⁻¹.val) =
        rs Y (inf_le_right : L.opens i ⊓ L.opens j ≤ L.opens j) (s.f j * (t j)⁻¹.val)
      have e := congrArg (·⁻¹) (Units.ext (ht i j) :
        Units.map (rs Y inf_le_left).toMonoidHom (t i) =
          transUnit L i j * Units.map (rs Y inf_le_right).toMonoidHom (t j))
      rw [mul_inv, ← map_inv, ← map_inv] at e
      have e' : rs Y (inf_le_left : L.opens i ⊓ L.opens j ≤ L.opens i) (t i)⁻¹.val =
          (transUnit L i j)⁻¹.val * rs Y (inf_le_right : L.opens i ⊓ L.opens j ≤ L.opens j)
            (t j)⁻¹.val := by
        simpa [mul_comm] using congrArg Units.val e
      rw [map_mul, map_mul, s.compat i j, e', mul_mul_mul_comm, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, one_mul])
  refine ⟨ρ, fun j ↦ ?_⟩
  have hj : rs Y le_top ρ = s.f j * (t j)⁻¹.val := hρ j
  rw [hj, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

section Loc

variable {ι : Type} {f : X ⟶ Spec (CommRingCat.of R)} {L : LineBundle X ι} (P : SectionMatrix f L)

private def loc (π : X' ⟶ X) (f' : X' ⟶ Spec (CommRingCat.of R')) (v : Fin P.a → R') (i : P.I) :
    Γ(X', π ⁻¹ᵁ P.W i) :=
  ∑ k, cst f' (π ⁻¹ᵁ P.W i) (v k) * (π.app (P.W i)).hom (P.u k i)

private def loc₀ (v : Fin P.a → R) (i : P.I) : Γ(X, P.W i) :=
  ∑ k, cst f (P.W i) (v k) * P.u k i

private lemma loc_smul (π : X' ⟶ X) (f' : X' ⟶ Spec (CommRingCat.of R')) (c : R')
    (v : Fin P.a → R') (i : P.I) :
    loc P π f' (c • v) i = cst f' _ c * loc P π f' v i := by
  simp only [loc, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

private lemma exists_mem (x : X) : ∃ i, x ∈ P.W i :=
  TopologicalSpace.Opens.mem_iSup.1 (P.cover.ge (Set.mem_univ x))

variable {g : R →+* R'} {π : X' ⟶ X} {f' : X' ⟶ Spec (CommRingCat.of R')}
  (h : IsPullback π f' f (Spec.map (CommRingCat.ofHom g)))
include h

private lemma loc_comp (v : Fin P.a → R) (i : P.I) :
    loc P π f' (g ∘ v) i = (π.app (P.W i)).hom (loc₀ P v i) := by
  simp only [loc, loc₀, map_sum, map_mul, app_cst h.w, Function.comp_apply]

private lemma hasFrame_of_loc (v : Fin P.a → R') (hv : (P.D₀.map g).mulVec v = 0)
    (H : ∀ y : X', ∃ i, y ∈ X'.basicOpen (loc P π f' v i)) : HasFrame (L.pull π) := by
  rw [hasFrame_iff_exists_unitSec]
  obtain ⟨E, hE⟩ := P.sec R' g X' π f' h
  have hu : ∀ j, IsUnit ((E ⟨v, hv⟩).f j) := fun j ↦ isUnit_of_basicOpen _ fun y hy ↦ by
    obtain ⟨i, hi⟩ := H y
    refine sec_basicOpen (E ⟨v, hv⟩) (j := P.ch i) hy ?_
    have hmem : y ∈ X'.basicOpen (rs X' (π.preimage_mono (P.le i)) ((E ⟨v, hv⟩).f (P.ch i))) := by
      rw [hE]
      exact hi
    exact (mem_basicOpen_rs (π.preimage_mono (P.le i)) ((E ⟨v, hv⟩).f (P.ch i))
      (X'.basicOpen_le _ hi)).1 hmem
  exact ⟨fun j ↦ (hu j).unit, (E ⟨v, hv⟩).compat⟩

private lemma loc_of_hasFrame (H : HasFrame (L.pull π)) :
    ∃ v : Fin P.a → R', (P.D₀.map g).mulVec v = 0 ∧
      (∀ i, IsUnit (loc P π f' v i)) ∧
      (Function.Surjective f'.appTop.hom →
        ∀ w, (P.D₀.map g).mulVec w = 0 → ∃ c : R', w = c • v) := by
  obtain ⟨E, hE⟩ := P.sec R' g X' π f' h
  obtain ⟨t, ht⟩ := (hasFrame_iff_exists_unitSec (L.pull π)).1 H
  let s : Sec (L.pull π) := ⟨fun i ↦ (t i).val, ht⟩
  obtain ⟨v, hv⟩ := E.surjective s
  have e : ∀ i, loc P π f' v.1 i = rs X' (π.preimage_mono (P.le i)) (t (P.ch i)).val := fun i ↦ by
    refine (hE v i).symm.trans ?_
    rw [hv]
  refine ⟨v.1, v.2, fun i ↦ by rw [e]; exact (t _).isUnit.map _, fun hs w hw ↦ ?_⟩
  obtain ⟨ρ, hρ⟩ := sec_ratio (E ⟨w, hw⟩) t ht
  obtain ⟨c', rfl⟩ := hs ρ
  obtain ⟨c, rfl⟩ :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R')).inv).2 c'
  have hc : (P.D₀.map g).mulVec (c • v.1) = 0 := by rw [Matrix.mulVec_smul, v.2, smul_zero]
  refine ⟨c, congrArg Subtype.val (E.injective (a₁ := ⟨w, hw⟩) (a₂ := ⟨c • v.1, hc⟩) ?_)⟩
  refine sec_ext _ _ (fun i ↦ π ⁻¹ᵁ P.W i) P.ch (fun i ↦ π.preimage_mono (P.le i))
    (fun y ↦ exists_mem P (π y)) fun i ↦ ?_
  refine Eq.trans ?_ ((hE ⟨c • v.1, hc⟩ i).trans (loc_smul P π f' c v.1 i)).symm
  exact (congrArg _ (hρ _)).trans ((map_mul _ _ _).trans (congrArg₂ (· * ·) (rs_rs _ _ _) (e i).symm))

end Loc

/-- **Seesaw criterion:** given a universal section matrix with `f : X ⟶ Spec R` universally closed and surjective,
and a field point `g₀ : R →+* K` with `Function.Bijective f₀.appTop.hom` and `HasFrame (L.pull π₀)`,
there exist `r ∈ R` (`g₀ r ≠ 0`) and a finitely generated ideal `I` of `R` cutting out triviality
of pullbacks of `L` over `D(r)`. -/
theorem seesaw_of_sectionMatrix {ι : Type} (f : X ⟶ Spec (CommRingCat.of R)) (L : LineBundle X ι)
    (hP : Nonempty (SectionMatrix f L)) [UniversallyClosed f] [Surjective f]
    {K : Type} [Field K] (g₀ : R →+* K) {X₀ : Scheme.{0}} {π₀ : X₀ ⟶ X}
    {f₀ : X₀ ⟶ Spec (CommRingCat.of K)}
    (h₀ : IsPullback π₀ f₀ f (Spec.map (CommRingCat.ofHom g₀)))
    (hb : Function.Bijective f₀.appTop.hom) (ht : HasFrame (L.pull π₀)) :
    ∃ (r : R) (I : Ideal R), g₀ r ≠ 0 ∧ I.FG ∧
      ∀ (R' : Type) [CommRing R'] (g : R →+* R') (X' : Scheme.{0}) (π : X' ⟶ X)
        (f' : X' ⟶ Spec (CommRingCat.of R')),
        IsPullback π f' f (Spec.map (CommRingCat.ofHom g)) → IsUnit (g r) →
        (HasFrame (L.pull π) ↔ I ≤ RingHom.ker g) := by
  obtain ⟨P⟩ := hP
  obtain ⟨v, hv, hu, hline⟩ := loc_of_hasFrame P h₀ ht
  let z : Spec (CommRingCat.of K) := (⊥ : PrimeSpectrum K)
  have unit_cst : ∀ (R' : Type) [CommRing R'] (g : R →+* R') (X' : Scheme.{0}) (π : X' ⟶ X)
      (f' : X' ⟶ Spec (CommRingCat.of R')),
      IsPullback π f' f (Spec.map (CommRingCat.ofHom g)) →
      ∀ (c : R') (w : Fin P.a → R'), (∀ i, IsUnit (loc P π f' (c • w) i)) → IsUnit c := by
    intro R' _ g X' π f' h c w H
    by_contra hc
    obtain ⟨m, hm, hcm⟩ := exists_max_ideal_of_mem_nonunits hc
    have : Surjective f' := MorphismProperty.of_isPullback h inferInstance
    obtain ⟨y, hy⟩ := f'.surjective (⟨m, hm.isPrime⟩ : PrimeSpectrum R')
    obtain ⟨i, hi⟩ := exists_mem P (π y)
    have h₁ := H i
    rw [loc_smul] at h₁
    have h₂ := (mem_basicOpen_cst f' _ c hi).1 (mem_of_isUnit (isUnit_of_mul_isUnit_left h₁) hi)
    rw [hy] at h₂
    exact h₂ hcm
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact not_isUnit_zero (unit_cst K g₀ X₀ π₀ f₀ h₀ 0 0 (by rwa [smul_zero]))
  obtain ⟨δ, v₀, hδ, hker⟩ := exists_kernel_vector g₀ P.D₀ v hv0 (hline hb.2)
  let G : X.Opens := ⨆ i, X.basicOpen (loc₀ P v₀ i)
  have hZ : IsClosed (f '' (G : Set X)ᶜ) := f.isClosedMap _ G.isOpen.isClosed_compl
  have hp : Spec.map (CommRingCat.ofHom g₀) z ∈ (f '' (G : Set X)ᶜ)ᶜ := by
    rintro ⟨x, hx, hfx⟩
    obtain ⟨y, rfl, -⟩ := Scheme.exists_preimage_of_isPullback h₀ x z hfx
    obtain ⟨i, hi⟩ := exists_mem P (π₀ y)
    obtain ⟨c, hc⟩ := hker K g₀ hδ.isUnit v hv
    have h₁ := hu i
    rw [hc, loc_smul, loc_comp P h₀] at h₁
    have h₂ := mem_of_isUnit (isUnit_of_mul_isUnit_right h₁) (y := y) hi
    rw [← Scheme.preimage_basicOpen] at h₂
    exact hx (TopologicalSpace.Opens.mem_iSup.2 ⟨i, h₂⟩)
  obtain ⟨_, ⟨r₁, rfl⟩, hr₁, hsub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).exists_subset_of_mem_open hp
      hZ.isOpen_compl
  have hr₁' : g₀ r₁ ≠ 0 := hr₁
  refine ⟨δ * r₁, Ideal.span (Set.range (P.D₀.mulVec v₀)), by rw [map_mul]; exact mul_ne_zero hδ hr₁',
    Submodule.fg_span (Set.finite_range _), fun R' _ g X' π f' h hr ↦ ?_⟩
  rw [map_mul] at hr
  have hI : Ideal.span (Set.range (P.D₀.mulVec v₀)) ≤ RingHom.ker g ↔
      (P.D₀.map g).mulVec (g ∘ v₀) = 0 := by
    rw [Ideal.span_le, Set.range_subset_iff, funext_iff]
    refine forall_congr' fun j ↦ ?_
    rw [← RingHom.map_mulVec]
    rfl
  rw [hI]
  constructor
  · intro H
    obtain ⟨w, hw, hwu, -⟩ := loc_of_hasFrame P h H
    obtain ⟨c, rfl⟩ := hker R' g (isUnit_of_mul_isUnit_left hr) w hw
    rw [Matrix.mulVec_smul] at hw
    exact ((unit_cst R' g X' π f' h c _ hwu).smul_eq_zero).1 hw
  · intro H
    refine hasFrame_of_loc P h _ H fun y ↦ ?_
    have hy : π y ∈ G := by
      by_contra hy
      have e : f (π y) = Spec.map (CommRingCat.ofHom g) (f' y) := congrArg (fun q ↦ q y) h.w
      refine hsub (a := f (π y)) ?_ ⟨π y, hy, rfl⟩
      rw [e]
      change g r₁ ∉ (f' y).asIdeal
      exact fun hm ↦
        (f' y).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm (isUnit_of_mul_isUnit_right hr))
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
    refine ⟨i, ?_⟩
    rw [loc_comp P h, ← Scheme.preimage_basicOpen]
    exact hi

/-- Seesaw from a perfect-complex presentation over the affine base. -/
theorem seesaw {ι : Type} (f : X ⟶ Spec (CommRingCat.of R)) (L : LineBundle X ι)
    (hP : Nonempty (Perf f L)) [UniversallyClosed f] [Surjective f]
    {K : Type} [Field K] (g₀ : R →+* K) {X₀ : Scheme.{0}} {π₀ : X₀ ⟶ X}
    {f₀ : X₀ ⟶ Spec (CommRingCat.of K)}
    (h₀ : IsPullback π₀ f₀ f (Spec.map (CommRingCat.ofHom g₀)))
    (hb : Function.Bijective f₀.appTop.hom) (ht : HasFrame (L.pull π₀)) :
    ∃ (r : R) (I : Ideal R), g₀ r ≠ 0 ∧ I.FG ∧
      ∀ (R' : Type) [CommRing R'] (g : R →+* R') (X' : Scheme.{0}) (π : X' ⟶ X)
        (f' : X' ⟶ Spec (CommRingCat.of R')),
        IsPullback π f' f (Spec.map (CommRingCat.ofHom g)) → IsUnit (g r) →
        (HasFrame (L.pull π) ↔ I ≤ RingHom.ker g) :=
  seesaw_of_sectionMatrix f L (hP.map Perf.toSectionMatrix) g₀ h₀ hb ht

end Seesaw

end New.CubePerf
