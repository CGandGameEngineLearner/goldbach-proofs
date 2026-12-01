import New.Derivatives.Sharpness.TameSquareJets
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Cubing on the tame multiplication-by-three cover

The square descent of `TameSquareJets.lean` (multiplication by two, sign eigenvectors, squares)
needs the residue characteristic to be odd. This file is the same descent on the
multiplication-by-three cover, for residue characteristic different from three — in particular
characteristic two:

* `span_cubeEigenvectors`: simultaneous eigenvectors with cube-root-of-unity eigenvalues span
  every representation of a finite abelian group of exponent three;
* `exists_cube_of_rootEigenvector`: the cube of such an eigenvector of the deck translations
  descends to a section of the cube downstairs;
* `dual_eq_of_same_cube`: a cube detects equality on a first-order neighbourhood of a nonzero
  value;
* `genericallySeparatesTangents_cube`: the cube of an ample symmetric line on an abelian variety
  separates first-order points on a nonempty open;
* `separatesFirstLiftsAt_zero_fourth_of_cube`: a balanced translate of the generically separating
  cube, multiplied by a nonvanishing translate of the primitive section, separates tangent
  vectors at the origin for the **fourth** power.

The statements and proofs follow `TameSquareJets.lean` declaration by declaration; the general
definitions (`GenericallySeparatesTangents`, `SeparatesFirstLiftsAt`, `pullFromQuotient`,
`quotientDeck`) are those of that file and of `QuotientSectionJets.lean`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
namespace New.LevelPrimeJetImage

/-- In residue characteristic different from three, simultaneous eigenvectors whose eigenvalues
are cube roots of unity span every representation of a finite abelian group of exponent three. -/
theorem span_cubeEigenvectors {k H V : Type*} [Field k] [CommGroup H] [Finite H]
    [AddCommGroup V] [Module k V] (three : (3 : k) ≠ 0) {ω : k} (hω : ω ^ 2 + ω + 1 = 0)
    (T : H →* Module.End k V) (tors : ∀ a : H, a * a * a = 1) :
    Submodule.span k {v : V | ∀ a : H, ∃ c : k, c ^ 3 = 1 ∧ T a v = c • v} = ⊤ := by
  classical
  let _ := Fintype.ofFinite H
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have e1 : ω * ω ^ 2 = 1 := by linear_combination hω3
  have e2 : ω ^ 2 * ω ^ 2 = ω := by linear_combination ω * hω3
  let E (s : Finset H) := {v : V | ∀ a ∈ s, ∃ c : k, c ^ 3 = 1 ∧ T a v = c • v}
  have span (s : Finset H) : Submodule.span k (E s) = ⊤ := by
    induction s using Finset.induction_on with
    | empty => simp [E]
    | @insert a s _ ih =>
      apply top_unique
      rw [← ih, Submodule.span_le]
      intro v hv
      have cube (w : V) : T a (T a (T a w)) = w := by
        change (T a * T a * T a) w = w
        rw [← map_mul, ← map_mul, tors, map_one]; rfl
      have comm (b : H) (w : V) : T b (T a w) = T a (T b w) :=
        congrArg (fun f : Module.End k V ↦ f w) ((Commute.all b a).map T).eq
      have old (c₁ c₂ : k) (b : H) (hb : b ∈ s) :
          ∃ c : k, c ^ 3 = 1 ∧ T b (v + c₁ • T a v + c₂ • T a (T a v)) =
            c • (v + c₁ • T a v + c₂ • T a (T a v)) := by
        obtain ⟨c, hc, eq⟩ := hv b hb
        refine ⟨c, hc, ?_⟩
        rw [map_add, map_add, map_smul, map_smul, comm b (T a v), comm b v, eq, map_smul,
          map_smul]
        module
      have m₀ : v + (1 : k) • T a v + (1 : k) • T a (T a v) ∈ E (insert a s) := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · refine ⟨1, one_pow 3, ?_⟩
          rw [map_add, map_add, map_smul, map_smul, cube]
          module
        · exact old 1 1 b hb
      have m₁ : v + ω ^ 2 • T a v + ω • T a (T a v) ∈ E (insert a s) := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · refine ⟨ω, hω3, ?_⟩
          rw [map_add, map_add, map_smul, map_smul, cube]
          have h : ω • (v + ω ^ 2 • T b v + ω • T b (T b v)) =
              ω • v + (ω * ω ^ 2) • T b v + ω ^ 2 • T b (T b v) := by module
          rw [h, e1]
          module
        · exact old (ω ^ 2) ω b hb
      have m₂ : v + ω • T a v + ω ^ 2 • T a (T a v) ∈ E (insert a s) := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · refine ⟨ω ^ 2, by rw [← pow_mul, pow_mul', hω3, one_pow], ?_⟩
          rw [map_add, map_add, map_smul, map_smul, cube]
          have h : ω ^ 2 • (v + ω • T b v + ω ^ 2 • T b (T b v)) =
              ω ^ 2 • v + (ω * ω ^ 2) • T b v + (ω ^ 2 * ω ^ 2) • T b (T b v) := by module
          rw [h, e1, e2]
          module
        · exact old ω (ω ^ 2) b hb
      have all := (Submodule.span k (E (insert a s))).add_mem
        ((Submodule.span k (E (insert a s))).add_mem (Submodule.subset_span m₀)
          (Submodule.subset_span m₁)) (Submodule.subset_span m₂)
      have total : v + (1 : k) • T a v + (1 : k) • T a (T a v) +
          (v + ω ^ 2 • T a v + ω • T a (T a v)) + (v + ω • T a v + ω ^ 2 • T a (T a v)) =
          (3 : k) • v + (ω ^ 2 + ω + 1) • T a v + (ω ^ 2 + ω + 1) • T a (T a v) := by module
      rw [total, hω, zero_smul, zero_smul, add_zero, add_zero] at all
      simpa [smul_smul, three] using (Submodule.span k (E (insert a s))).smul_mem (3 : k)⁻¹ all
  simpa only [E, Finset.mem_univ, forall_const] using span Finset.univ

variable {k H I : Type} [Field k] {A Q : Over (Spec (.of k))}
  (L : LineBundle Q.left I) (q : A ⟶ Q)

private theorem lands_cube {X : Scheme} (x : X ⟶ A.left) (j : Fin 3 → I) :
    LandsIn x (((L.pow 3).pull q.left).opens j) ↔
    ∀ a : Fin 3, LandsIn x ((L.pull q.left).opens (j a)) := by
  simp only [LineBundle.pull_opens, landsIn_preimage, LineBundle.pow, LineBundle.pi_opens,
    landsIn_iInf]

/-- Cube a section upstairs in the pullback of the actual cube downstairs. -/
def pullbackCubeSection (v : (L.pull q.left).H0 k) : ((L.pow 3).pull q.left).H0 k := by
  refine ⟨fun j B x ↦ v.val (j 0) B x * v.val (j 1) B x * v.val (j 2) B x, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro j B C φ x hx
    have h := (lands_cube L q x j).mp hx
    dsimp only
    rw [map_mul, map_mul, v.prop.1.1 _ φ x (h 0), v.prop.1.1 _ φ x (h 1), v.prop.1.1 _ φ x (h 2)]
  · intro i j B x hi hj
    have hi' := (lands_cube L q x i).mp hi
    have hj' := (lands_cube L q x j).mp hj
    dsimp only
    rw [v.prop.1.2 (i 0) (j 0) B x (hi' 0) (hj' 0), v.prop.1.2 (i 1) (j 1) B x (hi' 1) (hj' 1),
      v.prop.1.2 (i 2) (j 2) B x (hi' 2) (hj' 2)]
    simp only [LineBundle.pull_transition, LineBundle.pow, LineBundle.pi_transition,
      Fin.prod_univ_three, PointFn.pull, Pi.mul_apply]
    ring
  · intro j B x hx
    dsimp only
    by_cases h0 : LandsIn x ((L.pull q.left).opens (j 0))
    · by_cases h1 : LandsIn x ((L.pull q.left).opens (j 1))
      · have h2 : ¬ LandsIn x ((L.pull q.left).opens (j 2)) := fun h2 ↦
          hx ((lands_cube L q x j).mpr (Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_succ.2
            ⟨h1, Fin.forall_fin_succ.2 ⟨h2, fun i ↦ i.elim0⟩⟩⟩))
        rw [v.prop.2 _ _ _ h2, mul_zero]
      · rw [v.prop.2 _ _ _ h1, mul_zero, zero_mul]
    · rw [v.prop.2 _ _ _ h0, zero_mul, zero_mul]

/-- Each simultaneous eigenvector with cube-root-of-unity eigenvalues gives an actual section of
the cube downstairs, whose pullback is its cube on every chart of the cover. -/
theorem exists_cube_of_rootEigenvector [Flat q.left] [Surjective q.left] [QuasiCompact q.left]
    (g : H → (A ⟶ A)) (hg : ∀ a, g a ≫ q = q)
    (fibres : ∀ (B : Type) [CommRing B] [IsLocalRing B] (x y : Spec (.of B) ⟶ A.left),
      x ≫ q.left = y ≫ q.left → ∃ h, x ≫ (g h).left = y)
    (s : (L.pull q.left).H0 k)
    (eig : ∀ a, ∃ c : k, c ^ 3 = 1 ∧ quotientDeck L q (g a) (hg a) s = c • s) :
    ∃ t : (L.pow 3).H0 k, pullFromQuotient (L.pow 3) q t = pullbackCubeSection L q s := by
  apply (mem_range_pullFromQuotient_iff_deck_fixed (L.pow 3) q g hg fibres _).mpr
  intro a
  ext j B x
  change s.val (j 0) B (x ≫ (g a).left) * s.val (j 1) B (x ≫ (g a).left) *
      s.val (j 2) B (x ≫ (g a).left) = s.val (j 0) B x * s.val (j 1) B x * s.val (j 2) B x
  obtain ⟨c, hc, eqn⟩ := eig a
  have read (i : I) : s.val i B (x ≫ (g a).left) =
      (Spec.preimage (x ≫ A.hom)).hom c * s.val i B x :=
    congrArg (fun u : (L.pull q.left).H0 k ↦ u.val i B x) eqn
  have unit : (Spec.preimage (x ≫ A.hom)).hom c ^ 3 = 1 := by rw [← map_pow, hc, map_one]
  rw [read, read, read]
  linear_combination (s.val (j 0) B x * s.val (j 1) B x * s.val (j 2) B x) * unit

open CategoryTheory.CartesianMonoidalCategory New.Variety
open scoped MonoidalCategory

/-- On the actual multiplication-by-three cover of an abelian variety,
sections whose cubes descend span the full pulled-back section space. -/
theorem span_descending_cubes_of_three [IsAlgClosed k] [IsAbelianScheme Q]
    {g : ℕ} (dim : SmoothOfRelativeDimension g Q.hom) (three : (3 : k) ≠ 0) :
    let q := (3 : ℕ) • 𝟙 Q
    Submodule.span k {s : (L.pull q.left).H0 k | ∃ t : (L.pow 3).H0 k,
      pullFromQuotient (L.pow 3) q t = pullbackCubeSection L q s} = ⊤ := by
  classical
  let q := (3 : ℕ) • 𝟙 Q
  obtain ⟨isog, et⟩ := finiteEtale_nsmul_of_dimension dim (m := 3) (by simpa using three)
  let : IsIsogeny q := isog
  let : Etale q.left := et
  let I := Ideal.span {(3 : ℤ)}
  let H := Submodule.torsionBySet ℤ (𝟙_ _ ⟶ Q) I
  have triple (T : Over (Spec (.of k))) (x : T ⟶ Q) : x ≫ q = x + x + x := by
    simp only [q, comp_nsmul, Category.comp_id]
    rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]
  have iff (T : Over (Spec (.of k))) (x : T ⟶ Q) :
      x ∈ Submodule.torsionBySet ℤ (T ⟶ Q) I ↔ x ≫ q = 0 := by
    dsimp only [I]
    rw [← Ideal.submodule_span_eq, Submodule.torsionBySet_span_singleton_eq]
    change (3 : ℤ) • x = 0 ↔ x ≫ q = 0
    rw [triple, show (3 : ℤ) = 1 + 1 + 1 by decide, add_zsmul, add_zsmul, one_zsmul]

  obtain ⟨C,j,ker⟩ := exists_finite_kernel_ring (f := q) (inferInstance : IsFinite q.left)
  have := ker.finite
  have := ker.isClosedImmersion
  have : Mono j := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono j.left))
  have rep : Raynaud.RepresentsIdealKernel I j := by
    intro T x
    rw [iff]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (by rw [Category.assoc, ker.comp_eq_zero, comp_zero]),
      ker.exists_comp_eq x⟩
  let e : H ≃ {x : 𝟙_ _ ⟶ Q // x ≫ q = 0} := Equiv.subtypeEquivRight (iff _)
  have : Finite {x : 𝟙_ _ ⟶ Q // x ≫ q = 0} := (WeakNeron.TorsionDegree.finiteKernel_card_le ker).1
  have : Finite H := Finite.of_equiv _ e.symm
  let z : H →+ (𝟙_ _ ⟶ Q) := H.subtype.toAddMonoidHom
  have killed (a : H) : z a ≫ q = 0 := (iff _ _).mp a.prop
  have size : Module.finrank k C ≤ Nat.card H := ((WeakNeron.TorsionDegree.finiteKernel_card_eq ker).symm.trans
    (Nat.card_congr e).symm).le
  have points (K : Type) [Field K] (b : Spec (.of K) ⟶ Spec (.of k))
      (x : Over.mk b ⟶ Q) (hx : x ≫ q = 0) : ∃ a, x = toUnit _ ≫ z a :=
    rep.exhausts_geometricPoints z Subtype.val_injective (fun a ↦ a.prop) size K b x ((iff _ _).mpr hx)
  let D (a : Multiplicative H) := translation (z a.toAdd)
  have d1 : D 1 = 𝟙 Q := by simp [D,translation]
  have dm (a b : Multiplicative H) : D (a*b) = D a ≫ D b := by
    simp [D,translation,comp_add,add_assoc]
  have fixedMap (a : Multiplicative H) : D a ≫ q = q := by simp [D,translation,add_comp,Category.assoc,killed]
  have fibres (B : Type) [CommRing B] [IsLocalRing B] (x y : Spec (.of B) ⟶ Q.left)
      (h : x ≫ q.left = y ≫ q.left) : ∃ a, x ≫ (D a).left = y :=
    (CMGoodReduction.existsUnique_local_deck_translation q z Subtype.val_injective killed points x y h).exists
  have tors (a : Multiplicative H) : a*a*a = 1 := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change z a.toAdd + z a.toAdd + z a.toAdd = 0
    rw [← triple]
    exact killed a.toAdd
  have : NeZero ((3 : ℕ) : k) := ⟨by simpa using three⟩
  obtain ⟨ω, hprim⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k 3
  have hω : ω ^ 2 + ω + 1 = 0 := by
    have h := hprim.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
    linear_combination h
  apply top_unique
  rw [← span_cubeEigenvectors three hω (quotientDeckRep L q D d1 dm fixedMap) tors]
  apply Submodule.span_mono
  exact fun s hs ↦ exists_cube_of_rootEigenvector L q D fixedMap fibres s hs

/-- A cube detects equality on a first-order neighbourhood of a nonzero
value in characteristic different from three. -/
theorem dual_eq_of_same_cube {a b : TrivSqZeroExt k k} (three : (3 : k) ≠ 0)
    (base : a.fst = b.fst) (unit : a.fst ≠ 0) (cube : a ^ 3 = b ^ 3) : a = b := by
  apply TrivSqZeroExt.ext base
  have h := congrArg TrivSqZeroExt.snd cube
  rw [TrivSqZeroExt.snd_pow, TrivSqZeroExt.snd_pow, ← base] at h
  have hc : (3 : k) * a.fst ^ 2 ≠ 0 := mul_ne_zero three (pow_ne_zero _ unit)
  have h' : ((3 : k) * a.fst ^ 2) * a.snd = ((3 : k) * a.fst ^ 2) * b.snd := by
    simpa [nsmul_eq_mul, smul_eq_mul, mul_assoc] using h
  exact mul_left_cancel₀ hc h'

private def sectionValue {B : Type} [CommRing B] [Algebra k B] (i : I) (x : specOver k B ⟶ Q) :
    L.H0 k →ₗ[k] B where
  toFun t := t.val i _ x.left
  map_add' _ _ := rfl
  map_smul' a t := by
    rw [H0_smul, x.w, RingHom.id_apply, Algebra.smul_def]
    simp [specOver]

/-- A finite test of ratios also tests any pair in the linear span of its
sections, over the ring of dual numbers or any commutative coefficient algebra. -/
private theorem cross_eq_of_mem_span {B V : Type*} [CommRing B] [Algebra k B]
    [AddCommGroup V] [Module k V] (a b : V →ₗ[k] B) (S : Set V)
    (test : ∀ v ∈ S, ∀ w ∈ S, a v * b w = b v * a w)
    {v w : V} (hv : v ∈ Submodule.span k S) (hw : w ∈ Submodule.span k S) :
    a v * b w = b v * a w := by
  have linear (v : V) (hv : v ∈ S) : a v * b w = b v * a w := by
    induction hw using Submodule.span_induction with
    | mem w hw => exact test _ hv _ hw
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp [mul_add,h₁,h₂]
    | smul c _ _ h => simp [h]
  induction hv using Submodule.span_induction with
  | mem v hv => exact linear _ hv
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [add_mul,h₁,h₂]
  | smul c _ _ h => simp [h]

/-- On any open where the chosen sections are nonvanishing, equality of the
downstairs cube ratios forces equality of all ratios in the span upstairs. -/
theorem cross_eq_of_downstairs_cubes (three : (3 : k) ≠ 0) (i : I)
    (x y : specOver k (TrivSqZeroExt k k) ⟶ A)
    (base : specMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ x.left =
      specMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ y.left)
    (hx : LandsIn x.left ((L.pull q.left).opens i)) (hy : LandsIn y.left ((L.pull q.left).opens i))
    (S : Set ((L.pull q.left).H0 k))
    (down : S → (L.pow 3).H0 k)
    (cube : ∀ s : S, pullFromQuotient (L.pow 3) q (down s) = pullbackCubeSection L q s.val)
    (unit : ∀ s ∈ S, (s.val i _ x.left).fst ≠ 0)
    (same : ∀ a b : S,
      (down a).val (fun _ ↦ i) _ (x ≫ q).left * (down b).val (fun _ ↦ i) _ (y ≫ q).left =
      (down a).val (fun _ ↦ i) _ (y ≫ q).left * (down b).val (fun _ ↦ i) _ (x ≫ q).left)
    {v w : (L.pull q.left).H0 k} (hv : v ∈ Submodule.span k S) (hw : w ∈ Submodule.span k S) :
    v.val i _ x.left * w.val i _ y.left = v.val i _ y.left * w.val i _ x.left := by
  apply cross_eq_of_mem_span (sectionValue (L.pull q.left) i x) (sectionValue (L.pull q.left) i y) S _ hv hw
  intro u hu t ht
  change u.val i _ x.left * t.val i _ y.left = u.val i _ y.left * t.val i _ x.left
  have red (s : (L.pull q.left).H0 k) : (s.val i _ x.left).fst = (s.val i _ y.left).fst := by
    let φ := CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom
    exact ((s.prop.1.1 i φ x.left hx).symm.trans (congrArg (s.val i _) base)).trans (s.prop.1.1 i φ y.left hy)
  apply dual_eq_of_same_cube three
  · simp only [TrivSqZeroExt.fst_mul,red]
  · change (u.val i _ x.left).fst * (t.val i _ y.left).fst ≠ 0
    rw [← red t]
    exact mul_ne_zero (unit _ hu) (unit _ ht)
  let a : S := ⟨u,hu⟩
  let b : S := ⟨t,ht⟩
  have su := cube a
  have st := cube b
  have read (s : (L.pull q.left).H0 k) (v : (L.pow 3).H0 k)
      (eqn : pullFromQuotient (L.pow 3) q v = pullbackCubeSection L q s)
      (z : specOver k (TrivSqZeroExt k k) ⟶ A) :
      v.val (fun _ ↦ i) _ (z ≫ q).left = s.val i _ z.left * s.val i _ z.left * s.val i _ z.left :=
    congrArg (fun u : ((L.pow 3).pull q.left).H0 k ↦ u.val (fun _ ↦ i) _ z.left) eqn
  have h := same a b
  rw [read _ _ su x, read _ _ st y, read _ _ su y, read _ _ st x] at h
  linear_combination h

private theorem exists_unit_section_open [IsReduced Q.left] (s : L.H0 k) (hs : s ≠ 0) :
    ∃ (j : I) (U : Q.left.Opens), (U : Set Q.left).Nonempty ∧ U ≤ L.opens j ∧
      ∀ (B : CommRingCat) (x : Spec B ⟶ Q.left), LandsIn x U → IsUnit (s.val j B x) := by
  choose r hr using fun i ↦ (s.prop.1.1 i).exists_ofSection
  have ne : ∃ i, r i ≠ 0 := by
    by_contra! hz
    apply hs
    apply H0_ext
    intro i _ _ B x hx
    rw [← hr i B x hx, hz, map_zero]
    rfl
  obtain ⟨j,hj⟩ := ne
  refine ⟨j, Q.left.basicOpen (r j), ?_, Q.left.basicOpen_le _, fun B x hx ↦ ?_⟩
  · simpa [Set.nonempty_iff_ne_empty] using hj
  · have lands := hx.mono (Q.left.basicOpen_le (r j))
    rw [← hr j B x lands]
    exact (PointFn.landsIn_basicOpen lands (r j)).mp hx

private theorem exists_dual_lift [Etale q.left] (y : specOver k (TrivSqZeroExt k k) ⟶ Q)
    (a : Spec (.of k) ⟶ A.left) (ha : a ≫ q.left = sqZeroReduction k k ≫ y.left) :
    ∃ x : specOver k (TrivSqZeroExt k k) ⟶ A, sqZeroReduction k k ≫ x.left = a ∧ x ≫ q = y := by
  obtain ⟨U,z,hit,chart⟩ := exists_isEtaleChart (a (IsLocalRing.closedPoint k))
    ((Etale.iff_smoothOfRelativeDimension_zero _).mp (inferInstance : Etale q.left))
  obtain ⟨x,⟨red,_⟩,_⟩ := chart (ψ := CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)
    a (fun i : Fin 0 ↦ i.elim0) (landsIn_iff_mem.mpr hit) ha (funext fun i ↦ i.elim0)
  let x' : specOver k (TrivSqZeroExt k k) ⟶ A := Over.homMk x.left (by
    calc
      _ = x.left ≫ q.left ≫ Q.hom := by rw [q.w]
      _ = _ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Q.hom) (show x.left ≫ q.left = y.left from x.w)).trans y.w))
  exact ⟨x',red,Over.OverMorphism.ext x.w⟩

/-- On the actual étale multiplication cover, tangent separation by the pullback
descends generically to the cube downstairs. -/
theorem genericallySeparatesTangents_of_descending_cubes [IsAlgClosed k] [IsIntegral A.left] [Etale q.left]
    (three : (3 : k) ≠ 0) (test : GenericallySeparatesTangents (L.pull q.left))
    (span : Submodule.span k {s : (L.pull q.left).H0 k | ∃ t : (L.pow 3).H0 k,
      pullFromQuotient (L.pow 3) q t = pullbackCubeSection L q s} = ⊤) :
    GenericallySeparatesTangents (L.pow 3) := by
  classical
  obtain ⟨i,U,S,hU,nU,separates⟩ := test
  let E := {s : (L.pull q.left).H0 k | ∃ t : (L.pow 3).H0 k,
    pullFromQuotient (L.pow 3) q t = pullbackCubeSection L q s}
  have all : Submodule.span k (E \ {0}) = ⊤ := Submodule.span_sdiff_singleton_zero.trans span
  obtain ⟨T,hT,hS⟩ := Submodule.subset_span_finite_of_subset_span (s := E \ {0}) (t := S)
    (by rw [all]; exact fun _ _ ↦ Submodule.mem_top)
  obtain ⟨W,hW,nW,units⟩ := exists_common_unit_open (L.pull q.left) i U hU nU T
    (fun t ht ↦ (hT ht).2)
  let V : Q.left.Opens := ⟨q.left '' (W : Set A.left), q.left.isOpenMap _ W.isOpen⟩
  have vi : V ≤ (L.pow 3).opens (fun _ ↦ i) := by
    rintro y ⟨x,hx,rfl⟩
    change _ ∈ ⨅ _ : Fin 3, L.opens i
    simpa using hU (hW hx)
  let down (t : T) := (hT t.property).1.choose
  let D := Finset.univ.image down
  have dmem (t : T) : down t ∈ D := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨fun _ ↦ i,V,D,vi,nW.image _,?_⟩
  intro x y hx _ base cross
  have hit : (sqZeroReduction k k ≫ x.left) (IsLocalRing.closedPoint k) ∈ V :=
    landsIn_iff_mem.mp (hx.comp _)
  obtain ⟨a,ha,eqn⟩ := hit
  obtain ⟨r,hr⟩ := exists_point_over (W.ι ≫ q.left) (t := sqZeroReduction k k ≫ x.left)
    ⟨⟨a,ha⟩,eqn⟩
  let r₀ := r ≫ W.ι
  have rx : r₀ ≫ q.left = sqZeroReduction k k ≫ x.left := (Category.assoc _ _ _).trans hr
  have ry : r₀ ≫ q.left = sqZeroReduction k k ≫ y.left := rx.trans base
  obtain ⟨X, hX, Xq⟩ := exists_dual_lift q x r₀ rx
  obtain ⟨Y, hY, Yq⟩ := exists_dual_lift q y r₀ ry
  have rW : LandsIn r₀ W := fun _ _ ↦ (r _).property
  have up (v : specOver k (TrivSqZeroExt k k) ⟶ A) (hv : sqZeroReduction k k ≫ v.left = r₀) :
      LandsIn v.left W := isSqZeroExt_fstHom.landsIn_of_comp (hv ▸ rW)
  have XW := up X hX
  have YW := up Y hY
  have same : X = Y := by
    apply separates X Y (XW.mono hW) (YW.mono hW) (hX.trans hY.symm)
    intro a ha b hb
    apply cross_eq_of_downstairs_cubes L q three i X Y (hX.trans hY.symm)
      (XW.mono (hW.trans hU)) (YW.mono (hW.trans hU)) (T : Set _) down
      (fun t ↦ (hT t.prop).1.choose_spec) (fun t ht ↦
        (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp (units t ht _ _ XW)).ne_zero) _ (hS ha) (hS hb)
    intro u v
    rw [Xq,Yq]
    exact cross _ (dmem u) _ (dmem v)
  exact Xq.symm.trans ((congrArg (· ≫ q) same).trans Yq)

/-- The cube of an ample symmetric line on an abelian variety in characteristic different from
three separates first-order points on a nonempty open. Iterating the tame cube descent removes
the unspecified projectivity threshold. -/
theorem genericallySeparatesTangents_cube [IsAlgClosed k] [IsAbelianScheme Q]
    {g : ℕ} (dim : SmoothOfRelativeDimension g Q.hom) (three : (3 : k) ≠ 0)
    (par : L.picClass.ParallelogramLaw (A := Q))
    (high : ∃ b : ℕ, ∀ m ≥ b, ∃ (J : Type) (_ : Finite J) (V : LineBundle Q.left J),
      V.picClass = m • L.picClass ∧ V.IsProjEmbedding Q.hom) :
    GenericallySeparatesTangents (L.pow 3) := by
  have : IsIntegral Q.left := IsAbelianScheme.isIntegral_over_field Q
  let q := (3 : ℕ) • 𝟙 Q
  let : Etale q.left := (finiteEtale_nsmul_of_dimension dim (m := 3) (by simpa using three)).2
  have step (m : ℕ) (test : GenericallySeparatesTangents (L.pow (3^(m+2)))) :
      GenericallySeparatesTangents (L.pow (3^(m+1))) := by
    let N := L.pow (3^m)
    have pulled : (N.pull q.left).picClass = (L.pow (3^(m+2))).picClass := by
      rw [← Pic.pull_picClass, show N.picClass = (3^m) • L.picClass from LineBundle.picClass_pow ..,
        map_nsmul, pull_nsmul_eq_sq_smul par, LineBundle.picClass_pow, smul_smul, pow_add]
    have source := genericallySeparatesTangents_of_class (N.pull q.left) _ pulled test
    have cubed := genericallySeparatesTangents_of_descending_cubes N q three source
      (span_descending_cubes_of_three N dim three)
    apply genericallySeparatesTangents_of_class _ _ _ cubed
    rw [LineBundle.picClass_pow,LineBundle.picClass_pow,show N.picClass = _ from LineBundle.picClass_pow ..,
      smul_smul, pow_succ',Nat.mul_comm 3]
  have descend (m : ℕ) : GenericallySeparatesTangents (L.pow (3^(m+1))) → GenericallySeparatesTangents (L.pow 3) := by
    induction m with
    | zero => simp
    | succ m ih => exact fun test ↦ ih (step m test)
  obtain ⟨b,embed⟩ := high
  obtain ⟨J,_,V,cls,emb⟩ := embed (3^(b+1)) ((Nat.le_of_lt (show b < 3^b from Nat.lt_pow_self (by norm_num))).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ b)))
  apply descend b
  exact genericallySeparatesTangents_of_class _ V ((LineBundle.picClass_pow ..).trans cls.symm)
    (genericallySeparatesTangents_of_embedding V emb)

private def tensorSection {J : Type} (N : LineBundle Q.left J) (s : L.H0 k) (t : N.H0 k) :
    (L.mul N).H0 k := by
  refine ⟨fun j B x ↦ s.val j.1 B x * t.val j.2 B x, ⟨⟨?_,?_⟩,?_⟩⟩
  · intro j B C φ x hx
    obtain ⟨h₁,h₂⟩ := landsIn_inf.mp hx
    dsimp only
    rw [map_mul,s.prop.1.1 _ φ x h₁,t.prop.1.1 _ φ x h₂]
  · intro i j B x hi hj
    obtain ⟨hi₁,hi₂⟩ := landsIn_inf.mp hi
    obtain ⟨hj₁,hj₂⟩ := landsIn_inf.mp hj
    dsimp only
    rw [s.prop.1.2 i.1 j.1 B x hi₁ hj₁,t.prop.1.2 i.2 j.2 B x hi₂ hj₂]
    exact mul_mul_mul_comm _ _ _ _
  · intro j B x miss
    by_cases h : LandsIn x (L.opens j.1)
    · exact mul_eq_zero_of_right _ (t.prop.2 _ _ _ (fun h' ↦ miss (landsIn_inf.mpr ⟨h,h'⟩)))
    · exact mul_eq_zero_of_left (s.prop.2 _ _ _ h) _

/-- A balanced translate of the generically separating cube, multiplied by
a nonvanishing translate of the primitive section, separates tangent vectors of the fourth
power at the original zero section. -/
theorem separatesFirstLiftsAt_zero_fourth_of_cube [IsAlgClosed k] [IsAbelianScheme Q]
    (par : L.picClass.ParallelogramLaw (A := Q))
    (s : L.H0 k) (hs : s ≠ 0) (test : GenericallySeparatesTangents (L.pow 3)) :
    SeparatesFirstLiftsAt (L.pow 4) 0 := by
  have : IsIntegral Q.left := IsAbelianScheme.isIntegral_over_field Q
  obtain ⟨i,U,S,hU,nU,separates⟩ := test
  obtain ⟨j,W,nW,hW,unit⟩ := exists_unit_section_open L s hs
  let g := ((3 : ℕ) • 𝟙 Q) ≫ (-𝟙 Q)
  have : IsIso (-𝟙 Q) := ⟨-𝟙 Q, by simp [AddGrpObj.comp_neg], by simp [AddGrpObj.comp_neg]⟩
  have : Surjective ((3 : ℕ) • 𝟙 Q).left := IsAbelianScheme.nsmul_surjective 3 (by decide)
  have onto : Function.Surjective g.left := (show Surjective (((3 : ℕ) • 𝟙 Q).left ≫ (-𝟙 Q).left) by infer_instance).1
  have hit := nonempty_preirreducible_inter U.isOpen (g.left ⁻¹ᵁ W).isOpen nU (nW.preimage onto)
  obtain ⟨a,ha⟩ := exists_point_mem Q (U ⊓ (g.left ⁻¹ᵁ W)).isOpen.isLocallyClosed hit
  have atA : LandsIn a.left (U ⊓ (g.left ⁻¹ᵁ W)) := landsIn_iff_mem.mpr (by
    simpa [Subsingleton.elim (IsLocalRing.closedPoint k) (default : Spec (.of k))] using ha)
  obtain ⟨pos,neg⟩ := landsIn_inf.mp atA
  let t := translation a
  let r := translation (-((3:ℕ) • a))
  have oa : (0 : 𝟙_ _ ⟶ Q) ≫ t = a := by simp [t,translation,comp_add]
  have ob : (0 : 𝟙_ _ ⟶ Q) ≫ r = a ≫ g := by
    simp [g,r,translation,comp_add,comp_nsmul,AddGrpObj.comp_neg]
  have atT : LandsIn (0 : 𝟙_ _ ⟶ Q).left (t.left ⁻¹ᵁ U) :=
    landsIn_preimage.mpr (by change LandsIn ((0 : 𝟙_ _ ⟶ Q) ≫ t).left U; rwa [oa])
  have atR : LandsIn (0 : 𝟙_ _ ⟶ Q).left (r.left ⁻¹ᵁ W) :=
    landsIn_preimage.mpr (by change LandsIn ((0 : 𝟙_ _ ⟶ Q) ≫ r).left W; rw [ob]; exact landsIn_preimage.mp neg)
  let N := (L.pull r.left).mul ((L.pow 3).pull t.left)
  have cls : (L.pow 4).picClass = N.picClass := by
    symm
    simpa only [N,LineBundle.picClass_mul,← Pic.pull_picClass,LineBundle.picClass_pow,map_nsmul,
      Pic.atPoint,r,t] using
      (ERH.VacuumDescent.CubicalFibreModel.balanced_translate_class L par a 3)
  obtain ⟨F,u,frame,read⟩ := exists_isSectionLift (N := L.pow 4) (L := N) (𝟙 Q)
    (by rw [Over.id_left,Pic.pull_id]; exact cls)
  let mult (v : (L.pow 3).H0 k) : (L.pow 4).H0 k :=
    F (tensorSection _ _ (pullFromQuotient L r s) (pullFromQuotient (L.pow 3) t v))
  obtain ⟨e,he⟩ := (L.pow 4).exists_landsIn (0 : 𝟙_ _ ⟶ Q).left
  refine ⟨e,he,?_⟩
  intro x y hx hy cross
  have within (z : specOver k (TrivSqZeroExt k k) ⟶ Q)
      (red : sqZeroReduction k k ≫ z.left = (0 : 𝟙_ _ ⟶ Q).left)
      (V : Q.left.Opens) (atO : LandsIn (0 : 𝟙_ _ ⟶ Q).left V) : LandsIn z.left V :=
    isSqZeroExt_fstHom.landsIn_of_comp (red ▸ atO)
  let factor (z : specOver k (TrivSqZeroExt k k) ⟶ Q) := u (e,j,i) _ z.left * s.val j _ (z ≫ r).left
  have values (z : specOver k (TrivSqZeroExt k k) ⟶ Q)
      (red : sqZeroReduction k k ≫ z.left = (0 : 𝟙_ _ ⟶ Q).left) :
      IsUnit (factor z) ∧ ∀ v : (L.pow 3).H0 k, (mult v).val e _ z.left =
        factor z * v.val i _ (z ≫ t).left := by
    have hr : LandsIn (z ≫ r).left W := landsIn_preimage.mp (within z red _ atR)
    have ht : LandsIn (z ≫ t).left U := landsIn_preimage.mp (within z red _ atT)
    have hn : LandsIn z.left (N.opens (j,i)) := landsIn_inf.mpr
      ⟨landsIn_preimage.mpr (hr.mono hW),landsIn_preimage.mpr (ht.mono hU)⟩
    have hn' : LandsIn (z.left ≫ 𝟙 Q.left) (N.opens (j,i)) := by simpa using hn
    have hc := within z red _ he
    have coordinate : IsUnit (u (e,(j,i)) _ z.left) :=
      frame.2 (e,(j,i)) _ z.left (landsIn_inf.mpr ⟨hc, landsIn_preimage.mpr hn'⟩)
    have scalar : IsUnit (s.val j _ (z ≫ r).left) := unit _ _ hr
    refine ⟨coordinate.mul scalar,fun v ↦ ?_⟩
    let sv : N.H0 k := tensorSection _ _ (pullFromQuotient L r s) (pullFromQuotient (L.pow 3) t v)
    have h := read sv e (j,i) _ z.left hc hn'
    rw [Over.id_left,Category.comp_id] at h
    change (mult v).val e _ z.left = u (e,(j,i)) _ z.left *
      (s.val j _ (z ≫ r).left * v.val i _ (z ≫ t).left) at h
    exact h.trans (mul_assoc ..).symm
  obtain ⟨ux,vx⟩ := values x hx
  obtain ⟨uy,vy⟩ := values y hy
  have eqt : x ≫ t = y ≫ t := by
    have xt : LandsIn (x ≫ t).left U := landsIn_preimage.mp (within x hx _ atT)
    have yt : LandsIn (y ≫ t).left U := landsIn_preimage.mp (within y hy _ atT)
    apply separates (x ≫ t) (y ≫ t) xt yt
    · simp only [Over.comp_left,← Category.assoc,hx,hy]
    intro v _ w _
    have h := cross (mult v) (mult w)
    rw [vx,vy,vy,vx] at h
    apply (ux.mul uy).mul_right_inj.mp
    calc
      _ = _ := by ring
      _ = _ := h
      _ = _ := by ring
  exact (cancel_mono t).mp eqt

end New.LevelPrimeJetImage
