import New.Derivatives.Sharpness.WildQuotientPowers
import Lib.CM.EtaleKernelSections
import Lib.GroupScheme.Raynaud.IdealKernelBaseChange
import Lib.Shimura.AbelianScheme.CMRationalDivisionPoints

/-! # Squaring on the tame multiplication-by-two cover -/

noncomputable section

open AlgebraicGeometry CategoryTheory
namespace New.LevelPrimeJetImage

/-- In residue characteristic different from two, simultaneous sign eigenvectors
span every representation of a finite elementary abelian two-group. -/
theorem span_signEigenvectors {k H V : Type*} [Field k] [CommGroup H] [Finite H]
    [AddCommGroup V] [Module k V] (two : (2 : k) ≠ 0)
    (T : H →* Module.End k V) (invol : ∀ a : H, a*a = 1) :
    Submodule.span k {v : V | ∀ a : H, T a v = v ∨ T a v = -v} = ⊤ := by
  classical
  let _ := Fintype.ofFinite H
  let E (s : Finset H) := {v : V | ∀ a ∈ s, T a v = v ∨ T a v = -v}
  have span (s : Finset H) : Submodule.span k (E s) = ⊤ := by
    induction s using Finset.induction_on with
    | empty => simp [E]
    | @insert a s _ ih =>
      apply top_unique
      rw [← ih, Submodule.span_le]
      intro v hv
      have inv : T a (T a v) = v := by
        change (T a * T a) v = v
        rw [← map_mul, invol, map_one]; rfl
      have comm (b : H) : T b (T a v) = T a (T b v) :=
        congrArg (fun f : Module.End k V ↦ f v) ((Commute.all b a).map T).eq
      have plus : v + T a v ∈ E (insert a s) := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact Or.inl (by rw [map_add, inv, add_comm])
        rcases hv b hb with h | h
        · exact Or.inl (by rw [map_add, comm, h])
        · exact Or.inr (by rw [map_add, comm, h, map_neg, neg_add])
      have minus : v - T a v ∈ E (insert a s) := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact Or.inr (by rw [map_sub, inv, neg_sub])
        rcases hv b hb with h | h
        · exact Or.inl (by rw [map_sub, comm, h])
        · exact Or.inr (by rw [map_sub, comm, h, map_neg]; abel)
      have both := (Submodule.span k (E (insert a s))).add_mem (Submodule.subset_span plus)
        (Submodule.subset_span minus)
      rw [show v + T a v + (v - T a v) = (2:k) • v by rw [two_smul]; abel] at both
      simpa [smul_smul, two] using (Submodule.span k (E (insert a s))).smul_mem (2:k)⁻¹ both
  simpa only [E, Finset.mem_univ, forall_const] using span Finset.univ

variable {k H I : Type} [Field k] {A Q : Over (Spec (.of k))}
  (L : LineBundle Q.left I) (q : A ⟶ Q)

private theorem lands_square {X : Scheme} (x : X ⟶ A.left) (j : Fin 2 → I) :
    LandsIn x (((L.pow 2).pull q.left).opens j) ↔
    LandsIn x ((L.pull q.left).opens (j 0)) ∧ LandsIn x ((L.pull q.left).opens (j 1)) := by
  simp only [LineBundle.pull_opens, landsIn_preimage, LineBundle.pow, LineBundle.pi_opens,
    landsIn_iInf, Fin.forall_fin_two]

/-- Square a section upstairs in the pullback of the actual square downstairs. -/
def pullbackSquareSection (v : (L.pull q.left).H0 k) : ((L.pow 2).pull q.left).H0 k := by
  refine ⟨fun j B x ↦ v.val (j 0) B x * v.val (j 1) B x, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro j B C φ x hx
    obtain ⟨h₀, h₁⟩ := (lands_square L q x j).mp hx
    dsimp only
    rw [map_mul, v.prop.1.1 _ φ x h₀, v.prop.1.1 _ φ x h₁]
  · intro i j B x hi hj
    obtain ⟨hi₀, hi₁⟩ := (lands_square L q x i).mp hi
    obtain ⟨hj₀, hj₁⟩ := (lands_square L q x j).mp hj
    dsimp only
    rw [v.prop.1.2 (i 0) (j 0) B x hi₀ hj₀, v.prop.1.2 (i 1) (j 1) B x hi₁ hj₁]
    simp [LineBundle.pull_transition, LineBundle.pow, Fin.prod_univ_two, PointFn.pull, mul_mul_mul_comm]
  · intro j B x hx
    dsimp only
    by_cases h : LandsIn x ((L.pull q.left).opens (j 0))
    · rw [v.prop.2 _ _ _ (fun h' ↦ hx ((lands_square L q x j).mpr ⟨h,h'⟩)), mul_zero]
    · rw [v.prop.2 _ _ _ h, zero_mul]

/-- Each simultaneous sign eigenvector gives an actual section of the square
downstairs, whose pullback is its square on every chart of the cover. -/
theorem exists_square_of_signEigenvector [Flat q.left] [Surjective q.left] [QuasiCompact q.left]
    (g : H → (A ⟶ A)) (hg : ∀ a, g a ≫ q = q)
    (fibres : ∀ (B : Type) [CommRing B] [IsLocalRing B] (x y : Spec (.of B) ⟶ A.left),
      x ≫ q.left = y ≫ q.left → ∃ h, x ≫ (g h).left = y)
    (s : (L.pull q.left).H0 k)
    (eig : ∀ a, quotientDeck L q (g a) (hg a) s = s ∨ quotientDeck L q (g a) (hg a) s = -s) :
    ∃ t : (L.pow 2).H0 k, pullFromQuotient (L.pow 2) q t = pullbackSquareSection L q s := by
  apply (mem_range_pullFromQuotient_iff_deck_fixed (L.pow 2) q g hg fibres _).mpr
  intro a
  ext j B x
  change s.val (j 0) B (x ≫ (g a).left) * s.val (j 1) B (x ≫ (g a).left) =
    s.val (j 0) B x * s.val (j 1) B x
  rcases eig a with pos | neg
  · have read (i : I) : s.val i B (x ≫ (g a).left) = s.val i B x :=
      congrArg (fun u : (L.pull q.left).H0 k ↦ u.val i B x) pos
    rw [read,read]
  · have read (i : I) : s.val i B (x ≫ (g a).left) = -s.val i B x :=
      congrArg (fun u : (L.pull q.left).H0 k ↦ u.val i B x) neg
    rw [read,read,neg_mul_neg]

open CategoryTheory.CartesianMonoidalCategory New.Variety
open scoped MonoidalCategory

/-- On the actual multiplication-by-two cover of an abelian variety,
sections whose squares descend span the full pulled-back section space. -/
theorem span_descending_squares_of_two [IsAlgClosed k] [IsAbelianScheme Q]
    {g : ℕ} (dim : SmoothOfRelativeDimension g Q.hom) (two : (2 : k) ≠ 0) :
    let q := (2 : ℕ) • 𝟙 Q
    Submodule.span k {s : (L.pull q.left).H0 k | ∃ t : (L.pow 2).H0 k,
      pullFromQuotient (L.pow 2) q t = pullbackSquareSection L q s} = ⊤ := by
  classical
  let q := (2 : ℕ) • 𝟙 Q
  obtain ⟨isog, et⟩ := finiteEtale_nsmul_of_dimension dim (m := 2) (by simpa using two)
  let : IsIsogeny q := isog
  let : Etale q.left := et
  let I := Ideal.span {(2 : ℤ)}
  let H := Submodule.torsionBySet ℤ (𝟙_ _ ⟶ Q) I
  have iff (T : Over (Spec (.of k))) (x : T ⟶ Q) :
      x ∈ Submodule.torsionBySet ℤ (T ⟶ Q) I ↔ x ≫ q = 0 := by
    dsimp only [I]
    rw [← Ideal.submodule_span_eq, Submodule.torsionBySet_span_singleton_eq]
    change (2 : ℤ) • x = 0 ↔ x ≫ q = 0
    rw [show (2 : ℤ) = 1 + 1 by decide, add_zsmul, one_zsmul]
    simp only [q,two_nsmul,comp_add,Category.comp_id]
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
  have inv (a : Multiplicative H) : a*a = 1 := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change z a.toAdd + z a.toAdd = 0
    simpa only [q,two_nsmul,comp_add,Category.comp_id] using killed a.toAdd
  apply top_unique
  rw [← span_signEigenvectors two (quotientDeckRep L q D d1 dm fixedMap) inv]
  apply Submodule.span_mono
  exact fun s hs ↦ exists_square_of_signEigenvector L q D fixedMap fibres s hs

/-- A square detects equality on a first-order neighbourhood of a nonzero
value in odd characteristic. -/
theorem dual_eq_of_same_square {a b : TrivSqZeroExt k k} (two : (2:k) ≠ 0)
    (base : a.fst = b.fst) (unit : a.fst ≠ 0) (square : a^2 = b^2) : a = b := by
  have h : IsUnit (a+b) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by
    change IsUnit (a.fst + b.fst)
    rw [← base, ← two_mul]
    exact (mul_ne_zero two unit).isUnit)
  apply sub_eq_zero.mp
  apply h.mul_left_eq_zero.mp
  linear_combination square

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
downstairs square ratios forces equality of all ratios in the span upstairs.
All four evaluations belong to the same dual-number test. -/
theorem cross_eq_of_downstairs_squares (two : (2:k) ≠ 0) (i : I)
    (x y : specOver k (TrivSqZeroExt k k) ⟶ A)
    (base : specMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ x.left =
      specMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ y.left)
    (hx : LandsIn x.left ((L.pull q.left).opens i)) (hy : LandsIn y.left ((L.pull q.left).opens i))
    (S : Set ((L.pull q.left).H0 k))
    (down : S → (L.pow 2).H0 k)
    (square : ∀ s : S, pullFromQuotient (L.pow 2) q (down s) = pullbackSquareSection L q s.val)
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
  apply dual_eq_of_same_square two
  · simp only [TrivSqZeroExt.fst_mul,red]
  · change (u.val i _ x.left).fst * (t.val i _ y.left).fst ≠ 0
    rw [← red t]
    exact mul_ne_zero (unit _ hu) (unit _ ht)
  let a : S := ⟨u,hu⟩
  let b : S := ⟨t,ht⟩
  have su := square a
  have st := square b
  have read (s : (L.pull q.left).H0 k) (v : (L.pow 2).H0 k)
      (eqn : pullFromQuotient (L.pow 2) q v = pullbackSquareSection L q s)
      (z : specOver k (TrivSqZeroExt k k) ⟶ A) :
      v.val (fun _ ↦ i) _ (z ≫ q).left = s.val i _ z.left * s.val i _ z.left :=
    congrArg (fun u : ((L.pow 2).pull q.left).H0 k ↦ u.val (fun _ ↦ i) _ z.left) eqn
  have h := same a b
  simpa only [read _ _ su,read _ _ st,pow_two,mul_mul_mul_comm] using h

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

/-- Shrink the given chart once so every member of a finite family of nonzero
sections is a unit on every test ring there. -/
theorem exists_common_unit_open [IsIntegral Q.left] (i : I) (U : Q.left.Opens) (hU : U ≤ L.opens i)
    (hU' : (U : Set Q.left).Nonempty) (S : Finset (L.H0 k)) (nonzero : ∀ s ∈ S, s ≠ 0) :
    ∃ V : Q.left.Opens, V ≤ U ∧ (V : Set Q.left).Nonempty ∧ ∀ s ∈ S, ∀ (B : CommRingCat)
      (x : Spec B ⟶ Q.left), LandsIn x V → IsUnit (s.val i B x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨U,le_rfl,hU',by simp⟩
  | @insert s S _ ih =>
    obtain ⟨V,hV,hV',units⟩ := ih (fun t ht ↦ nonzero t (Finset.mem_insert_of_mem ht))
    obtain ⟨j,W,hW,hW',unit⟩ := exists_unit_section_open L s (nonzero s (Finset.mem_insert_self _ _))
    refine ⟨V ⊓ W, inf_le_left.trans hV, (W.isOpen.dense hW).inter_open_nonempty _ V.isOpen hV', ?_⟩
    intro t ht B x hx
    obtain ⟨hxV,hxW⟩ := landsIn_inf.mp hx
    rcases Finset.mem_insert.mp ht with rfl | ht
    · have hi := hxV.mono (hV.trans hU)
      have hj := hxW.mono hW'
      rw [t.prop.1.2 i j B x hi hj]
      exact (L.isUnit_transition hi hj).mul (unit B x hxW)
    · exact units _ ht B x hxV

/-- Finitely many sections of the named line distinguish first-order lifts
of the same geometric point on a single nonempty trivializing open. -/
def GenericallySeparatesTangents : Prop :=
  ∃ (i : I) (U : Q.left.Opens) (S : Finset (L.H0 k)), U ≤ L.opens i ∧
    (U : Set Q.left).Nonempty ∧ ∀ (x y : specOver k (TrivSqZeroExt k k) ⟶ Q),
      LandsIn x.left U → LandsIn y.left U →
      specMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ x.left =
        specMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ y.left →
      (∀ a ∈ S, ∀ b ∈ S, a.val i _ x.left * b.val i _ y.left =
        a.val i _ y.left * b.val i _ x.left) → x = y

/-- The coordinates of a projective embedding separate all first-order lifts
on any one nonempty standard chart. -/
theorem genericallySeparatesTangents_of_embedding [Finite I] [AddObj Q] (emb : L.IsProjEmbedding Q.hom) :
    GenericallySeparatesTangents L := by
  classical
  let _ := Fintype.ofFinite I
  let o := (0 : 𝟙_ _ ⟶ Q).left
  obtain ⟨i, hi⟩ := L.exists_landsIn o
  let v := coordSection emb.isLinearSystem
  let S := Finset.univ.image v
  have mem (a : I) : v a ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  refine ⟨i,L.opens i,S,le_rfl,⟨_,landsIn_iff_mem.mp hi⟩,?_⟩
  intro x y hx hy _ cross
  apply Over.OverMorphism.ext
  apply emb.eq_of_transition_eq hx hy _ (x.w.trans y.w.symm)
  intro a
  have h := cross (v a) (mem a) (v i) (mem i)
  simpa only [v,coordSection_val, L.transition_self i _ x.left hx, L.transition_self i _ y.left hy,
    mul_one] using h

/-- Changing the representative of the Picard class multiplies all coordinates
by the same unit and preserves generic tangent separation. -/
theorem genericallySeparatesTangents_of_class [IsIntegral Q.left] [AddObj Q]
    {J : Type} (N : LineBundle Q.left J) (cls : L.picClass = N.picClass)
    (test : GenericallySeparatesTangents N) : GenericallySeparatesTangents L := by
  classical
  obtain ⟨i,U,S,subset,nonempty,separates⟩ := test
  obtain ⟨f,u,frame,read⟩ := exists_isSectionLift (L := N) (N := L) (𝟙 Q)
    (by rw [Over.id_left,Pic.pull_id]; exact cls)
  obtain ⟨j,hj⟩ := L.exists_landsIn (0 : 𝟙_ _ ⟶ Q).left
  have nj : (L.opens j : Set Q.left).Nonempty := ⟨_, landsIn_iff_mem.mp hj⟩
  refine ⟨j,U ⊓ L.opens j,S.image f,inf_le_right,(L.opens j).isOpen.dense nj |>.inter_open_nonempty _ U.isOpen nonempty,?_⟩
  intro x y hx hy base cross
  obtain ⟨hxU,hxj⟩ := landsIn_inf.mp hx
  obtain ⟨hyU,hyj⟩ := landsIn_inf.mp hy
  apply separates x y hxU hyU base
  intro a ha b hb
  have eval (z : specOver k (TrivSqZeroExt k k) ⟶ Q) (hj : LandsIn z.left (L.opens j))
      (hU : LandsIn z.left U) (s : N.H0 k) :
      (f s).val j _ z.left = u (j,i) _ z.left * s.val i _ z.left := by
    simpa only [Over.id_left,Category.comp_id] using read s j i _ z.left hj
      (show LandsIn (z.left ≫ (𝟙 Q.left)) (N.opens i) by simpa using hU.mono subset)
  have un (z : specOver k (TrivSqZeroExt k k) ⟶ Q) (hj : LandsIn z.left (L.opens j))
      (hU : LandsIn z.left U) : IsUnit (u (j,i) _ z.left) :=
    frame.2 (j,i) _ z.left (landsIn_inf.mpr ⟨hj, by simpa using hU.mono subset⟩)
  have h := cross _ (Finset.mem_image_of_mem f ha) _ (Finset.mem_image_of_mem f hb)
  rw [eval x hxj hxU,eval y hyj hyU,eval y hyj hyU,eval x hxj hxU] at h
  apply ((un x hxj hxU).mul (un y hyj hyU)).mul_right_inj.mp
  calc
    _ = _ := by ring
    _ = _ := h
    _ = _ := by ring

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

/-- On the actual étale multiplication cover, tangent separation by a power
of degree four descends generically to a power of degree two. -/
theorem genericallySeparatesTangents_of_descending_squares [IsAlgClosed k] [IsIntegral A.left] [Etale q.left]
    (two : (2 : k) ≠ 0) (test : GenericallySeparatesTangents (L.pull q.left))
    (span : Submodule.span k {s : (L.pull q.left).H0 k | ∃ t : (L.pow 2).H0 k,
      pullFromQuotient (L.pow 2) q t = pullbackSquareSection L q s} = ⊤) :
    GenericallySeparatesTangents (L.pow 2) := by
  classical
  obtain ⟨i,U,S,hU,nU,separates⟩ := test
  let E := {s : (L.pull q.left).H0 k | ∃ t : (L.pow 2).H0 k,
    pullFromQuotient (L.pow 2) q t = pullbackSquareSection L q s}
  have all : Submodule.span k (E \ {0}) = ⊤ := Submodule.span_sdiff_singleton_zero.trans span
  obtain ⟨T,hT,hS⟩ := Submodule.subset_span_finite_of_subset_span (s := E \ {0}) (t := S)
    (by rw [all]; exact fun _ _ ↦ Submodule.mem_top)
  obtain ⟨W,hW,nW,units⟩ := exists_common_unit_open (L.pull q.left) i U hU nU T
    (fun t ht ↦ (hT ht).2)
  let V : Q.left.Opens := ⟨q.left '' (W : Set A.left), q.left.isOpenMap _ W.isOpen⟩
  have vi : V ≤ (L.pow 2).opens (fun _ ↦ i) := by
    rintro y ⟨x,hx,rfl⟩
    change _ ∈ ⨅ _ : Fin 2, L.opens i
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
    apply cross_eq_of_downstairs_squares L q two i X Y (hX.trans hY.symm)
      (XW.mono (hW.trans hU)) (YW.mono (hW.trans hU)) (T : Set _) down
      (fun t ↦ (hT t.prop).1.choose_spec) (fun t ht ↦
        (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp (units t ht _ _ XW)).ne_zero) _ (hS ha) (hS hb)
    intro u v
    rw [Xq,Yq]
    exact cross _ (dmem u) _ (dmem v)
  exact Xq.symm.trans ((congrArg (· ≫ q) same).trans Yq)

/-- The square of an ample symmetric line on an abelian variety in odd
characteristic separates first-order points on a nonempty open. Iterating the
tame square descent removes the unspecified projectivity threshold. -/
theorem genericallySeparatesTangents_square [IsAlgClosed k] [IsAbelianScheme Q]
    {g : ℕ} (dim : SmoothOfRelativeDimension g Q.hom) (two : (2 : k) ≠ 0)
    (par : L.picClass.ParallelogramLaw (A := Q))
    (high : ∃ b : ℕ, ∀ m ≥ b, ∃ (J : Type) (_ : Finite J) (V : LineBundle Q.left J),
      V.picClass = m • L.picClass ∧ V.IsProjEmbedding Q.hom) :
    GenericallySeparatesTangents (L.pow 2) := by
  have : IsIntegral Q.left := IsAbelianScheme.isIntegral_over_field Q
  let q := (2 : ℕ) • 𝟙 Q
  let : Etale q.left := (finiteEtale_nsmul_of_dimension dim (m := 2) (by simpa using two)).2
  have step (m : ℕ) (test : GenericallySeparatesTangents (L.pow (2^(m+2)))) :
      GenericallySeparatesTangents (L.pow (2^(m+1))) := by
    let N := L.pow (2^m)
    have pulled : (N.pull q.left).picClass = (L.pow (2^(m+2))).picClass := by
      rw [← Pic.pull_picClass, show N.picClass = (2^m) • L.picClass from LineBundle.picClass_pow ..,
        map_nsmul, pull_nsmul_eq_sq_smul par, LineBundle.picClass_pow, smul_smul, pow_add]
    have source := genericallySeparatesTangents_of_class (N.pull q.left) _ pulled test
    have squared := genericallySeparatesTangents_of_descending_squares N q two source
      (span_descending_squares_of_two N dim two)
    apply genericallySeparatesTangents_of_class _ _ _ squared
    rw [LineBundle.picClass_pow,LineBundle.picClass_pow,show N.picClass = _ from LineBundle.picClass_pow ..,
      smul_smul, pow_succ',Nat.mul_comm 2]
  have descend (m : ℕ) : GenericallySeparatesTangents (L.pow (2^(m+1))) → GenericallySeparatesTangents (L.pow 2) := by
    induction m with
    | zero => simp
    | succ m ih => exact fun test ↦ ih (step m test)
  obtain ⟨b,embed⟩ := high
  obtain ⟨J,_,V,cls,emb⟩ := embed (2^(b+1)) ((Nat.le_of_lt (show b < 2^b from Nat.lt_two_pow_self)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ b)))
  apply descend b
  exact genericallySeparatesTangents_of_class _ V ((LineBundle.picClass_pow ..).trans cls.symm)
    (genericallySeparatesTangents_of_embedding V emb)

/-- A fixed set of first lifts at a specified residue point is determined by
cross products of global section coordinates in one chart containing the point. -/
def SeparatesFirstLiftsAt (o : 𝟙_ (Over (Spec (.of k))) ⟶ Q) : Prop :=
  ∃ j : I, LandsIn o.left (L.opens j) ∧ ∀ x y : specOver k (TrivSqZeroExt k k) ⟶ Q,
    sqZeroReduction k k ≫ x.left = o.left → sqZeroReduction k k ≫ y.left = o.left →
    (∀ a b : L.H0 k, a.val j _ x.left * b.val j _ y.left =
      a.val j _ y.left * b.val j _ x.left) → x = y

/-- Cross-product determination of first lifts implies the section-ratio
tangent test used on the marked chart. A unit section fixes the denominator. -/
theorem tangentRatioTest_of_separatesFirstLiftsAt [AddObj Q] (test : SeparatesFirstLiftsAt L 0)
    (gen : ∀ (j : I), LandsIn (0 : 𝟙_ _ ⟶ Q).left (L.opens j) →
      ∃ t : L.H0 k, (t.val j _ (0 : 𝟙_ _ ⟶ Q).left) ≠ 0)
    (v : specOver k (TrivSqZeroExt k k) ⟶ Q)
    (red : sqZeroReduction k k ≫ v.left = (0 : 𝟙_ _ ⟶ Q).left)
    (kill : ∀ (a b : L.H0 k) (j : I), LandsIn v.left (L.opens j) →
      IsUnit (b.val j _ v.left) → (a.val j _ v.left * Ring.inverse (b.val j _ v.left)).snd = 0) :
    v = 0 := by
  let Z := specOver k (TrivSqZeroExt k k)
  let o := (0 : 𝟙_ _ ⟶ Q).left
  let z : Z ⟶ Q := 0
  let π := specMap (algebraMap k (TrivSqZeroExt k k))
  have zmap : z.left = π ≫ o := by
    have h : (Over.homMk π (by simp [π,Z,specOver]) : Z ⟶ 𝟙_ _) ≫ (0 : 𝟙_ _ ⟶ Q) = 0 := comp_zero _
    exact congrArg Over.Hom.left h.symm
  have idk : sqZeroReduction k k ≫ π = 𝟙 _ := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp,← Spec.map_id]
    congr 1
  have redz : sqZeroReduction k k ≫ z.left = o := by rw [zmap,← Category.assoc,idk,Category.id_comp]
  obtain ⟨i,hi,check⟩ := test
  have hv : LandsIn v.left (L.opens i) := isSqZeroExt_fstHom.landsIn_of_comp (red ▸ hi)
  have fst (a : L.H0 k) : (a.val i _ v.left).fst = a.val i _ o := by
    have r := (a.prop.1.1 i (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) v.left hv).symm
    exact r.trans (congrArg (a.val i _) red)
  have zeroVal (a : L.H0 k) : a.val i _ z.left = algebraMap k (TrivSqZeroExt k k) (a.val i _ o) := by
    rw [zmap]
    exact a.prop.1.1 i (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k))) o hi
  obtain ⟨t,ht⟩ := gen i hi
  have u : IsUnit (t.val i _ v.left) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    (isUnit_iff_ne_zero.mpr (by rw [fst]; exact ht))
  let d := Ring.inverse (t.val i _ v.left)
  have ud : IsUnit d := by obtain ⟨c,hc⟩ := u; dsimp [d]; rw [← hc,Ring.inverse_unit]; exact c⁻¹.isUnit
  apply check v z red redz
  intro a b
  apply ud.mul_right_inj.mp
  rw [show d * (a.val i _ v.left * b.val i _ z.left) = (a.val i _ v.left * d) * b.val i _ z.left by ring,
    show d * (a.val i _ z.left * b.val i _ v.left) = (b.val i _ v.left * d) * a.val i _ z.left by ring]
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_mul,fst,zeroVal]
    change (a.val i _ o * d.fst) * b.val i _ o = (b.val i _ o * d.fst) * a.val i _ o
    ring
  · have ad := kill a t i hv u
    have bd := kill b t i hv u
    change (a.val i _ v.left * d).fst * (b.val i _ z.left).snd +
      (a.val i _ v.left * d).snd * (b.val i _ z.left).fst =
      (b.val i _ v.left * d).fst * (a.val i _ z.left).snd +
      (b.val i _ v.left * d).snd * (a.val i _ z.left).fst
    rw [show (a.val i _ v.left * d).snd = 0 from ad,show (b.val i _ v.left * d).snd = 0 from bd,
      zeroVal,zeroVal]
    have scalar (c : k) : ((algebraMap k (TrivSqZeroExt k k)) c).snd = 0 := rfl
    simp [scalar]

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

/-- A balanced translate of the generically separating square, multiplied by
a nonvanishing translate of the primitive section, separates cubic tangent
vectors at the original zero section. -/
theorem separatesFirstLiftsAt_zero_cube_of_square [IsAlgClosed k] [IsAbelianScheme Q]
    (par : L.picClass.ParallelogramLaw (A := Q))
    (s : L.H0 k) (hs : s ≠ 0) (test : GenericallySeparatesTangents (L.pow 2)) :
    SeparatesFirstLiftsAt (L.pow 3) 0 := by
  have : IsIntegral Q.left := IsAbelianScheme.isIntegral_over_field Q
  obtain ⟨i,U,S,hU,nU,separates⟩ := test
  obtain ⟨j,W,nW,hW,unit⟩ := exists_unit_section_open L s hs
  let g := ((2 : ℕ) • 𝟙 Q) ≫ (-𝟙 Q)
  have : IsIso (-𝟙 Q) := ⟨-𝟙 Q, by simp [AddGrpObj.comp_neg], by simp [AddGrpObj.comp_neg]⟩
  have : Surjective ((2 : ℕ) • 𝟙 Q).left := IsAbelianScheme.nsmul_surjective 2 (by decide)
  have onto : Function.Surjective g.left := (show Surjective (((2 : ℕ) • 𝟙 Q).left ≫ (-𝟙 Q).left) by infer_instance).1
  have hit := nonempty_preirreducible_inter U.isOpen (g.left ⁻¹ᵁ W).isOpen nU (nW.preimage onto)
  obtain ⟨a,ha⟩ := exists_point_mem Q (U ⊓ (g.left ⁻¹ᵁ W)).isOpen.isLocallyClosed hit
  have atA : LandsIn a.left (U ⊓ (g.left ⁻¹ᵁ W)) := landsIn_iff_mem.mpr (by
    simpa [Subsingleton.elim (IsLocalRing.closedPoint k) (default : Spec (.of k))] using ha)
  obtain ⟨pos,neg⟩ := landsIn_inf.mp atA
  let t := translation a
  let r := translation (-((2:ℕ) • a))
  have oa : (0 : 𝟙_ _ ⟶ Q) ≫ t = a := by simp [t,translation,comp_add]
  have ob : (0 : 𝟙_ _ ⟶ Q) ≫ r = a ≫ g := by
    simp [g,r,translation,comp_add,comp_nsmul,AddGrpObj.comp_neg]
  have atT : LandsIn (0 : 𝟙_ _ ⟶ Q).left (t.left ⁻¹ᵁ U) :=
    landsIn_preimage.mpr (by change LandsIn ((0 : 𝟙_ _ ⟶ Q) ≫ t).left U; rwa [oa])
  have atR : LandsIn (0 : 𝟙_ _ ⟶ Q).left (r.left ⁻¹ᵁ W) :=
    landsIn_preimage.mpr (by change LandsIn ((0 : 𝟙_ _ ⟶ Q) ≫ r).left W; rw [ob]; exact landsIn_preimage.mp neg)
  let N := (L.pull r.left).mul ((L.pow 2).pull t.left)
  have cls : (L.pow 3).picClass = N.picClass := by
    symm
    simpa only [N,LineBundle.picClass_mul,← Pic.pull_picClass,LineBundle.picClass_pow,map_nsmul,
      Pic.atPoint,r,t] using
      (ERH.VacuumDescent.CubicalFibreModel.balanced_translate_class L par a 2)
  obtain ⟨F,u,frame,read⟩ := exists_isSectionLift (N := L.pow 3) (L := N) (𝟙 Q)
    (by rw [Over.id_left,Pic.pull_id]; exact cls)
  let mult (v : (L.pow 2).H0 k) : (L.pow 3).H0 k :=
    F (tensorSection _ _ (pullFromQuotient L r s) (pullFromQuotient (L.pow 2) t v))
  obtain ⟨e,he⟩ := (L.pow 3).exists_landsIn (0 : 𝟙_ _ ⟶ Q).left
  refine ⟨e,he,?_⟩
  intro x y hx hy cross
  have within (z : specOver k (TrivSqZeroExt k k) ⟶ Q)
      (red : sqZeroReduction k k ≫ z.left = (0 : 𝟙_ _ ⟶ Q).left)
      (V : Q.left.Opens) (atO : LandsIn (0 : 𝟙_ _ ⟶ Q).left V) : LandsIn z.left V :=
    isSqZeroExt_fstHom.landsIn_of_comp (red ▸ atO)
  let factor (z : specOver k (TrivSqZeroExt k k) ⟶ Q) := u (e,j,i) _ z.left * s.val j _ (z ≫ r).left
  have values (z : specOver k (TrivSqZeroExt k k) ⟶ Q)
      (red : sqZeroReduction k k ≫ z.left = (0 : 𝟙_ _ ⟶ Q).left) :
      IsUnit (factor z) ∧ ∀ v : (L.pow 2).H0 k, (mult v).val e _ z.left =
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
    let sv : N.H0 k := tensorSection _ _ (pullFromQuotient L r s) (pullFromQuotient (L.pow 2) t v)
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

/-- A generated Picard representative gives a unit reading in each chart at
the specified rational point. -/
theorem exists_unit_section_of_generated_class {J : Type} (V : LineBundle Q.left J)
    (cls : L.picClass = V.picClass) (gen : V.IsLinearSystem) (o : 𝟙_ _ ⟶ Q)
    (i : I) (hi : LandsIn o.left (L.opens i)) : ∃ t : L.H0 k, t.val i _ o.left ≠ 0 := by
  obtain ⟨j,hj⟩ := V.exists_landsIn o.left
  obtain ⟨F,u,frame,read⟩ := exists_isSectionLift (L := V) (N := L) (𝟙 Q) (by simpa using cls)
  have hj' : LandsIn (o.left ≫ 𝟙 Q.left) (V.opens j) := by simpa using hj
  have h := read (coordSection gen j) i j _ o.left hi hj'
  change (F (coordSection gen j)).val i _ o.left = u (i,j) _ o.left *
    V.transition j j _ (o.left ≫ 𝟙 _) at h
  rw [Category.comp_id,V.transition_self _ _ _ hj,mul_one] at h
  exact ⟨_,h ▸ (frame.2 (i,j) _ o.left (landsIn_inf.mpr ⟨hi,hj'⟩)).ne_zero⟩

end New.LevelPrimeJetImage
