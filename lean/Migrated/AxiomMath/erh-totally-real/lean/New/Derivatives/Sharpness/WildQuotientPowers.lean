import New.Derivatives.Sharpness.EtaleLevelLine
import New.Derivatives.Vacuum.SpecialFibreThetaAction
import Lib.Shimura.WeakNeron.TorsionPolarization.ConstantProjectiveMatrices

/-! # Effective lines on a wild étale quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory
namespace New.LevelPrimeJetImage

/-- A finite commuting family of unipotent deck operators has a common nonzero
fixed vector. The section space may have infinite dimension. -/
theorem exists_nonzero_fixed_of_wild {k H V : Type*} [Field k] [CommGroup H] [Finite H]
    [AddCommGroup V] [Module k V] (p : ℕ) [ExpChar k p] (T : H →* Module.End k V)
    (tors : ∀ a : H, ∃ m : ℕ, a ^ (p ^ m) = 1) (u : V) (hu : u ≠ 0) :
    ∃ v : V, v ≠ 0 ∧ ∀ a, T a v = v := by
  classical
  have : Nontrivial V := ⟨u, 0, hu⟩
  have : Nontrivial (Module.End k V) := inferInstance
  have : ExpChar (Module.End k V) p := expChar_of_injective_algebraMap
    (algebraMap k (Module.End k V)).injective p
  let _ := Fintype.ofFinite H
  have finite (s : Finset H) : ∃ v : V, v ≠ 0 ∧ ∀ a ∈ s, T a v = v := by
    induction s using Finset.induction_on with
    | empty => exact ⟨u, hu, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨v, hv, fixed⟩ := ih
      let D := T a - 1
      obtain ⟨m, hm⟩ := tors a
      have zero : D ^ (p ^ m) = 0 := by
        dsimp [D]
        rw [sub_pow_expChar_pow_of_commute p m (Commute.one_right _), ← map_pow, hm, map_one, one_pow, sub_self]
      have van : ∃ n : ℕ, (D ^ n) v = 0 := ⟨p ^ m, by rw [zero]; rfl⟩
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find van) (by
        intro h
        have h0 := Nat.find_spec van
        rw [h, pow_zero] at h0
        exact hv h0)
      have last : (D ^ n) v ≠ 0 := Nat.find_min van (by omega)
      have stop := Nat.find_spec van
      rw [hn, pow_succ'] at stop
      change T a ((D ^ n) v) - (D ^ n) v = 0 at stop
      refine ⟨(D ^ n) v, last, fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact sub_eq_zero.mp stop
      have commute : Commute (T b) D := ((Commute.all b a).map T).sub_right (Commute.one_right _)
      exact (congrArg (fun f : Module.End k V ↦ f v) (commute.pow_right n).eq).trans
        (congrArg (D ^ n) (fixed b hb))
  obtain ⟨v, hv, fixed⟩ := finite Finset.univ
  exact ⟨v, hv, fun a ↦ fixed a (Finset.mem_univ a)⟩

variable {k H I : Type} [Field k] [CommGroup H] [Finite H] {A Q : Over (Spec (.of k))}
  (M : LineBundle Q.left I) (q : A ⟶ Q) [Flat q.left] [Surjective q.left] [QuasiCompact q.left]
  (g : H → (A ⟶ A)) (g1 : g 1 = 𝟙 A) (gm : ∀ a b, g (a*b) = g a ≫ g b) (hg : ∀ a, g a ≫ q = q)
  (p : ℕ) [ExpChar k p] (tors : ∀ a : H, ∃ m : ℕ, a ^ (p ^ m) = 1)
  (fibres : ∀ (B : Type) [CommRing B] [IsLocalRing B] (x y : Spec (.of B) ⟶ A.left),
    x ≫ q.left = y ≫ q.left → ∃ h, x ≫ (g h).left = y)

include g1 gm hg tors fibres in
/-- Effectivity descends through a constant abelian p-cover in characteristic p.
The section downstairs belongs to the specified line itself in degree one. -/
theorem exists_section_ne_zero_of_wild_pullback
    (v : (M.pull q.left).H0 k) (hv : v ≠ 0) : ∃ w : M.H0 k, w ≠ 0 := by
  obtain ⟨s, hs, fixed⟩ := exists_nonzero_fixed_of_wild p (quotientDeckRep M q g g1 gm hg) tors v hv
  obtain ⟨w, rfl⟩ := (mem_range_pullFromQuotient_iff_deck_fixed M q g hg fibres s).mpr fixed
  exact ⟨w, fun h ↦ hs (by rw [h, map_zero])⟩

open CategoryTheory.CartesianMonoidalCategory

private theorem nonzero_section_of_frame {J : Type} (L : LineBundle A.left J) [AddObj A]
    {u : J → PointFn A.left} (frame : L.IsFrame u) : ∃ s : L.H0 k, s ≠ 0 := by
  choose r hr using fun j ↦ (frame.1.1 j).exists_ofSection
  let v (j : J) := PointFn.ofSection (r j)
  have sec : L.IsSection v := by
    refine ⟨fun _ ↦ PointFn.isRegularOn_ofSection _, fun i j B t hi hj ↦ ?_⟩
    exact (hr i B t hi).trans ((frame.1.2 i j B t hi hj).trans (congrArg (_ * ·) (hr j B t hj).symm))
  let s : L.H0 k := ⟨v, sec, fun j _ _ h ↦ PointFn.ofSection_eq_zero h _⟩
  let o := (0 : 𝟙_ _ ⟶ A).left
  obtain ⟨i, hi⟩ := L.exists_landsIn o
  exact ⟨s, fun h ↦ (frame.2 i _ o hi).ne_zero ((hr i _ o hi).symm.trans
    (congrArg (fun w : L.H0 k ↦ w.val i _ o) h))⟩

include g1 gm hg tors fibres in
/-- Pullback on the Picard group along a constant wild cover is injective when
global functions upstairs are constant. A fixed nonzero section of a trivial
pullback is an everywhere nonvanishing scalar multiple of its frame. -/
theorem picPull_injective_of_wild [AddObj A] (const : HasConstFunctions A.hom) :
    Function.Injective (Pic.pull q.left) := by
  apply (injective_iff_map_eq_zero _).2
  intro c hc
  obtain ⟨J, L, rfl⟩ := c.exists_picClass_eq
  let N := L.pull q.left
  obtain ⟨u, frame⟩ := N.exists_isFrame_of_picClass_eq_zero hc
  obtain ⟨v, hv⟩ := nonzero_section_of_frame N frame
  obtain ⟨s, hs, fixed⟩ := exists_nonzero_fixed_of_wild p (quotientDeckRep L q g g1 gm hg) tors v hv
  obtain ⟨w, rfl⟩ := (mem_range_pullFromQuotient_iff_deck_fixed L q g hg fibres s).mpr fixed
  let s := pullFromQuotient L q w
  obtain ⟨f, hf⟩ := frame.exists_eq_mul s.prop.1
  let o := (0 : 𝟙_ _ ⟶ A).left
  let a := PointFn.ofSection f _ o
  have scalar (B : CommRingCat) (x : Spec B ⟶ A.left) :
      (Spec.preimage (x ≫ A.hom)).hom a = PointFn.ofSection f B x := by
    simp [a, o, ← PointFn.isRegularOn_ofSection _ _, const f _ _ x]
  have ha : a ≠ 0 := by
    intro hz
    apply hs
    apply Variety.H0_ext
    intro j _ _ B x hx
    change s.val j B x = 0
    rw [hf j B x hx, Pi.mul_apply, Pi.mul_apply, ← scalar, hz, map_zero, zero_mul]
  have nonvanish : N.IsFrame s.val := by
    refine ⟨s.prop.1, fun j B x hx ↦ ?_⟩
    rw [hf j B x hx, Pi.mul_apply, Pi.mul_apply, ← scalar]
    exact (ha.isUnit.map _).mul (frame.2 j B x hx)
  obtain ⟨w', hw'⟩ := LineBundle.exists_isFrame_of_fpqc q.left nonvanish (fun j B x y xy _ ↦ by
    change w.val j B (x ≫ q.left) = w.val j B (y ≫ q.left)
    rw [xy])
  have one : (LineBundle.one : LineBundle Q.left Unit).IsFrame 1 := by
    simp [LineBundle.IsFrame, LineBundle.IsSection, PointFn.IsRegularOn]
  exact (LineBundle.picClass_eq_iff.2 ⟨_, hw'.mul one.inv⟩).trans LineBundle.picClass_one

include g1 gm hg tors fibres in
/-- Parallelogram descends from the pullback of the specified quotient line.
The field cube law on the quotient and faithfulness on Picard classes give
symmetry before taking powers. -/
theorem parallelogramLaw_of_wild_pullback [IsAlgClosed k] [IsAbelianScheme A] [IsAbelianScheme Q]
    [IsAdditive q] (const : HasConstFunctions A.hom)
    (par : (M.pull q.left).picClass.ParallelogramLaw (A := A)) : M.picClass.ParallelogramLaw (A := Q) := by
  apply Pic.ParallelogramLaw.of_cubeLaw_of_isSymmetric
    (WeakNeron.TorsionPolarization.field_cube_of_constantProjectiveSectionMatrix
      WeakNeron.TorsionPolarization.constantProjectiveSectionMatrix k Q _)
  apply Pic.isSymmetric_of_pull_neg
  apply picPull_injective_of_wild q g g1 gm hg p tors fibres const
  have comm : q.left ≫ (-𝟙 Q).left = (-𝟙 A).left ≫ q.left := by
    simp [← Over.comp_left, AddGrpObj.neg_comp, AddGrpObj.comp_neg]
  rw [← Pic.pull_comp, comm, Pic.pull_comp, Pic.pull_picClass]
  simpa [Pic.atPoint, Pic.pull_picClass] using par.isSymmetric (𝟙 A)

include g1 gm hg tors fibres in
/-- Every power of degree at least two of the same descended line has a finite
basepoint-free linear system, when the symmetric pullback has a nonzero section. -/
theorem exists_linearSystem_power_of_wild_pullback [IsAlgClosed k] [IsAbelianScheme A] [IsAbelianScheme Q]
    [IsAdditive q] (const : HasConstFunctions A.hom)
    (par : (M.pull q.left).picClass.ParallelogramLaw (A := A))
    (v : (M.pull q.left).H0 k) (hv : v ≠ 0) (d : ℕ) (hd : 2 ≤ d) :
    ∃ (J : Type) (_ : Finite J) (W : LineBundle Q.left J), (M.pow d).picClass = W.picClass ∧ W.IsLinearSystem := by
  obtain ⟨s, hs⟩ := exists_section_ne_zero_of_wild_pullback M q g g1 gm hg p tors fibres v hv
  have law := parallelogramLaw_of_wild_pullback M q g g1 gm hg p tors fibres const par
  obtain ⟨J, fin, sec, regular, gen⟩ := ERH.VacuumDescent.CubicalFibreModel.exists_generators_power_of_parallelogram
    M law s hs (m := d-1) (by omega)
  have deg : d-1+1 = d := by omega
  obtain ⟨f, cls, _⟩ := (M.pow (d-1+1)).exists_picClass_eq_pull_hyperplane (𝟙 Q.left) regular
    (fun i K _ t ↦ by simpa using gen i K t)
  exact ⟨J, fin, _, deg ▸ cls, ProjSpace.isLinearSystem_hyperplaneBundle.pull f⟩

omit [Flat q.left] in
open CategoryTheory.Limits in
/-- If a generated class pulls back to a projective embedding through a
surjection, its coordinate map is finite. Each standard chart is therefore
affine and all sufficiently high powers of this very class embed. -/
theorem projective_powers_of_generated_pullback {J K : Type} [Finite J] [Finite K]
    [IsProper Q.hom] [IsIntegral Q.left] (W : LineBundle Q.left J) (lin : W.IsLinearSystem)
    (V : LineBundle A.left K) (emb : V.IsProjEmbedding A.hom)
    (cls : (W.pull q.left).picClass = V.picClass) :
    ∃ b : ℕ, ∀ m ≥ b, ∃ (T : Type) (_ : Finite T) (L : LineBundle Q.left T),
      L.picClass = m • W.picClass ∧ L.IsProjEmbedding Q.hom := by
  let Z := Over.mk (Y := ProjSpace J ⨯ Spec (.of k)) (prod.snd : _ ⟶ Spec (.of k))
  obtain ⟨f, base, co⟩ := lin.exists_hom_projSpace Q.hom
  let F : Q ⟶ Z := Over.homMk f base
  have : IsProper (prod.snd : ProjSpace J ⨯ Spec (.of k) ⟶ _) := isProjEmbedding_projSpace.isProper
  have : IsSeparated Z.hom := inferInstanceAs (IsSeparated (prod.snd : ProjSpace J ⨯ Spec (.of k) ⟶ _))
  have proper : IsProper f := by
    have : IsProper (f ≫ prod.snd) := base ▸ inferInstanceAs (IsProper Q.hom)
    exact IsProper.of_comp f prod.snd
  let c := Pic.pull (prod.fst : Z.left ⟶ ProjSpace J) (ProjSpace.hyperplaneBundle J).picClass
  have fc : Pic.pull f c = W.picClass := by
    change (Pic.pull f) ((Pic.pull prod.fst) _) = _
    rw [Pic.pull_picClass, Pic.pull_picClass, co]
  have : LocallyQuasiFinite (q ≫ F).left := Variety.locallyQuasiFinite_of_pull_picClass emb
    (m := 1) one_ne_zero (c := c) (by rw [Over.comp_left, Pic.pull_comp, one_smul]; exact
      (congrArg (Pic.pull q.left) fc).trans cls)
  have : QuasiCompact (q ≫ F).left := inferInstanceAs (QuasiCompact (q.left ≫ f))
  have : LocallyQuasiFinite f := .of_finite_preimage_singleton f fun y ↦ by
    have fin := ((q ≫ F).left.finite_preimage_singleton y).image q.left
    apply fin.subset
    rintro z hz
    obtain ⟨x, rfl⟩ := q.left.surjective z
    exact ⟨x, hz, rfl⟩
  have : IsFinite f := .of_isProper_of_locallyQuasiFinite _
  have : IsAffineHom (prod.fst : Z.left ⟶ ProjSpace J) :=
    MorphismProperty.of_isPullback (.flip (.of_hasBinaryProduct' (ProjSpace J) (Spec (.of k)))) inferInstance
  apply WeakNeron.TorsionPolarization.exists_projective_powers_of_affine_system Q W lin
  intro j
  rw [← co]
  exact ((ProjSpace.isAffineOpen_chart j).preimage (prod.fst : Z.left ⟶ _)).preimage f

include g1 gm hg tors fibres in
/-- Ampleness descends on the named symmetric wild quotient line. Every
sufficiently high degree embeds, including all congruence classes of exponents. -/
theorem exists_eventual_embeddings_of_wild_pullback [IsAlgClosed k] [IsAbelianScheme A] [IsAbelianScheme Q]
    [IsAdditive q] (const : HasConstFunctions A.hom)
    (par : (M.pull q.left).picClass.ParallelogramLaw (A := A))
    (v : (M.pull q.left).H0 k) (hv : v ≠ 0)
    (high : ∃ b : ℕ, ∀ m ≥ b, ∃ (I : Type) (_ : Finite I) (V : LineBundle A.left I),
      V.IsProjEmbedding A.hom ∧ V.picClass = m • (M.pull q.left).picClass) :
    ∃ b : ℕ, ∀ m ≥ b, ∃ (T : Type) (_ : Finite T) (L : LineBundle Q.left T),
      L.picClass = m • M.picClass ∧ L.IsProjEmbedding Q.hom := by
  have generated := exists_linearSystem_power_of_wild_pullback M q g g1 gm hg p tors fibres const par v hv
  obtain ⟨b, hhigh⟩ := high
  let a := b+2
  obtain ⟨I, _, V, emb, hV⟩ := hhigh a (by dsimp [a]; omega)
  obtain ⟨J, _, W, hW, lin⟩ := generated a (by dsimp [a]; omega)
  have cls : (W.pull q.left).picClass = V.picClass := by
    rw [← Pic.pull_picClass, ← hW, LineBundle.picClass_pow, map_nsmul, Pic.pull_picClass, hV]
  have : IsIntegral Q.left := IsAbelianScheme.isIntegral_over_field Q
  obtain ⟨r, h⟩ := projective_powers_of_generated_pullback q W lin V emb cls
  obtain ⟨T, _, B, hB, hEmb⟩ := h r le_rfl
  refine ⟨r*a+2, fun m hm ↦ ?_⟩
  obtain ⟨U, _, D, hD, hLin⟩ := generated (m-r*a) (by omega)
  refine ⟨T × U, inferInstance, B.mul D, ?_, hEmb.isLinearSystem.mul hLin, hEmb.isProper, ?_⟩
  · rw [LineBundle.picClass_mul, hB, ← hW, ← hD, LineBundle.picClass_pow, LineBundle.picClass_pow,
      smul_smul, ← add_nsmul, show r*a+(m-r*a) = m by omega]
  · rintro ⟨i,j⟩ C x y hx hy coords base
    obtain ⟨hxB,hxD⟩ := landsIn_inf.mp hx
    obtain ⟨hyB,hyD⟩ := landsIn_inf.mp hy
    apply hEmb.eq_of_transition_eq hxB hyB _ base
    intro l
    simpa [LineBundle.transition_self, hxD, hyD] using coords (l,j)

/-- The primitive quotient line is effective, all powers of degree at least two
are generated, and every sufficiently high power embeds the very quotient. -/
def DescendedLevelLine.HasAmpleQuotientPowers {R P : Type} [CommRing R] [IsLocalRing R]
    [CommGroup P] {n : ℕ} (S : DescendedLevelLine R P n) : Prop :=
  (∃ v : S.M.H0 (IsLocalRing.ResidueField R), v ≠ 0) ∧
  (∀ d : ℕ, 2 ≤ d → ∃ (J : Type) (_ : Finite J) (W : LineBundle S.Q.left J),
    (S.M.pow d).picClass = W.picClass ∧ W.IsLinearSystem) ∧
  ∃ b : ℕ, ∀ d ≥ b, ∃ (J : Type) (_ : Finite J) (W : LineBundle S.Q.left J),
    W.picClass = d • S.M.picClass ∧ W.IsProjEmbedding S.Q.hom

section PhysicalLine

open Variety CategoryTheory.Limits CategoryTheory.Over IsLocalRing
variable {R P I J : Type} [CommRing R] [IsLocalRing R] [CommGroup P] [Fintype P]
  {A : Over (Spec (.of R))} {F Q : Over (Spec (.of (ResidueField R)))} [AddObj F] [AddObj Q]
  (ι : F.left ⟶ A.left) (cart : IsPullback ι F.hom A.hom (specMap (residue R)))
  (q : F ⟶ Q) [IsAdditive q] [Etale q.left] [Surjective q.left] [QuasiCompact q.left]
  (L : LineBundle A.left I) (L₀ : LineBundle F.left J)
  (z : Additive P →+ (𝟙_ (Over (Spec (.of (ResidueField R)))) ⟶ F))
  (p m n : ℕ) [ExpChar (ResidueField R) p] [PerfectRing (ResidueField R) p]

/-- The line picked by the actual étale-quotient-powers constructor remembers
the primitive wild pullback, before tensoring by the residual level. -/
theorem DescendedLevelLine.ofEtaleKernelPowers_primitive
    (hF : HasConstFunctions F.hom) (hsym : L₀.picClass.ParallelogramLaw (A := F))
    (project : ∃ b : ℕ, ∀ d ≥ b, ∃ (J : Type) (_ : Finite J) (W : LineBundle F.left J),
      W.IsProjEmbedding F.hom ∧ W.picClass = d • (L₀.pow (p^m)).picClass)
    (hlevel : (L.pull ι).picClass = (L₀.pow (p^m*n)).picClass)
    [Nontrivial ((L.pull ι).H0 (ResidueField R))]
    (expP : ∀ a : P, a^(p^m) = 1) (hz : Function.Injective z) (killed : ∀ a, z a ≫ q = 0)
    (kerPoints : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (b : Spec (.of K) ⟶ Spec (.of (ResidueField R)))
      (x : Over.mk b ⟶ F), x ≫ q = 0 → ∃ a, x = toUnit _ ≫ z a) :
    let S := DescendedLevelLine.ofEtaleKernelPowers ι cart q L L₀ z p m n hF hsym project
      hlevel expP hz killed kerPoints
    (L₀.pow (p^m)).picClass = (S.M.pull S.q.left).picClass :=
  (exists_descendedLine_of_etale_kernel_powers z q L₀ p m hF hsym project expP hz killed kerPoints).choose_spec.choose_spec.1

end PhysicalLine

end New.LevelPrimeJetImage
