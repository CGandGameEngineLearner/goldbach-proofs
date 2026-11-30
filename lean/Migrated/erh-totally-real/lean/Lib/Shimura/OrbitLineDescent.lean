import Lib.Shimura.LevelPrimeTranslationLift
import Lib.General.Geometry.SerreTheorem

/-!
# Descent of the wild level line by projective coordinates

On a free finite orbit in a projective embedding, products of hyperplanes
separate any one point from the others. Taking traces of these products gives
an invariant linear system without dividing by the order of the deck group.
-/

noncomputable section

namespace New.Variety

open CategoryTheory AlgebraicGeometry LineBundle ProjSpace Limits
open scoped BigOperators MonoidalCategory

private theorem exists_nonzero_monomial_sum {P J K : Type} [Fintype P] [One P] [Field K]
    (v : P → J → K) (i : J) (hi : v 1 i = 1)
    (sep : ∀ a ≠ 1, ∃ j, v a j ≠ v a i * v 1 j)
    (d : ℕ) (hd : Fintype.card P - 1 ≤ d) (u : P → K) (hu : u 1 ≠ 0) :
    ∃ f : Fin d → J, ∑ b, u b * ∏ h, v b (f h) ≠ 0 := by
  classical
  suffices aux : ∀ (S : Finset P), 1 ∉ S → ∀ (n : ℕ), S.card ≤ n →
      ∀ w : P → K, w 1 ≠ 0 → (∀ a ≠ 1, a ∉ S → w a = 0) →
        ∃ f : Fin n → J, ∑ b, w b * ∏ h, v b (f h) ≠ 0 by
    apply aux (Finset.univ.erase 1) (by simp) d (by simpa using hd) u hu
    intro a ha hmem
    exact (hmem (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)).elim
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ n _ w hw hsup
    refine ⟨fun _ ↦ i, ?_⟩
    rw [Finset.sum_eq_single 1]
    · simpa [hi] using hw
    · exact fun b _ hb ↦ by rw [hsup b hb (by simp), zero_mul]
    · simp
  | @insert a S ha ih =>
    intro h1 n hn w hw hsup
    have ha1 : a ≠ 1 := fun h ↦ h1 (h ▸ Finset.mem_insert_self a S)
    obtain ⟨j, hj⟩ := sep a ha1
    cases n with
    | zero => simp [ha] at hn
    | succ n =>
      let w' (b : P) := w b * (v a j * v b i - v a i * v b j)
      obtain ⟨f, hf⟩ := ih (fun h ↦ h1 (Finset.mem_insert_of_mem h)) n
        (by simpa [ha] using hn) w' (by simpa [w', hi] using mul_ne_zero hw (sub_ne_zero.mpr hj))
        (fun b hb hbS ↦ by
          by_cases hba : b = a
          · simp [w', hba, mul_comm]
          · simp [w', hsup b hb (by simp [hba, hbS])])
      by_contra! hzero
      apply hf
      have expand (t : J) := hzero (Fin.cons t f)
      simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at expand
      calc
        ∑ b, w' b * ∏ h, v b (f h) =
            v a j * (∑ b, w b * (v b i * ∏ h, v b (f h))) -
            v a i * (∑ b, w b * (v b j * ∏ h, v b (f h))) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun b _ ↦ by dsimp [w']; ring
        _ = 0 := by rw [expand i, expand j]; ring

variable {k P J : Type} [Field k] [Group P] [Fintype P]
  {A : Over (Spec (CommRingCat.of k))} (M : LineBundle A.left J)
  (emb : M.IsProjEmbedding A.hom) (g : P → (A ⟶ A)) (g1 : g 1 = 𝟙 A)
  (free : ∀ (K : Type) [Field K] (x : Spec (CommRingCat.of K) ⟶ A.left) (a : P),
    x ≫ (g a).left = x → a = 1)

omit [Fintype P] in
include emb g1 free in
private theorem separate_deck_orbit {K : Type} [Field K] (x : Spec (CommRingCat.of K) ⟶ A.left)
    (j : P → J) (hj : ∀ a, LandsIn (x ≫ (g a).left) (M.opens (j a))) :
    let v (a : P) (b : J) := M.transition (j a) b (CommRingCat.of K) (x ≫ (g a).left)
    ∀ a ≠ 1, ∃ l, v a l ≠ v a (j 1) * v 1 l := by
  dsimp only
  intro a ha
  by_contra! heq
  let v (b : P) := fun l ↦ M.transition (j b) l (CommRingCat.of K) (x ≫ (g b).left)
  have hunit : IsUnit (v a (j 1)) := by
    apply IsUnit.of_mul_eq_one _ (b := v 1 (j a))
    exact (heq (j a)).symm.trans (M.transition_self _ _ _ (hj a))
  have hcoords (b : P) : M.IsHomogeneousCoords (x ≫ (g b).left) (v b) :=
    emb.isLinearSystem.isHomogeneousCoords_transition (hj b)
  have h : x ≫ (g a).left = x ≫ (g 1).left := by
    apply emb.eq_of_isHomogeneousCoords (by simp [Category.assoc]) (hcoords a) _ ⟨_, hj a⟩
    rw [show v a = v a (j 1) • v 1 from funext heq]
    exact (hcoords 1).smul hunit
  exact ha (free K x a (by simpa [g1] using h))

include g1 free in
/-- The trace of some actual degree-d coordinate section is nonzero at the
prescribed point, in every chart containing it. This applies in wild
characteristic even when every scalar trace of a constant vanishes. -/
theorem exists_orbitTrace_coordSection_ne_zero (d : ℕ) (hd : Fintype.card P - 1 ≤ d)
    (T : P →* Module.End k ((M.pow d).H0 k))
    (lift : ∀ a, IsSectionLift (M.pow d) (M.pow d) (g a).left (T a))
    (i : Fin d → J) (K : Type) [Field K] (x : Spec (CommRingCat.of K) ⟶ A.left)
    (hx : LandsIn x ((M.pow d).opens i)) :
    ∃ c : Fin d → J, (∑ a, T a (coordSection (IsLinearSystem.pi (fun _ : Fin d ↦ emb.isLinearSystem)) c)).val i _ x ≠ 0 := by
  classical
  choose j hj using fun a : P ↦ M.exists_landsIn (x ≫ (g a).left)
  let v (a : P) (b : J) := M.transition (j a) b (CommRingCat.of K) (x ≫ (g a).left)
  let frame (a : P) := (lift a).choose
  have readFrame (a : P) := (lift a).choose_spec
  have hchart (a : P) : LandsIn (x ≫ (g a).left) ((M.pow d).opens fun _ ↦ j a) :=
    (landsIn_iInf _).2 fun _ ↦ hj a
  let u (a : P) := frame a (i, fun _ ↦ j a) _ x
  have hu (a : P) : IsUnit (u a) := (readFrame a).1.2 _ _ x (landsIn_inf.2 ⟨hx, hchart a⟩)
  obtain ⟨c, hc⟩ := exists_nonzero_monomial_sum v (j 1) (M.transition_self _ _ _ (hj 1))
    (separate_deck_orbit M emb g g1 free x j hj) d hd u (hu 1).ne_zero
  refine ⟨c, ?_⟩
  let e : (M.pow d).H0 k →+ K :=
    { toFun s := s.val i _ x, map_zero' := rfl, map_add' _ _ := rfl }
  change e (∑ a, _) ≠ 0
  rw [map_sum]
  have term (a : P) :
      e (T a (coordSection (IsLinearSystem.pi (fun _ : Fin d ↦ emb.isLinearSystem)) c)) = u a * ∏ h, v a (c h) := by
    exact ((readFrame a).2 _ i (fun _ ↦ j a) _ x hx (hchart a)).trans <|
      congrArg (u a * ·) (pow_transition_apply M _ _ _)
  simp_rw [term]
  exact hc

private theorem eq_of_projective_coords {I : Type} [Finite I] {B : CommRingCat}
    {x y : Spec B ⟶ ProjSpace I} {v : I → B}
    (hx : (hyperplaneBundle I).IsHomogeneousCoords x v)
    (hy : (hyperplaneBundle I).IsHomogeneousCoords y v)
    (hc : ∃ j, LandsIn x ((hyperplaneBundle I).opens j)) : x = y := by
  have eq : prod.lift x (𝟙 (Spec B)) = prod.lift y (𝟙 (Spec B)) := by
    apply isProjEmbedding_projSpace.eq_of_isHomogeneousCoords (v := v) (by simp)
    · simpa [IsHomogeneousCoords.pull_iff] using hx
    · simpa [IsHomogeneousCoords.pull_iff] using hy
    · simpa [landsIn_preimage] using hc
  simpa using congrArg (· ≫ prod.fst) eq

section Descent

variable {Q : Scheme} (q : A.left ⟶ Q) (overQ : ∀ a, (g a).left ≫ q = q)

/-- Map from the copies of the source indexed by the deck group to the kernel pair. -/
def deckGraphs : (∐ fun _ : P ↦ A.left) ⟶ pullback q q :=
  Sigma.desc fun a ↦ pullback.lift (𝟙 _) (g a).left (by simpa using (overQ a).symm)

omit [Group P] [Fintype P] in
/-- For an étale quotient it suffices to test the covering by deck graphs
on algebraically closed fields. Each graph is a section of an étale
projection, and the union of the graphs is faithfully flat. -/
theorem epi_deckGraphs_of_geometricFibers [Etale q]
    (fibers : ∀ (K : Type) [Field K] [IsAlgClosed K] (x y : Spec (CommRingCat.of K) ⟶ A.left),
      x ≫ q = y ≫ q → ∃ a, x ≫ (g a).left = y) : Epi (deckGraphs g q overQ) := by
  let D := pullback q q
  let v (a : P) : A.left ⟶ D := pullback.lift (𝟙 _) (g a).left (by simpa using (overQ a).symm)
  have he (a : P) : Etale (v a) := by
    have : Etale (v a ≫ pullback.fst q q) := by simpa [v] using (inferInstance : Etale (𝟙 A.left))
    exact Etale.of_comp (v a) (pullback.fst q q)
  have : ∀ a, Flat (v a) := fun a ↦ inferInstance
  have : Flat (Sigma.desc v) := inferInstance
  have : Surjective (Sigma.desc v) := by
    apply Surjective.sigmaDesc_of_union_range_eq_univ
    rw [Set.eq_univ_iff_forall]
    intro r
    let K := AlgebraicClosure (D.residueField r)
    let t : Spec (CommRingCat.of K) ⟶ D :=
      specMap (algebraMap (D.residueField r) K) ≫ D.fromSpecResidueField r
    obtain ⟨a,ha⟩ := fibers K (t ≫ pullback.fst q q) (t ≫ pullback.snd q q)
      (by simp [Category.assoc, pullback.condition])
    have h : (t ≫ pullback.fst q q) ≫ v a = t := by
      apply pullback.hom_ext
      · simp [v]
      · simpa [v, Category.assoc] using ha
    let o : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
    apply Set.mem_iUnion.mpr
    refine ⟨a, (t ≫ pullback.fst q q) o, ?_⟩
    change ((t ≫ pullback.fst q q) ≫ v a) o = r
    rw [h]
    change (D.fromSpecResidueField r) ((specMap (algebraMap (D.residueField r) K)) o) = r
    exact D.fromSpecResidueField_apply r ((specMap (algebraMap (D.residueField r) K)) o)
  exact Flat.epi_of_flat_of_surjective (Sigma.desc v)

omit [Group P] [Fintype P] in
/-- For a constant torsor the graphs of all deck transformations cover the
kernel pair. An invariant morphism therefore descends by effective epimorphy. -/
private theorem descend_invariant_map [EffectiveEpi q] [Epi (deckGraphs g q overQ)]
    {Y : Scheme} (f : A.left ⟶ Y) (fix : ∀ a, (g a).left ≫ f = f) :
    ∃ F : Q ⟶ Y, q ≫ F = f := by
  have rel : pullback.fst q q ≫ f = pullback.snd q q ≫ f := by
    apply (cancel_epi (deckGraphs g q overQ)).1
    apply Sigma.hom_ext
    intro a
    simp [deckGraphs, fix]
  have compat {X : Scheme} (x y : X ⟶ A.left) (h : x ≫ q = y ≫ q) : x ≫ f = y ≫ f := by
    simpa using congrArg (pullback.lift x y h ≫ ·) rel
  exact ⟨EffectiveEpi.desc q f compat, EffectiveEpi.fac q f compat⟩

omit [Fintype P] in
set_option backward.isDefEq.respectTransparency false in
/-- An invariant generating system presents an actual line on the quotient,
as the pullback of the hyperplane bundle of its descended projective map. -/
private theorem descend_generated_line [EffectiveEpi q] [Epi (deckGraphs g q overQ)]
    {I : Type} [Finite I] (s : I → M.H0 k)
    (generates : ∀ (i : J) (K : Type) [Field K] (x : Spec (CommRingCat.of K) ⟶ A.left),
      LandsIn x (M.opens i) → ∃ b, (s b).val i _ x ≠ 0)
    (T : P →* Module.End k (M.H0 k))
    (lift : ∀ a, IsSectionLift M M (g a).left (T a)) (fix : ∀ a b, T a (s b) = s b) :
    ∃ N : LineBundle Q I, M.picClass = (N.pull q).picClass := by
  obtain ⟨f, hclass, hcoords⟩ := M.exists_picClass_eq_pull_hyperplane (𝟙 _) (fun b ↦ (s b).prop.1)
    (fun i K _ x ↦ by simpa using generates i K x)
  have hinv (a : P) : (g a).left ≫ f = f := by
    obtain ⟨u, hu, read⟩ := lift a
    let H := hyperplaneBundle I
    apply hom_ext_of_isOpenCover (isOpenCover_inf M.isOpenCover
      (isOpenCover_inf (isOpenCover_preimage M.isOpenCover (g a).left)
        (isOpenCover_preimage H.isOpenCover f)))
    rintro ⟨i,j,b⟩ B x hx
    obtain ⟨hi,hrest⟩ := landsIn_inf.1 hx
    obtain ⟨hj,hb⟩ := landsIn_inf.1 hrest
    have hj' := landsIn_preimage.1 hj
    have hv := (IsHomogeneousCoords.pull_iff.1 (hcoords j B (x ≫ (g a).left) hj')).smul
      (hu.2 (i,j) B x (landsIn_inf.2 ⟨hi,hj⟩))
    have vals : (u (i,j) B x • fun l ↦ (s l).val j B (x ≫ (g a).left)) =
        fun l ↦ (s l).val i B x := by
      ext l
      exact (read (s l) i j B x hi hj').symm.trans (congrArg (fun w : M.H0 k ↦ w.val i B x) (fix a l))
    rw [vals] at hv
    symm
    exact eq_of_projective_coords (IsHomogeneousCoords.pull_iff.1 (hcoords i B x hi))
      (by simpa [Category.assoc] using hv) ⟨b, landsIn_preimage.1 hb⟩
  obtain ⟨F,hF⟩ := descend_invariant_map g q overQ f hinv
  exact ⟨(hyperplaneBundle I).pull F, by rwa [← LineBundle.pull_comp, hF]⟩

include emb g1 free in
/-- In degree at least the number of other points in a free orbit, invariant
traces of coordinate sections give a descended line of this degree. -/
theorem exists_descended_power_of_orbitTraces [Finite J] [EffectiveEpi q] [Epi (deckGraphs g q overQ)]
    (d : ℕ) (hd : Fintype.card P - 1 ≤ d) (T : P →* Module.End k ((M.pow d).H0 k))
    (lift : ∀ a, IsSectionLift (M.pow d) (M.pow d) (g a).left (T a)) :
    ∃ N : LineBundle Q (Fin d → J), (M.pow d).picClass = (N.pull q).picClass := by
  classical
  let s (c : Fin d → J) := ∑ a, T a (coordSection (IsLinearSystem.pi (fun _ : Fin d ↦ emb.isLinearSystem)) c)
  apply descend_generated_line (M.pow d) g q overQ s _ T lift
  · intro a c
    dsimp [s]
    rw [map_sum]
    simp_rw [← mul_apply_eq_comp, ← map_mul]
    exact
      (Equiv.sum_comp (Equiv.mulLeft a) (fun b ↦ T b (coordSection
        (IsLinearSystem.pi (fun _ : Fin d ↦ emb.isLinearSystem)) c)))
  · exact exists_orbitTrace_coordSection_ne_zero M emb g g1 free d hd T lift

end Descent

section Translation

open CartesianMonoidalCategory Over

variable {H : Type} [CommGroup H] [Fintype H] [AddObj A] [Finite J]
  (z : Additive H →+ (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A))
  {Q : Scheme} (q : A.left ⟶ Q)
  (overQ : ∀ a : H, (translation (z (Additive.ofMul a))).left ≫ q = q)

omit [Finite J] in
include emb in
private theorem nontrivial_pow_sections (d : ℕ) : Nontrivial ((M.pow d).H0 k) := by
  let o := (0 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A).left
  obtain ⟨j,hj⟩ := (M.pow d).exists_landsIn o
  let s : (M.pow d).H0 k := coordSection (IsLinearSystem.pi fun _ : Fin d ↦ emb.isLinearSystem) j
  refine ⟨s, 0, fun e ↦ (one_ne_zero : (1 : k) ≠ 0) ?_⟩
  calc (1 : k) = s.val j _ o := ((M.pow d).transition_self _ _ _ hj).symm
    _ = 0 := congrArg (fun w : (M.pow d).H0 k ↦ w.val j _ o) e

omit [Fintype H] in
private theorem translation_free (hz : Function.Injective z) (K : Type) [Field K]
    (x : Spec (CommRingCat.of K) ⟶ A.left) (a : H)
    (hx : x ≫ (translation (z (Additive.ofMul a))).left = x) : a = 1 := by
  let U := Over.mk (x ≫ A.hom)
  let y : U ⟶ A := Over.homMk x
  have he : y ≫ translation (z (Additive.ofMul a)) = y := Over.OverMorphism.ext hx
  have : Epi (toUnit U).left := inferInstanceAs (Epi (x ≫ A.hom))
  have : Epi (toUnit U) := Over.epi_of_epi_left _
  apply ofMul_eq_zero.1
  apply hz
  rw [map_zero]
  apply (cancel_epi (toUnit U)).1
  simpa [translation, comp_add] using he

include emb in
/-- Effective descent in the geometric Picard group on a free constant wild
quotient. A presentation of the invariant class by a projective embedding
suffices. Traces descend two consecutive powers, whose difference gives
the required line itself. -/
theorem exists_descendedLine_wild [EffectiveEpi q]
    [Epi (deckGraphs (fun a : H ↦ translation (z (Additive.ofMul a))) q overQ)]
    (p m : ℕ) [ExpChar k p] [PerfectRing k p] (hA : HasConstFunctions A.hom)
    (expH : ∀ a : H, a ^ (p^m) = 1)
    (kernel : ∀ a : H, M.picClass.pairing (toUnit A ≫ z (Additive.ofMul a)) (𝟙 A) = 0)
    (hz : Function.Injective z) :
    ∃ (I : Type) (N : LineBundle Q I), M.picClass = (N.pull q).picClass := by
  let G (a : H) := translation (z (Additive.ofMul a))
  have G1 : G 1 = 𝟙 A := by simp [G, translation]
  have power (d : ℕ) (hd : Fintype.card H - 1 ≤ d) :
      ∃ c : Pic Q, c.pull q = d • M.picClass := by
    let := nontrivial_pow_sections M emb d
    have hker (a : H) : (M.pow d).picClass.pairing (toUnit A ≫ z (Additive.ofMul a)) (𝟙 A) = 0 := by
      calc _ = d • M.picClass.pairing (toUnit A ≫ z (Additive.ofMul a)) (𝟙 A) := by
              simp [Pic.pairing, Pic.atPoint, smul_sub, smul_add]
           _ = 0 := by rw [kernel, smul_zero]
    obtain ⟨T,hT,-⟩ := existsUnique_wildTranslationAction p m hA z expH hker
    obtain ⟨N,hN⟩ := exists_descended_power_of_orbitTraces M emb G G1 (translation_free z hz) q overQ d hd T hT
    exact ⟨N.picClass, by simpa using hN.symm⟩
  let d := Fintype.card H - 1
  obtain ⟨c,hc⟩ := power d le_rfl
  obtain ⟨c',hc'⟩ := power (d+1) (Nat.le_succ d)
  obtain ⟨I,N,hN⟩ := Pic.exists_picClass_eq (c'-c)
  refine ⟨I,N, ?_⟩
  rw [← Pic.pull_picClass, hN, map_sub, hc', hc, succ_nsmul, add_sub_cancel_left]

include emb in
/-- On the selected p-primary quotient, one descended line works for all
prime-to-p residual powers. The input projective embedding represents the
wild tensor power of the original symmetric class. -/
theorem exists_descendedLine_wild_pow [EffectiveEpi q]
    [Epi (deckGraphs (fun a : H ↦ translation (z (Additive.ofMul a))) q overQ)]
    {I₀ : Type} (L : LineBundle A.left I₀) (p m : ℕ) [ExpChar k p] [PerfectRing k p]
    (hA : HasConstFunctions A.hom) (hL : L.picClass.ParallelogramLaw (A := A))
    (hM : M.picClass = (L.pow (p^m)).picClass) (expH : ∀ a : H, a^(p^m) = 1)
    (hz : Function.Injective z) :
    ∃ (I : Type) (N : LineBundle Q I), (L.pow (p^m)).picClass = (N.pull q).picClass ∧
      ∀ n : ℕ, (L.pow (p^m * n)).picClass = ((N.pow n).pull q).picClass := by
  have hk (a : H) : M.picClass.pairing (toUnit A ≫ z (Additive.ofMul a)) (𝟙 A) = 0 := by
    rw [hM, picClass_pow, hL.nsmul_pairing_eq_pairing_nsmul, ← comp_nsmul, ← map_nsmul,
      ← ofMul_pow, expH, ofMul_one, map_zero]
    simp [Pic.pairing]
  obtain ⟨I,N,hN⟩ := exists_descendedLine_wild M emb z q overQ p m hA expH hk hz
  refine ⟨I,N,hM.symm.trans hN, fun n ↦ ?_⟩
  rw [← Pic.pull_picClass, picClass_pow (L := N) n, map_nsmul, Pic.pull_picClass, ← hN, hM,
    picClass_pow, picClass_pow, smul_smul, Nat.mul_comm]

variable {B : Over (Spec (CommRingCat.of k))} [AddObj B] (π : A ⟶ B) [IsAdditive π]

include emb in
/-- An étale isogeny whose geometric kernel is the marked constant p-group
carries the descended wild power and all its residual powers. The kernel
calculation is only on algebraically closed field-valued points. -/
theorem exists_descendedLine_of_etale_kernel [Etale π.left] [Surjective π.left] [QuasiCompact π.left]
    {I₀ : Type} (L : LineBundle A.left I₀) (p m : ℕ) [ExpChar k p] [PerfectRing k p]
    (hA : HasConstFunctions A.hom) (hL : L.picClass.ParallelogramLaw (A := A))
    (hM : M.picClass = (L.pow (p^m)).picClass) (expH : ∀ a : H, a^(p^m) = 1)
    (hz : Function.Injective z) (killed : ∀ a, z a ≫ π = 0)
    (kerPoints : ∀ (K : Type) [Field K] [IsAlgClosed K] (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
      (x : Over.mk b ⟶ A), x ≫ π = 0 → ∃ a, x = toUnit _ ≫ z a) :
    ∃ (I : Type) (N : LineBundle B.left I), (L.pow (p^m)).picClass = (N.pull π.left).picClass ∧
      ∀ n : ℕ, (L.pow (p^m * n)).picClass = ((N.pow n).pull π.left).picClass := by
  let G (a : H) := translation (z (Additive.ofMul a))
  have act (a) : (G a).left ≫ π.left = π.left := by
    change (G a ≫ π).left = π.left
    simp [G, translation, add_comp, Category.assoc, killed]
  have : Epi (deckGraphs G π.left act) := by
    apply epi_deckGraphs_of_geometricFibers
    intro K _ _ x y h
    let b := x ≫ A.hom
    let X : Over.mk b ⟶ A := Over.homMk x
    let Y : Over.mk b ⟶ A := Over.homMk y (by
      dsimp [b]
      rw [← π.w, ← Category.assoc, ← h, Category.assoc])
    have hxy : X ≫ π = Y ≫ π := Over.OverMorphism.ext h
    obtain ⟨a,ha⟩ := kerPoints K b (Y-X) (by rw [AddGrpObj.sub_comp, hxy, sub_self])
    refine ⟨a.toMul, ?_⟩
    have ht : X ≫ G a.toMul = Y := by
      simp [G, translation, comp_add, ← ha]
    exact congrArg CommaMorphism.left ht
  exact exists_descendedLine_wild_pow M emb z π.left act L p m hA hL hM expH hz

/-- Two consecutive high powers determine the descended Picard class. Projectivity
of high powers suffices, also when the wild power itself fails to embed the fibre. -/
theorem exists_descendedLine_of_etale_kernel_powers [Etale π.left] [Surjective π.left] [QuasiCompact π.left]
    {I₀ : Type} (L : LineBundle A.left I₀) (p m : ℕ) [ExpChar k p] [PerfectRing k p]
    (hA : HasConstFunctions A.hom) (hL : L.picClass.ParallelogramLaw (A := A))
    (project : ∃ b : ℕ, ∀ d ≥ b, ∃ (I : Type) (_ : Finite I) (H : LineBundle A.left I),
      H.IsProjEmbedding A.hom ∧ H.picClass = d • (L.pow (p^m)).picClass)
    (expH : ∀ a : H, a^(p^m) = 1) (hz : Function.Injective z) (killed : ∀ a, z a ≫ π = 0)
    (kerPoints : ∀ (K : Type) [Field K] [IsAlgClosed K] (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
      (x : Over.mk b ⟶ A), x ≫ π = 0 → ∃ a, x = toUnit _ ≫ z a) :
    ∃ (I : Type) (N : LineBundle B.left I), (L.pow (p^m)).picClass = (N.pull π.left).picClass ∧
      ∀ n : ℕ, (L.pow (p^m * n)).picClass = ((N.pow n).pull π.left).picClass := by
  obtain ⟨b, high⟩ := project
  have power (d : ℕ) (hd : b ≤ d) : ∃ c : Pic B.left, c.pull π.left = d • (L.pow (p^m)).picClass := by
    obtain ⟨I, _, V, embed, cls⟩ := high d hd
    have par : (L.pow d).picClass.ParallelogramLaw (A := A) := by
      rw [picClass_pow]
      intro T x y
      simpa only [Pic.atPoint, map_nsmul, smul_add, smul_comm d 2] using congrArg (d • ·) (hL x y)
    have eqn : V.picClass = ((L.pow d).pow (p^m)).picClass := by
      rw [cls, picClass_pow, picClass_pow, picClass_pow, smul_comm d]
    obtain ⟨_, N, pull, _⟩ := exists_descendedLine_of_etale_kernel V embed z π (L.pow d) p m
      hA par eqn expH hz killed kerPoints
    exact ⟨N.picClass, (Pic.pull_picClass _ _).trans (pull.symm.trans (eqn.symm.trans cls))⟩
  obtain ⟨c, hc⟩ := power b le_rfl
  obtain ⟨e, he⟩ := power (b+1) (Nat.le_succ _)
  obtain ⟨I, N, hN⟩ := Pic.exists_picClass_eq (e-c)
  have pull : (L.pow (p^m)).picClass = (N.pull π.left).picClass := by
    rw [← Pic.pull_picClass, hN, map_sub, he, hc, succ_nsmul, add_sub_cancel_left]
  refine ⟨I, N, pull, fun n ↦ ?_⟩
  rw [← Pic.pull_picClass, picClass_pow (L := N) n, map_nsmul, Pic.pull_picClass,
    ← pull, picClass_pow, picClass_pow, smul_smul, Nat.mul_comm]

end Translation
end New.Variety
