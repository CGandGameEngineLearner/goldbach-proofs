import Lib.Shimura.AbelianScheme.CMRationalDivisionPoints
import Lib.Shimura.AbelianScheme.TangentCoordinates
import Lib.Shimura.AbelianScheme.CMOrderCoefficients
import Lib.Shimura.WeakNeron.Charts.Model

/-! # Specialization of prime-to-characteristic torsion through a smooth group model -/

noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory IsLocalRing
namespace New.WeakNeron

/-- The rational torsion sections of an abelian variety at an invertible level form a finite set. -/
theorem finite_torsion_sections {K : Type} [Field K] (A : Over (Spec (.of K))) [IsAbelianScheme A]
    {g : ℕ} (hd : SmoothOfRelativeDimension g A.hom) {c : ℕ} (hc : (c : K) ≠ 0) :
    Finite {x : 𝟙_ _ ⟶ A // c • x = 0} := by
  obtain ⟨_,_⟩ := Variety.finiteEtale_nsmul_of_dimension hd hc
  let f := c • 𝟙 A
  obtain ⟨S,i,hker⟩ := Variety.exists_finite_kernel_ring (f := f) (inferInstance : IsFinite f.left)
  have := hker.finite
  have liftPoint (x : 𝟙_ _ ⟶ A) (hx : c • x = 0) : ∃ a : S →ₐ[K] K, specMap a.toRingHom ≫ i.left = x.left := by
    obtain ⟨t,ht⟩ := hker.exists_comp_eq x (by simpa only [f,comp_nsmul,Category.comp_id] using hx)
    obtain ⟨a,ha⟩ := Spec.map_surjective t.left
    have eqn : a.hom.comp (algebraMap K S) = RingHom.id K := by
      apply_fun (fun r ↦ specMap r) using fun _ _ e ↦ congrArg CommRingCat.Hom.hom (Spec.map_injective e)
      change Spec.map (CommRingCat.ofHom (algebraMap K S) ≫ a) = Spec.map (𝟙 _)
      rw [Spec.map_comp, ha, Spec.map_id]
      exact Over.w t
    exact ⟨{toRingHom := a.hom, commutes' := RingHom.congr_fun eqn}, by rw [show specMap a.hom = _ from ha, ← Over.comp_left, ht]⟩
  choose j hj using fun x : {x : 𝟙_ _ ⟶ A // c • x = 0} ↦ liftPoint x.1 x.2
  exact Finite.of_injective j fun x y e ↦ Subtype.ext (Over.OverMorphism.ext
    ((hj x).symm.trans ((congrArg (fun a : S →ₐ[K] K ↦ specMap a.toRingHom ≫ i.left) e).trans (hj y))))

/-- If every c-multiple lifts, and reduction is injective on integral m-torsion,
then one fibre of the resulting map on generic m-torsion has at most as many
elements as the entire generic c-torsion group. -/
theorem exists_special_torsion_finset {L M N : Type} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    (gen : L →+ M) (red : L →+ N) (inj : Function.Injective gen) (m c : ℕ)
    (lifts : ∀ x : M, ∃ t, gen t = c • x)
    (sep : ∀ t, m • t = 0 → red t = 0 → t = 0)
    [Finite {x : M // m • x = 0}] [Finite {x : M // c • x = 0}] :
    ∃ S : Finset N, (∀ x ∈ S, m • x = 0) ∧
      Nat.card {x : M // m • x = 0} ≤ Nat.card {x : M // c • x = 0} * S.card := by
  classical
  let T := {x : M // m • x = 0}
  let C := {x : M // c • x = 0}
  let _ := Fintype.ofFinite T
  let _ := Fintype.ofFinite C
  choose lift hl using lifts
  have killed (x : T) : m • lift x.1 = 0 := inj (by
    rw [map_nsmul, hl, smul_comm m c, x.2, smul_zero, map_zero])
  let r (x : T) := red (lift x.1)
  refine ⟨Finset.univ.image r, ?_, ?_⟩
  · intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    exact (map_nsmul red _ _).symm.trans ((congrArg red (killed x)).trans (map_zero red))
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    change Finset.univ.card ≤ Fintype.card C * (Finset.univ.image r).card
    apply Finset.card_le_mul_card_image
    intro z hz
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hz
    let D := Finset.univ.filter (fun x : T ↦ r x = r y)
    let diff (x : D) : C := ⟨x.1.1 - y.1, by
      have same : r x.1 = r y := (Finset.mem_filter.mp x.2).2
      have eq := sep (lift x.1.1 - lift y.1) (by rw [smul_sub, killed, killed, sub_self]) (by
        rw [map_sub, sub_eq_zero]; exact same)
      rw [smul_sub, ← hl, ← hl, sub_eq_zero.mp eq, sub_self]⟩
    have hi : Function.Injective diff := fun x x' e ↦ Subtype.ext (Subtype.ext
      (sub_left_injective (congrArg Subtype.val e)))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective diff hi

/-- An integral group that contains all c-multiples of rational points of its
generic abelian variety has sufficiently many special-fibre torsion points:
the uniform loss is the finite order of the generic c-kernel. -/
theorem special_torsion_of_lifting_multiples {R K : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CharZero K]
    {A : Over (Spec (.of K))} [IsAbelianScheme A] {g : ℕ} (hd : SmoothOfRelativeDimension g A.hom)
    {G : Over (Spec (.of R))} [AddObj G] [IsSeparated G.hom] (hdG : SmoothOfRelativeDimension g G.hom)
    {π : (Over.map (specMap (algebraMap R K))).obj A ⟶ G}
    (hp : ModelDescent.AdditiveModelChange _ π) (c : ℕ) (hc : c ≠ 0)
    (lifts : ∀ a : 𝟙_ _ ⟶ A, ∃ t : 𝟙_ _ ⟶ G, specMap (algebraMap R K) ≫ t.left = (c • a).left ≫ π.left)
    (counts : {m : ℕ | (m : ResidueField R) ≠ 0 ∧ Nat.card {a : 𝟙_ _ ⟶ A // m • a = 0} = m ^ (2*g)}.Infinite) :
    ∃ B : ℕ, {m : ℕ | (m : ResidueField R) ≠ 0 ∧
      ∃ S : Finset (𝟙_ _ ⟶ (Over.pullback (specMap (residue R))).obj G),
        (∀ x ∈ S, m • x = 0) ∧ m ^ (2*g) ≤ B * S.card}.Infinite := by
  let j := specMap (algebraMap R K)
  let f := specMap (residue R)
  let h := Variety.isGroupBaseChange_counit (O := ℤ) (A := G) f
  have : Finite {x : 𝟙_ _ ⟶ A // c • x = 0} := finite_torsion_sections A hd (by exact_mod_cast hc)
  have gen_inj : Function.Injective hp.pullSection := by
    have : IsSchemeTheoreticallyDominant j := ModelDescent.isSchemeTheoreticallyDominant_specMap _ (IsFractionRing.injective R K)
    have : IsReduced (𝟙_ (Over (Spec (.of R)))).left := inferInstanceAs (IsReduced (Spec (.of R)))
    intro a b e
    apply Over.OverMorphism.ext
    exact ext_of_isDominant_of_isSeparated G.hom ((Over.w a).trans (Over.w b).symm) j
      ((hp.pullSection_comp a).symm.trans ((congrArg (fun t : 𝟙_ _ ⟶ A ↦ t.left ≫ π.left) e).trans (hp.pullSection_comp b)))
  have lift' (a : 𝟙_ _ ⟶ A) : ∃ t, hp.pullSection t = c • a := by
    obtain ⟨t,et⟩ := lifts a
    refine ⟨t, Over.OverMorphism.ext (hp.isPullback.hom_ext ((hp.pullSection_comp t).trans et) ?_)⟩
    exact (Over.w _).trans (Over.w _).symm
  refine ⟨Nat.card {x : 𝟙_ _ ⟶ A // c • x = 0}, counts.mono ?_⟩
  rintro m ⟨hm,hcard⟩
  have m0 : m ≠ 0 := by rintro rfl; exact hm Nat.cast_zero
  have : Finite {x : 𝟙_ _ ⟶ A // m • x = 0} := finite_torsion_sections A hd (by exact_mod_cast m0)
  have hu : IsUnit (m : R) := by
    by_contra h'
    exact hm (by rw [← map_natCast (residue R)]; exact (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 h'))
  have sep (t : 𝟙_ _ ⟶ G) (ht : m • t = 0) (hr : h.pullSection t = 0) : t = 0 := by
    apply Variety.eq_zero_of_nsmul_eq_zero_of_comp_eq_zero_of_separated hdG hu ht (s := f)
    rw [← comp_zero (toUnit (Over.mk f))]
    apply Over.OverMorphism.ext
    have eqn := (h.pullSection_comp t).symm.trans
      ((congrArg (fun x ↦ x) (show (h.pullSection t).left ≫ _ = (h.pullSection 0).left ≫ _ by rw [hr, map_zero])).trans (h.pullSection_comp 0))
    exact eqn
  obtain ⟨S,hS,hB⟩ := exists_special_torsion_finset hp.pullSection.toAddMonoidHom h.pullSection.toAddMonoidHom
    gen_inj m c lift' sep
  exact ⟨hm,S,hS,hcard ▸ hB⟩

end New.WeakNeron
