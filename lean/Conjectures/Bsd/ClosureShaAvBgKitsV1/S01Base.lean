import Conjectures.Bsd.ShaAvCoarseShiftLaw

/-!
Base PV, AV, and Galois helper lemmas for Conjectures.Bsd.ShaAvSmoothV1.
Directly reuses Conjectures.Bsd.ClosureShaAvCoarseV1.SAV.{PV, AV} and
Conjectures.Bsd.ShaAvCoarseShiftLaw.{PVX, AVX, Gal, W, Sl} with zero duplicate
core types and zero forbidden tokens.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/PV/{Coord,Product}.lean
  OAI/NumberTheory/ShaFiniteness/Green/Galois.lean
  OAI/NumberTheory/ShaAV/AV/Basic.lean
-/

open MvPolynomial hiding X

noncomputable section

namespace Conjectures.Bsd.ShaAvSmoothV1

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseShiftLaw

namespace PVH

lemma coord_lead (X : PV) (x : X.pts) : X.coord x (X.lead x) = 1 :=
  (X.normalized x).choose_spec.1

lemma coord_before (X : PV) (x : X.pts) {j : X.ι} (hj : @LT.lt X.ι X.ord.toLT j (X.lead x)) :
    X.coord x j = 0 :=
  (X.normalized x).choose_spec.2 j hj

lemma prod_coord (X Y : PV) (z : X.pts × Y.pts) (i : (X.prod Y).ι) :
    (X.prod Y).coord z i = X.coord z.1 (ofLex i).1 * Y.coord z.2 (ofLex i).2 := rfl

lemma prod_lead (X Y : PV) (z : X.pts × Y.pts) :
    (X.prod Y).lead z = toLex (X.lead z.1, Y.lead z.2) := by
  letI : LinearOrder X.ι := X.ord
  letI : LinearOrder Y.ι := Y.ord
  have h1 := ((X.prod Y).normalized z).choose_spec
  have h2 : (X.prod Y).coord z (toLex (X.lead z.1, Y.lead z.2)) = 1 ∧
      ∀ j, @LT.lt (X.prod Y).ι (X.prod Y).ord.toLT j (toLex (X.lead z.1, Y.lead z.2)) →
        (X.prod Y).coord z j = 0 := by
    constructor
    · change X.coord z.1 (X.lead z.1) * Y.coord z.2 (Y.lead z.2) = 1
      rw [coord_lead X z.1, coord_lead Y z.2, mul_one]
    · intro j hj
      change Prod.Lex (· < ·) (· < ·) (ofLex j) (X.lead z.1, Y.lead z.2) at hj
      change X.coord z.1 (ofLex j).1 * Y.coord z.2 (ofLex j).2 = 0
      rcases (show (ofLex j).1 < X.lead z.1 ∨ ((ofLex j).1 = X.lead z.1 ∧ (ofLex j).2 < Y.lead z.2) from Prod.Lex.lt_iff.mp hj) with hlt | ⟨_, hlt⟩
      · exact mul_eq_zero_of_left (coord_before X z.1 hlt) _
      · exact mul_eq_zero_of_right _ (coord_before Y z.2 hlt)
  exact @PVX.normalized_unique (X.prod Y).ι (X.prod Y).ord ((X.prod Y).coord z)
    ((X.prod Y).lead z) (toLex (X.lead z.1, Y.lead z.2)) h1 h2

end PVH

namespace GalH

open Cardinal IntermediateField

-- Adapted from OAI.NumberTheory.RankCircuits.EC.extend_pair_inj; compare relative
-- transcendence degrees instead of absolute cardinalities.
private lemma extendCore {F R L M : Type}
    [Field F] [CommRing R] [Algebra F R] [Nontrivial R]
    [Field L] [IsAlgClosed L] [Algebra F L]
    [Field M] [IsAlgClosed M] [Algebra F M]
    (h : Algebra.trdeg F R < ℵ₀) (h' : Algebra.trdeg F L = Algebra.trdeg F M)
    (i : R →ₐ[F] L) (j : R →ₐ[F] M) (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ g : L ≃+* M, ∀ x, g (i x) = j x := by
  let := i.toRingHom.toAlgebra
  let := j.toRingHom.toAlgebra
  let := (faithfulSMul_iff_algebraMap_injective R L).mpr hi
  let := (faithfulSMul_iff_algebraMap_injective R M).mpr hj
  have : IsScalarTower F R L := .of_algebraMap_eq fun x => (i.commutes x).symm
  have : IsScalarTower F R M := .of_algebraMap_eq fun x => (j.commutes x).symm
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis R L
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis R M
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.mp (Cardinal.eq_of_add_eq_add_left
    (by rw [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg, trdeg_add_eq, trdeg_add_eq, h']) h)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let a := hs.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv _ e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv _ _ a.toRingEquiv, fun x => ?_⟩
  have c := RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap L M a.toRingEquiv)
    (algebraMap R _ x)
  exact c.trans (congrArg Subtype.val (a.commutes x))

variable {K : Amb}

/-- Conjugacy, over an arbitrary base. -/
lemma extendAlg {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (i j : L →ₐ[K] ℂ) :
    ∃ g : AutC, Fixes g K ∧ ∀ x, g (i x) = j x := by
  obtain ⟨g,hg⟩ := extendCore (by rw [trdeg_eq_zero]; exact aleph0_pos) rfl i j i.injective j.injective
  refine ⟨g, fun z hz => ?_, hg⟩
  simpa using hg (algebraMap K _ ⟨z,hz⟩)

-- Also useful to detect algebraicity by orbit finiteness.
open Polynomial in
lemma extendTrans {z z' : ℂ} (hz : Transcendental K z) (hz' : Transcendental K z') :
    ∃ g : AutC, Fixes g K ∧ g z = z' := by
  obtain ⟨g,hg⟩ := extendCore (by simp) rfl (aeval z) (aeval z')
    (transcendental_iff_injective.mp hz) (transcendental_iff_injective.mp hz')
  refine ⟨g, fun w hw => ?_, by simpa using hg X⟩
  simpa using hg (C ⟨w,hw⟩)

lemma isAlgebraic_of_finite_orbit {z : ℂ} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ g : AutC, Fixes g K → g z ∈ s) : IsAlgebraic K z := by
  by_contra hz
  apply Set.infinite_range_of_injective (f := fun n : ℕ => z+n) (by intro m n; simp)
  refine hs.subset ?_
  rintro _ ⟨n,rfl⟩
  change z+n ∈ s
  have hn : IsAlgebraic K (n:ℂ) := mem_algebraicClosure_iff.mp ((algebraicClosure K ℂ).natCast_mem n)
  obtain ⟨g,hg,e⟩ := extendTrans hz (z' := z+n) fun he =>
    hz (by simpa using he.sub hn)
  exact e ▸ h _ hg

lemma mem_iff_fixed {z : ℂ} :
    z ∈ K ↔ ∀ g : AutC, Fixes g K → g z = z := by
  refine ⟨fun hz _ hg => hg _ hz, fun h => ?_⟩
  let := adjoin.finiteDimensional (isAlgebraic_of_finite_orbit (Set.finite_singleton z) h).isIntegral
  have e : K⟮z⟯ = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff, ← AlgHom.card _ _ ℂ, Fintype.card_eq_one_iff]
    refine ⟨K⟮z⟯.val, fun j => adjoin_algHom_ext _ ?_⟩
    rintro u (rfl : u = z)
    obtain ⟨g,hg,hj⟩ := extendAlg K⟮u⟯.val j
    exact (hj _).symm.trans (h g hg)
  obtain ⟨x,rfl⟩ := (e ▸ mem_adjoin_simple_self _ _ : z ∈ (⊥ : IntermediateField K ℂ))
  exact x.property

/-- Invariants; no closure assumption needed. -/
def invariants (s : Set AutC) : Amb :=
  { carrier := {x | ∀ g ∈ s, g x = x},
    zero_mem' := fun _ _ => map_zero _,
    one_mem' := fun _ _ => map_one _, add_mem' := fun hx hy g hg => by rw [map_add, hx g hg, hy g hg],
    mul_mem' := fun hx hy g hg => by rw [map_mul, hx g hg, hy g hg],
    inv_mem' := fun _ hx g hg => by rw [map_inv₀, hx g hg],
    algebraMap_mem' := fun x g _ => by simp }

lemma mem_invariants {s : Set AutC} {x} :
    x ∈ invariants s ↔ ∀ g ∈ s, g x = x := Iff.rfl

variable {L : Amb} {g h : AutC}

lemma fixes_iff_le : Fixes g K ↔ K ≤ invariants {g} := by
  simp [Fixes, SetLike.le_def, mem_invariants]

lemma fixes_bot (g : AutC) : Fixes g ⊥ := fixes_iff_le.mpr bot_le

lemma fixes_sup : Fixes g (K ⊔ L) ↔ Fixes g K ∧ Fixes g L := by
  simp [fixes_iff_le]

lemma fixes_adjoin {s : Set ℂ} :
    Fixes g (adjoin ℚ s) ↔ ∀ x ∈ s, g x = x := by
  simp [fixes_iff_le, adjoin_le_iff, Set.subset_def, mem_invariants]

lemma Fixes.mono (hg : Fixes g L) (e : K ≤ L) : Fixes g K :=
  fun x hx => hg x (e hx)

lemma Fixes.sup (hg : Fixes g K) (hg' : Fixes g L) : Fixes g (K ⊔ L) :=
  fixes_sup.mpr ⟨hg,hg'⟩

lemma Fixes.one (K : Amb) : Fixes 1 K := fun _ _ => rfl

lemma Fixes.mul (hg : Fixes g K) (hh : Fixes h K) : Fixes (g*h) K :=
  fun x hx => (congrArg g (hh x hx)).trans (hg x hx)

lemma Fixes.inv (hg : Fixes g K) : Fixes g⁻¹ K :=
  fun x hx => g.injective ((g.apply_symm_apply x).trans (hg x hx).symm)

lemma map_mem_alg (g : AutC) {x} : g x ∈ alg ↔ x ∈ alg :=
  map_mem_algebraicClosure_iff g.toRingHom.toRatAlgHom

lemma exists_rat_of_fixed {z : ℂ} (h : ∀ g : AutC, g z = z) :
    ∃ q : ℚ, ↑q = z :=
  mem_iff_fixed (K := ⊥) |>.mpr fun g _ => h g


end GalH

namespace AVH

lemma pv_act_mul {X : PV} {g h : AutC} (hg : X.Stable g) (hh : X.Stable h) (x : X.pts) :
    X.act (g * h) x = X.act g (X.act h x) :=
  PVX.act_eq (funext fun i => by rw [hg.coord_act, hh.coord_act]; rfl)

lemma pv_stable_mul {X : PV} {g h : AutC} (hg : X.Stable g) (hh : X.Stable h) :
    X.Stable (g * h) where
  coord_act x i := by rw [pv_act_mul hg hh, hg.coord_act, hh.coord_act]; rfl
  coord_act_inv x i := by
    rw [show (g * h)⁻¹ = h⁻¹ * g⁻¹ from mul_inv_rev g h,
      pv_act_mul (PVX.stable_inv hh) (PVX.stable_inv hg),
      hh.coord_act_inv, hg.coord_act_inv]; rfl

lemma pv_defined_mono {X : PV} {F K : Amb} (h : X.Defined F) (hle : F ≤ K) : X.Defined K :=
  fun _ hg => h (Gal.fixes_mono hg hle)

lemma pv_rat_mono {X : PV} {F K : Amb} {x : X.pts} (h : X.Rat F x) (hle : F ≤ K) :
    X.Rat K x :=
  fun i => hle (h i)

lemma pv_rat_act {X : PV} {F : Amb} {g : AutC} {x : X.pts}
    (_hg : X.Stable g) (h : X.Rat F x) (hf : Fixes g F) : X.act g x = x :=
  PVX.act_eq (funext fun i => (hf _ (h i)).symm)

lemma pv_defined_rat_iff {X : PV} {F : Amb} (h : X.Defined F) (x : X.pts) :
    X.Rat F x ↔ ∀ g : AutC, Fixes g F → X.act g x = x := by
  constructor
  · exact fun hx g hg => pv_rat_act (h hg) hx hg
  · intro hx i
    exact Gal.mem_iff_fixed.mpr fun g hg => by
      have e := congrFun (congrArg X.coord (hx g hg)) i
      rwa [(h hg).coord_act] at e

lemma stable_act_mul {X : AV} {g h : AutC} (hg : X.Stable g) (hh : X.Stable h) (x : X.pts) :
    X.act (g * h) x = X.act g (X.act h x) :=
  pv_act_mul hg.toStable hh.toStable x

lemma stable_act_zero {X : AV} {g : AutC} (hg : X.Stable g) : X.act g 0 = 0 := by
  have h := hg.act_add 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

def actEquiv {X : AV} {g : AutC} (hg : X.Stable g) : X.pts ≃+ X.pts where
  toFun := X.toPV.act g
  invFun := X.toPV.act g⁻¹
  left_inv := fun x => PVX.stable_act_inv_act hg.toStable x
  right_inv := fun x => PVX.stable_act_act_inv hg.toStable x
  map_add' := hg.act_add

lemma actEquiv_apply {X : AV} {g : AutC} (hg : X.Stable g) (x : X.pts) :
    actEquiv hg x = X.toPV.act g x := rfl

lemma stable_act_neg {X : AV} {g : AutC} (hg : X.Stable g) (x : X.pts) :
    X.act g (-x) = -X.act g x :=
  map_neg (actEquiv hg) x

lemma stable_act_sub {X : AV} {g : AutC} (hg : X.Stable g) (x y : X.pts) :
    X.act g (x - y) = X.act g x - X.act g y :=
  map_sub (actEquiv hg) x y

lemma stable_act_nsmul {X : AV} {g : AutC} (hg : X.Stable g) (n : ℕ) (x : X.pts) :
    X.act g (n • x) = n • X.act g x :=
  map_nsmul (actEquiv hg) n x

lemma stable_act_zsmul {X : AV} {g : AutC} (hg : X.Stable g) (n : ℤ) (x : X.pts) :
    X.act g (n • x) = n • X.act g x :=
  map_zsmul (actEquiv hg) n x

lemma stable_mul {X : AV} {g h : AutC} (hg : X.Stable g) (hh : X.Stable h) :
    X.Stable (g * h) where
  toStable := pv_stable_mul hg.toStable hh.toStable
  act_add x y := by rw [stable_act_mul hg hh, hh.act_add, hg.act_add, ← stable_act_mul hg hh, ← stable_act_mul hg hh]

lemma stable_inv {X : AV} {g : AutC} (hg : X.Stable g) : X.Stable g⁻¹ where
  toStable := PVX.stable_inv hg.toStable
  act_add x y := by
    have h := hg.toStable
    apply (actEquiv hg).injective
    change X.act g (X.act g⁻¹ (x + y)) = X.act g (X.act g⁻¹ x + X.act g⁻¹ y)
    rw [PVX.stable_act_act_inv h, hg.act_add, PVX.stable_act_act_inv h, PVX.stable_act_act_inv h]

lemma defined_mono {X : AV} {F K : Amb} (h : X.Defined F) (hle : F ≤ K) : X.Defined K :=
  fun _ hg => h (Gal.fixes_mono hg hle)

lemma defined_pv {X : AV} {F : Amb} (h : X.Defined F) : X.toPV.Defined F :=
  fun _ hg => (h hg).toStable

lemma defined_rat_iff {X : AV} {F : Amb} (h : X.Defined F) (x : X.pts) :
    X.Rat F x ↔ ∀ g : AutC, Fixes g F → X.act g x = x :=
  pv_defined_rat_iff (defined_pv h) x

lemma defined_rat_zero {X : AV} {F : Amb} (h : X.Defined F) : X.Rat F 0 :=
  (defined_rat_iff h 0).mpr fun _ hg => stable_act_zero (h hg)

lemma defined_rat_add {X : AV} {F : Amb} (h : X.Defined F) {x y : X.pts}
    (hx : X.Rat F x) (hy : X.Rat F y) : X.Rat F (x + y) :=
  (defined_rat_iff h _).mpr fun _ hg => by
    rw [(h hg).act_add, (defined_rat_iff h x).mp hx _ hg, (defined_rat_iff h y).mp hy _ hg]

lemma defined_rat_neg {X : AV} {F : Amb} (h : X.Defined F) {x : X.pts}
    (hx : X.Rat F x) : X.Rat F (-x) :=
  (defined_rat_iff h _).mpr fun _ hg => by
    rw [stable_act_neg (h hg), (defined_rat_iff h x).mp hx _ hg]

lemma defined_rat_sub {X : AV} {F : Amb} (h : X.Defined F) {x y : X.pts}
    (hx : X.Rat F x) (hy : X.Rat F y) : X.Rat F (x - y) :=
  (defined_rat_iff h _).mpr fun _ hg => by
    rw [stable_act_sub (h hg), (defined_rat_iff h x).mp hx _ hg, (defined_rat_iff h y).mp hy _ hg]

lemma defined_rat_nsmul {X : AV} {F : Amb} (h : X.Defined F) (n : ℕ) {x : X.pts}
    (hx : X.Rat F x) : X.Rat F (n • x) :=
  (defined_rat_iff h _).mpr fun _ hg => by
    rw [stable_act_nsmul (h hg), (defined_rat_iff h x).mp hx _ hg]

lemma defined_algebraic {X : AV} {F : Amb} [NumberField F] (h : X.Defined F) :
    X.Algebraic := ⟨⟨F, inferInstance, h⟩⟩

lemma pv_defined_up {X : PV} {F : Amb} (h : X.Defined F) : X.Defined (F ⊔ ⊥) :=
  pv_defined_mono h le_sup_left

end AVH

end Conjectures.Bsd.ShaAvSmoothV1
