import Conjectures.Bsd.ShaAvCoarseShiftLaw.M03aMetricChord
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Nullstellensatz

/-!
Galois action on PV, algebraic-number characterization via automorphisms,
projective Nullstellensatz, and metric distortion bounds for polynomial maps.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Green/{Galois,Number}.lean
  OAI/NumberTheory/ShaAV/AV/Act.lean
  OAI/NumberTheory/ShaAV/PV/Basepoint.lean
  OAI/NumberTheory/ShaAV/Metric/{Forms,Rat,Distortion}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseShiftLaw

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Cardinal IntermediateField Filter MvPolynomial
open scoped Pointwise

/-! ## Field theory over C (Green.Galois & Green.Number) -/

namespace Gal

private lemma extendCore {F R L M : Type}
    [Field F] [CommRing R] [Algebra F R] [Nontrivial R]
    [Field L] [IsAlgClosed L] [Algebra F L]
    [Field M] [IsAlgClosed M] [Algebra F M]
    (h : Algebra.trdeg F R < ℵ₀) (h' : Algebra.trdeg F L = Algebra.trdeg F M)
    (i : R →ₐ[F] L) (j : R →ₐ[F] M) (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ g : L ≃+* M, ∀ x, g (i x) = j x := by
  letI := i.toRingHom.toAlgebra
  letI := j.toRingHom.toAlgebra
  letI := (faithfulSMul_iff_algebraMap_injective R L).mpr hi
  letI := (faithfulSMul_iff_algebraMap_injective R M).mpr hj
  haveI : IsScalarTower F R L := .of_algebraMap_eq fun x => (i.commutes x).symm
  haveI : IsScalarTower F R M := .of_algebraMap_eq fun x => (j.commutes x).symm
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R M
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.mp (Cardinal.eq_of_add_eq_add_left
    (by rw [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg, trdeg_add_eq, trdeg_add_eq, h']) h)
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let a := hs.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv _ e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv _ _ a.toRingEquiv, fun x => ?_⟩
  have c := RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap L M a.toRingEquiv)
    (algebraMap R _ x)
  exact c.trans (congrArg Subtype.val (a.commutes x))

private lemma extendAlg {K : Amb} {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (i j : L →ₐ[K] ℂ) : ∃ g : AutC, Fixes g K ∧ ∀ x, g (i x) = j x := by
  obtain ⟨g, hg⟩ := extendCore (by rw [trdeg_eq_zero]; exact aleph0_pos) rfl i j i.injective j.injective
  refine ⟨g, fun z hz => ?_, hg⟩
  simpa using hg (algebraMap K _ ⟨z, hz⟩)

private lemma extendTrans {K : Amb} {z z' : ℂ}
    (hz : Transcendental K z) (hz' : Transcendental K z') :
    ∃ g : AutC, Fixes g K ∧ g z = z' := by
  obtain ⟨g, hg⟩ := extendCore (by simp) rfl (Polynomial.aeval z) (Polynomial.aeval z')
    (transcendental_iff_injective.mp hz) (transcendental_iff_injective.mp hz')
  refine ⟨g, fun w hw => ?_, by simpa using hg Polynomial.X⟩
  simpa using hg (Polynomial.C ⟨w, hw⟩)

private lemma isAlgebraic_of_finite_orbit {K : Amb} {z : ℂ} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ g : AutC, Fixes g K → g z ∈ s) : IsAlgebraic K z := by
  by_contra hz
  apply Set.infinite_range_of_injective (f := fun n : ℕ => z + n) (by intro m n; simp)
  refine hs.subset ?_
  rintro _ ⟨n, rfl⟩
  change z + n ∈ s
  have hn : IsAlgebraic K (n : ℂ) := mem_algebraicClosure_iff.mp ((algebraicClosure K ℂ).natCast_mem n)
  obtain ⟨g, hg, e⟩ := extendTrans hz (z' := z + n) fun he =>
    hz (by simpa using he.sub hn)
  exact e ▸ h _ hg

lemma mem_iff_fixed {K : Amb} {z : ℂ} :
    z ∈ K ↔ ∀ g : AutC, Fixes g K → g z = z := by
  refine ⟨fun hz _ hg => hg _ hz, fun h => ?_⟩
  letI := adjoin.finiteDimensional (isAlgebraic_of_finite_orbit (Set.finite_singleton z) h).isIntegral
  have e : K⟮z⟯ = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff, ← AlgHom.card _ _ ℂ, Fintype.card_eq_one_iff]
    refine ⟨K⟮z⟯.val, fun j => adjoin_algHom_ext _ ?_⟩
    rintro u (rfl : u = z)
    obtain ⟨g, hg, hj⟩ := extendAlg K⟮u⟯.val j
    exact (hj _).symm.trans (h g hg)
  obtain ⟨x, rfl⟩ := (e ▸ mem_adjoin_simple_self _ _ : z ∈ (⊥ : IntermediateField K ℂ))
  exact x.property

lemma fixes_mono {K L : Amb} {g : AutC} (hg : Fixes g L) (e : K ≤ L) : Fixes g K :=
  fun x hx => hg x (e hx)

lemma le_alg (K : Amb) [NumberField K] : K ≤ alg :=
  le_algebraicClosure _ _ K

lemma av_defined_alg (X : AV) [X.Algebraic] : X.Defined alg := by
  obtain ⟨K, _, h⟩ := AV.Algebraic.exists_defined (X := X)
  exact fun _ hg => h (fixes_mono hg (le_alg K))

end Gal

/-! ## Galois action on PV coordinates and functions -/

namespace PVX

variable {X Y : PV} {g h : AutC} {F : Amb}

lemma act_eq {x y : X.pts} (he : X.coord y = g ∘ X.coord x) : X.act g x = y := by
  unfold PV.act
  split
  · rename_i e
    exact X.coord_injective (e.choose_spec.trans he.symm)
  · rename_i hn
    exact (hn ⟨y, he⟩).elim

lemma stable_act_inv_act (hg : X.Stable g) (x : X.pts) : X.act g⁻¹ (X.act g x) = x :=
  X.coord_injective (funext fun i => by rw [hg.coord_act_inv, hg.coord_act]; exact g.symm_apply_apply _)

lemma stable_act_act_inv (hg : X.Stable g) (x : X.pts) : X.act g (X.act g⁻¹ x) = x :=
  X.coord_injective (funext fun i => by rw [hg.coord_act, hg.coord_act_inv]; exact g.apply_symm_apply _)

lemma stable_inv (hg : X.Stable g) : X.Stable g⁻¹ :=
  ⟨hg.coord_act_inv, by simpa using hg.coord_act⟩

lemma stable_surjective (hg : X.Stable g) : Function.Surjective (X.act g) :=
  fun y => ⟨X.act g⁻¹ y, stable_act_act_inv hg y⟩

lemma stable_of_exists
    (h1 : ∀ x : X.pts, ∃ y, X.coord y = (g : ℂ → ℂ) ∘ X.coord x)
    (h2 : ∀ x : X.pts, ∃ y, X.coord y = ((g⁻¹ : AutC) : ℂ → ℂ) ∘ X.coord x) : X.Stable g where
  coord_act x i := by
    obtain ⟨y, hy⟩ := h1 x
    rw [act_eq hy]
    exact congrFun hy i
  coord_act_inv x i := by
    obtain ⟨y, hy⟩ := h2 x
    rw [act_eq (g := g⁻¹) hy]
    exact congrFun hy i

private lemma prod_coord_act (hx : X.Stable g) (hy : Y.Stable g) (z : X.pts × Y.pts) :
    (X.prod Y).coord (X.act g z.1, Y.act g z.2) = (g : ℂ → ℂ) ∘ (X.prod Y).coord z := by
  funext k
  obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective k
  change X.coord (X.act g z.1) i * Y.coord (Y.act g z.2) j = g (X.coord z.1 i * Y.coord z.2 j)
  rw [map_mul, hx.coord_act, hy.coord_act]

lemma stable_prod (hx : X.Stable g) (hy : Y.Stable g) : (X.prod Y).Stable g :=
  stable_of_exists (fun z => ⟨(X.act g z.1, Y.act g z.2), prod_coord_act hx hy z⟩)
    (fun z => ⟨(X.act g⁻¹ z.1, Y.act g⁻¹ z.2), prod_coord_act (stable_inv hx) (stable_inv hy) z⟩)

lemma defined_prod (hx : X.Defined F) (hy : Y.Defined F) : (X.prod Y).Defined F :=
  fun _ hg => stable_prod (hx hg) (hy hg)

def gal (X : PV) (g : AutC) : (X.pts → ℂ) →+* (X.pts → ℂ) where
  toFun f x := g (f (X.act g⁻¹ x))
  map_one' := funext fun _ => map_one g
  map_mul' _ _ := funext fun _ => map_mul g _ _
  map_zero' := funext fun _ => map_zero g
  map_add' _ _ := funext fun _ => map_add g _ _

lemma gal_smul (X : PV) (g : AutC) (c : ℂ) (f : X.pts → ℂ) :
    gal X g (c • f) = g c • gal X g f :=
  funext fun x => map_mul g c (f (X.act g⁻¹ x))

lemma stable_gal_act (hg : X.Stable g) (f : X.pts → ℂ) (x : X.pts) :
    gal X g f (X.act g x) = g (f x) := by
  change g (f (X.act g⁻¹ (X.act g x))) = g (f x)
  rw [stable_act_inv_act hg]

lemma stable_gal_eq_iff (hg : X.Stable g) {f f' : X.pts → ℂ} :
    gal X g f = f' ↔ ∀ x, f' (X.act g x) = g (f x) := by
  constructor
  · rintro rfl; exact stable_gal_act hg _
  · intro e
    funext y
    obtain ⟨x, rfl⟩ := stable_surjective hg y
    rw [stable_gal_act hg, e]

lemma stable_gal_var (hg : X.Stable g) (i : X.ι) :
    gal X g (X.var i) = X.var i :=
  (stable_gal_eq_iff hg).mpr fun x => hg.coord_act x i

lemma stable_gal_ev (hg : X.Stable g) (P : MvPolynomial X.ι ℂ) :
    gal X g (X.ev P) = X.ev (P.map g.toRingHom) := by
  refine (stable_gal_eq_iff hg).mpr fun x => ?_
  change aeval _ _ = g.toRingHom (aeval _ _)
  rw [aeval_eq_eval, aeval_eq_eval, map_eval]
  exact congrArg (fun v => eval v (P.map g.toRingHom)) (funext fun i => hg.coord_act x i)

/-! ## Projective Nullstellensatz (PV.Basepoint) -/

private def liftIdeal (X : PV) (R : ℕ → Submodule ℂ (X.pts → ℂ)) : Ideal (MvPolynomial X.ι ℂ) :=
  Ideal.span {P | ∃ n, IsHomogeneous P n ∧ X.ev P ∈ R n}

private lemma of_mem_liftIdeal (X : PV) (R : ℕ → Submodule ℂ (X.pts → ℂ))
    (hmul : ∀ m n, R m * X.forms n ≤ R (m + n))
    {d : ℕ} {P : MvPolynomial X.ι ℂ} (hP : IsHomogeneous P d)
    (h : P ∈ liftIdeal X R) : X.ev P ∈ R d := by
  rw [← homogeneousComponent_eq_self hP]
  clear hP
  unfold liftIdeal Ideal.span at h
  induction h using Submodule.closure_induction with
  | zero => simp
  | add _ _ _ _ h k =>
      rw [map_add, map_add]
      exact (R d).add_mem h k
  | smul_mem A B h =>
      obtain ⟨m, hB, h⟩ := h
      rw [smul_eq_mul, mul_comm, ← sum_homogeneousComponent A, Finset.mul_sum, map_sum, map_sum]
      apply Submodule.sum_mem
      intro n _
      have hA := homogeneousComponent_isHomogeneous n A
      rw [homogeneousComponent_of_mem (hB.mul hA)]
      split
      · subst d
        rw [map_mul]
        exact hmul m n (Submodule.mul_mem_mul h ⟨_, hA, rfl⟩)
      · simp

private lemma radical_liftIdeal (X : PV) (R : ℕ → Submodule ℂ (X.pts → ℂ))
    {d : ℕ} (hd : 0 < d) {P : MvPolynomial X.ι ℂ} (hP : IsHomogeneous P d)
    (hbase : ∀ x : X.pts, X.ev P x ≠ 0 → ∃ m g, g ∈ R m ∧ g ∈ X.forms m ∧ g x ≠ 0) :
    P ∈ (liftIdeal X R).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  intro u hu
  rw [aeval_eq_eval]
  by_cases hz : u = 0
  · subst u
    simpa [zero_pow hd.ne'] using eval_smul hP 0 0
  have hub {m : ℕ} {Q : MvPolynomial X.ι ℂ} (hQ : IsHomogeneous Q m)
      (h : X.ev Q ∈ R m) : eval u Q = 0 := by
    rw [← aeval_eq_eval]
    exact hu Q (Ideal.subset_span ⟨_, hQ, h⟩)
  obtain ⟨x, c, hx⟩ : ∃ (x : X.pts) (c : ℂ), u = c • X.coord x := by
    apply cut_smul X hz
    intro m Q hQ h
    apply hub hQ
    have he : X.ev Q = 0 := funext fun y => by rw [ev_apply, h]; rfl
    rw [he]
    exact (R m).zero_mem
  rw [hx, eval_smul hP]
  by_contra hn
  have hnx : X.ev P x ≠ 0 := by
    rw [ev_apply]
    exact (mul_ne_zero_iff.mp hn).2
  obtain ⟨m, _, h, hform, hne⟩ := hbase x hnx
  obtain ⟨Q, hQ, rfl⟩ := (mem_forms X).mp hform
  have hc : c ≠ 0 := by
    rintro rfl
    exact hz (by simpa using hx)
  have hzQ := hub hQ h
  rw [hx, eval_smul hQ] at hzQ
  rw [ev_apply] at hne
  exact mul_ne_zero (pow_ne_zero _ hc) hne hzQ

private lemma eventually_radical_pow (X : PV) (R : ℕ → Submodule ℂ (X.pts → ℂ)) :
    ∀ᶠ k : ℕ in atTop, (liftIdeal X R).radical ^ k ≤ liftIdeal X R := by
  obtain ⟨n, hn⟩ := (liftIdeal X R).exists_radical_pow_le_of_fg
    (IsNoetherian.noetherian _)
  exact (eventually_ge_atTop n).mono fun _ h => (Ideal.pow_le_pow_right h).trans hn

lemma eventually_forms_le (X : PV) (R : ℕ → Submodule ℂ (X.pts → ℂ))
    (hmul : ∀ m n, R m * X.forms n ≤ R (m + n))
    (hbase : ∀ x : X.pts, ∃ m g, g ∈ R m ∧ g ∈ X.forms m ∧ g x ≠ 0) :
    ∀ᶠ k : ℕ in atTop, X.forms k ≤ R k := by
  have h : ∀ k : ℕ, ∀ P ∈ homogeneousSubmodule X.ι ℂ 1 ^ k,
      P ∈ (liftIdeal X R).radical ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, pow_succ]
        intro P hP
        refine Submodule.mul_induction_on hP ?_ (fun _ _ => Ideal.add_mem _)
        intro A hA B hB
        exact Ideal.mul_mem_mul (ih A hA)
          (radical_liftIdeal X R Nat.one_pos hB fun x _ => hbase x)
  simp only [homogeneousSubmodule_one_pow] at h
  refine (eventually_radical_pow X R).mono ?_
  rintro k hk _ ⟨P, hP, rfl⟩
  exact of_mem_liftIdeal X R hmul hP (hk (h k P hP))

lemma eventually_mul_forms_eq (X : PV) {d : ℕ}
    (V : Submodule ℂ (X.pts → ℂ)) (hV : V ≤ X.forms d)
    (hbase : ∀ x : X.pts, ∃ f ∈ V, f x ≠ 0) :
    ∀ᶠ n : ℕ in atTop, V * X.forms n = X.forms (d + n) := by
  let J := fun k => if d ≤ k then V * X.forms (k - d) else 0
  have h : ∀ᶠ k : ℕ in atTop, X.forms k ≤ J k := by
    apply eventually_forms_le X J
    · intro m n
      by_cases h : d ≤ m
      · have h' : d ≤ m + n := by omega
        simp only [J, if_pos h, if_pos h', mul_assoc, forms_mul,
          show m + n - d = m - d + n by omega, le_refl]
      · simp [J, h]
    · intro x
      obtain ⟨f, hf, hfx⟩ := hbase x
      exact ⟨d, f, by simpa [J, forms_zero] using hf, hV hf, hfx⟩
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  refine (eventually_ge_atTop k).mono fun n hn => le_antisymm ?_ ?_
  · rw [← forms_mul]
    gcongr
  · simpa [J] using hk (d + n) (by omega)

/-! ## Adelic bounds on systems of forms (Metric.Forms) -/

lemma bound_of_span (X : PV) (s : Set (X.pts → ℂ))
    (hs : ∀ f ∈ s, ∀ g, Fixes g alg → gal X g f = f)
    (B : World → X.pts → ℝ) (hB : ∀ w x, 0 ≤ B w x)
    (hb : ∀ f ∈ s, ∀ w x, w.v (f x) ≤ B w x)
    (F : X.pts → ℂ) (hF : F ∈ Submodule.span ℂ s)
    (hf : ∀ g, Fixes g alg → gal X g F = F) :
    ∃ c : Slack, ∀ w x, w.v (F x) ≤ c.toFun w * B w x := by
  obtain ⟨s', hs', hF⟩ := Submodule.mem_span_finite_of_mem_span hF
  obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent ℂ (s' : Set (X.pts → ℂ))
  letI : Fintype t := (s'.finite_toSet.subset ht).fintype
  have ht' (i : t) : i.val ∈ s := hs' (ht i.property)
  rw [← he, ← Subtype.range_val (s := t), Submodule.mem_span_range_iff_exists_fun] at hF
  obtain ⟨a, rfl⟩ := hF
  have ha (i : t) : a i ∈ alg := by
    refine Gal.mem_iff_fixed.mpr fun g hg => ?_
    exact Fintype.linearIndependent_iffₛ.mp hi (fun j => g (a j)) a
      (by simpa only [map_sum, gal_smul, fun j => hs _ (ht' j) g hg] using hf g hg) i
  obtain ⟨c, hc⟩ := Sl.exists_majorant_v_finite ha
  refine ⟨Sl.mul (Sl.arch (Fintype.card t)) c, fun w x => ?_⟩
  rw [Sl.mul_apply, Finset.sum_apply, mul_assoc]
  refine (W.v_sum w _ _ (mul_nonneg (Sl.nonneg c w) (hB w x)) ?_).trans ?_
  · intro i _
    rw [Pi.smul_apply, smul_eq_mul, map_mul]
    exact mul_le_mul (hc w i) (hb _ (ht' i) w x) (w.v.nonneg _) (Sl.nonneg c w)
  · rw [Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (Sl.loss_le_arch _ _)
      (mul_nonneg (Sl.nonneg c w) (hB w x))

private lemma coord_pow_bound (X : PV) (hX : X.Defined alg) {d : ℕ} {f : X.pts → ℂ}
    (hf : f ∈ Set.range X.var ^ d) :
    (∀ g, Fixes g alg → gal X g f = f) ∧
    ∀ w x, w.v (f x) ≤ X.size w x ^ d := by
  induction d generalizing f with
  | zero =>
    rw [pow_zero, Set.mem_one] at hf
    simp [hf]
  | succ d ih =>
    rw [pow_succ, Set.mem_mul] at hf
    obtain ⟨f, hf, _, ⟨i, rfl⟩, rfl⟩ := hf
    exact ⟨fun g hg => by rw [map_mul, (ih hf).1 g hg, stable_gal_var (hX hg)],
      fun w x => by
        rw [Pi.mul_apply, map_mul, pow_succ]
        exact mul_le_mul ((ih hf).2 w x) (le_size X w x i) (w.v.nonneg _)
          (pow_nonneg (size_pos X w x).le d)⟩

lemma form_bound (X : PV) (hX : X.Defined alg) {d : ℕ} {f : X.pts → ℂ}
    (hf : f ∈ X.forms d) (ha : ∀ g, Fixes g alg → gal X g f = f) :
    ∃ c : Slack, ∀ w x, w.v (f x) ≤ c.toFun w * X.size w x ^ d := by
  rw [← forms_pow, forms_one, Submodule.span_pow] at hf
  exact bound_of_span X _ (fun _ h => (coord_pow_bound X hX h).1)
    _ (fun w x => pow_nonneg (size_pos X w x).le d)
    (fun _ h => (coord_pow_bound X hX h).2) _ hf ha

lemma form_sup_upper (X : PV) (hX : X.Defined alg) {d : ℕ} {ι : Type*} [Finite ι]
    (f : ι → X.pts → ℂ) (hf : ∀ i, f i ∈ X.forms d)
    (ha : ∀ i g, Fixes g alg → gal X g (f i) = f i) :
    ∃ c : Slack, ∀ w x, w.sup (fun i => f i x) ≤ c.toFun w * X.size w x ^ d := by
  choose c hc using fun i => form_bound X hX (hf i) (ha i)
  obtain ⟨c', hc'⟩ := Sl.uniform c
  refine ⟨c', fun w x => ?_⟩
  have h0 := pow_nonneg (size_pos X w x).le d
  exact W.sup_le w (mul_nonneg (Sl.nonneg c' _) h0) fun i =>
    (hc i w x).trans (mul_le_mul_of_nonneg_right (hc' i w) h0)

lemma form_sup_lower (X : PV) (hX : X.Defined alg) {d : ℕ} {ι : Type*} [Finite ι]
    (f : ι → X.pts → ℂ) (hf : ∀ i, f i ∈ X.forms d)
    (ha : ∀ i g, Fixes g alg → gal X g (f i) = f i)
    (hbase : ∀ x : X.pts, ∃ i, f i x ≠ 0) :
    ∃ c : Slack, ∀ w x, X.size w x ^ d ≤ c.toFun w * w.sup (fun i => f i x) := by
  obtain ⟨n, hn⟩ := (eventually_mul_forms_eq X (d := d)
    (Submodule.span ℂ (Set.range f))
    (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hf i))
    (fun x => by
      obtain ⟨i, hi⟩ := hbase x
      exact ⟨f i, Submodule.subset_span (Set.mem_range_self _), hi⟩)).exists
  rw [← forms_pow X n, forms_one, Submodule.span_pow, Submodule.span_mul_span] at hn
  let B (w : World) (x : X.pts) := w.sup (fun i => f i x) * X.size w x ^ n
  have h (j : X.ι) : ∃ c : Slack, ∀ w x,
      w.v ((X.var j ^ (d + n)) x) ≤ c.toFun w * B w x := by
    refine bound_of_span X (Set.range f * Set.range X.var ^ n) ?_ B ?_ ?_ _ ?_ ?_
    · simp only [Set.mem_mul]
      rintro _ ⟨_, ⟨i, rfl⟩, F, hF, rfl⟩ g hg
      rw [map_mul, ha i g hg, (coord_pow_bound X hX hF).1 g hg]
    · exact fun w x => mul_nonneg (W.sup_nonneg w _) (pow_nonneg (size_pos X w x).le n)
    · simp only [Set.mem_mul]
      rintro _ ⟨_, ⟨i, rfl⟩, F, hF, rfl⟩ w x
      rw [Pi.mul_apply, map_mul]
      exact mul_le_mul (W.le_sup w (fun i => f i x) i) ((coord_pow_bound X hX hF).2 w x)
        (w.v.nonneg _) (W.sup_nonneg w _)
    · rw [hn]
      simpa only [one_mul] using pow_mem X (var_mem X j) (d + n)
    · exact fun g hg => by rw [map_pow, stable_gal_var (hX hg)]
  choose c hc using h
  obtain ⟨c', hc'⟩ := Sl.uniform c
  refine ⟨c', fun w x => ?_⟩
  obtain ⟨j, hj⟩ := exists_peak X w x
  have hh := hc j w x
  change w.v ((X.coord x j) ^ (d + n)) ≤ (c j).toFun w * (w.sup (fun i => f i x) * X.size w x ^ n) at hh
  rw [map_pow, hj, pow_add] at hh
  have hle : X.size w x ^ d * X.size w x ^ n ≤ (c'.toFun w * w.sup (fun i => f i x)) * X.size w x ^ n := by
    calc X.size w x ^ d * X.size w x ^ n
        ≤ (c j).toFun w * (w.sup (fun i => f i x) * X.size w x ^ n) := hh
      _ ≤ c'.toFun w * (w.sup (fun i => f i x) * X.size w x ^ n) :=
          mul_le_mul_of_nonneg_right (hc' j w) (mul_nonneg (W.sup_nonneg w _) (pow_nonneg (size_pos X w x).le n))
      _ = (c'.toFun w * w.sup (fun i => f i x)) * X.size w x ^ n := by ring
  exact le_of_mul_le_mul_right hle (pow_pos (size_pos X w x) n)

/-! ## Distortion for maps given by homogeneous coordinates (Metric.Distortion) -/

lemma exists_unit_align (X : PV) (w : World) (x y : X.pts) :
    ∃ a b : ℂ, w.sup (a • X.coord x) = 1 ∧ w.sup (b • X.coord y) ≤ 1 ∧
      w.sup (a • X.coord x - b • X.coord y) ≤ X.chord w x y := by
  obtain ⟨c, hc, he⟩ := exists_align X w x y
  obtain ⟨i, hi⟩ := exists_peak X w x
  let a := (X.coord x i)⁻¹
  have ha : w.v a * X.size w x = 1 := by
    change w.v (X.coord x i)⁻¹ * X.size w x = 1
    rw [map_inv₀, hi, inv_mul_cancel₀ (size_pos X w x).ne']
  refine ⟨a, a * c, ?_, ?_, ?_⟩
  · rw [W.sup_smul]; exact ha
  · rw [W.sup_smul, map_mul]
    calc w.v a * w.v c * X.size w y = w.v a * (w.v c * X.size w y) := by ring
      _ ≤ w.v a * X.size w x := mul_le_mul_of_nonneg_left hc (w.v.nonneg _)
      _ = 1 := ha
  · rw [mul_smul, ← smul_sub, W.sup_smul]
    calc w.v a * w.sup (X.coord x - c • X.coord y)
        ≤ w.v a * (X.chord w x y * X.size w x) := mul_le_mul_of_nonneg_left he (w.v.nonneg _)
      _ = X.chord w x y * (w.v a * X.size w x) := by ring
      _ = X.chord w x y := by rw [ha, mul_one]

lemma exists_coeff_slack {ι : Type*} (P : MvPolynomial ι ℂ)
    (ha : ∀ d, P.coeff d ∈ alg) :
    ∃ c : Slack, ∀ w d, w.v (P.coeff d) ≤ c.toFun w := by
  obtain ⟨c, hc⟩ := Sl.exists_majorant_v_finite (fun d : P.support => ha d)
  refine ⟨c, fun w d => ?_⟩
  rcases eq_or_ne (P.coeff d) 0 with he | he
  · rw [he, map_zero]; exact Sl.nonneg c _
  · exact hc w ⟨d, MvPolynomial.mem_support_iff.mpr he⟩

lemma exists_polyLip {ι : Type*} [Finite ι] (P : MvPolynomial ι ℂ)
    (ha : ∀ d, P.coeff d ∈ alg) :
    ∃ c : Slack, ∀ w x y, w.sup x ≤ 1 → w.sup y ≤ 1 →
      w.v (P.eval x - P.eval y) ≤ c.toFun w * w.sup (x - y) := by
  obtain ⟨c, hc⟩ := exists_coeff_slack P ha
  refine ⟨Sl.mul (Sl.mul (Sl.arch P.support.card) c) (Sl.arch P.totalDegree),
    fun w x y hx hy => ?_⟩
  have h := W.v_eval_sub_le w P le_rfl (W.sup_nonneg w (x - y)) (hc w)
    (fun i => (W.le_sup w x i).trans hx)
    (fun i => (W.le_sup w y i).trans hy)
    (fun i => W.le_sup w (x - y) i)
  rw [one_pow, mul_one] at h
  refine h.trans ?_
  rw [Sl.mul_apply, Sl.mul_apply]
  have h1 := Sl.loss_le_arch w (P.support.card : ℝ)
  have h2 := Sl.loss_le_arch w (P.totalDegree : ℝ)
  have hc0 := Sl.nonneg c w
  have hs0 := W.sup_nonneg w (x - y)
  have hl1 := W.loss_nonneg w (Nat.cast_nonneg (α := ℝ) P.support.card)
  have hl2 := W.loss_nonneg w (Nat.cast_nonneg (α := ℝ) P.totalDegree)
  calc w.loss P.support.card * c.toFun w * w.loss P.totalDegree * w.sup (x - y)
      ≤ (Sl.arch P.support.card).toFun w * c.toFun w * (Sl.arch P.totalDegree).toFun w * w.sup (x - y) := by
        refine mul_le_mul_of_nonneg_right ?_ hs0
        refine mul_le_mul ?_ h2 hl2 (mul_nonneg (by linarith) hc0)
        exact mul_le_mul_of_nonneg_right h1 hc0

structure Distortion (X Y : PV) (d : ℕ) (f : X.pts → Y.pts) (a : X.pts → ℂ)
    (w : World) (C : ℝ) : Prop where
  upper (x : X.pts) : w.v (a x) * Y.size w (f x) / X.size w x ^ d ≤ C
  lower (x : X.pts) : C⁻¹ ≤ w.v (a x) * Y.size w (f x) / X.size w x ^ d
  chord (x y : X.pts) : Y.chord w (f x) (f y) ≤ C * X.chord w x y
  const [Ultra w.v] (x y : X.pts) : X.chord w x y < C⁻¹ →
    w.v (a x) * Y.size w (f x) / X.size w x ^ d =
      w.v (a y) * Y.size w (f y) / X.size w y ^ d

lemma exists_distortion (X Y : PV) (d : ℕ) (f : X.pts → Y.pts) (a : X.pts → ℂ)
    (P : Y.ι → MvPolynomial X.ι ℂ)
    (hX : X.Defined alg)
    (ha : ∀ x, a x ≠ 0)
    (hom : ∀ i, (P i).IsHomogeneous d)
    (ev : ∀ x i, (P i).eval (X.coord x) = a x * Y.coord (f x) i)
    (halg : ∀ i m, (P i).coeff m ∈ alg) :
    ∃ c : Slack, ∀ w,
      Distortion X Y d f a w (c.toFun w) ∧ ∀ i m, w.v ((P i).coeff m) ≤ c.toFun w := by
  -- 1. Ratio bounds
  have hratio : ∃ c : Slack, ∀ w x,
      (c.toFun w)⁻¹ ≤ w.v (a x) * Y.size w (f x) / X.size w x ^ d ∧
      w.v (a x) * Y.size w (f x) / X.size w x ^ d ≤ c.toFun w := by
    let F i := X.ev (P i)
    have hF i : F i ∈ X.forms d := ev_mem X (hom i)
    have hFa i g (hg : Fixes g alg) : gal X g (F i) = F i := by
      have : (P i).map g.toRingHom = P i :=
        MvPolynomial.ext _ _ fun m => (MvPolynomial.coeff_map _ _ _).trans (hg _ (halg i m))
      change gal X g (X.ev (P i)) = X.ev (P i)
      rw [stable_gal_ev (hX hg), this]
    obtain ⟨c, hc⟩ := form_sup_upper X hX F hF hFa
    obtain ⟨c', hc'⟩ := form_sup_lower X hX F hF hFa (fun x =>
      ⟨Y.lead (f x), by
        change X.ev (P (Y.lead (f x))) x ≠ 0
        rw [ev_apply X, ev x, coord_lead Y, mul_one]
        exact ha x⟩)
    refine ⟨Sl.sup c c', fun w x => ?_⟩
    have hc1 := hc w x
    have hc2 := hc' w x
    have he : (fun i => F i x) = a x • Y.coord (f x) :=
      funext fun i => by change X.ev (P i) x = a x * Y.coord (f x) i; rw [ev_apply X (P i) x, ev x i]
    rw [he, W.sup_smul] at hc1 hc2
    change w.v (a x) * Y.size w (f x) ≤ c.toFun w * X.size w x ^ d at hc1
    change X.size w x ^ d ≤ c'.toFun w * (w.v (a x) * Y.size w (f x)) at hc2
    have hdpos : 0 < X.size w x ^ d := pow_pos (size_pos X w x) d
    have hsup_pos : 0 < (Sl.sup c c').toFun w := Sl.pos _ w
    have hc_le : c.toFun w ≤ (Sl.sup c c').toFun w := Sl.le_sup_left c c' w
    have hc'_le : c'.toFun w ≤ (Sl.sup c c').toFun w := Sl.le_sup_right c c' w
    constructor
    · rw [inv_eq_one_div, div_le_div_iff₀ hsup_pos hdpos, one_mul, mul_comm (w.v (a x) * Y.size w (f x))]
      exact hc2.trans (mul_le_mul_of_nonneg_right hc'_le (mul_nonneg (w.v.nonneg _) (size_pos Y w _).le))
    · rw [div_le_iff₀ hdpos]
      exact hc1.trans (mul_le_mul_of_nonneg_right hc_le hdpos.le)
  -- 2. Aligned Lipschitz
  have halign : ∃ c : Slack, ∀ w x y, ∃ r s : ℂ,
      w.sup (r • Y.coord (f x)) = w.v (a x) * Y.size w (f x) / X.size w x ^ d ∧
      w.sup (s • Y.coord (f y)) ≤ w.v (a y) * Y.size w (f y) / X.size w y ^ d ∧
      w.sup (r • Y.coord (f x) - s • Y.coord (f y)) ≤ c.toFun w * X.chord w x y := by
    choose c hc using fun i => exists_polyLip (P i) (halg i)
    obtain ⟨c', hc'⟩ := Sl.uniform c
    refine ⟨c', fun w x y => ?_⟩
    obtain ⟨r, s, hr, hs, he⟩ := exists_unit_align X w x y
    refine ⟨r ^ d * a x, s ^ d * a y, ?_, ?_, ?_⟩
    · rw [W.sup_smul, map_mul, map_pow]
      have hvr : w.v r * X.size w x = 1 := by rwa [W.sup_smul] at hr
      have hpx := (pow_pos (size_pos X w x) d).ne'
      have hvr_d : w.v r ^ d = (X.size w x ^ d)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← mul_pow, hvr, one_pow]
      rw [hvr_d]
      change (X.size w x ^ d)⁻¹ * w.v (a x) * Y.size w (f x) = _
      ring
    · rw [W.sup_smul, map_mul, map_pow]
      have hvs : w.v s * X.size w y ≤ 1 := by rwa [W.sup_smul] at hs
      have hdpos := pow_pos (size_pos X w y) d
      have hvs_d : w.v s ^ d ≤ (X.size w y ^ d)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hdpos, ← mul_pow]
        exact pow_le_one₀ (mul_nonneg (w.v.nonneg _) (size_pos X w y).le) hvs
      change w.v s ^ d * w.v (a y) * Y.size w (f y) ≤ _
      calc w.v s ^ d * w.v (a y) * Y.size w (f y)
          ≤ (X.size w y ^ d)⁻¹ * w.v (a y) * Y.size w (f y) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hvs_d (w.v.nonneg _)) (size_pos Y w (f y)).le
        _ = w.v (a y) * Y.size w (f y) / X.size w y ^ d := by ring
    · refine W.sup_le w (mul_nonneg (Sl.nonneg c' w) (chord_nonneg X w x y)) fun i => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [← ev, ← ev, ← eval_smul (hom i), ← eval_smul (hom i)]
      exact (hc i w _ _ hr.le hs).trans
        (mul_le_mul (hc' i w) he (W.sup_nonneg w _) (Sl.nonneg c' w))
  obtain ⟨c, hc⟩ := hratio
  obtain ⟨b, hb⟩ := halign
  choose e he using fun i => exists_coeff_slack (P i) (halg i)
  obtain ⟨k, hk⟩ := Sl.uniform e
  let C := Sl.mul (Sl.mul (Sl.mul (Sl.arch 2) c) b) k
  refine ⟨C, fun w => ?_⟩
  have h1a : 1 ≤ (Sl.arch 2).toFun w := Sl.one_le_arch w 2
  have h1c : 1 ≤ c.toFun w := Sl.one_le c w
  have h1b : 1 ≤ b.toFun w := Sl.one_le b w
  have h1k : 1 ≤ k.toFun w := Sl.one_le k w
  have hC_eq : C.toFun w = (Sl.arch 2).toFun w * c.toFun w * b.toFun w * k.toFun w := rfl
  have hc_le_C : c.toFun w ≤ C.toFun w := by
    rw [hC_eq]
    calc c.toFun w
        ≤ (Sl.arch 2).toFun w * c.toFun w := le_mul_of_one_le_left (Sl.nonneg c w) h1a
      _ ≤ (Sl.arch 2).toFun w * c.toFun w * b.toFun w := le_mul_of_one_le_right (by positivity) h1b
      _ ≤ (Sl.arch 2).toFun w * c.toFun w * b.toFun w * k.toFun w := le_mul_of_one_le_right (by positivity) h1k
  have hk_le_C : k.toFun w ≤ C.toFun w := by
    rw [hC_eq]
    have h1 : 1 ≤ (Sl.arch 2).toFun w * c.toFun w * b.toFun w :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1a h1c) h1b
    exact le_mul_of_one_le_left (Sl.nonneg k w) h1
  have hbc_le_C : b.toFun w * c.toFun w ≤ C.toFun w := by
    rw [hC_eq]
    calc b.toFun w * c.toFun w
        = c.toFun w * b.toFun w := by ring
      _ ≤ (Sl.arch 2).toFun w * c.toFun w * b.toFun w := by
          rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) h1a
      _ ≤ (Sl.arch 2).toFun w * c.toFun w * b.toFun w * k.toFun w := le_mul_of_one_le_right (by positivity) h1k
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun x => (hc w x).2.trans hc_le_C
  · exact fun x => (inv_anti₀ (Sl.pos c w) hc_le_C).trans (hc w x).1
  · intro x y
    obtain ⟨r, s, hr, -, h⟩ := hb w x y
    have hcl := chord_le_sub Y w (f x) (f y) r s
    rw [hr] at hcl
    have hlow : (c.toFun w)⁻¹ ≤ w.v (a x) * Y.size w (f x) / X.size w x ^ d := (hc w x).1
    have hch0 := chord_nonneg Y w (f x) (f y)
    have hm : Y.chord w (f x) (f y) * (c.toFun w)⁻¹ ≤ (Sl.arch 2).toFun w * (b.toFun w * X.chord w x y) :=
      (mul_le_mul_of_nonneg_left hlow hch0).trans
        (hcl.trans (mul_le_mul (Sl.loss_le_arch w 2) h (W.sup_nonneg w _) (by linarith)))
    have hmul := mul_le_mul_of_nonneg_right hm (Sl.pos c w).le
    rw [mul_assoc, inv_mul_cancel₀ (Sl.pos c w).ne', mul_one] at hmul
    have hprod : (Sl.arch 2).toFun w * b.toFun w * c.toFun w ≤ C.toFun w := by
      rw [hC_eq]; nlinarith
    exact hmul.trans (by
      calc (Sl.arch 2).toFun w * (b.toFun w * X.chord w x y) * c.toFun w
          = ((Sl.arch 2).toFun w * b.toFun w * c.toFun w) * X.chord w x y := by ring
        _ ≤ C.toFun w * X.chord w x y := mul_le_mul_of_nonneg_right hprod (chord_nonneg X w x y))
  · intro _ x y h
    have aux (u v : X.pts) (huv : X.chord w u v < (b.toFun w * c.toFun w)⁻¹) :
        w.v (a u) * Y.size w (f u) / X.size w u ^ d ≤
        w.v (a v) * Y.size w (f v) / X.size w v ^ d := by
      obtain ⟨r, s, hr, hs, he⟩ := hb w u v
      have hlt : w.sup (r • Y.coord (f u) - s • Y.coord (f v)) < w.sup (r • Y.coord (f u)) := by
        calc w.sup (r • Y.coord (f u) - s • Y.coord (f v))
            ≤ b.toFun w * X.chord w u v := he
          _ < b.toFun w * (b.toFun w * c.toFun w)⁻¹ := mul_lt_mul_of_pos_left huv (Sl.pos b w)
          _ = (c.toFun w)⁻¹ := by field_simp
          _ ≤ w.v (a u) * Y.size w (f u) / X.size w u ^ d := (hc w u).1
          _ = w.sup (r • Y.coord (f u)) := hr.symm
      have heq : w.sup (s • Y.coord (f v)) = w.sup (r • Y.coord (f u)) := by
        rw [W.sup_sub_comm] at hlt
        exact W.sup_eq_of_sub_lt w hlt
      linarith
    have h' : X.chord w x y < (b.toFun w * c.toFun w)⁻¹ :=
      h.trans_le (inv_anti₀ (mul_pos (Sl.pos b w) (Sl.pos c w)) hbc_le_C)
    exact le_antisymm (aux x y h') (aux y x (by rwa [chord_comm]))
  · exact fun i m => (he i w m).trans ((hk i w).trans hk_le_C)

end PVX

end Conjectures.Bsd.ShaAvCoarseShiftLaw
