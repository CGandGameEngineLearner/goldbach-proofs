import Mathlib
import Conjectures.MathEncyclopedia.ExactRank28.Ideals

/-
SPDX-License-Identifier: Apache-2.0
Port for Lean4 v4.36.0. Changes include module layout, explicit types and replacement proofs.
Copyright 2026 Touko Ursin and upstream contributors.
Source ToukoUrsin/elkies-rank-28 735c85d71cfe76cd33e8e3d6c03b0d310c110da8,
including MichaelStollBayreuth/EllipticCurves and the Bach class group library.
AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4.
Project reference lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS without warranties or conditions of any kind.
See the entry file for notices and license.
-/

-- EllipticCurves.Mathlib.Henselian
section
section

open TensorProduct

local instance kernelIsPrime {R S F : Type*} [Semiring R] [Semiring S]
    [Nontrivial S] [NoZeroDivisors S] [FunLike F R S] [RingHomClass F R S]
    (f : F) : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f

noncomputable local instance localizeAlgebra {A B : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra A B] (p : Ideal A) [p.IsPrime] (P : Ideal B) [P.IsPrime] [P.LiesOver p] :
    Algebra (Localization.AtPrime p) (Localization.AtPrime P) :=
  Localization.AtPrime.algebraOfLiesOver p P

open scoped nonZeroDivisors


instance IsIdempotentElem.Corner.algebra
    {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    {e : S} (he : IsIdempotentElem e) : Algebra R he.Corner where
  smul r x := ⟨r • x.1, by
    simp [he, Subsemigroup.mem_corner_iff, (Subsemigroup.mem_corner_iff he).mp x.2]⟩
  algebraMap :=
  { toFun r := ⟨r • e, by simp [he, Subsemigroup.mem_corner_iff, he.eq]⟩
    map_one' := by simp; rfl
    map_mul' a b := Subtype.ext <| show (a * b) • e = (a • e) * (b • e) by
      simp [he.eq, ← mul_smul, mul_comm]
    map_zero' := by simp; rfl
    map_add' a b := Subtype.ext (add_smul _ _ _) }
  commutes' r x := Subtype.ext (show r • e * x.1 = x.1 * r • e by
    simp [(Subsemigroup.mem_corner_iff he).mp x.2])
  smul_def' r x := Subtype.ext (show r • x.1 = (r • e) * x.1 by
    simp [(Subsemigroup.mem_corner_iff he).mp x.2])

instance {R R' S : Type*} [CommSemiring R] [CommSemiring R'] [Semiring S] [Algebra R S]
    [Algebra R R'] [Algebra R' S] [IsScalarTower R R' S]
    {e : S} (he : IsIdempotentElem e) : IsScalarTower R R' he.Corner :=
  .of_algebraMap_eq fun _ ↦ Subtype.ext (IsScalarTower.algebraMap_smul _ _ _).symm

lemma IsIdempotentElem.toCorner_surjective
    {R : Type*} [CommSemiring R] {e : R} (he : IsIdempotentElem e) :
    Function.Surjective (algebraMap R he.Corner) :=
  fun x ↦ ⟨x.1, Subtype.ext ((Subsemigroup.mem_corner_iff he).mp x.2).2⟩

lemma IsIdempotentElem.ker_toCorner
    {R : Type*} [CommRing R] {e : R} (he : IsIdempotentElem e) :
    RingHom.ker (algebraMap R he.Corner) = Ideal.span {1 - e} := by
  apply le_antisymm
  · intro x hx
    refine Ideal.mem_span_singleton.mpr ⟨x, ?_⟩
    simp [show x * e = 0 from congrArg Subtype.val (show algebraMap R he.Corner x = 0 from hx), sub_mul, mul_comm e]
  · simpa [Ideal.span_le, sub_eq_zero, -FaithfulSMul.ker_algebraMap_eq_bot] using!
      Subtype.ext he.eq.symm

lemma Ideal.isRadical_ker {R S : Type*} [CommRing R] [CommRing S] [IsReduced S] (f : R →+* S) :
    (RingHom.ker f).IsRadical := by
  simpa [IsRadical, IsConcreteLE.le_iff, Ideal.mem_radical_iff] using
    fun _ _ ↦ eq_zero_of_pow_eq_zero

lemma Ideal.IsRadical.pow_mem_iff {R : Type*} [CommRing R] {I : Ideal R} (hI : I.IsRadical)
    {x : R} {n : ℕ} (hn : n ≠ 0) :
    x ^ n ∈ I ↔ x ∈ I :=
  ⟨fun h ↦ hI ⟨_, h⟩, (Ideal.pow_mem_of_mem _ · _ hn.bot_lt)⟩

lemma Algebra.FormallyUnramified.isField_of_isLocalRing
    (R S : Type*) [Field R] [CommRing S] [Algebra R S]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] [IsLocalRing S] : IsField S :=
  have := finite_of_free R S
  have := IsArtinianRing.of_finite R S
  have := isReduced_of_field R S
  IsArtinianRing.isField_of_isReduced_of_isLocalRing _

open TensorProduct


open scoped nonZeroDivisors

namespace Algebra


private theorem exists_etale_completeOrthogonalIdempotents_forall_liesOver_eq_aux.{v, u}
    {R : Type u} {S : Type (max u v)} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    [q.LiesOver p] (R' : Type u) [CommRing R'] [Algebra R R'] [Algebra.Etale R R'] (P : Ideal R')
    [P.IsPrime] [P.LiesOver p] (e : R' ⊗[R] S) (P' : Ideal (R' ⊗[R] S))
    [P'.IsPrime] [P'.LiesOver P]
    (hP'q : Ideal.comap Algebra.TensorProduct.includeRight.toRingHom P' = q)
    (heP' : e ∉ P') (hpP : Function.Bijective
      (Ideal.ResidueField.mapₐ p P (Algebra.ofId _ _) (P.over_def p)))
    (H : ∀ (P'' : Ideal (R' ⊗[R] S)), P''.IsPrime → P''.LiesOver P → e ∉ P'' → P'' = P')
    (R'' : Type u) [CommRing R''] [Algebra R' R''] [Algebra R R''] [IsScalarTower R R' R'']
    [Algebra.Etale R' R''] (Q : Ideal R'')
    [Q.IsPrime] [Q.LiesOver P] (n : ℕ)
    (e' : Fin ((n + 1) + 1) → R'' ⊗[R] S)
    (he' : CompleteOrthogonalIdempotents e')
    (he'0 : e' 0 = Algebra.TensorProduct.map (Algebra.ofId R' R'') (AlgHom.id R S) e)
    (Q' : Fin n → Ideal (R'' ⊗[R] S)) [∀ i, (Q' i).IsPrime] [∀ i, (Q' i).LiesOver Q]
    (hPQ : Function.Bijective (Ideal.ResidueField.mapₐ P Q (Algebra.ofId _ _) (Q.over_def P)))
    (hQ' : ∀ (i : Fin n), e' i.succ.castSucc ∉ Q' i)
    (H' : ∀ (P'' : Ideal (R'' ⊗[R] S)), e' 0 ∈ P'' → P''.IsPrime → P''.LiesOver Q →
      e' (.last _) ∈ P'' ∧ ∀ (i : Fin n), e' i.succ.castSucc ∉ P'' → P'' = Q' i) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (P : Ideal R')
      (_ : P.IsPrime) (_ : P.LiesOver p) (n : ℕ) (e : Fin (n + 1) → R' ⊗[R] S)
      (_ : CompleteOrthogonalIdempotents e) (P' : Fin n → Ideal (R' ⊗[R] S))
      (_ : ∀ i, (P' i).IsPrime) (_ : ∀ i, (P' i).LiesOver P),
      Function.Bijective (Ideal.ResidueField.mapₐ p P (Algebra.ofId _ _) (P.over_def p)) ∧
      (∀ i, e i.castSucc ∉ P' i) ∧
      ∀ (P'' : Ideal (R' ⊗[R] S)), P''.IsPrime → P''.LiesOver P →
        e (.last n) ∈ P'' ∧ ∀ i, e i.castSucc ∉ P'' → P'' = P' i := by
  let φ := Algebra.TensorProduct.map (Algebra.ofId R' R'') (AlgHom.id R S)
  have : Q.LiesOver p := .trans _ P _
  have hpQ :
    Function.Bijective (Ideal.ResidueField.mapₐ p Q (Algebra.ofId _ _) (Q.over_def p)) := by
    convert hPQ.comp hpP
    rw [← @AlgHom.coe_restrictScalars' R R', ← AlgHom.coe_comp]; congr 1; ext
  let P'φ := (Ideal.fiberIsoOfBijectiveResidueField hpQ).symm
    (Ideal.fiberIsoOfBijectiveResidueField hpP ⟨P', ‹_›, ‹_›⟩)
  have : P'φ.1.LiesOver P := .trans _ Q _
  have : (P'φ.1.comap φ.toRingHom).LiesOver P := inferInstanceAs ((P'φ.1.comap φ).LiesOver P)
  have hP'φ : P'φ.1.comap φ.toRingHom = P' := by
    apply Ideal.eq_of_comap_eq_comap_of_bijective_residueFieldMap hpP
    rw [Ideal.comap_comap]
    convert Ideal.comap_fiberIsoOfBijectiveResidueField_symm hpQ _
    · ext; simp [φ]
    · simp; rfl
  refine ⟨R'', inferInstance, _, .comp R R' R'', Q, ‹_›, .trans _ P _, _, _, he', Fin.cons P'φ
    Q', Fin.cases P'φ.2.1 ?_, Fin.cases P'φ.2.2 ?_, hpQ, Fin.cases ?_ ?_, ?_⟩
  · intro P'' _ _
    by_cases heP'' : e ∈ P''.comap φ
    · obtain ⟨h₁, h₂⟩ := H' P'' (by simpa [he'0]) inferInstance inferInstance
      exact ⟨h₁, Fin.cases (fun h ↦ (h (by simpa [he'0])).elim) (by simpa)⟩
    · have : P''.LiesOver P := .trans _ Q _
      obtain rfl := H _ inferInstance inferInstance heP''
      have : ∀ i ≠ 0, e' i ∈ P'' := by
        intro j hj
        rw [← Ideal.IsPrime.mul_mem_left_iff (I := P'') heP'']
        simp [φ, ← he'0, he'.ortho hj.symm]
      refine ⟨by simp [this], Fin.cases (fun _ ↦ ?_) (by simp [this])⟩
      simp only [Fin.cons_zero]
      apply Ideal.eq_of_comap_eq_comap_of_bijective_residueFieldMap hpQ
      have : (φ.restrictScalars _).comp Algebra.TensorProduct.includeRight =
          Algebra.TensorProduct.includeRight := by ext; simp [φ]
      rw [← this]
      exact congr(($hP'φ).comap Algebra.TensorProduct.includeRight).symm
  · simp only [Fin.cons_succ]; infer_instance
  · simp only [Fin.cons_succ]; infer_instance
  · rw [← hP'φ] at heP'; simpa [he'0]
  · simpa



private lemma exists_etale_completeOrthogonalIdempotents_forall_liesOver_eq'.{u, v}
    {R : Type u} {S : Type max u v} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    (p : Ideal R) [p.IsPrime] :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (P : Ideal R')
      (_ : P.IsPrime) (_ : P.LiesOver p) (n : ℕ) (e : Fin (n + 1) → R' ⊗[R] S)
      (_ : CompleteOrthogonalIdempotents e) (P' : Fin n → Ideal (R' ⊗[R] S))
      (_ : ∀ i, (P' i).IsPrime) (_ : ∀ i, (P' i).LiesOver P),
      Function.Bijective (Ideal.ResidueField.mapₐ p P (Algebra.ofId _ _) (P.over_def p)) ∧
      (∀ i, e i.castSucc ∉ P' i) ∧
      ∀ (P'' : Ideal (R' ⊗[R] S)), P''.IsPrime → P''.LiesOver P →
        e (.last n) ∈ P'' ∧ ∀ i, e i.castSucc ∉ P'' → P'' = P' i := by
  induction h : (p.primesOver S).ncard using Nat.strong_induction_on generalizing R S with
  | ind n IH =>
    have : IsArtinianRing (p.ResidueField ⊗[R] S) := IsArtinianRing.of_finite p.ResidueField _
    have hpSfin : (p.primesOver S).Finite :=
      (PrimeSpectrum.primesOverOrderIsoFiber R S p).finite_iff.mpr inferInstance
    cases n with
    | zero =>
      have := (Set.ncard_eq_zero hpSfin).mp h
      refine ⟨R, inferInstance, inferInstance, inferInstance, p, inferInstance, ⟨rfl⟩, 0, 1,
        ⟨⟨by simp [IsIdempotentElem],
          by simp only [Nat.reduceAdd, Pi.one_apply, mul_one, Subsingleton.pairwise]⟩,
          by simp⟩, nofun, nofun, nofun, ?_, nofun, ?_⟩
      · convert show Function.Bijective (AlgHom.id R _) from Function.bijective_id; ext
      · exact fun P h₁ h₂ ↦ (this.le
          ⟨show (P.comap Algebra.TensorProduct.includeRight.toRingHom).IsPrime from inferInstance,
          ⟨by simp [P.over_def p, Ideal.under, Ideal.comap_comap]⟩⟩).elim
    | succ n =>
    obtain ⟨q, hq, hq'⟩ := Set.nonempty_of_ncard_ne_zero (h.trans_ne (by simp))
    obtain ⟨R', _, _, _, P, _, _, e, he, P', _, _, hP'q, heP', hpP, _, H⟩ :=
      Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq p q
    have : (P.primesOver (R' ⊗[R] S ⧸ Ideal.span {e})).ncard < n + 1 := by
      let F := Ideal.fiberIsoOfBijectiveResidueField hpP (S := S)
      refine (Ideal.ncard_primesOver_quotient_singleton_lt_of_notMem _ _
        P' heP' (F.finite_iff.mpr hpSfin)).trans_le ?_
      rw [← h, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr F.toEquiv]
    obtain ⟨R'', _, _, _, Q, _, _, n, e' : _ → R'' ⊗[R'] (R' ⊗[R] S ⧸ Ideal.span {e}),
      he', Q' : _ → Ideal (R'' ⊗[R'] (R' ⊗[R] S ⧸ Ideal.span {e})), _, _, hPQ, hQ', H'⟩ :=
      IH _ this (R := R') (S := R' ⊗[R] S ⧸ Ideal.span {e}) P rfl
    change ∀ (P'' : Ideal (R'' ⊗[R'] (R' ⊗[R] S ⧸ Ideal.span {e}))), P''.IsPrime → P''.LiesOver Q →
      e' (Fin.last n) ∈ P'' ∧ ∀ (i : Fin n), e' i.castSucc ∉ P'' → P'' = Q' i at H'
    let : Algebra R R'' := .compHom _ (algebraMap R R')
    have : IsScalarTower R R' R'' := .of_algebraMap_eq' rfl
    let φ := Algebra.TensorProduct.map (Algebra.ofId R' R'') (AlgHom.id R S)
    let e₁ : R'' ⊗[R'] (R' ⊗[R] S ⧸ Ideal.span {e}) ≃ₐ[R''] (R'' ⊗[R] S ⧸ Ideal.span {φ e}) :=
      tensorQuotientTensorEquiv (R'' := R'') e
    obtain ⟨e'', he'', he''e'⟩ := CompleteOrthogonalIdempotents.exists_eq_comp_of_ker_eq_span
      (Ideal.Quotient.mk (Ideal.span {φ e})) (I := Fin (n + 1)) (φ e) (he.map φ) (by simp)
      (e₁ ∘ e') (he'.map e₁.toRingHom) (fun _ ↦ Ideal.Quotient.mk_surjective _)
    have he''e'' (i : _) : e₁ (e' i) = e'' i := congr_fun he''e' i
    have hψe'' (i : _) : (e' i) = e₁.symm (e'' i) := e₁.eq_symm_apply.mpr (he''e'' i)
    refine exists_etale_completeOrthogonalIdempotents_forall_liesOver_eq_aux p q R' P e P'
      hP'q heP' hpP (fun P'' h₁ h₂ heP'' ↦ H P'' h₁ h₂ heP'') R'' Q n _
      ((CompleteOrthogonalIdempotents.equiv (finSuccEquiv _)).mpr he'') rfl
      (Q' · |>.comap (e₁.symm.toAlgHom.comp (Ideal.Quotient.mkₐ _ _))) hPQ
      (fun i ↦ by rw [Function.comp_def]; simpa [← hψe''] using hQ' i) ?_
    simp only [Function.comp_apply, finSuccEquiv_zero,
      show finSuccEquiv (n + 1) (Fin.last (n + 1)) = Fin.last n from rfl, Fin.castSucc_succ,
      finSuccEquiv_succ]
    intro P'' heP'' _ _
    have : (P''.map (Ideal.Quotient.mk (.span {φ e}))).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa [Ideal.span_le])
    have : (P''.map (Ideal.Quotient.mk (.span {φ e}))).LiesOver Q := ⟨by
      have : P'' ⊔ Ideal.span {φ e} = P'' := by simpa [Ideal.span_le]
      rw [← Ideal.under_under (B := R'' ⊗[R] S)]
      simpa [Ideal.under, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, this] using P''.over_def Q⟩
    have := H' ((P''.map (Ideal.Quotient.mk (.span {φ e}))).comap e₁) inferInstance
      (inferInstanceAs <| ((P''.map (Ideal.Quotient.mk (.span {φ e}))).comap
        e₁.toAlgHom).LiesOver Q)
    have hP'' : (1 - φ e) ∉ P'' :=
      fun h ↦ ‹P''.IsPrime›.one_notMem (by convert add_mem heP'' h; ring)
    simp only [Ideal.mem_comap, he''e'',
      Ideal.mem_map_span_singleton_iff_of_isIdempotentElem (he.map φ),
      Ideal.IsPrime.mul_mem_left_iff hP''] at this
    refine ⟨this.1, fun i hi ↦ (this.2 i hi).symm ▸ ?_⟩
    change _ = Ideal.comap (Ideal.Quotient.mk _) (Ideal.comap (e₁.symm.trans e₁).toRingHom _)
    simp only [AlgEquiv.symm_trans_self, RingEquiv.toRingHom_eq_coe,
      AlgEquiv.toRingEquiv_toRingHom, AlgEquiv.refl_toRingHom, Ideal.comap_id]
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    simpa [left_eq_sup, ← RingHom.ker_eq_comap_bot, Ideal.span_le] using heP''

end Algebra

open Polynomial TensorProduct

open IsLocalRing

universe u

variable {R : Type*} [CommRing R] [HenselianLocalRing R]


open Polynomial TensorProduct KaehlerDifferential

open nonZeroDivisors


lemma Ideal.isMaximal_of_isMaximal_under_of_formallyUnramified
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    (I : Ideal S) [I.IsPrime] (hI : (I.under R).IsMaximal) : I.IsMaximal := by
  let Q := I.under R
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I (Ideal.IsPrime.ne_top inferInstance)
  have : J.LiesOver Q := ⟨Ideal.IsMaximal.eq_of_le hI (Ideal.IsPrime.ne_top inferInstance)
    (Ideal.comap_mono hIJ)⟩
  suffices J ≤ I from this.antisymm hIJ ▸ hJ
  refine ((PrimeSpectrum.primesOverOrderIsoFiber R S Q).le_iff_le
    (x := ⟨J, inferInstance, inferInstance⟩)
    (y := ⟨I, inferInstance, inferInstance⟩)).mp ?_
  let : Module.Free Q.ResidueField (Q.ResidueField ⊗[R] S) := .of_divisionRing ..
  have := Algebra.FormallyUnramified.finite_of_free Q.ResidueField (Q.ResidueField ⊗[R] S)
  have : IsArtinianRing (Q.ResidueField ⊗[R] S) := .of_finite Q.ResidueField _
  rw [← PrimeSpectrum.asIdeal_le_asIdeal]
  refine (Ideal.IsMaximal.eq_of_le (Ideal.IsPrime.isMaximal' (R := Q.ResidueField ⊗[R] S)
    inferInstance) (Ideal.IsPrime.ne_top inferInstance) ?_).ge
  rwa [PrimeSpectrum.asIdeal_le_asIdeal, OrderIso.le_iff_le]

lemma HenselianLocalRing.exists_lift_of_to_ResidueField
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A]
    [HenselianLocalRing R] (f : A →ₐ[R] ResidueField R) :
    ∃ (g : A →ₐ[R] R), f = (IsScalarTower.toAlgHom _ _ _).comp g := by
  let P := RingHom.ker f.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨r, hrP, ⟨⟨𝓟⟩⟩⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) P
  let φ : Localization.Away r →ₐ[R] ResidueField R :=
    IsLocalization.liftAlgHom (M := .powers r) (f := f) <| Subtype.forall.mpr <|
      show Submonoid.powers r ≤ (IsUnit.submonoid _).comap _ from Submonoid.powers_le.mpr
      (by simpa [IsUnit.mem_submonoid_iff])
  obtain ⟨x, hx⟩ := residue_surjective (φ 𝓟.x)
  obtain ⟨y, hy, hxy⟩ := HenselianLocalRing.is_henselian 𝓟.f 𝓟.monic_f x (by
    rw [← residue_eq_zero_iff, ← ResidueField.algebraMap_eq, eval, hom_eval₂, RingHom.comp_id,
      ← aeval_def, ResidueField.algebraMap_eq, hx, aeval_algHom_apply, 𝓟.hasMap.1, map_zero]) (by
    rw [← residue_ne_zero_iff_isUnit, ← ResidueField.algebraMap_eq, eval, hom_eval₂,
      RingHom.comp_id, ← aeval_def, ResidueField.algebraMap_eq, hx, aeval_algHom_apply]
    exact (𝓟.hasMap.isUnit_derivative_f.map φ).ne_zero)
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero] at hxy
  have Hy : 𝓟.HasMap y := by
    refine ⟨hy, ?_⟩
    rw [← residue_ne_zero_iff_isUnit, ← ResidueField.algebraMap_eq, ← aeval_algebraMap_apply,
      ResidueField.algebraMap_eq, hxy, hx, aeval_algHom_apply]
    exact (𝓟.hasMap.2.map φ).ne_zero
  refine ⟨((𝓟.lift _ Hy).comp 𝓟.equivRing.toAlgHom).comp (IsScalarTower.toAlgHom _ _ _), ?_⟩
  trans ((φ.comp 𝓟.equivRing.symm.toAlgHom).comp 𝓟.equivRing.toAlgHom).comp
      (IsScalarTower.toAlgHom _ _ _)
  · ext; simp [φ]
  · simp_rw [← AlgHom.comp_assoc]
    congr 2
    ext
    simp [hxy, hx]


lemma HenselianLocalRing.exists_completeOrthogonalIdempotents_forall_isLocalRing
    {R A : Type*} [CommRing R]
    [HenselianLocalRing R] [CommRing A] [Algebra R A] [Module.Finite R A] :
    ∃ (n : ℕ) (e : Fin n → A) (he : CompleteOrthogonalIdempotents e),
      ∀ i, IsLocalRing (he.idem i).Corner := by
  obtain ⟨R', _, _, _, P, _, _, n, e, he, P', _, _, hP, hP', H⟩ :=
    Algebra.exists_etale_completeOrthogonalIdempotents_forall_liesOver_eq (R := R) (S := A) (maximalIdeal R)
  let φ : (ResidueField R) ≃ₐ[R] (maximalIdeal R).ResidueField := .ofBijective
    (IsScalarTower.toAlgHom R (R ⧸ (maximalIdeal R)) (maximalIdeal R).ResidueField)
    (Ideal.bijective_algebraMap_quotient_residueField _)
  let φ' := φ.trans (AlgEquiv.ofBijective _ hP)
  obtain ⟨ψ, hψ⟩ := HenselianLocalRing.exists_lift_of_to_ResidueField
    (φ'.symm.toAlgHom.comp (IsScalarTower.toAlgHom R R' _))
  have hPeq : P = (maximalIdeal R).comap ψ.toRingHom := by
    trans RingHom.ker (IsScalarTower.toAlgHom R R' P.ResidueField).toRingHom
    · exact P.ker_algebraMap_residueField.symm
    · rw [← RingHom.ker_comp_of_injective _ (f := RingHomClass.toRingHom φ'.symm) φ'.symm.injective,
        ← AlgEquiv.toAlgHom_toRingHom, AlgHom.toRingHom_eq_coe, ← AlgHom.comp_toRingHom, hψ,
        AlgHom.comp_toRingHom, ← RingHom.comap_ker, ← (maximalIdeal R).mk_ker]; rfl
  have hψ : Function.Surjective ψ.toRingHom := fun x ↦ ⟨algebraMap _ _ x, by simp⟩
  have : P.IsMaximal := by rw [hPeq]; exact Ideal.comap_isMaximal_of_surjective _ hψ
  let ψ' : R' ⊗[R] A →ₐ[R] A :=
    Algebra.TensorProduct.lift ((Algebra.ofId _ _).comp ψ) (.id R A) fun _ _ ↦ .all _ _
  have hψ' : Function.Surjective ψ'.toRingHom := fun x ↦ ⟨1 ⊗ₜ x, by simp [ψ']⟩
  have h₁ : ψ' (e (.last _)) = 0 := by
    suffices IsUnit (1 - ψ' (e (Fin.last n))) by
      simpa using this.mul_left_cancel
        (((he.idem (.last n)).map ψ').one_sub.eq.trans (mul_one _).symm)
    by_contra he'
    obtain ⟨M, hM, heM⟩ := Ideal.exists_le_maximal (Ideal.span {1 - ψ' (e (Fin.last n))}) (by simpa)
    have := (H (M.comap ψ'.toRingHom) inferInstance ⟨by
      rw [Ideal.under, Ideal.comap_comap]
      trans M.comap ((algebraMap R A).comp ψ.toRingHom); swap
      · congr 1; ext; simp [ψ']
      · have hmax : Ideal.comap (algebraMap R A) M = (maximalIdeal R) :=
          eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) M)
        rw [hPeq, ← Ideal.comap_comap, hmax]⟩).1
    simp only [AlgHom.toRingHom_eq_coe, Ideal.mem_comap, RingHom.coe_coe, Ideal.span_le,
      Set.singleton_subset_iff, SetLike.mem_coe] at this heM
    exact Ideal.one_notMem M (by convert add_mem this heM; ring)
  refine ⟨n, ψ' ∘ e ∘ Fin.castSucc, ⟨(he.map ψ'.toRingHom).1.embedding Fin.castSuccEmb, ?_⟩, ?_⟩
  · simpa [Fin.sum_univ_castSucc, h₁] using (he.map ψ'.toRingHom).2
  · intro i
    have he₀ := (he.idem i.castSucc).map ψ'
    let Q := (P' i).comap Algebra.TensorProduct.includeRight.toRingHom
    have _ : (P' i).LiesOver (maximalIdeal R) := .trans _ P _
    have _ : Q.LiesOver (maximalIdeal R) :=
      inferInstanceAs (((P' i).comap Algebra.TensorProduct.includeRight).LiesOver _)
    have _ : (P' i).LiesOver (maximalIdeal R) := .trans _ P _
    have : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := R) _
      (by rw [← Q.over_def (maximalIdeal R)]; infer_instance)
    have hψ' : Function.Surjective ψ'.toRingHom := fun x ↦ ⟨1 ⊗ₜ x, by simp [ψ']⟩
    have hQP' : Q.comap ψ'.toRingHom = P' i := by
      have : (Ideal.comap ψ'.toRingHom Q).LiesOver P := by
        rw [hPeq]
        simp only [Ideal.liesOver_iff, Ideal.under, Ideal.comap_comap, Q, (P' i).over_def (maximalIdeal R)]
        congr 1
        ext a; simp [ψ']
      apply Ideal.eq_of_comap_eq_comap_of_bijective_residueFieldMap hP
      simp only [Ideal.comap_comap, Q]
      congr 1; ext; simp [ψ']
    have hQP'' : (P' i).comap Algebra.TensorProduct.includeRight.toRingHom = Q := by
      rw [← hQP', Ideal.comap_comap]; convert Ideal.comap_id _; ext; simp [ψ']
    have heQ : RingHom.ker (algebraMap A he₀.Corner) ≤ Q := by
      rw [he₀.ker_toCorner, Ideal.span_le]
      simp only [Set.singleton_subset_iff, SetLike.mem_coe]
      rw [← Ideal.IsPrime.mul_mem_left_iff (I := Q) fun h ↦ hP' i (hQP'.le h)]
      simp [mul_sub, ← map_mul, (he.idem _).eq]
    have := Ideal.IsMaximal.map_of_surjective_of_ker_le he₀.toCorner_surjective heQ
    refine IsLocalRing.of_unique_max_ideal ⟨Q.map (algebraMap A he₀.Corner), ‹_›, fun Q' hQ' ↦ ?_⟩
    have inst := Ideal.comap_isMaximal_of_surjective _ he₀.toCorner_surjective (K := Q')
    refine (hQ'.eq_of_le this.ne_top ?_)
    refine Ideal.le_map_of_comap_le_of_surjective _ he₀.toCorner_surjective ?_
    suffices (Q'.comap (algebraMap A _)).comap ψ'.toRingHom = P' i by
      rw [← hQP'', ← this, Ideal.comap_comap,]
      simp only [AlgHom.toRingHom_eq_coe, ← AlgHom.comp_toRingHom, ψ', Function.comp_apply, le_refl,
        Algebra.TensorProduct.lift_comp_includeRight', AlgHom.id_toRingHom, Ideal.comap_id]
    refine (H _ inferInstance ⟨?_⟩).2 _ ?_
    · rw [hPeq, ← eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R)
        (Q'.comap (algebraMap A he₀.Corner)))]
      simp only [Ideal.under, Ideal.comap_comap, RingHom.comp_assoc]
      congr 2; ext; simp [ψ']
    · have : algebraMap _ he₀.Corner (ψ' (e i.castSucc)) = 1 := Subtype.ext ((he.idem _).map ψ')
      simpa [this] using Ideal.one_notMem Q'

lemma Module.finrank_pos_of_free {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] [Nontrivial M] : 0 < Module.finrank R M := by
  nontriviality R
  simpa [Module.finrank_eq_card_chooseBasisIndex] using Fintype.card_pos

theorem HenselianLocalRing.of_finite_aux
    {A : Type*} [CommRing A] [IsLocalRing A]
    (f : A[X]) (a₀ : A) (ha₀ : eval a₀ f ∈ (maximalIdeal A))
    (ha₀' : IsUnit (eval a₀ (derivative f))) (e : AdjoinRoot f)
    (he : IsIdempotentElem e) [IsLocalRing he.Corner]
    (ha₀'' : AdjoinRoot.liftAlgHom _ (Algebra.ofId _ (ResidueField A)) (algebraMap _ _ a₀)
      (by simpa using ha₀) e ≠ 0) :
    1 ⊗ₜ[A] (algebraMap (AdjoinRoot f) he.Corner) (AdjoinRoot.root f) = residue A a₀ ⊗ₜ[A] 1 := by
  let φ : AdjoinRoot f →ₐ[A] (ResidueField A) := AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _)
    (algebraMap _ _ a₀) (by simpa using ha₀)
  have hφ : Function.Surjective φ := residue_surjective.forall.mpr fun x ↦ ⟨.of f x, by simp [φ]⟩
  set root := (1 : (ResidueField A)) ⊗ₜ[A] algebraMap _ he.Corner (AdjoinRoot.root f)
  obtain ⟨g, hg⟩ : X - C (residue A a₀) ∣ f.map (residue A) := by
    simpa [dvd_iff_isRoot, eval_map] using ha₀
  obtain ⟨g, rfl⟩ := Polynomial.map_surjective _ residue_surjective g
  have hga₀ : IsUnit (eval a₀ g) := by
    rw [← residue_ne_zero_iff_isUnit, ← ResidueField.algebraMap_eq,
      eval, hom_eval₂, RingHom.comp_id, ← eval_map, ResidueField.algebraMap_eq] at ha₀' ⊢
    rw [← derivative_map, hg] at ha₀'
    simpa using ha₀'
  let φ' : he.Corner →ₐ[A] (ResidueField A) := by
    refine AlgHom.liftOfSurjective (IsScalarTower.toAlgHom _ _ _)
      he.toCorner_surjective φ ?_
    refine he.ker_toCorner.trans_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    rw [← Ideal.IsPrime.mul_mem_left_iff (by exact ha₀''), mul_sub, mul_one, he.eq, sub_self]
    exact zero_mem _
  have hφ' (x : AdjoinRoot f) : φ' (algebraMap _ _ x) = φ x :=
    AlgHom.liftOfSurjective_apply ..
  have hφ'' : IsLocalHom φ'.toRingHom :=
    .of_surjective _ (AlgHom.liftOfSurjective_surjective _ _ _ _ hφ)
  have hrootf : aeval root f = 0 := by
    refine (aeval_algHom_apply Algebra.TensorProduct.includeRight _ _).trans ?_
    simp [aeval_algebraMap_apply]
  have hrootg : IsUnit (aeval root g) := by
    have := hφ''.1 (algebraMap _ _ (AdjoinRoot.mk f g)) (by simpa [hφ', φ])
    convert this.map (Algebra.TensorProduct.includeRight : _ →ₐ[A] (ResidueField A) ⊗[A] he.Corner)
    rw [← AdjoinRoot.aeval_eq, ← aeval_algebraMap_apply, ← aeval_algHom_apply]
    rfl
  rw [← sub_eq_zero, ← hrootg.mul_left_inj]
  simpa [← ResidueField.algebraMap_eq, hrootf, -mul_eq_zero, -mul_eq_left₀, -mul_eq_right₀] using
    congr(aeval root $hg).symm

lemma HenselianLocalRing.of_finite
    {R A : Type*} [CommRing R] [HenselianLocalRing R] [CommRing A] [Algebra R A]
    [Module.Finite R A] [IsLocalRing A] : HenselianLocalRing A := by
  refine ⟨fun f hf a₀ ha₀ ha₀' ↦ ?_⟩
  have := hf.finite_adjoinRoot
  have := hf.free_adjoinRoot
  have : Module.Finite R (AdjoinRoot f) := .trans A _
  obtain ⟨n, e, he, h⟩ := HenselianLocalRing.exists_completeOrthogonalIdempotents_forall_isLocalRing
    (R := R) (A := AdjoinRoot f)
  let φ : AdjoinRoot f →ₐ[A] (ResidueField A) := AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _)
    (algebraMap _ _ a₀) (by simpa using ha₀)
  have hφ : Function.Surjective φ := residue_surjective.forall.mpr fun x ↦ ⟨.of f x, by simp [φ]⟩
  have : (RingHom.ker φ.toRingHom).IsMaximal := RingHom.ker_isMaximal_of_surjective _ hφ
  obtain ⟨i, hi⟩ : ∃ i, e i ∉ RingHom.ker φ := by
    by_contra! H
    exact Ideal.one_notMem (RingHom.ker φ.toRingHom) (he.complete ▸ sum_mem fun i _ ↦ H i)
  have : Module.Finite A (he.idem i).Corner := .of_surjective
    (IsScalarTower.toAlgHom _ (AdjoinRoot f) _).toLinearMap (he.idem i).toCorner_surjective
  have : Module.Free A (he.idem i).Corner :=
    have : Module.Projective A (he.idem i).Corner :=
      .of_split ⟨⟨Subtype.val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
        (IsScalarTower.toAlgHom _ (AdjoinRoot f) _).toLinearMap
        (LinearMap.ext fun a ↦ Subtype.ext ((Subsemigroup.mem_corner_iff (he.idem i)).mp a.2).2)
    have : Module.Flat A (he.idem i).Corner := Module.Flat.of_projective
    Module.free_of_flat_of_isLocalRing
  have hroot :
      1 ⊗ₜ algebraMap _ (he.idem i).Corner (AdjoinRoot.root f) = residue A a₀ ⊗ₜ[A] 1 :=
    HenselianLocalRing.of_finite_aux f a₀ ha₀ ha₀' _ (he.idem i) hi
  have H : Function.Surjective (algebraMap (ResidueField A) ((ResidueField A) ⊗[A] (he.idem i).Corner)) := by
    intro x
    obtain ⟨x, rfl⟩ := Algebra.TensorProduct.includeRight_surjective _
      (by exact residue_surjective) x
    obtain ⟨x, rfl⟩ := (he.idem i).toCorner_surjective x
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    have h₁ : residue _ (eval a₀ g) = φ (.mk f g) := by simp [φ]
    have h₂ : (IsScalarTower.toAlgHom _ _ ((ResidueField A) ⊗[A] (he.idem i).Corner)).comp φ =
        Algebra.TensorProduct.includeRight.comp (IsScalarTower.toAlgHom _ _ _) := by
      ext; simp [φ, ← hroot]
    use algebraMap _ _ (aeval a₀ g)
    trans algebraMap _ _ (eval a₀ g)
    · simp
    · simpa [φ] using congr($h₂ (.mk f g))
  have : Module.finrank A (he.idem i).Corner = 1 := by
    apply le_antisymm ?_ (Nat.one_le_iff_ne_zero.mpr Module.finrank_pos_of_free.ne')
    · rw [← Module.finrank_baseChange (R := (ResidueField A)), finrank_le_one_iff]
      refine ⟨1, H.forall.mpr fun x ↦
        ⟨x, by simp [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']⟩⟩
  rw [Algebra.finrank_eq_one_iff_bijective_algebraMap] at this
  obtain ⟨a, ha⟩ := this.2 (algebraMap _ _ (AdjoinRoot.root f))
  refine ⟨a, this.1 ?_, ?_⟩
  · rw [eval, hom_eval₂, RingHom.comp_id, ← aeval_def, ha, aeval_algebraMap_apply]
    simp
  · rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    apply (algebraMap (ResidueField A) ((ResidueField A) ⊗[A] (he.idem i).Corner)).injective
    trans Algebra.TensorProduct.includeRight (algebraMap _ _ a)
    · simp
    · rw [ha]; simp [← hroot]

instance {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R]
    [Algebra.IsIntegral R S] [Nontrivial S] : IsLocalHom (algebraMap R S) := by
  have : (algebraMap R S).kerLift.IsIntegral :=
    .tower_top (Ideal.Quotient.mk _) _
      (by have := algebraMap_isIntegral_iff.mpr ‹Algebra.IsIntegral R S›; exact this)
  have := this.isLocalHom (algebraMap R S).kerLift_injective
  have : Nontrivial (R ⧸ RingHom.ker (algebraMap R S)) :=
    Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top _)
  have : IsLocalHom (Ideal.Quotient.mk (RingHom.ker (algebraMap R S))) :=
    .of_surjective _ Ideal.Quotient.mk_surjective
  exact RingHom.isLocalHom_comp (algebraMap R S).kerLift (Ideal.Quotient.mk _)

lemma HenselianLocalRing.exist_residueFieldMap_eq_of_etale {A B : Type*}
    [CommRing A] [IsLocalRing A] [Algebra R A]
      [IsLocalHom (algebraMap R A)] [Algebra.Etale R A]
    [CommRing B] [IsLocalRing B] [Algebra R B] [Module.Finite R B]
    (f : (ResidueField A) →ₐ[(ResidueField R)] (ResidueField B)) :
    ∃ (g : A →ₐ[R] B) (_ : IsLocalHom g.toRingHom), ResidueField.map g.toRingHom = f.toRingHom := by
  have : HenselianLocalRing B := .of_finite (R := R)
  let f' : B ⊗[R] A →ₐ[B] (ResidueField B) :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _)
      ((f.restrictScalars R).comp <| IsScalarTower.toAlgHom _ _ _) fun _ _ ↦ .all _ _
  obtain ⟨g, hg⟩ := HenselianLocalRing.exists_lift_of_to_ResidueField f'
  let g' := (g.restrictScalars R).comp Algebra.TensorProduct.includeRight
  have H (x : _) : residue B (g' x) = f (residue _ x) := by
    trans f' (1 ⊗ₜ x)
    · exact congr($hg (1 ⊗ₜ x)).symm
    · simp [f']
  have : IsLocalHom g'.toRingHom := by
    refine ⟨fun x hx ↦ ?_⟩
    rw [← residue_ne_zero_iff_isUnit] at hx
    simpa [H, f'] using hx
  refine ⟨g', this, ?_⟩
  ext x
  obtain ⟨x, rfl⟩ := residue_surjective x
  simp [ResidueField.map_residue, H]

lemma IsLocalRing.eq_of_eval_derivative_notMem
    (p : R[X]) (a b : R) (ha : p.eval a = 0) (hb : p.eval b = 0) (hab : a - b ∈ (maximalIdeal R))
    (ha' : p.derivative.eval a ∉ (maximalIdeal R)) : a = b := by
  obtain ⟨c, hc⟩ : ∃ c, c * (b - a) * (b - a) + eval a (derivative p) * (b - a) = 0 := by
    have : (taylor a p).eval (b - a) = 0 := by
      rw [taylor_eval]; simp [hb]
    rw [eval_eq_sum_range' (n := (taylor (b - a) p).natDegree + 2),
      Finset.sum_range_succ',  Finset.sum_range_succ'] at this
    · simp only [natDegree_taylor, pow_add, pow_one, ← mul_assoc, ← Finset.sum_mul, zero_add,
        taylor_coeff_one, taylor_coeff_zero, ha, pow_zero, mul_one, add_zero] at this
      exact ⟨_, this⟩
    · simp
  have hc' : IsUnit (c * (b - a) + eval a (derivative p)) := by
    rwa [← @not_not (IsUnit _), ← mem_nonunits_iff, ← mem_maximalIdeal,
      Ideal.add_mem_iff_right]
    exact Ideal.mul_mem_left _ _ (sub_mem_comm_iff.mpr hab)
  rwa [← add_mul, hc'.mul_right_eq_zero, sub_eq_zero, eq_comm] at hc

lemma HenselianLocalRing.eq_of_toAlgHom_residueField_comp_eq_of_isStandardEtale
    {A : Type*} [CommRing A] [Algebra R A] [Algebra.IsStandardEtale R A] (f₁ f₂ : A →ₐ[R] R)
    (H : (IsScalarTower.toAlgHom _ _ (ResidueField R)).comp f₁ =
      (IsScalarTower.toAlgHom _ _ _).comp f₂) : f₁ = f₂ := by
  obtain ⟨𝓟⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := R) (S := A)
  apply 𝓟.hom_ext
  apply IsLocalRing.eq_of_eval_derivative_notMem 𝓟.f
  · rw [← coe_aeval_eq_eval, aeval_algHom_apply, 𝓟.hasMap.1, map_zero]
  · rw [← coe_aeval_eq_eval, aeval_algHom_apply, 𝓟.hasMap.1, map_zero]
  · rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact congr($H _)
  · rw [← coe_aeval_eq_eval, aeval_algHom_apply]
    simpa using 𝓟.hasMap.isUnit_derivative_f.map f₁

lemma HenselianLocalRing.eq_of_toAlgHom_residueField_comp_eq
    {A : Type*} [CommRing A] [Algebra R A] [Algebra.Etale R A] (f₁ f₂ : A →ₐ[R] R)
    (H : (IsScalarTower.toAlgHom _ _ (ResidueField R)).comp f₁ =
      (IsScalarTower.toAlgHom _ _ _).comp f₂) : f₁ = f₂ := by
  let P := RingHom.ker ((IsScalarTower.toAlgHom R R (ResidueField R)).comp f₁).toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨r, hrP, _⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) P
  have hf₁ : IsUnit (f₁ r) := by
    rw [← residue_ne_zero_iff_isUnit]
    exact hrP
  have hf₂ : IsUnit (f₂ r) := by
    rw [← residue_ne_zero_iff_isUnit]
    refine congr($H r).symm.trans_ne hrP
  have : IsLocalization.liftAlgHom (S := Localization.Away r) (f := f₁) (M := .powers r)
        (by simp [Submonoid.mem_powers_iff, hf₁.pow _]) =
      IsLocalization.liftAlgHom (f := f₂) (M := .powers r)
        (by simp [Submonoid.mem_powers_iff, hf₂.pow _]) := by
    apply HenselianLocalRing.eq_of_toAlgHom_residueField_comp_eq_of_isStandardEtale
    apply IsLocalization.algHom_ext (.powers r)
    ext x
    simpa [Algebra.algHom] using congr($H x)
  ext x
  simpa using congr($this (algebraMap _ _ x))

lemma HenselianLocalRing.eq_of_residueFieldMap_eq {A B : Type*}
    [CommRing A] [IsLocalRing A] [Algebra R A]
    [Algebra.Etale R A]
    [CommRing B] [IsLocalRing B] [Algebra R B] [Module.Finite R B]
    (f₁ f₂ : A →ₐ[R] B) [IsLocalHom f₁.toRingHom] [IsLocalHom f₂.toRingHom]
    (H : ResidueField.map f₁.toRingHom = ResidueField.map f₂.toRingHom) : f₁ = f₂ := by
  have : HenselianLocalRing B := .of_finite (R := R)
  have := HenselianLocalRing.eq_of_toAlgHom_residueField_comp_eq
    (R := B) (A := B ⊗[R] A)
    (Algebra.TensorProduct.lift (Algebra.ofId _ _) f₁ fun _ _ ↦ .all _ _)
    (Algebra.TensorProduct.lift (Algebra.ofId _ _) f₂ fun _ _ ↦ .all _ _)
    (by ext a; simpa using congr($H (algebraMap _ _ a)))
  ext x
  simpa using congr($this (1 ⊗ₜ x))

lemma HenselianLocalRing.exist_algEquiv_residueFieldMap_eq_of_etale
    {R A B : Type*} [CommRing R] [HenselianLocalRing R]
    [CommRing A] [IsLocalRing A] [Algebra R A]
    [Module.Finite R A] [Algebra.Etale R A]
    [CommRing B] [IsLocalRing B] [Algebra R B] [Module.Finite R B] [Algebra.Etale R B]
    (f : (ResidueField A) ≃ₐ[(ResidueField R)] (ResidueField B)) :
    ∃ (g : A ≃ₐ[R] B) (_ : IsLocalHom g.toRingHom), ResidueField.map g.toRingHom = f.toRingHom := by
  obtain ⟨φ, hφ, hφ'⟩ := exist_residueFieldMap_eq_of_etale f.toAlgHom
  obtain ⟨ψ, hψ, hψ'⟩ := exist_residueFieldMap_eq_of_etale f.symm.toAlgHom
  have : φ.comp ψ = .id _ _ := by
    have : IsLocalHom (AlgHom.id R B).toRingHom := by dsimp; infer_instance
    have : IsLocalHom (φ.comp ψ).toRingHom := by
      dsimp [AlgHom.comp_toRingHom] at hφ hψ ⊢; exact RingHom.isLocalHom_comp _ _
    apply HenselianLocalRing.eq_of_residueFieldMap_eq
    dsimp [AlgHom.comp_toRingHom] at hφ hψ ⊢ hφ' hψ'
    simp only [ResidueField.map_comp, ResidueField.map_id, *]
    ext; simp
  have : ψ.comp φ = .id _ _ := by
    have : IsLocalHom (AlgHom.id R A).toRingHom := by dsimp; infer_instance
    have : IsLocalHom (ψ.comp φ).toRingHom := by
      dsimp [AlgHom.comp_toRingHom] at hφ hψ ⊢; exact RingHom.isLocalHom_comp _ _
    apply HenselianLocalRing.eq_of_residueFieldMap_eq
    dsimp [AlgHom.comp_toRingHom] at hφ hψ ⊢ hφ' hψ'
    simp only [ResidueField.map_comp, ResidueField.map_id, *]
    ext; simp
  exact ⟨.ofAlgHom φ ψ ‹_› ‹_›, _, hφ'⟩

end
end

-- EllipticCurves.Mathlib.SelmerGroup
section
section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal

open scoped nonZeroDivisors

theorem Group.fg_of_module_finite_int {G : Type*} [CommGroup G]
    (h : Module.Finite ℤ (Additive G)) : IsMulFG G :=
  isAddFG_additive_iff.mp (Module.Finite.iff_addGroup_fg.mp h)

theorem Subgroup.fg_of_commGroup_fg {G : Type*} [CommGroup G] [IsMulFG G] (H : Subgroup G) :
    IsMulFG H :=
  Group.fg_of_module_finite_int <| Module.Finite.iff_fg.mpr <|
    IsNoetherian.noetherian (R := ℤ) (AddSubgroup.toIntSubmodule H.toAddSubgroup)

theorem Group.fg_of_fg_ker_of_fg_range {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (hker : IsMulFG φ.ker) (hrange : IsMulFG φ.range) : IsMulFG G := by
  obtain ⟨S, hS, hSfin⟩ := (Subgroup.fg_iff _).mp ((Group.fg_iff_subgroup_fg _).mp hker)
  obtain ⟨T, hT, hTfin⟩ := (Subgroup.fg_iff _).mp ((Group.fg_iff_subgroup_fg _).mp hrange)

  obtain ⟨V, -, hVfin, hTV⟩ := (Set.exists_subset_image_finite_and (s := Set.univ)).mp
    ⟨T, fun t ht ↦ by simpa using hT.le (Subgroup.subset_closure ht), hTfin, subset_rfl⟩
  refine Group.fg_iff.mpr ⟨V ∪ S, ?_, hVfin.union hSfin⟩
  refine Subgroup.map_injective_of_ker_le φ
    (hS.ge.trans (Subgroup.closure_mono Set.subset_union_right)) le_top
    (le_antisymm (Subgroup.map_mono le_top) ?_)
  rw [← MonoidHom.range_eq_map, ← hT, MonoidHom.map_closure, Set.image_union]
  exact Subgroup.closure_mono (hTV.trans Set.subset_union_left)

theorem Subgroup.two_mul_card_inf_ker_le {G H : Type*} [Group G] [Group H] {X : Subgroup G}
    [Finite X] (φ : G →* H) {x : G} (hx : x ∈ X) (hφx : φ x ≠ 1) :
    2 * Nat.card (X ⊓ φ.ker : Subgroup G) ≤ Nat.card X := by
  set ψ := φ.comp X.subtype with hψ
  have : Finite ψ.range := Finite.of_surjective _ ψ.rangeRestrict_surjective
  have hker : Nat.card ψ.ker = Nat.card (X ⊓ φ.ker : Subgroup G) :=
    Nat.card_congr ⟨fun a ↦ ⟨a.1, a.1.2, a.2⟩, fun a ↦ ⟨⟨a.1, a.2.1⟩, a.2.2⟩,
      fun a ↦ rfl, fun a ↦ rfl⟩
  have hrange : 2 ≤ Nat.card ψ.range := by
    have : Nontrivial ψ.range :=
      ⟨1, ⟨ψ ⟨x, hx⟩, MonoidHom.mem_range.mpr ⟨⟨x, hx⟩, rfl⟩⟩,
        fun hc ↦ hφx (Subtype.ext_iff.mp hc).symm⟩
    exact Finite.one_lt_card
  calc 2 * Nat.card (X ⊓ φ.ker : Subgroup G) = 2 * Nat.card ψ.ker := by rw [hker]
    _ ≤ Nat.card ψ.range * Nat.card ψ.ker := Nat.mul_le_mul_right _ hrange
    _ = Nat.card X := by rw [mul_comm]; exact Subgroup.card_ker_mul_card_range ψ

lemma AddMonoidHom.ker_nsmulAddMonoidHom {G : Type*} [AddCommGroup G] [HasUniqueDiv G] {n : ℕ}
    (hn : n ≠ 0) : (nsmulAddMonoidHom (α := G) n).ker = ⊥ :=
  AddMonoidHom.ker_eq_bot _ fun _ _ hab ↦
    nsmul_right_injective hn (by simpa only [nsmulAddMonoidHom_apply] using hab)

lemma AddMonoidHom.range_nsmulAddMonoidHom (R : Type*) [CommRing R] (n : ℕ) :
    (nsmulAddMonoidHom (α := R) n).range = (Ideal.span {(n : R)}).toAddSubgroup := by
  ext x
  simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, Submodule.mem_toAddSubgroup,
    Ideal.mem_span_singleton']
  constructor <;> exact fun ⟨c, hc⟩ ↦ ⟨c, by rw [← hc, nsmul_eq_mul, mul_comm]⟩

open AddSubgroup in

private lemma relIndex_range_comp_subtype {G : Type*} [AddCommGroup G]
    (U : AddSubgroup G) (n : ℕ) :
    (((nsmulAddMonoidHom (α := G) n).comp U.subtype).range).relIndex
        (nsmulAddMonoidHom (α := G) n).range =
      ((nsmulAddMonoidHom (α := G) n).ker ⊔ U).index := by
  set φG := nsmulAddMonoidHom (α := G) n
  set B : AddSubgroup G := (φG.comp U.subtype).range
  set C : AddSubgroup G := φG.ker ⊔ U
  set ρ := (QuotientAddGroup.mk' (B.addSubgroupOf φG.range)).comp φG.rangeRestrict with hρdef
  have hρ : Function.Surjective ρ :=
    (QuotientAddGroup.mk'_surjective _).comp φG.rangeRestrict_surjective
  have hker : ρ.ker = C := by
    ext g
    rw [AddMonoidHom.mem_ker, hρdef, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
    constructor
    · intro ⟨u, hu⟩
      refine AddSubgroup.mem_sup.mpr ⟨g - u, ?_, u, u.2, by abel⟩
      rw [AddMonoidHom.mem_ker, map_sub]
      have : φG (u : G) = φG g := hu
      rw [this, sub_self]
    · intro hg
      obtain ⟨k, hk, u, hu, rfl⟩ := AddSubgroup.mem_sup.mp hg
      refine ⟨⟨u, hu⟩, ?_⟩
      have hk0 : φG k = 0 := hk
      show φG (u : G) = φG (k + u)
      rw [map_add, hk0, zero_add]
  calc B.relIndex φG.range
      = Nat.card (φG.range ⧸ B.addSubgroupOf φG.range) := rfl
    _ = Nat.card (G ⧸ C) := Nat.card_congr <| ((QuotientAddGroup.quotientKerEquivOfSurjective
          ρ hρ).symm.trans (QuotientAddGroup.quotientAddEquivOfEq hker)).toEquiv
    _ = C.index := rfl

open AddSubgroup in

private lemma relIndex_sup_ker_mul_card_ker {G : Type*} [AddCommGroup G]
    (U : AddSubgroup G) (n : ℕ) :
    U.relIndex ((nsmulAddMonoidHom (α := G) n).ker ⊔ U) *
        Nat.card (nsmulAddMonoidHom (α := U) n).ker =
      Nat.card (nsmulAddMonoidHom (α := G) n).ker := by
  set φG := nsmulAddMonoidHom (α := G) n
  set φU := nsmulAddMonoidHom (α := U) n
  have h2 : Nat.card (φG.ker ⧸ U.addSubgroupOf φG.ker) = U.relIndex (φG.ker ⊔ U) :=
    Nat.card_congr (QuotientAddGroup.quotientInfEquivSumNormalQuotient φG.ker U).toEquiv
  have h3 : Nat.card (U.addSubgroupOf φG.ker) = Nat.card φU.ker :=
    Nat.card_congr
      ⟨fun x ↦ ⟨⟨(x : G), x.2⟩, Subtype.ext (x : φG.ker).2⟩,
        fun y ↦ ⟨⟨(y : U), congrArg Subtype.val y.2⟩, (y : U).2⟩,
        fun x ↦ rfl, fun y ↦ rfl⟩
  rw [← h2, ← h3]
  exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _).symm

open AddSubgroup in

theorem AddSubgroup.index_range_nsmul_mul_card_ker {G : Type*} [AddCommGroup G]
    (U : AddSubgroup G) [U.FiniteIndex] (n : ℕ) :
    (nsmulAddMonoidHom (α := G) n).range.index *
        Nat.card ((nsmulAddMonoidHom (α := U) n)).ker =
      Nat.card ((nsmulAddMonoidHom (α := G) n)).ker *
        (nsmulAddMonoidHom (α := U) n).range.index := by
  set φG := nsmulAddMonoidHom (α := G) n
  set φU := nsmulAddMonoidHom (α := U) n
  set B : AddSubgroup G := (φG.comp U.subtype).range
  set C : AddSubgroup G := φG.ker ⊔ U

  have hBA : B ≤ φG.range := by
    rintro _ ⟨u, rfl⟩
    exact ⟨u, rfl⟩
  have hBU : B ≤ U := by
    rintro _ ⟨u, rfl⟩
    exact U.nsmul_mem u.2 n
  have hUC : U ≤ C := le_sup_right

  have hrBU : B.relIndex U = φU.range.index := by
    have h : B.addSubgroupOf U = φU.range := by
      ext u
      exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩, fun ⟨w, hw⟩ ↦ ⟨w, congrArg Subtype.val hw⟩⟩
    rw [relIndex, h]
  have hrBA : B.relIndex φG.range = C.index := relIndex_range_comp_subtype U n
  have hUK : U.relIndex C * Nat.card φU.ker = Nat.card φG.ker :=
    relIndex_sup_ker_mul_card_ker U n

  have h24 : C.index * φG.range.index = φU.range.index * U.index := by
    rw [← hrBA, ← hrBU, relIndex_mul_index hBA, relIndex_mul_index hBU]
  have hCne : C.index ≠ 0 := by
    intro h
    exact FiniteIndex.index_ne_zero (H := U)
      (Nat.eq_zero_of_zero_dvd (h ▸ AddSubgroup.index_dvd_of_le hUC))
  have hA : φG.range.index = φU.range.index * U.relIndex C := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hCne) ?_
    rw [h24, ← relIndex_mul_index hUC]
    ring
  calc φG.range.index * Nat.card φU.ker
      = φU.range.index * (U.relIndex C * Nat.card φU.ker) := by rw [hA]; ring
    _ = φU.range.index * Nat.card φG.ker := by rw [hUK]
    _ = Nat.card φG.ker * φU.range.index := mul_comm _ _

lemma AddEquiv.map_ker_nsmulAddMonoidHom {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) (n : ℕ) :
    ((nsmulAddMonoidHom (α := M) n).ker).map e.toAddMonoidHom =
      (nsmulAddMonoidHom (α := N) n).ker := by
  ext x
  rw [AddSubgroup.mem_map_equiv]
  simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
  rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff]

lemma AddEquiv.index_range_nsmulAddMonoidHom {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) (n : ℕ) :
    (nsmulAddMonoidHom (α := M) n).range.index = (nsmulAddMonoidHom (α := N) n).range.index := by
  simpa [AddEquiv.map_range_nsmulAddMonoidHom]
    using (AddSubgroup.index_map_equiv (nsmulAddMonoidHom (α := M) n).range e).symm

lemma nsmulAddMonoidHom_range_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B] (n : ℕ) :
    (nsmulAddMonoidHom (α := A × B) n).range =
      ((nsmulAddMonoidHom (α := A) n).range).prod (nsmulAddMonoidHom (α := B) n).range := by
  ext x
  simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, AddSubgroup.mem_prod]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y.1, congrArg Prod.fst hy⟩, ⟨y.2, congrArg Prod.snd hy⟩⟩,
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), Prod.ext ha hb⟩⟩

lemma nsmulAddMonoidHom_ker_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B] (n : ℕ) :
    (nsmulAddMonoidHom (α := A × B) n).ker =
      ((nsmulAddMonoidHom (α := A) n).ker).prod (nsmulAddMonoidHom (α := B) n).ker := by
  ext x
  simp [AddMonoidHom.mem_ker, AddSubgroup.mem_prod, Prod.ext_iff]

lemma Module.rank_eq_zero_of_finite (R M : Type*) [Ring R] [CharZero R] [AddCommGroup M]
    [Module R M] [Finite M] :
    Module.rank R M = 0 :=
  rank_eq_zero_iff.mpr fun x ↦ ⟨addOrderOf x, Nat.cast_ne_zero.mpr (addOrderOf_pos x).ne',
    by rw [Nat.cast_smul_eq_nsmul]; exact addOrderOf_nsmul_eq_zero x⟩

open scoped DirectSum in
open Module in

theorem AddSubgroup.index_range_nsmul_of_fg (G : Type*) [AddCommGroup G] [IsAddFG G]
    {n : ℕ} (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := G) n).range.index =
      n ^ finrank ℤ G * Nat.card (nsmulAddMonoidHom (α := G) n).ker := by
  obtain ⟨r, ι, fι, p, hp, e, ⟨eqv⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have hne (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).pos.ne'⟩
  have hTfin : Finite (⨁ i, ZMod (p i ^ e i)) := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have hidx : (nsmulAddMonoidHom (α := G) n).range.index
      = (nsmulAddMonoidHom (α := (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) n).range.index := by
    simpa [AddEquiv.map_range_nsmulAddMonoidHom]
      using (AddSubgroup.index_map_equiv (nsmulAddMonoidHom (α := G) n).range eqv).symm
  have hker : Nat.card (nsmulAddMonoidHom (α := G) n).ker
      = Nat.card (nsmulAddMonoidHom (α := (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) n).ker := by
    rw [← eqv.map_ker_nsmulAddMonoidHom n]
    exact Nat.card_congr
      (AddSubgroup.equivMapOfInjective _ eqv.toAddMonoidHom eqv.injective).toEquiv
  have hrk : finrank ℤ G = r := by
    have h1 : Module.rank ℤ ((Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) = r := by
      set π := LinearMap.fst ℤ (Fin r →₀ ℤ) (⨁ i, ZMod (p i ^ e i)) with hπ
      have h0 : Module.rank ℤ (LinearMap.ker π) = 0 := by
        have e2 : LinearMap.ker π ≃ₗ[ℤ] ⨁ i, ZMod (p i ^ e i) :=
          { toFun x := x.1.2
            map_add' _ _ := rfl
            map_smul' _ _ := rfl
            invFun t := ⟨(0, t), rfl⟩
            left_inv x := Subtype.ext (Prod.ext (x.2 : x.1.1 = 0).symm rfl)
            right_inv t := rfl }
        rw [e2.rank_eq]
        exact Module.rank_eq_zero_of_finite ℤ _
      rw [← π.rank_range_add_rank_ker, LinearMap.range_eq_top.mpr Prod.fst_surjective, rank_top,
        rank_finsupp_self', Cardinal.mk_fin, h0, add_zero]
    have h2 : finrank ℤ ((Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) = r := by
      simp [Module.finrank, h1]
    rw [eqv.toIntLinearEquiv.finrank_eq]
    convert h2 using 2
  have hkerF : (nsmulAddMonoidHom (α := Fin r →₀ ℤ) n).ker = ⊥ :=
    (AddMonoidHom.ker_eq_bot_iff _).mpr
      (AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree hn)
  rw [hidx, hker, hrk, nsmulAddMonoidHom_range_prod, AddSubgroup.index_prod,
    AddSubgroup.index_range_nsmul, AddSubgroup.index_range,
    nsmulAddMonoidHom_ker_prod, Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv,
    Nat.card_prod, hkerF]
  simp

open Module in

theorem CommGroup.card_modPow (G : Type*) [CommGroup G] [IsMulFG G] {n : ℕ} (hn : n ≠ 0) :
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) =
      n ^ finrank ℤ (Additive G) * Nat.card (powMonoidHom n : G →* G).ker := by
  have hrange : (powMonoidHom n : G →* G).range =
      AddSubgroup.toSubgroup' (nsmulAddMonoidHom (α := Additive G) n).range := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨Additive.ofMul y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y.toMul, hy⟩⟩
  have hker : (powMonoidHom n : G →* G).ker =
      AddSubgroup.toSubgroup' (nsmulAddMonoidHom (α := Additive G) n).ker := by
    ext x
    exact Iff.rfl
  rw [hrange, hker, ← Subgroup.index_eq_card]
  exact AddSubgroup.index_range_nsmul_of_fg (Additive G) hn

theorem Units.card_ker_powMonoidHom_two (R : Type*) [CommRing R] [IsDomain R]
    (h2 : ringChar R ≠ 2) :
    Nat.card ((powMonoidHom 2 : Rˣ →* Rˣ).ker) = 2 := by
  have hker : (powMonoidHom 2 : Rˣ →* Rˣ).ker = Subgroup.zpowers (-1 : Rˣ) := by
    ext x
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    constructor
    · intro hx
      have : (x : R) * x = 1 := by
        rw [← Units.val_mul, ← sq, hx, Units.val_one]
      rcases mul_self_eq_one_iff.mp this with h | h
      · exact ⟨0, by ext; simp [h]⟩
      · exact ⟨1, by ext; simp [h]⟩
    · rintro ⟨k, rfl⟩
      calc ((-1 : Rˣ) ^ k) ^ 2 = ((-1 : Rˣ) ^ 2) ^ k := by group
        _ = 1 := by simp
  rw [hker, Nat.card_zpowers, orderOf_neg_one, ite_eq_right h2]

open Module in

theorem Units.card_modPow_two (R : Type*) [CommRing R] [IsDomain R] [IsMulFG Rˣ]
    (h2 : ringChar R ≠ 2) :
    Nat.card (Units.modPow R 2) = 2 ^ (finrank ℤ (Additive Rˣ) + 1) := by
  rw [Units.modPow, CommGroup.card_modPow Rˣ two_ne_zero, Units.card_ker_powMonoidHom_two R h2,
    pow_succ]

open Module in

theorem AddCommGroup.nonempty_addEquiv_int_of_finrank_le_one {G : Type*} [AddCommGroup G]
    [IsAddFG G] [HasUniqueDiv G] [Nontrivial G] (h : Module.finrank ℤ G ≤ 1) :
    Nonempty (G ≃+ ℤ) := by
  have hfin : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr ‹_›
  have h1 : Module.finrank ℤ G = 1 := le_antisymm h Module.finrank_pos
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ G) = 1 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, h1]
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hcard
  exact ⟨((Module.Free.chooseBasis ℤ G).equiv (Basis.singleton Unit ℤ)
    (Equiv.equivPUnit _)).toAddEquiv⟩

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

variable (S : Set (HeightOneSpectrum R))

noncomputable def sUnitValuation : S.unit K →* (S → Multiplicative ℤ) where
  toFun x v := (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ)
  map_one' := funext fun _ ↦ map_one _
  map_mul' x y := by simp only [Subgroup.coe_mul, map_mul]; rfl

@[simp]
lemma sUnitValuation_apply (x : S.unit K) (v : S) :
    sUnitValuation K S x v = (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ) :=
  rfl

theorem ker_sUnitValuation :
    (sUnitValuation K S).ker =
      ((∅ : Set (HeightOneSpectrum R)).unit K).subgroupOf (S.unit K) := by
  ext x
  simp only [MonoidHom.mem_ker, funext_iff, Pi.one_apply, sUnitValuation_apply,
    Subgroup.mem_subgroupOf]
  refine ⟨fun hx v _ ↦ ?_, fun hx v ↦ ?_⟩
  · by_cases hv : v ∈ S
    · simpa using (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mp (hx ⟨v, hv⟩)
    · exact x.property v hv
  · exact (v.1.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by
      simpa using hx v.1 (Set.notMem_empty _))

variable (R) in

noncomputable def unitsEquivEmptyUnit : Rˣ ≃* (∅ : Set (HeightOneSpectrum R)).unit K :=
  let e₁ : R ≃ₐ[R] (⊥ : Subalgebra R K) :=
    (Algebra.botEquivOfInjective (IsFractionRing.injective R K)).symm
  let e₂ : (⊥ : Subalgebra R K) ≃ₐ[R] (∅ : Set (HeightOneSpectrum R)).integer K :=
    Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty R K).symm
  (Units.mapEquiv (e₁.trans e₂).toRingEquiv.toMulEquiv).trans (Set.unitEquivUnitsInteger _ K).symm

@[simp]
lemma coe_unitsEquivEmptyUnit (a : Rˣ) :
    ((unitsEquivEmptyUnit R K a : ↥((∅ : Set (HeightOneSpectrum R)).unit K)) : Kˣ) =
      Units.map (algebraMap R K : R →* K) a :=
  Units.ext rfl

theorem fg_sUnit [IsMulFG Rˣ] (hS : S.Finite) : IsMulFG (S.unit K) := by
  have : Finite S := hS.to_subtype
  refine Group.fg_of_fg_ker_of_fg_range (sUnitValuation K S) ?_ (Subgroup.fg_of_commGroup_fg _)
  rw [ker_sUnitValuation]
  have : IsMulFG ((∅ : Set (HeightOneSpectrum R)).unit K) :=
    Group.fg_of_surjective (f := (unitsEquivEmptyUnit R K).toMonoidHom)
      (unitsEquivEmptyUnit R K).surjective
  have hle : (∅ : Set (HeightOneSpectrum R)).unit K ≤ S.unit K := Set.unit_mono S.empty_subset
  exact Group.fg_of_surjective
    (f := (Subgroup.subgroupOfEquivOfLe hle).symm.toMonoidHom)
    (Subgroup.subgroupOfEquivOfLe hle).symm.surjective

section Rank

open Module

noncomputable def sUnitLog : Additive (S.unit K) →ₗ[ℤ] (S → ℤ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x w ↦ Multiplicative.toAdd (sUnitValuation K S (Additive.toMul x) w)
      map_zero' := by ext w; simp
      map_add' := fun x y ↦ by ext w; simp }

@[simp]
lemma sUnitLog_apply (x : Additive (S.unit K)) (w : S) :
    sUnitLog K S x w = Multiplicative.toAdd (sUnitValuation K S (Additive.toMul x) w) :=
  rfl

lemma mem_ker_sUnitLog_iff (x : Additive (S.unit K)) :
    x ∈ LinearMap.ker (sUnitLog K S) ↔
      Additive.toMul x ∈ MonoidHom.ker (sUnitValuation K S) := by
  simp only [LinearMap.mem_ker, MonoidHom.mem_ker]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · ext w
    have h2 : Multiplicative.toAdd (sUnitValuation K S (Additive.toMul x) w) = 0 :=
      congrFun hx w
    simpa using toAdd_eq_zero.mp h2
  · ext w
    show Multiplicative.toAdd (sUnitValuation K S (Additive.toMul x) w) = 0
    rw [hx]
    rfl

noncomputable def sUnitLogKerEquiv : ↥(LinearMap.ker (sUnitLog K S)) ≃ₗ[ℤ] Additive Rˣ :=
  have ekermul : ↥(MonoidHom.ker (sUnitValuation K S)) ≃* Rˣ :=
    ((unitsEquivEmptyUnit R K).trans <|
      ((Subgroup.subgroupOfEquivOfLe (Set.unit_mono S.empty_subset)).symm.trans
        (MulEquiv.subgroupCongr (ker_sUnitValuation K S)).symm)).symm
  AddEquiv.toIntLinearEquiv <|
    AddEquiv.trans
      { toFun := fun x ↦ Additive.ofMul (⟨Additive.toMul x.1, (mem_ker_sUnitLog_iff K S _).mp x.2⟩ :
          ↥(MonoidHom.ker (sUnitValuation K S)))
        invFun := fun y ↦ ⟨Additive.ofMul ((Additive.toMul y : _) : S.unit K),
          (mem_ker_sUnitLog_iff K S _).mpr (Additive.toMul y).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
      (MulEquiv.toAdditive ekermul)

variable [Finite (ClassGroup R)]

lemma exists_sUnit_valuation_single (v : S) :
    ∃ (x : S.unit K) (n : ℤ), n ≠ 0 ∧ sUnitValuation K S x v = Multiplicative.ofAdd n ∧
      ∀ w : S, w ≠ v → sUnitValuation K S x w = 1 := by
  classical
  obtain ⟨h, π, hpos, hπ0, hπ⟩ := (v : HeightOneSpectrum R).exists_pow_eq_span
  have hπK : algebraMap R K π ≠ 0 :=
    fun h0 ↦ hπ0 (IsFractionRing.injective R K (h0.trans (map_zero _).symm))

  have hmem : Units.mk0 (algebraMap R K π) hπK ∈ S.unit K := fun w hw ↦
    HeightOneSpectrum.valuation_algebraMap_eq_one_of_pow_eq_span
      (fun hc ↦ hw (by rw [hc]; exact v.2)) hπ

  have hval (w : S) : Multiplicative.toAdd
      (sUnitValuation K S ⟨Units.mk0 (algebraMap R K π) hπK, hmem⟩ w) =
        -(if (w : HeightOneSpectrum R) = v then (h : ℤ) else 0) := by
    show Multiplicative.toAdd
      ((w : HeightOneSpectrum R).valuationOfNeZero (Units.mk0 (algebraMap R K π) hπK)) = _
    rw [toAdd_valuationOfNeZero, Units.val_mk0, ← coeIdeal_span_singleton, ← hπ, coeIdeal_pow,
      count_pow, count_maximal]
    simp only [mul_ite, mul_one, mul_zero]
    exact congrArg Neg.neg (if_congr eq_comm rfl rfl)
  refine ⟨⟨Units.mk0 (algebraMap R K π) hπK, hmem⟩, -(h : ℤ),
    neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hpos.ne'), ?_, fun w hne ↦ ?_⟩
  · exact Multiplicative.toAdd.injective (by rw [toAdd_ofAdd, hval v, ite_eq_left rfl])
  · exact Multiplicative.toAdd.injective (by
      rw [toAdd_one, hval w, ite_eq_right (fun hc ↦ hne (Subtype.ext hc)), neg_zero])

open Module in

lemma finrank_range_sUnitLog (hS : S.Finite) :
    finrank ℤ ↥(LinearMap.range (sUnitLog K S)) = S.ncard := by
  classical
  have hSfin : Finite S := hS.to_subtype
  have hSfin' : Fintype S := Fintype.ofFinite S
  choose x n hn hxv hxw using fun v : S ↦ exists_sUnit_valuation_single K S v
  have hψx (v w : S) : sUnitLog K S (Additive.ofMul (x v)) w = if w = v then n v else 0 := by
    rw [sUnitLog_apply]
    rcases eq_or_ne w v with rfl | hne
    · rw [ite_eq_left rfl, toMul_ofMul, hxv w, toAdd_ofAdd]
    · rw [ite_eq_right hne, toMul_ofMul, hxw v w hne, toAdd_one]
  have hfam : LinearIndependent ℤ fun v : S ↦ sUnitLog K S (Additive.ofMul (x v)) := by
    refine linearIndependent_of_diagonal (fun v ↦ ?_) (fun v w hne ↦ ?_)
    · rw [hψx v v, ite_eq_left rfl]
      exact hn v
    · rw [hψx v w, ite_eq_right hne]
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine le_antisymm ?_ ?_
  · have h := Submodule.finrank_le (LinearMap.range (sUnitLog K S))
    rwa [finrank_fintype_fun_eq_card] at h
  · have hfam' : LinearIndependent ℤ fun v : S ↦
        (⟨sUnitLog K S (Additive.ofMul (x v)), LinearMap.mem_range_self _ _⟩ :
          ↥(LinearMap.range (sUnitLog K S))) :=
      hfam.of_comp (LinearMap.range (sUnitLog K S)).subtype
    exact hfam'.fintype_card_le_finrank

open Module in

theorem finrank_sUnit [IsMulFG Rˣ] (hS : S.Finite) :
    finrank ℤ (Additive (S.unit K)) = finrank ℤ (Additive Rˣ) + S.ncard := by
  have hFG : IsMulFG (S.unit K) := fg_sUnit K S hS

  have hadd := Submodule.rank_quotient_add_rank (LinearMap.ker (sUnitLog K S))
  have hM := rank_lt_aleph0 ℤ (Additive (S.unit K))
  rw [← hadd] at hM
  have htn := congrArg Cardinal.toNat hadd
  rw [Cardinal.toNat_add (le_self_add.trans_lt hM) (le_add_self.trans_lt hM)] at htn

  have h₁ := congrArg Cardinal.toNat (LinearMap.quotKerEquivRange (sUnitLog K S)).lift_rank_eq
  have h₂ := congrArg Cardinal.toNat (sUnitLogKerEquiv K S).lift_rank_eq
  simp only [Cardinal.toNat_lift] at h₁ h₂
  rw [h₁, h₂] at htn
  rw [show Cardinal.toNat (Module.rank ℤ ↥(LinearMap.range (sUnitLog K S))) =
      finrank ℤ ↥(LinearMap.range (sUnitLog K S)) from rfl, finrank_range_sUnitLog K S hS] at htn
  have htn' : S.ncard + finrank ℤ (Additive Rˣ) = finrank ℤ (Additive (S.unit K)) := htn
  rw [← htn', Nat.add_comm]

end Rank

variable (S : Set (HeightOneSpectrum R)) (n : ℕ)

noncomputable def sUnitToSelmer : S.unit K →* selmerGroup (K := K) (S := S) (n := n) where
  toFun x := ⟨QuotientGroup.mk (x : Kˣ), fun v hv ↦ by
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
    have : v.valuationOfNeZero (x : Kˣ) = 1 :=
      (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by rw [x.property v hv, WithZero.coe_one])
    simp [this]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
lemma coe_sUnitToSelmer (x : S.unit K) :
    (sUnitToSelmer K S n x : Units.modPow K n) = QuotientGroup.mk (x : Kˣ) :=
  rfl

noncomputable def sUnitModPowToSelmer :
    (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) →*
      selmerGroup (K := K) (S := S) (n := n) :=
  QuotientGroup.lift _ (sUnitToSelmer K S n) <| by
    rintro _ ⟨x, rfl⟩
    refine Subtype.ext ?_
    exact (QuotientGroup.eq_one_iff _).mpr ⟨(x : Kˣ), rfl⟩

@[simp]
lemma range_sUnitModPowToSelmer :
    (sUnitModPowToSelmer K S n).range = (sUnitToSelmer K S n).range := by
  ext
  exact ⟨by rintro ⟨y, rfl⟩; induction y using QuotientGroup.induction_on with
    | H y => exact ⟨y, rfl⟩, fun ⟨y, hy⟩ ↦ ⟨QuotientGroup.mk y, hy⟩⟩

lemma SInteger.valuationOfNeZero_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S})
    (u : Kˣ) : (SInteger.heightOneSpectrumEquiv K S v).valuationOfNeZero u
      = (v : HeightOneSpectrum R).valuationOfNeZero u := by
  rw [← WithZero.coe_inj,
    show ((_ : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = _ from
      HeightOneSpectrum.valuationOfNeZero_eq _ u, HeightOneSpectrum.valuationOfNeZero_eq,
    SInteger.valuation_heightOneSpectrumEquiv K S v (u : K)]

lemma mem_selmerGroup_iff_unitsNDivisible (u : Kˣ) :
    (QuotientGroup.mk u : Units.modPow K n) ∈ selmerGroup (R := R) (K := K) (S := S) (n := n) ↔
      u ∈ unitsNDivisible (S.integer K) K n := by
  rw [mem_unitsNDivisible, ← (SInteger.heightOneSpectrumEquiv K S).forall_congr_right,
    Subtype.forall]
  exact forall₂_congr fun v hv ↦ by
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff,
      ← SInteger.valuationOfNeZero_heightOneSpectrumEquiv K S ⟨v, hv⟩,
      toAdd_valuationOfNeZero, Int.dvd_neg]

noncomputable def selmerGroupFromUnits :
    unitsNDivisible (S.integer K) K n →* selmerGroup (R := R) (K := K) (S := S) (n := n) :=
  (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range).restrict
    fun u hu ↦ (mem_selmerGroup_iff_unitsNDivisible K S n u).mpr hu

@[simp] lemma coe_selmerGroupFromUnits (u : unitsNDivisible (S.integer K) K n) :
    (selmerGroupFromUnits K S n u : Units.modPow K n) = QuotientGroup.mk (u : Kˣ) := rfl

lemma selmerGroupFromUnits_surjective :
    Function.Surjective (selmerGroupFromUnits K S n) := by
  intro ⟨c, hc⟩
  induction c using QuotientGroup.induction_on with
  | H u =>
    exact ⟨⟨u, (mem_selmerGroup_iff_unitsNDivisible K S n u).mp hc⟩, rfl⟩

lemma ker_selmerGroupFromUnits_le [NeZero n] :
    (selmerGroupFromUnits K S n).ker ≤ (nthRootClass (S.integer K) K n).ker := by
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  have : (QuotientGroup.mk (u : Kˣ) : Units.modPow K n) = 1 := congrArg Subtype.val hu
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp this
  exact (nthRootClass_eq_one_iff _ _ (NeZero.ne n) u).mpr ⟨1, w, by
    rw [map_one, one_mul]; exact hw⟩

noncomputable def toSClassGroup [NeZero n] :
    selmerGroup (R := R) (K := K) (S := S) (n := n) →* ClassGroup (S.integer K) :=
  (QuotientGroup.lift _ (nthRootClass (S.integer K) K n)
      (ker_selmerGroupFromUnits_le K S n)).comp
    (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm.toMonoidHom

lemma toSClassGroup_selmerGroupFromUnits [NeZero n] (u : unitsNDivisible (S.integer K) K n) :
    toSClassGroup K S n (selmerGroupFromUnits K S n u) =
      nthRootClass (S.integer K) K n u := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm (selmerGroupFromUnits K S n u) =
        QuotientGroup.mk u := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [toSClassGroup, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h, QuotientGroup.lift_mk']

lemma coe_unitEquivUnitsInteger_symm (a : (S.integer K)ˣ) :
    ((S.unitEquivUnitsInteger K).symm a : Kˣ) =
      Units.map (algebraMap (S.integer K) K : S.integer K →* K) a := by
  apply Units.ext
  rw [Set.unitEquivUnitsInteger_symm_apply_coe]
  rfl

theorem ker_toSClassGroup [NeZero n] :
    (toSClassGroup K S n).ker = (sUnitToSelmer K S n).range := by
  ext x
  obtain ⟨u, rfl⟩ := selmerGroupFromUnits_surjective K S n x
  rw [MonoidHom.mem_ker, toSClassGroup_selmerGroupFromUnits,
    nthRootClass_eq_one_iff _ _ (NeZero.ne n)]
  simp only [MonoidHom.mem_range, Subtype.ext_iff, coe_sUnitToSelmer, coe_selmerGroupFromUnits,
    Units.modPow.mk_eq_mk_iff]
  refine (S.unitEquivUnitsInteger K).symm.toEquiv.exists_congr fun a ↦ exists_congr fun w ↦ ?_
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, coe_unitEquivUnitsInteger_symm,
    eq_comm]

theorem range_toSClassGroup [NeZero n] :
    (toSClassGroup K S n).range =
      (powMonoidHom n : ClassGroup (S.integer K) →* ClassGroup (S.integer K)).ker := by
  ext c
  rw [MonoidHom.mem_ker, powMonoidHom_apply]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := selmerGroupFromUnits_surjective K S n x
    rw [toSClassGroup_selmerGroupFromUnits, nthRootClass_apply, ← map_pow, nthRootHom_pow]
    exact ClassGroup.mk_eq_one_iff_exists.mpr ⟨(u : Kˣ), rfl⟩
  · intro hc
    obtain ⟨I, rfl⟩ : ∃ I, ClassGroup.mk K I = c :=
      ClassGroup.induction (K := K) (fun I ↦ ⟨I, rfl⟩) c
    rw [← map_pow, ClassGroup.mk_eq_one_iff_exists] at hc
    obtain ⟨x, hx⟩ := hc
    have hcount (v : HeightOneSpectrum (S.integer K)) :
        count K v ((toPrincipalIdeal (S.integer K) K x : (FractionalIdeal (S.integer K)⁰ K)ˣ) :
            FractionalIdeal (S.integer K)⁰ K) =
          n * count K v ((I : (FractionalIdeal (S.integer K)⁰ K)ˣ) :
            FractionalIdeal (S.integer K)⁰ K) := by
      rw [hx, Units.val_pow_eq_pow_val, count_pow]
    have hmem : x ∈ unitsNDivisible (S.integer K) K n := fun v ↦ by
      rw [hcount v]; exact Dvd.intro _ rfl
    refine ⟨selmerGroupFromUnits K S n ⟨x, hmem⟩, ?_⟩
    rw [toSClassGroup_selmerGroupFromUnits, nthRootClass_apply]
    congr 1
    refine count_injective fun v ↦ ?_
    rw [nthRootHom_apply, count_nthRootFun, coe_unitsNDivisibleToNDivisible, hcount v,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (NeZero.ne n))]

variable (R) in

theorem finite_selmerGroup [Finite (ClassGroup R)] [IsMulFG Rˣ] (hS : S.Finite) [NeZero n] :
    Finite (selmerGroup (K := K) (S := S) (n := n)) := by
  have := fg_sUnit K S hS
  have hker : Finite (toSClassGroup K S n).ker := by
    rw [ker_toSClassGroup, ← range_sUnitModPowToSelmer]
    have := Subgroup.finiteIndex_range_powMonoidHom_of_fg (S.unit K) (NeZero.ne n)
    exact Finite.Set.finite_range _
  have hquot : Finite (selmerGroup (K := K) (S := S) (n := n) ⧸ (toSClassGroup K S n).ker) :=
    .of_injective _ (QuotientGroup.kerLift_injective (toSClassGroup K S n))
  exact Finite.of_subgroup_quotient (toSClassGroup K S n).ker

theorem sUnitToSelmer_surjective [NeZero n] [Subsingleton (ClassGroup (S.integer K))] :
    Function.Surjective (sUnitToSelmer K S n) := fun x ↦ by
  have hx : x ∈ (sUnitToSelmer K S n).range := by
    rw [← ker_toSClassGroup, MonoidHom.mem_ker]
    exact Subsingleton.elim _ _
  exact hx

theorem card_selmerGroup_le [NeZero n] [IsMulFG Rˣ] (hS : S.Finite)
    [Subsingleton (ClassGroup (S.integer K))] :
    Nat.card (selmerGroup (K := K) (S := S) (n := n)) ≤
      Nat.card (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) := by
  have := fg_sUnit K S hS
  have := Subgroup.finiteIndex_range_powMonoidHom_of_fg (S.unit K) (NeZero.ne n)
  refine Nat.card_le_card_of_surjective (sUnitModPowToSelmer K S n) fun x ↦ ?_
  obtain ⟨u, hu⟩ := sUnitToSelmer_surjective K S n x
  exact ⟨QuotientGroup.mk u, hu⟩

theorem card_selmerGroup_empty_le [NeZero n] [IsMulFG Rˣ] [Subsingleton (ClassGroup R)] :
    Nat.card (selmerGroup (K := K) (S := (∅ : Set (HeightOneSpectrum R))) (n := n)) ≤
      Nat.card (Units.modPow R n) := by
  refine (card_selmerGroup_le K ∅ n Set.finite_empty).trans_eq ?_
  exact Nat.card_congr
    (QuotientGroup.congrRangePowMonoidHom (unitsEquivEmptyUnit K (R := R)).symm n).toEquiv

section Etale

variable {ι : Type*} (L : ι → Type*) [(i : ι) → Field (L i)]
  (B : (i : ι) → Type*) [(i : ι) → CommRing (B i)] [(i : ι) → IsDedekindDomain (B i)]
  [(i : ι) → Algebra (B i) (L i)] [(i : ι) → IsFractionRing (B i) (L i)]
  (S : (i : ι) → Set (HeightOneSpectrum (B i))) (n : ℕ)

noncomputable def selmerGroupPi : Subgroup ((i : ι) → Units.modPow (L i) n) :=
  Subgroup.pi Set.univ fun i ↦ selmerGroup (R := B i) (K := L i) (S := S i) (n := n)

lemma mem_selmerGroupPi_iff (x : (i : ι) → Units.modPow (L i) n) :
    x ∈ selmerGroupPi L B S n ↔
      ∀ i, x i ∈ selmerGroup (R := B i) (K := L i) (S := S i) (n := n) := by
  simp [selmerGroupPi, Subgroup.mem_pi]

theorem finite_selmerGroupPi [Finite ι] [(i : ι) → Finite (ClassGroup (B i))]
    [(i : ι) → IsMulFG (B i)ˣ] (hS : ∀ i, (S i).Finite) [NeZero n] :
    Finite (selmerGroupPi L B S n) := by
  have (i : ι) : Finite (selmerGroup (R := B i) (K := L i) (S := S i) (n := n)) :=
    finite_selmerGroup (B i) (L i) (S i) n (hS i)
  exact .of_injective (fun x i ↦ (⟨x.1 i, (mem_selmerGroupPi_iff L B S n x.1).mp x.2 i⟩ :
    selmerGroup (R := B i) (K := L i) (S := S i) (n := n)))
    fun x y hxy ↦ Subtype.ext <| funext fun i ↦ congrArg Subtype.val (congrFun hxy i)

variable {A : Type*} [CommRing A]

noncomputable def selmerGroupOfEquiv
    (e : Units.modPow A n ≃* ((i : ι) → Units.modPow (L i) n)) :
    Subgroup (Units.modPow A n) :=
  (selmerGroupPi L B S n).comap e.toMonoidHom

lemma mem_selmerGroupOfEquiv_iff (e : Units.modPow A n ≃* ((i : ι) → Units.modPow (L i) n))
    (x : Units.modPow A n) :
    x ∈ selmerGroupOfEquiv L B S n e ↔
      ∀ i, e x i ∈ selmerGroup (R := B i) (K := L i) (S := S i) (n := n) := by
  simp [selmerGroupOfEquiv, selmerGroupPi, Subgroup.mem_pi]

theorem finite_selmerGroupOfEquiv [Finite ι] [(i : ι) → Finite (ClassGroup (B i))]
    [(i : ι) → IsMulFG (B i)ˣ] (hS : ∀ i, (S i).Finite) [NeZero n]
    (e : Units.modPow A n ≃* ((i : ι) → Units.modPow (L i) n)) :
    Finite (selmerGroupOfEquiv L B S n e) := by
  have := finite_selmerGroupPi L B S n hS
  exact .of_injective (fun x ↦ (⟨e x.1, x.2⟩ : selmerGroupPi L B S n))
    fun x y hxy ↦ Subtype.ext <| e.injective <| congrArg Subtype.val hxy

end Etale

section NumberField

open NumberField

variable (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ)

theorem finite_selmerGroup_of_numberField [NeZero n] (hS : S.Finite) :
    Finite (selmerGroup (K := F) (S := S) (n := n)) :=
  finite_selmerGroup (𝓞 F) F S n hS

open Module in

theorem finrank_sUnit_of_numberField (hS : S.Finite) :
    finrank ℤ (Additive (S.unit F)) = NumberField.Units.rank F + S.ncard := by
  rw [finrank_sUnit F S hS, NumberField.Units.finrank_eq]

end NumberField

end IsDedekindDomain

end
end

-- EllipticCurves.Mathlib.FormalGroup
section
section

open IsDedekindDomain Polynomial WithZero

section Henselian

open IsLocalRing

theorem IsSquare.of_sub_one_mem_maximalIdeal {A : Type*} [CommRing A] [HenselianLocalRing A]
    (h2 : IsUnit (2 : A)) {u : A} (hu : u - 1 ∈ maximalIdeal A) : IsSquare u := by
  obtain ⟨a, ha, -⟩ := HenselianLocalRing.is_henselian (X ^ 2 - C u)
    (monic_X_pow_sub_C u two_ne_zero) 1 (by simpa using neg_mem hu)
    (by simpa [one_add_one_eq_two] using h2)
  have h : a ^ 2 = u := by simpa [IsRoot, sub_eq_zero] using ha
  exact ⟨a, by rw [← h, pow_two]⟩

theorem Nat.card_units_quotient_squares {k : Type*} [Field k] [Finite k]
    (h2 : ringChar k ≠ 2) :
    Nat.card (kˣ ⧸ (powMonoidHom 2 : kˣ →* kˣ).range) = 2 := by
  have : Fintype k := Fintype.ofFinite k
  have hodd : Fintype.card k % 2 = 1 := FiniteField.odd_card_of_char_ne_two h2
  rw [← Subgroup.index, IsCyclic.index_powMonoidHom_range, Nat.card_units,
    Nat.card_eq_fintype_card,
    Nat.gcd_eq_right (by have := Fintype.card_pos (α := k); lia)]

theorem Nat.card_units_quotient_squares_of_henselian {A : Type*} [CommRing A]
    [HenselianLocalRing A] [Finite (ResidueField A)] (h2 : IsUnit (2 : A)) :
    Nat.card (Aˣ ⧸ (powMonoidHom 2 : Aˣ →* Aˣ).range) = 2 := by
  have h2' : ringChar (ResidueField A) ≠ 2 := by
    intro h
    have : (2 : ResidueField A) = 0 := by
      rw [show (2 : ResidueField A) = ((2 : ℕ) : ResidueField A) by push_cast; rfl, ← h,
        ringChar.Nat.cast_ringChar]
    exact (h2.map (residue A)).ne_zero (by rwa [map_ofNat])

  let φ : Aˣ →* (ResidueField A)ˣ := Units.map (residue A)
  let ρ : Aˣ →* (ResidueField A)ˣ ⧸ (powMonoidHom 2 : _ →* (ResidueField A)ˣ).range :=
    (QuotientGroup.mk' _).comp φ
  have hlift (w : (ResidueField A)ˣ) : ∃ u : Aˣ, φ u = w := by
    obtain ⟨x, hx⟩ := residue_surjective (w : ResidueField A)
    have hxu : IsUnit x := isUnit_of_map_unit (residue A) x (hx ▸ w.isUnit)
    exact ⟨hxu.unit, Units.ext (by simpa [φ] using hx)⟩
  have hρ : Function.Surjective ρ := by
    intro c
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ c
    obtain ⟨u, hu⟩ := hlift w
    exact ⟨u, congrArg _ hu⟩
  have hker : ρ.ker = (powMonoidHom 2 : Aˣ →* Aˣ).range := by
    ext u
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, MonoidHom.mem_range, ρ]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨φ c, by rw [← hc]; simp [φ, powMonoidHom_apply]⟩⟩

    obtain ⟨c, hc⟩ := hlift w
    have h1 : φ (u * (c ^ 2)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_pow, hc, ← hw]
      simp [powMonoidHom_apply]
    have hval : residue A ((u * (c ^ 2)⁻¹ : Aˣ) : A) = 1 := by
      have := congrArg Units.val h1
      rwa [show (φ (u * (c ^ 2)⁻¹) : ResidueField A) = residue A ((u * (c ^ 2)⁻¹ : Aˣ) : A)
        from rfl, Units.val_one] at this
    have hmem : ((u * (c ^ 2)⁻¹ : Aˣ) : A) - 1 ∈ maximalIdeal A := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
      exact hval
    obtain ⟨a, ha⟩ := IsSquare.of_sub_one_mem_maximalIdeal h2 hmem
    have hau : IsUnit a := isUnit_of_mul_isUnit_left (ha ▸ (u * (c ^ 2)⁻¹).isUnit)
    have hsq : hau.unit ^ 2 = u * (c ^ 2)⁻¹ :=
      Units.ext (by rw [Units.val_pow_eq_pow_val, pow_two, IsUnit.unit_spec]; exact ha.symm)
    exact ⟨hau.unit * c, by rw [powMonoidHom_apply, mul_pow, hsq, inv_mul_cancel_right]⟩
  calc Nat.card (Aˣ ⧸ (powMonoidHom 2 : Aˣ →* Aˣ).range)
      = Nat.card ((ResidueField A)ˣ ⧸ (powMonoidHom 2 : _ →* (ResidueField A)ˣ).range) :=
        Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective ρ hρ)).toEquiv
    _ = 2 := Nat.card_units_quotient_squares h2'

open IsDiscreteValuationRing in

theorem IsDedekindDomain.selmerGroup.fromUnitLift_surjective {B : Type*} [CommRing B]
    [IsDedekindDomain B] [IsDiscreteValuationRing B] {L : Type*} [Field L]
    [Algebra B L] [IsFractionRing B L] {n : ℕ} [Fact (0 < n)] :
    Function.Surjective (@fromUnitLift B _ _ L _ _ _ n _) := by
  intro x
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective x.1

  obtain ⟨k, hk⟩ : (n : ℤ) ∣ Multiplicative.toAdd
      ((IsDiscreteValuationRing.maximalIdeal B).valuationOfNeZero u) := by
    rw [← HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff, hu]
    exact x.2 (IsDiscreteValuationRing.maximalIdeal B) (Set.notMem_empty _)

  obtain ⟨π, hπ⟩ :=
    (IsDiscreteValuationRing.maximalIdeal B).valuation_exists_uniformizer L
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  set πu : Lˣ := Units.mk0 π hπ0 with hπu
  have hπval : (IsDiscreteValuationRing.maximalIdeal B).valuationOfNeZero πu =
      Multiplicative.ofAdd (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq_iff]
    exact hπ

  set y : Lˣ := u * πu ^ ((n : ℤ) * k) with hy
  have hyval : (IsDiscreteValuationRing.maximalIdeal B).valuationOfNeZero y = 1 := by
    have : Multiplicative.toAdd
        ((IsDiscreteValuationRing.maximalIdeal B).valuationOfNeZero y) = 0 := by
      rw [hy, map_mul, map_zpow, hπval, toAdd_mul, toAdd_zpow, hk]
      simp
    rwa [← toAdd_eq_zero]

  have hymem : (y : L) ∈ MonoidHom.mker
      ((IsDiscreteValuationRing.maximalIdeal B).valuation L) := by
    rw [MonoidHom.mem_mker]
    rw [HeightOneSpectrum.valuationOfNeZero_eq_iff] at hyval
    simpa using hyval
  rw [mker_valuation_eq_isUnitSubmonoid] at hymem
  obtain ⟨b, (hb : IsUnit b), hby⟩ := hymem
  refine ⟨QuotientGroup.mk hb.unit, ?_⟩

  have h1 : @fromUnitLift B _ _ L _ _ _ n _ (QuotientGroup.mk hb.unit) =
      fromUnit (K := L) (n := n) hb.unit := rfl
  refine Subtype.ext ?_
  rw [h1]
  show QuotientGroup.mk (Units.map (algebraMap B L : B →* L) hb.unit) = x.1
  have hunits : Units.map (algebraMap B L : B →* L) hb.unit = y :=
    Units.ext (by simpa using hby)
  have hone : (QuotientGroup.mk (πu ^ ((n : ℤ) * k)) :
      Lˣ ⧸ (powMonoidHom n : Lˣ →* Lˣ).range) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr
      ⟨πu ^ k, by rw [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm (k : ℤ)]⟩
  rw [hunits, ← hu, hy, QuotientGroup.mk_mul, hone]
  exact mul_one (QuotientGroup.mk u : Lˣ ⧸ (powMonoidHom n : Lˣ →* Lˣ).range)

end Henselian

namespace IsDedekindDomain.HeightOneSpectrum

open IsLocalRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R)
  (L : Type*) [Field L] [Algebra (v.adicCompletionIntegers K) L]

theorem isUnit_two_integralClosure (hv2 : (2 : R) ∉ v.asIdeal) :
    IsUnit (2 : integralClosure (v.adicCompletionIntegers K) L) := by
  have h : IsUnit (2 : v.adicCompletionIntegers K) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    rw [show (2 : v.adicCompletionIntegers K) = algebraMap R (v.adicCompletionIntegers K) 2
        from (map_ofNat _ 2).symm, ← Ideal.mem_comap,
      v.comap_maximalIdeal_adicCompletionIntegers] at hmem
    exact hv2 hmem
  have := h.map (algebraMap (v.adicCompletionIntegers K)
    (integralClosure (v.adicCompletionIntegers K) L))
  rwa [map_ofNat] at this

variable [Algebra (v.adicCompletion K) L]
  [IsScalarTower (v.adicCompletionIntegers K) (v.adicCompletion K) L]
  [FiniteDimensional (v.adicCompletion K) L]
  [Algebra.IsSeparable (v.adicCompletion K) L]

instance module_finite_integralClosure :
    Module.Finite (v.adicCompletionIntegers K)
      (integralClosure (v.adicCompletionIntegers K) L) :=
  IsIntegralClosure.finite (v.adicCompletionIntegers K) (v.adicCompletion K) L _

instance isTorsionFree_integralClosure :
    Module.IsTorsionFree (v.adicCompletionIntegers K)
      (integralClosure (v.adicCompletionIntegers K) L) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  have hinj : Function.Injective (algebraMap (v.adicCompletionIntegers K) L) := by
    rw [IsScalarTower.algebraMap_eq (v.adicCompletionIntegers K) (v.adicCompletion K) L]
    exact (algebraMap (v.adicCompletion K) L).injective.comp
      (FaithfulSMul.algebraMap_injective _ _)
  exact fun a b hab ↦ hinj (congrArg Subtype.val hab)

instance isLocalRing_integralClosure :
    IsLocalRing (integralClosure (v.adicCompletionIntegers K) L) := by
  obtain ⟨n, e, he, hloc⟩ :=
    HenselianLocalRing.exists_completeOrthogonalIdempotents_forall_isLocalRing
      (R := v.adicCompletionIntegers K) (A := integralClosure (v.adicCompletionIntegers K) L)

  obtain ⟨i, hi⟩ : ∃ i, e i = 1 := by
    by_contra! h
    have h0 i : e i = 0 :=
      (IsIdempotentElem.iff_eq_zero_or_one.mp (he.idem i)).resolve_right (h i)
    have := he.complete
    rw [Finset.sum_eq_zero fun i _ ↦ h0 i] at this
    exact zero_ne_one this

  have hbij : Function.Bijective
      (algebraMap (integralClosure (v.adicCompletionIntegers K) L) (he.idem i).Corner) := by
    refine ⟨?_, (he.idem i).toCorner_surjective⟩
    rw [RingHom.injective_iff_ker_eq_bot, (he.idem i).ker_toCorner, hi, sub_self,
      Ideal.span_singleton_eq_bot]
  exact @RingEquiv.isLocalRing _ _ _ (hloc i) _ (RingEquiv.ofBijective _ hbij).symm

instance henselianLocalRing_integralClosure :
    HenselianLocalRing (integralClosure (v.adicCompletionIntegers K) L) :=
  .of_finite (R := v.adicCompletionIntegers K)

section

variable [Finite (R ⧸ v.asIdeal)]

instance finite_residueField_integralClosure :
    Finite (ResidueField (integralClosure (v.adicCompletionIntegers K) L)) :=
  IsLocalRing.ResidueField.finite_of_finite
    (Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv)

end

variable [IsDedekindDomain (integralClosure (v.adicCompletionIntegers K) L)]

instance isDiscreteValuationRing_integralClosure :
    IsDiscreteValuationRing (integralClosure (v.adicCompletionIntegers K) L) := by

  have hnf : ¬ IsField (integralClosure (v.adicCompletionIntegers K) L) := by
    intro hf
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
    set z := algebraMap (v.adicCompletionIntegers K)
      (integralClosure (v.adicCompletionIntegers K) L) π with hz
    have hinj : Function.Injective (algebraMap (v.adicCompletionIntegers K) L) := by
      rw [IsScalarTower.algebraMap_eq (v.adicCompletionIntegers K) (v.adicCompletion K) L]
      exact (algebraMap (v.adicCompletion K) L).injective.comp
        (FaithfulSMul.algebraMap_injective _ _)
    have hz0 : z ≠ 0 := by
      intro h
      apply hπ.ne_zero
      apply hinj
      rw [map_zero, IsScalarTower.algebraMap_apply (v.adicCompletionIntegers K)
        (integralClosure (v.adicCompletionIntegers K) L) L, ← hz, h, map_zero]
    have : IsUnit z := by
      obtain ⟨w, hw⟩ := hf.mul_inv_cancel hz0
      exact IsUnit.of_mul_eq_one w hw
    exact hπ.not_isUnit (isUnit_of_map_unit _ π this)
  exact ((IsDiscreteValuationRing.TFAE
    (R := integralClosure (v.adicCompletionIntegers K) L) hnf).out 3 1).mp
    (inferInstance : IsDedekindDomain (integralClosure (v.adicCompletionIntegers K) L))

private lemma exists_intValuation_eq_exp_neg {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] {r : A} (hr : r ≠ 0) :
    ∃ n : ℕ, (IsDiscreteValuationRing.maximalIdeal A).intValuation r = exp (-(n : ℤ)) ∧
      Ideal.span {r} = IsLocalRing.maximalIdeal A ^ n := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hπ
  have hπ1 : (IsDiscreteValuationRing.maximalIdeal A).intValuation π = exp (-1) :=
    (IsDiscreteValuationRing.maximalIdeal A).intValuation_singleton hπ.ne_zero
      hπ.maximalIdeal_eq
  have hu : (IsDiscreteValuationRing.maximalIdeal A).intValuation u = 1 := by
    simp [IsDiscreteValuationRing.maximalIdeal]
  refine ⟨n, ?_, ?_⟩
  · rw [map_mul, map_pow, hu, hπ1, one_mul, ← exp_nsmul]
    simp
  · rw [Ideal.span_singleton_eq_span_singleton.mpr (associated_unit_mul_left _ _ u.isUnit),
      ← Ideal.span_singleton_pow, hπ.maximalIdeal_eq]

private lemma charZero_fractionRing [CharZero K] :
    CharZero (FractionRing (v.adicCompletionIntegers K)) :=
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have : CharZero (v.adicCompletionIntegers K) :=
    (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)).charZero
  charZero_of_injective_algebraMap (IsFractionRing.injective (v.adicCompletionIntegers K) _)

private lemma valued_norm_algebraMap [CharZero K]
    (w : HeightOneSpectrum (integralClosure (v.adicCompletionIntegers K) L))
    {r : integralClosure (v.adicCompletionIntegers K) L} (hr : r ≠ 0) :
    Valued.v (Algebra.norm (v.adicCompletion K)
        (algebraMap (integralClosure (v.adicCompletionIntegers K) L) L r)) =
      w.intValuation r ^ w.asIdeal.inertiaDeg (v.adicCompletionIntegers K) := by
  obtain rfl := w.eq_maximalIdeal
  have := charZero_fractionRing (K := K) v
  have : (IsLocalRing.maximalIdeal (integralClosure (v.adicCompletionIntegers K) L)).LiesOver
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) :=
    ⟨(IsLocalRing.eq_maximalIdeal inferInstance).symm⟩
  obtain ⟨n, hval, hspan⟩ := exists_intValuation_eq_exp_neg hr
  have hrel : Ideal.span {(Algebra.intNorm (v.adicCompletionIntegers K)
      (integralClosure (v.adicCompletionIntegers K) L) r)} =
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^
        ((IsLocalRing.maximalIdeal (integralClosure (v.adicCompletionIntegers K) L)).inertiaDeg
          (v.adicCompletionIntegers K) * n) := by
    rw [← Ideal.relNorm_singleton, hspan, map_pow,
      Ideal.relNorm_eq_pow_of_isMaximal _ (IsLocalRing.maximalIdeal _), ← pow_mul]
  rw [← Algebra.algebraMap_intNorm (A := v.adicCompletionIntegers K) (L := L),
    valued_of_span_singleton_eq_maximalIdeal_pow v hrel, hval, ← exp_nsmul]
  simp [mul_comm]

variable [IsFractionRing (integralClosure (v.adicCompletionIntegers K) L) L]

theorem valued_norm_eq_pow_inertiaDeg [CharZero K]
    (w : HeightOneSpectrum (integralClosure (v.adicCompletionIntegers K) L)) {z : L}
    (hz : z ≠ 0) :
    Valued.v (Algebra.norm (v.adicCompletion K) z) =
      w.valuation L z ^ w.asIdeal.inertiaDeg (v.adicCompletionIntegers K) := by
  obtain ⟨r, s, hs, rfl⟩ :=
    IsFractionRing.div_surjective (A := integralClosure (v.adicCompletionIntegers K) L) z
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsL : algebraMap (integralClosure (v.adicCompletionIntegers K) L) L s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr hs0
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hz
  rw [map_div₀ (w.valuation L), valuation_of_algebraMap, valuation_of_algebraMap, div_pow,
    eq_div_iff (pow_ne_zero _ (w.intValuation_ne_zero s hs0)),
    ← valued_norm_algebraMap v L w hr0, ← valued_norm_algebraMap v L w hs0,
    ← map_mul, ← map_mul, div_mul_cancel₀ _ hsL]

variable [Finite (R ⧸ v.asIdeal)]

theorem card_selmerGroup_integralClosure (hv2 : (2 : R) ∉ v.asIdeal) :
    Nat.card (selmerGroup (R := integralClosure (v.adicCompletionIntegers K) L) (K := L)
      (S := (∅ : Set (HeightOneSpectrum (integralClosure (v.adicCompletionIntegers K) L))))
      (n := 2)) = 2 := by
  have : Fact (0 < 2) := ⟨two_pos⟩
  have hbij : Function.Bijective
      (@IsDedekindDomain.selmerGroup.fromUnitLift
        (integralClosure (v.adicCompletionIntegers K) L) _ _ L _ _ _ 2 _) :=
    ⟨IsDedekindDomain.selmerGroup.fromUnitLift_injective,
      IsDedekindDomain.selmerGroup.fromUnitLift_surjective⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij)]
  exact Nat.card_units_quotient_squares_of_henselian (v.isUnit_two_integralClosure L hv2)

end IsDedekindDomain.HeightOneSpectrum

end
end
