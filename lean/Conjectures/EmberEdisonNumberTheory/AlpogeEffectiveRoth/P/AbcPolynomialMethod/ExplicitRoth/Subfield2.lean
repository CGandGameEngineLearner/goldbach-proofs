import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.PrimeMvPolynomialCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {naturalInProof_37 : ι' → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem supportIdentity_58 (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natDegreeBound p v) := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

omit [Fact p.Prime] in
theorem mulIdentity_840 (c : ℝ) (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p (fun l => c * ω l) a = c * asIdealEqP p ω a := by
  rw [supportIdentity_58, supportIdentity_58, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem depMemSubmoduleDep_12 (ω : ι → ℝ) (x : K) : (C x : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K ω 0 := by
  classical
  refine depIffSupport_2.2 fun b hb => ?_
  rw [mem_support_iff, coeff_C] at hb
  split_ifs at hb with h
  · subst h
    simp [asIdealEqP]
  · exact absurd rfl hb

theorem monomialMemDep_3 (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) (x : K) :
    (monomial a x : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K ω (asIdealEqP p ω a) :=
  depIffSupport_2.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem qMemSubmoduleDep_15 {ω : ι → ℝ} {γ γ' : ℝ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep_2 p dep K ω γ)
    (h : γ' ≤ γ) :
    Q ∈ submoduleDep_3 p dep K ω γ' :=
  depIffSupport_3.2 fun b hb => by rw [depIffSupport_2.1 hQ b hb]; exact h

theorem pMemSubmoduleDep {ω : ι → ℝ} {γ γ' : ℝ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep_2 p dep K ω γ)
    (h : γ ≤ γ') :
    Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun b hb => by rw [depIffSupport_2.1 hQ b hb]; exact h

theorem qMemDep {ω : ι → ℝ} {γ γ' : ℝ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun b hb => (depIffSupport.1 hQ b hb).trans h

theorem qMemSubmoduleDep_17 {ω ω' : ι → ℝ} {γ : ℝ} {Q : idealMvPowerSeries K dep} (hω : ∀ l, ω' l ≤ ω l)
    (hQ : Q ∈ submoduleDep p dep K ω γ) : Q ∈ submoduleDep p dep K ω' γ :=
  depIffSupport.2 fun b hb => (supportIdentitySumLeSumLe hω b).trans (depIffSupport.1 hQ b hb)

theorem prodMemSubmoduleDep_5 {β : Type} (s : Finset β) (f : β → idealMvPowerSeries K dep) (g : β → ℝ) {ω : ι → ℝ}
    (h : ∀ b ∈ s, f b ∈ submoduleDep_2 p dep K ω (g b)) : ∏ b ∈ s, f b ∈ submoduleDep_2 p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact depMemSubmoduleDep_12 ω 1
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact mulMemDep_3 (h b (Finset.mem_insert_self b s))
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem prodMemDep {β : Type} (s : Finset β) (f : β → idealMvPowerSeries K dep) (g : β → ℝ) {ω : ι → ℝ}
    (h : ∀ b ∈ s, f b ∈ submoduleDep p dep K ω (g b)) : ∏ b ∈ s, f b ∈ submoduleDep p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact pMemSubmoduleDep (depMemSubmoduleDep_12 ω 1) le_rfl
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact mulMemDep (h b (Finset.mem_insert_self b s))
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem aevalMemSubmoduleDep_4 (φ : elimInr dep → idealMvPowerSeries K naturalInProof_37) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ submoduleDep_2 p naturalInProof_37 K ω (c v.1.1 * natDegreeBound p v)) (a : ProjectiveVarietiesCondition dep) (x : K) :
    aeval φ (monomial a x) ∈ submoduleDep_2 p naturalInProof_37 K ω (asIdealEqP p c a) := by
  rw [aeval_monomial, supportIdentity_58, Finsupp.prod, algebraMap_eq]
  have h := mulMemDep_3 (depMemSubmoduleDep_12 (p := p) ω x) (prodMemSubmoduleDep_5 a.support (fun v => φ v ^ a v)
    (fun v => (a v : ℝ) * (c v.1.1 * natDegreeBound p v)) fun v _ => powMemDep_2 (hφ v) (a v))
  rwa [zero_add] at h

theorem aevalMemSubmoduleDep (φ : elimInr dep → idealMvPowerSeries K naturalInProof_37) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ submoduleDep p naturalInProof_37 K ω (c v.1.1 * natDegreeBound p v)) (a : ProjectiveVarietiesCondition dep) (x : K) :
    aeval φ (monomial a x) ∈ submoduleDep p naturalInProof_37 K ω (asIdealEqP p c a) := by
  rw [aeval_monomial, supportIdentity_58, Finsupp.prod, algebraMap_eq]
  have h := mulMemDep (pMemSubmoduleDep (depMemSubmoduleDep_12 (p := p) ω x) le_rfl) (prodMemDep a.support
    (fun v => φ v ^ a v) (fun v => (a v : ℝ) * (c v.1.1 * natDegreeBound p v)) fun v _ => powMemDep (hφ v) (a v))
  rwa [zero_add] at h

theorem aevalMemSubmoduleDep_9 (φ : elimInr dep → idealMvPowerSeries K naturalInProof_37) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ submoduleDep_2 p naturalInProof_37 K ω (c v.1.1 * natDegreeBound p v)) {Q : idealMvPowerSeries K dep} {γ : ℝ}
        (hQ : Q ∈ submoduleDep_2 p dep K c γ) :
    aeval φ Q ∈ submoduleDep_2 p naturalInProof_37 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← depIffSupport_2.1 hQ a ha]
  exact aevalMemSubmoduleDep_4 φ c hφ a _

theorem aevalMemSubmoduleDep_3 (φ : elimInr dep → idealMvPowerSeries K naturalInProof_37) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ submoduleDep_2 p naturalInProof_37 K ω (c v.1.1 * natDegreeBound p v)) {Q : idealMvPowerSeries K dep} {γ : ℝ}
        (hQ : Q ∈ submoduleDep_3 p dep K c γ) :
    aeval φ Q ∈ submoduleDep_3 p naturalInProof_37 K ω γ := by
  rw [Q.as_sum, map_sum]
  exact Submodule.sum_mem _ fun a ha =>
    qMemSubmoduleDep_15 (aevalMemSubmoduleDep_4 φ c hφ a _) (depIffSupport_3.1 hQ a ha)

omit [Fact p.Prime] in
theorem renameMemSubmoduleDep_2 {κ : Type} {naturalInProof_82 : κ → ℕ} {φ : κ → ι}
    (h : ∀ k, naturalInProof_82 k = dep (φ k)) {ω : ι → ℝ}
    {c : κ → ℝ} (hω : ∀ k, ω (φ k) = c k) {γ : ℝ} {Q : idealMvPowerSeries K naturalInProof_82} (hQ : Q ∈ submoduleDep_2 p naturalInProof_82 K c γ) :
    rename (SigDepTheory.elimInrDep_2 φ h) Q ∈ submoduleDep_2 p dep K ω γ := by
  classical
  have hc : (fun k => ω (φ k)) = c := funext hω
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show asIdealEqP p ω _ = γ
  rw [SigDepTheory.finsuppIdentity_5, hc]
  exact hQ (mem_support_iff.2 hb)

theorem qEqZero_12 {ω : ι → ℝ} {γ : ℝ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep_2 p dep K ω γ)
    (hNeInProof : ∀ b ∈ Q.support, asIdealEqP p ω b ≠ γ) : Q = 0 := by
  by_contra h0
  obtain ⟨b, hb⟩ := (MvPolynomial.ne_zero_iff).1 h0
  exact hNeInProof b (mem_support_iff.2 hb) (depIffSupport_2.1 hQ b (mem_support_iff.2 hb))

theorem aevalIdentity_277 {σ : Type} (φ₁ φ₂ : σ → idealMvPowerSeries K naturalInProof_37) (a : σ →₀ ℕ) (x : K) :
    aeval (fun v => φ₁ v * φ₂ v) (monomial a x) = aeval φ₁ (monomial a (1 : K)) * aeval φ₂
        (monomial a x) := by
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_one, one_mul]
  ring

end degrees

section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime]

theorem coeffIdentity_307 {R : Type} [CommRing R] {n : ℕ} (z x y : WittVector p R)
    (h : ∀ i < n, x.coeff i = y.coeff i) {j : ℕ} (hj : j < n) : (z - x).coeff j =
        (z - y).coeff j := by
  have ht : WittVector.truncate n x = WittVector.truncate n y := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]
  have h2 : WittVector.truncate n (z - x) = WittVector.truncate n (z - y) := by
    rw [map_sub, map_sub, ht]
  have h3 := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h2
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h3

theorem wittVectorEqAeval_7 {σ R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (x : σ → WittVector p R)
    (G : MvPolynomial σ ℤ) : WittVector.map g (aeval x G) = aeval
        (fun i => WittVector.map g (x i)) G := by
  exact AlgHom.congr_fun (MvPolynomial.comp_aeval (f := x) (WittVector.map g).toIntAlgHom) G

theorem mvPolynomialGt_39 (e : ℕ) :
    (X 0 - X 1 : MvPolynomial (Fin 2) ℤ).IsWeightedHomogeneous (fun _ => e) e := by
  have h0 := isWeightedHomogeneous_X ℤ (fun _ : Fin 2 => e) 0
  have h1 := isWeightedHomogeneous_X ℤ (fun _ : Fin 2 => e) 1
  have h : (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) ∈ weightedHomogeneousSubmodule ℤ
      (fun _ : Fin 2 => e) e :=
    Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h0)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1)
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 h

end surjectiveEqCoeff

abbrev explicitBoundsRothTheorem_4 (n : ℕ) : Option (Fin 3) → ℕ := fun _ => n

def elimInProof_98 (ω : Fin 3 → ℝ) (c : ℝ) : Option (Fin 3) → ℝ := fun o => o.elim c ω

def explicitBoundsRothTheorem_5 (a b : ℝ) : Fin 3 → ℝ := fun l => if l = 2 then b else a

def explicitBoundsRothTheorem_2 (p n : ℕ) (a : ProjectiveVarietiesCondition (explicitBoundsRothTheorem_4 n)) (o : Option (Fin 3)) : ℝ := (mapDomainEqDegree p a o : ℝ) * p / (p :
    ℝ) ^ n

theorem valueNonneg_227 (p n : ℕ) (a : ProjectiveVarietiesCondition (explicitBoundsRothTheorem_4 n)) (o : Option (Fin
    3)) : 0 ≤ explicitBoundsRothTheorem_2 p n a o :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)

theorem elimEqAdd_7 {p : ℕ} [Fact p.Prime] {n : ℕ} (ω : Fin 3 → ℝ) (c : ℝ) (a : ProjectiveVarietiesCondition (explicitBoundsRothTheorem_4
    n)) :
    asIdealEqP p (elimInProof_98 ω c) a = ω 0 * explicitBoundsRothTheorem_2 p n a (some 0) + ω 1 * explicitBoundsRothTheorem_2 p n a (some
            1) + ω 2 * explicitBoundsRothTheorem_2 p n a
            (some 2) +
      c * explicitBoundsRothTheorem_2 p n a none := by
  rw [depIdentity, Fintype.sum_option, Fin.sum_univ_three]
  simp only [elimInProof_98, Option.elim_none, Option.elim_some, explicitBoundsRothTheorem_2]
  ring

theorem aIdentity_82 (a b : ℝ) : explicitBoundsRothTheorem_5 a b 0 = a := if_neg (by decide)
theorem aIdentity_86 (a b : ℝ) : explicitBoundsRothTheorem_5 a b 1 = a := if_neg (by decide)
theorem bIdentity_24 (a b : ℝ) : explicitBoundsRothTheorem_5 a b 2 = b := if_pos rfl

theorem elimNonneg {ω : Fin 3 → ℝ} {c : ℝ} (hω : ∀ l, 0 ≤ ω l) (hc : 0 ≤ c) (o : Option
    (Fin 3)) :
    0 ≤ elimInProof_98 ω c o := by
  cases o
  · exact hc
  · exact hω _

theorem valueNonneg_228 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : Fin
    3) : 0 ≤ explicitBoundsRothTheorem_5 a b l := by
  unfold explicitBoundsRothTheorem_5
  split_ifs
  · exact hb
  · exact ha

section relation
variable (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ)

def subfieldInProof_89 : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) →ₐ[ResidueGeometry.PrimeFieldClosure p] idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (explicitBoundsRothTheorem_4
    n) :=
  rename (SigDepTheory.elimInrDep_2 (dep := explicitBoundsRothTheorem_4 n) (naturalInProof_37 := arithmeticRoth_2 n)
      (fun i => some (Fin.castSucc i)) fun _ => rfl)

def subfieldInProof_116 : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin 2 => n) →ₐ[ResidueGeometry.PrimeFieldClosure p] idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure
    p)
    (explicitBoundsRothTheorem_4 n) :=
  rename (SigDepTheory.elimInrDep_2 (dep := explicitBoundsRothTheorem_4 n) (naturalInProof_37 := fun _ : Fin 2 => n)
    (fun i => if i = 0 then some 2 else none) fun _ => rfl)

def wittVectorSubfield_14 : WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin 2 => n)) :=
  aevalIdentity p (fun _ : Fin 2 => n) (ResidueGeometry.PrimeFieldClosure p) 0 - aevalIdentity p (fun _ : Fin 2 => n) (ResidueGeometry.PrimeFieldClosure p) 1

def wittVectorSubfield_10 : WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (explicitBoundsRothTheorem_4 n)) :=
  aevalIdentity p (explicitBoundsRothTheorem_4 n) (ResidueGeometry.PrimeFieldClosure p) (some 2) - aevalIdentity p (explicitBoundsRothTheorem_4 n) (ResidueGeometry.PrimeFieldClosure p) none

def wittVectorSubfield_15 : WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin 3 => n) :=
  WittVector.map (subfieldInProof_48 p n).toRingHom (wittVectorSubfield_2 p n F)

def subfieldInProof_101 (v : elimInr (explicitBoundsRothTheorem_4 n)) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Unit => n :=
  v.1.1.elim (X ⟨((), v.1.2), v.2⟩) fun _ => 1

def elimInr_36 (v : elimInr (explicitBoundsRothTheorem_4 n)) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin 3 => n :=
  v.1.1.elim 1 fun l => X ⟨(l, v.1.2), v.2⟩

def subfieldInProof_94 (v : elimInr (explicitBoundsRothTheorem_4 n)) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin 3 => n :=
  ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n) (mvPolynomialInProof_33 p n F) (subfieldInProof_101 p n v) * elimInr_36 p n v

def subfieldInProof_104 : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (explicitBoundsRothTheorem_4 n) →ₐ[ResidueGeometry.PrimeFieldClosure p] idealMvPowerSeries
    (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin 3 => n :=
  aeval (subfieldInProof_94 p n F)

def subfieldInProof_110 : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin 2 => n) →ₐ[ResidueGeometry.PrimeFieldClosure p] idealMvPowerSeries
    (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin 3 => n :=
  aeval fun v => if v.1.1 = 0 then X ⟨(2, v.1.2), v.2⟩ else (wittVectorSubfield_15 p n F).coeff v.1.2

theorem subfieldEqMvPolynomial_4 (j : ℕ) (hj : j < n) : subfieldInProof_94 p n F ⟨(none, j), hj⟩ =
    (mvPolynomialInProof_33 p n F ()).coeff j := by
  show ev _ _ _ (X _) * 1 = _
  rw [mul_one]
  exact aeval_X _ _

theorem subfieldIdentity_22 (l : Fin 3) (j : ℕ) (hj : j < n) : subfieldInProof_94 p n F ⟨(some l, j),
    hj⟩ = X
    ⟨(l, j), hj⟩ := by
  show ev _ _ _ 1 * X _ = _
  rw [map_one, one_mul]

theorem castSuccIdentity_11 (v : elimInr (arithmeticRoth_2 n)) :
    subfieldInProof_48 p n (X v) =
        (X ⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin 3 => n) :=
  rename_X _ _

theorem subfieldIdentity_20 (q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) : subfieldInProof_104 p n F
    (subfieldInProof_89 p n q) = subfieldInProof_48 p n q := by
  have h : (subfieldInProof_104 p n F).comp (subfieldInProof_89 p n) = subfieldInProof_48 p n := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, subfieldInProof_89, rename_X, subfieldInProof_104, aeval_X, castSuccIdentity_11]
    exact subfieldIdentity_22 p n F (Fin.castSucc v.1.1) v.1.2 v.2
  exact AlgHom.congr_fun h q

theorem wittVectorEqAevalIdentity_12 (i : Fin 2) :
    WittVector.map (subfieldInProof_48 p n).toRingHom (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) i) =
      aevalIdentity p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (Fin.castSucc i) :=
  SigDepTheory.wittVectorEqAevalIdentity (dep := fun _ : Fin 3 => n) (naturalInProof_37 := arithmeticRoth_2 n) (φ := Fin.castSucc)
      (fun _ => rfl) i

theorem mvPolynomialEqAevalIdentity_7 : mvPolynomialInProof_33 p n F () = aevalIdentity p (fun _ : Fin 3 => n)
    (ResidueGeometry.PrimeFieldClosure p) 2 - wittVectorSubfield_15 p n F := by
  simp only
      [mvPolynomialInProof_33, mvPolynomialInProof_116, wittVectorSubfield_15, wittVectorSubfield_2, wittVectorEqAeval_7, wittVectorEqAevalIdentity_12, map_sub,
      aeval_X, aeval_rename] <;> rfl

theorem subfieldEqCoeff_2 {j : ℕ} (hj : j < n) :
    subfieldInProof_104 p n F ((wittVectorSubfield_10 p n).coeff j) = (wittVectorSubfield_15 p n F).coeff j := by
  have hm : WittVector.map (subfieldInProof_104 p n F).toRingHom (aevalIdentity p (explicitBoundsRothTheorem_4 n) (ResidueGeometry.PrimeFieldClosure p) (some
      2)) =
      aevalIdentity p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X (subfieldInProof_94 p n F) _).trans (subfieldIdentity_22 p n F 2 i hi)
    · exact map_zero _
  have hg : ∀ i < n,
      (WittVector.map (subfieldInProof_104 p n F).toRingHom (aevalIdentity p (explicitBoundsRothTheorem_4 n) (ResidueGeometry.PrimeFieldClosure p)
          none)).coeff i =
      (mvPolynomialInProof_33 p n F ()).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk, dif_pos hi]
    exact (aeval_X (subfieldInProof_94 p n F) _).trans (subfieldEqMvPolynomial_4 p n F i hi)
  calc subfieldInProof_104 p n F ((wittVectorSubfield_10 p n).coeff j)
      = (WittVector.map (subfieldInProof_104 p n F).toRingHom (wittVectorSubfield_10 p n)).coeff j :=
        (WittVector.map_coeff (subfieldInProof_104 p n F).toRingHom (wittVectorSubfield_10 p n) j).symm
    _ = (aevalIdentity p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) 2 -
          WittVector.map (subfieldInProof_104 p n F).toRingHom (aevalIdentity p (explicitBoundsRothTheorem_4 n) (ResidueGeometry.PrimeFieldClosure p) none)).coeff
              j := by
        rw [wittVectorSubfield_10, map_sub, hm]
    _ = (aevalIdentity p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) 2 - mvPolynomialInProof_33 p n F ()).coeff j :=
        coeffIdentity_307 _ _ _ hg hj
    _ = (wittVectorSubfield_15 p n F).coeff j := by rw [mvPolynomialEqAevalIdentity_7, sub_sub_cancel]

variable {p n F}

theorem mvPolynomialMemSubmoduleDep_4 (hW : PrimeMvPolynomialCondition_17) {d : ℕ} (hF : F.IsHomogeneous d) {j : ℕ} (hj : j < n) :
    (mvPolynomialInProof_33 p n F ()).coeff j ∈
      submoduleDep_2 p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (explicitBoundsRothTheorem_5 1 d)
              ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hD := hW p (Fin 2) (fun _ => d) n d j (X 0 - X 1) (mvPolynomialGt_39 d) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have h0 : WittVector.map (subfieldInProof_110 p n F).toRingHom (aevalIdentity p (fun _ : Fin 2 => n) (ResidueGeometry.PrimeFieldClosure p)
      0) =
      aevalIdentity p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X _ _).trans (if_pos rfl)
    · exact map_zero _
  have h1 : ∀ i < n,
      (WittVector.map (subfieldInProof_110 p n F).toRingHom
      (aevalIdentity p (fun _ : Fin 2 => n) (ResidueGeometry.PrimeFieldClosure p) 1)).coeff i =
      (wittVectorSubfield_15 p n F).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk, dif_pos hi]
    exact (aeval_X _ _).trans (if_neg (by simp))
  have hr : (mvPolynomialInProof_33 p n F ()).coeff j = subfieldInProof_110 p n F
      ((aevalIdentity p (fun _ : Fin 2 => n) (ResidueGeometry.PrimeFieldClosure p) 0 -
      aevalIdentity p (fun _ : Fin 2 => n) (ResidueGeometry.PrimeFieldClosure p) 1).coeff j) := by
    calc (mvPolynomialInProof_33 p n F ()).coeff j
        = (aevalIdentity p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) 2 - wittVectorSubfield_15 p n F).coeff j :=
            by rw [mvPolynomialEqAevalIdentity_7]
      _ = (aevalIdentity p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) 2 -
            WittVector.map (subfieldInProof_110 p n F).toRingHom
                (aevalIdentity p (fun _ : Fin 2 => n) (ResidueGeometry.PrimeFieldClosure p) 1)).coeff j :=
          (coeffIdentity_307 _ _ _ h1 hj).symm
      _ = (WittVector.map (subfieldInProof_110 p n F).toRingHom (aevalIdentity p (fun _ : Fin 2 => n) (ResidueGeometry.PrimeFieldClosure p) 0 -
            aevalIdentity p (fun _ : Fin 2 => n) (ResidueGeometry.PrimeFieldClosure p) 1)).coeff j := by rw [map_sub, h0]
      _ = _ := WittVector.map_coeff _ _ _
  rw [hr, subfieldInProof_110]
  refine aevalMemSubmoduleDep_9 _ (fun _ => (d : ℝ)) ?_ hD
  rintro ⟨⟨l, i⟩, hi⟩
  by_cases hl : l = 0
  · subst hl
    have h := SigDepTheory.depMemSubmoduleDep_2 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (dep := fun _ : Fin 3 => n)
        (ω := explicitBoundsRothTheorem_5 1 d)
      ⟨(2, i), hi⟩ 1
    rw [pow_one, Nat.cast_one, one_mul, bIdentity_24] at h
    show (if (0 : Fin 2) = 0 then _ else _) ∈ _
    rw [if_pos rfl]
    exact h
  · have hf := hW p (Fin 2) 1 n d i F hF hi
    have hw : ∀ k : Fin 2, explicitBoundsRothTheorem_5 1 d (Fin.castSucc k) = (((1 : Fin 2 → ℕ) k : ℕ) : ℝ) := by
      intro k
      fin_cases k <;> simp [explicitBoundsRothTheorem_5, Fin.ext_iff]
    have he := renameMemSubmoduleDep_2 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (dep := fun _ : Fin 3 => n)
        (naturalInProof_82 := arithmeticRoth_2 n)
      (φ := Fin.castSucc) (ω := explicitBoundsRothTheorem_5 1 d) (fun _ => rfl) hw hf
    rw [mul_div_assoc] at he
    show (if l = 0 then _ else _) ∈ _
    rw [if_neg hl, wittVectorSubfield_15, WittVector.map_coeff]
    exact he

theorem coeffMemSubmoduleDep_14 (hW : PrimeMvPolynomialCondition_17) (e : ℕ) {w : Option (Fin 3) → ℝ} (hm : w (some 2) = e)
    (hg : w none = e) {j : ℕ} (hj : j < n) :
    (wittVectorSubfield_10 p n).coeff j ∈ submoduleDep_2 p (explicitBoundsRothTheorem_4 n) (ResidueGeometry.PrimeFieldClosure p) w
        ((e : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hD := hW p (Fin 2) (fun _ => e) n e j (X 0 - X 1) (mvPolynomialGt_39 e) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have hw : ∀ k : Fin 2, w (if k = 0 then some 2 else none) = (e : ℝ) := by
    intro k
    by_cases hk : k = 0
    · rw [if_pos hk, hm]
    · rw [if_neg hk, hg]
  have hmapImpl : WittVector.map (subfieldInProof_116 p n).toRingHom (wittVectorSubfield_14 p n) = wittVectorSubfield_10 p n := by
    rw [wittVectorSubfield_14, map_sub, subfieldInProof_116, SigDepTheory.wittVectorEqAevalIdentity,
        SigDepTheory.wittVectorEqAevalIdentity] <;> rfl
  rw [← hmapImpl, WittVector.map_coeff]
  exact renameMemSubmoduleDep_2 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (dep := explicitBoundsRothTheorem_4 n) (naturalInProof_82 := fun _ : Fin 2 =>
      n)
    (φ := fun i : Fin 2 => if i = 0 then some 2 else none) (ω := w) (c := fun _ => (e : ℝ))
        (fun _ => rfl) hw hD

end relation

end ExplicitBounds.RothTheorem

end
