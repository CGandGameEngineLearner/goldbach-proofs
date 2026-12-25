import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.SubmoduleSpan
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.GrpOverMemSubmoduleDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AllDegreesAbcConstants.SigDiff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.Submodule

section

noncomputable section

namespace ExplicitBounds.DepRelTheory

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ExplicitBounds.DepFactTheory
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open ArithmeticProofFramework.PrimePowerModules (sig)
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex mulMemBall)

private theorem aevalEqEval_3 {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A)
    (f : MvPolynomial ι ℤ) : φ (aeval u f) = aeval (fun i => φ (u i)) f :=
  comp_aeval_apply u φ.toIntAlgHom f

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem aevalIdentity_802 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ}
    (z : Pt p ι S) (f : κ → MvPolynomial ι ℤ) (Q : idealMvPowerSeries K fun _ : κ => n) :
    ev K (fun _ : ι => n) z
        (ev K (fun _ : κ => n) (fun k => aeval (aevalIdentity p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [subfieldIdentity]
  refine DFunLike.congr_fun (evalIdentity_5 fun k => ?_) Q
  rw [Pt.map, aevalEqEval_3, aevalEqEval_3, aevalEqEval_3]
  congr 2
  funext i
  exact wittVectorIdentity_2 (K := K) (dep := fun _ : ι => n) z i

private theorem aLeH {ι : Type} {dep : ι → ℕ} {A : idealMvPowerSeries K dep} {v : elimInr dep} {M : ℕ}
    (h : X v ^ M ∣ A) {a : ProjectiveVarietiesCondition dep} (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := supportEqAdd ha
  rw [X_pow_eq_monomial] at hb
  simp [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem finsuppMemSupport_4 {ι : Type} {dep : ι → ℕ} {Q : idealMvPowerSeries K dep}
    (v : elimInr dep) (k : ℕ) {a : ProjectiveVarietiesCondition dep} (ha : a ∈ Q.support) :
    Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rwa [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul, ← mem_support_iff]

private theorem coeffDvdSig_2 {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3}
    {g : ℝ} (z : Pt p (Fin 3) S) {Q : idealMvPowerSeries K (depInProof 2 (m + 1))}
    (hQ : ev K _ (sigInProof p K m v e) Q ∈ submoduleInProof_101 p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (depInProof 2 (m + 1)) (fun k => sig v e z (SigDepTheory.differentiableOnIdentity k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (succPos m) ^ M ∣ ev K _ (sigInProof p K m v e) Q := SigDepTheory.powDvdA_2 fun a ha => by
    have h2 : g ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SigDepTheory.differentiableOnIdentity k)) =
        sig v e y (SigDepTheory.differentiableOnIdentity k) := fun y k => by
    simpa using SigDepTheory.sigIdentity v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] _).toRingHom X k
  have h3 : sigInProof p K m v e = fun k => aeval (aevalIdentity p (depInProof 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SigDepTheory.differentiableOnIdentity k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  have h2 := map_dvd (ev K (depInProof 3 (m + 1)) z) h1
  rw [map_pow, depEqCoeff, h3, aevalIdentity_802] at h2
  simp only [key] at h2
  exact h2

variable {r m : ℕ}

omit [Fact p.Prime] in
private theorem aevalIdentityEqBottom (y : Arithmetic.modularFormCard.LtImpl r) :
    (aevalIdentity p (arithmeticInProof_62 r m) K y).coeff 0 = X (elimInrArithmetic y) := by
  simp [aevalIdentity, WittVector.coeff_mk, elimInrArithmetic]

omit [Fact p.Prime] in
private theorem powIdentity_243 (y : Arithmetic.modularFormCard.LtImpl r) :
    arithmeticInProof_86 p K r m y = X (elimInrArithmetic y) ^ p ^ m := by
  rw [arithmeticInProof_86, grpOver, aeval_X, aevalIdentityEqBottom]
  rfl

private theorem isoLinIdentity_3 {y : Arithmetic.modularFormCard.LtImpl r} (h0 : y ≠ Arithmetic.modularFormCard.LtImpl.aevalEqCoeff) (h1
    : y ≠ Arithmetic.modularFormCard.LtImpl.b0Impl) :
    isoLin p K r m (X (elimInrArithmetic y)) = X (elimInrArithmetic y) := by
  rw [isoLin, depEqCoeff]
  change (if y = Arithmetic.modularFormCard.LtImpl.aevalEqCoeff then _ else if y = Arithmetic.modularFormCard.LtImpl.b0Impl then _ else aevalIdentity p
      (arithmeticInProof_62 r m) K y).coeff 0 =
    _
  simp only [h0, h1, ↓reduceIte, aevalIdentityEqBottom]

variable (p K r m) in
private def aevalIdentityArithmetic : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_62 r m)) :=
  ![aevalIdentity p (arithmeticInProof_62 r m) K Arithmetic.modularFormCard.LtImpl.coeffGt ^ r * aeval (aevalIdentity p (arithmeticInProof_62 r m) K)
      (mvPolynomialArithmetic_2 r),
    aevalIdentity p (arithmeticInProof_62 r m) K Arithmetic.modularFormCard.LtImpl.equivPerm_2 ^ r * aeval (aevalIdentity p (arithmeticInProof_62 r m) K) (mvPolynomialArithmetic_3
            r)]

private theorem isoLinEqAdd (P : idealMvPowerSeries K (depInProof 2 (m + 1))) :
    isoLin p K r m (ev K (depInProof 2 (m + 1)) (arithmeticInProof_112 p K r m) P) =
      ev K (depInProof 2 (m + 1)) (aevalIdentityArithmetic p K r m + arithmeticInProof_112 p K r m) P := by
  have h1 : arithmeticInProof_112 p K r m = fun k => aeval (aevalIdentity p (arithmeticInProof_62 r m) K)
      ((![X Arithmetic.modularFormCard.LtImpl.coeffGt ^ r * X Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, X Arithmetic.modularFormCard.LtImpl.equivPerm_2 ^ r * X
          Arithmetic.modularFormCard.LtImpl.b0Impl] : Fin 2 → MvPolynomial (Arithmetic.modularFormCard.LtImpl r) ℤ) k) := by
    funext k
    fin_cases k <;> simp [arithmeticInProof_112]
  conv_lhs => rw [h1, isoLin, aevalIdentity_802]
  congr 2
  funext k
  fin_cases k <;> simp [aevalIdentityArithmetic, arithmeticInProof_112] <;> ring

private theorem depSubfield_7 (k : Fin 2) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_10 (arithmeticInProof_62 r m) K (m + 1) {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl} (0 :
        Pt p (Arithmetic.modularFormCard.LtImpl r) K)) (-1) m
      (arithmeticInProof_112 p K r m k) := by
  have h : ∀ y : Arithmetic.modularFormCard.LtImpl r, WittVectorDegrees.AnalyticAtCondition (depInProof_10 (arithmeticInProof_62 r m) K (m + 1) {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff,
      Arithmetic.modularFormCard.LtImpl.b0Impl}
      (0 : Pt p (Arithmetic.modularFormCard.LtImpl r) K)) (if y ∈ ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl} : Finset
          (Arithmetic.modularFormCard.LtImpl r)) then -1 else 0) m
      (aevalIdentity p (arithmeticInProof_62 r m) K y) := fun y => by
    simpa [Pt.map] using depMembership_9 (dep := arithmeticInProof_62 r m) (K := K) (n := m + 1)
      {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl} (0 : Pt p (Arithmetic.modularFormCard.LtImpl r) K) y (Nat.lt_succ_self
          m)
  fin_cases k
  · exact (((h Arithmetic.modularFormCard.LtImpl.coeffGt).pow r).mul (h Arithmetic.modularFormCard.LtImpl.aevalEqCoeff)).of_eqImpl (by simp)
  · exact (((h Arithmetic.modularFormCard.LtImpl.equivPerm_2).pow r).mul (h Arithmetic.modularFormCard.LtImpl.b0Impl)).of_eqImpl (by simp)

private theorem aevalIdentityIdentity_122 (v : Fin 3) (j : Fin (r ^ 2 + 1)) :
    ∃ z : Pt p (Fin 3) (idealMvPowerSeries K (arithmeticInProof_62 r m)), z 1 = aevalIdentity p (arithmeticInProof_62 r m) K
        (Arithmetic.modularFormCard.LtImpl.u v j) ∧
      aevalIdentityArithmetic p K r m = fun k => sig v (ex r j) z (SigDepTheory.differentiableOnIdentity k) := by
  set w := aevalIdentity p (arithmeticInProof_62 r m) K
  obtain ⟨c, hc⟩ : ∃ c, aeval w (Arithmetic.modularFormCard.finrankEqSubmodule r v) = w (Arithmetic.modularFormCard.LtImpl.u v j) ^ ex r j * c := by
    rw [Arithmetic.modularFormCard.finrankEqSubmodule, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_pow, aeval_X]
    exact ⟨_, rfl⟩
  have singleIdentity : aeval w (mvPolynomialArithmetic_2 r) = aeval w (Arithmetic.modularFormCard.finrankEqSubmodule r 0) *
      (aeval w (Arithmetic.modularFormCard.finrankEqSubmodule r 2) * w (Arithmetic.modularFormCard.LtImpl.q 1) + w Arithmetic.modularFormCard.LtImpl.equivPerm_2 ^ r * aeval w
          (Arithmetic.modularFormCard.finrankEqSubmodule r 1) * w (Arithmetic.modularFormCard.LtImpl.q 2)) := by
    simp [mvPolynomialArithmetic_2]
  have evalIdentity : aeval w (mvPolynomialArithmetic_3 r) = aeval w (Arithmetic.modularFormCard.finrankEqSubmodule r 1) *
      (aeval w (Arithmetic.modularFormCard.finrankEqSubmodule r 2) * w (Arithmetic.modularFormCard.LtImpl.q 0) - w Arithmetic.modularFormCard.LtImpl.coeffGt ^ r * aeval w
          (Arithmetic.modularFormCard.finrankEqSubmodule r 0) * w (Arithmetic.modularFormCard.LtImpl.q 2)) := by
    simp [mvPolynomialArithmetic_3]
  have sig_eq : ∀ (e : ℕ) (x y z : WittVector p (idealMvPowerSeries K (arithmeticInProof_62 r m))),
      (fun k => sig 0 e ![x, y, z] (SigDepTheory.differentiableOnIdentity k)) = ![y ^ e * z, x] ∧
      (fun k => sig 1 e ![x, y, z] (SigDepTheory.differentiableOnIdentity k)) = ![x, y ^ e * z] ∧
      (fun k => sig 2 e ![x, y, z] (SigDepTheory.differentiableOnIdentity k)) = ![y ^ e * z - x, x] := fun _ _ _ _ =>
    ⟨by funext k; fin_cases k <;> rfl, by funext k; fin_cases k <;> rfl,
      by funext k; fin_cases k <;> rfl⟩
  obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  · refine ⟨![w Arithmetic.modularFormCard.LtImpl.equivPerm_2 ^ r * aeval w (mvPolynomialArithmetic_3 r), w (Arithmetic.modularFormCard.LtImpl.u 0 j), c * w
      Arithmetic.modularFormCard.LtImpl.coeffGt ^ r *
      (aeval w (Arithmetic.modularFormCard.finrankEqSubmodule r 2) * w (Arithmetic.modularFormCard.LtImpl.q 1) + w Arithmetic.modularFormCard.LtImpl.equivPerm_2 ^ r * aeval w
          (Arithmetic.modularFormCard.finrankEqSubmodule r 1) * w (Arithmetic.modularFormCard.LtImpl.q 2))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).1, aevalIdentityArithmetic, singleIdentity, hc]
    refine congrArg₂ Matrix.vecCons ?_ rfl
    ring
  · refine ⟨![w Arithmetic.modularFormCard.LtImpl.coeffGt ^ r * aeval w (mvPolynomialArithmetic_2 r), w (Arithmetic.modularFormCard.LtImpl.u 1 j), c *
      w Arithmetic.modularFormCard.LtImpl.equivPerm_2 ^ r *
      (aeval w (Arithmetic.modularFormCard.finrankEqSubmodule r 2) * w (Arithmetic.modularFormCard.LtImpl.q 0) - w Arithmetic.modularFormCard.LtImpl.coeffGt ^ r * aeval w
          (Arithmetic.modularFormCard.finrankEqSubmodule r 0) * w (Arithmetic.modularFormCard.LtImpl.q 2))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).2.1, aevalIdentityArithmetic, evalIdentity, hc]
    refine congrArg₂ Matrix.vecCons rfl (congrArg₂ Matrix.vecCons ?_ rfl)
    ring
  · refine ⟨![w Arithmetic.modularFormCard.LtImpl.equivPerm_2 ^ r * aeval w (mvPolynomialArithmetic_3 r), w (Arithmetic.modularFormCard.LtImpl.u 2 j), c *
      (w Arithmetic.modularFormCard.LtImpl.coeffGt ^ r * aeval w (Arithmetic.modularFormCard.finrankEqSubmodule r 0) * w (Arithmetic.modularFormCard.LtImpl.q 1) + w
          Arithmetic.modularFormCard.LtImpl.equivPerm_2 ^ r * aeval w (Arithmetic.modularFormCard.finrankEqSubmodule r 1) *
        w (Arithmetic.modularFormCard.LtImpl.q 0))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).2.2, aevalIdentityArithmetic, singleIdentity, evalIdentity, hc]
    refine congrArg₂ Matrix.vecCons ?_ rfl
    ring

private theorem mulLtJ {T e l s m x : ℝ} (hT : T = 8 * (m + 1) ^ 2) (he : 2 ≤ e) (hs : 0 ≤ s)
    (hm : 0 ≤ m) (hx : x ≤ 1) :
    (e - 1) * (T * (l - (2 * s + 1))) ≤ T * ((e - 1) * l - s * e) - (e + m + 1) * x := by
  have h1 : (e + m + 1) * x ≤ e + m + 1 := mul_le_of_le_one_right (by linarith) hx
  have h2 : 8 * m + 8 ≤ T := by nlinarith
  have h3 : (8 * m + 8) * (e - 1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : 0 ≤ T * (s * (e - 2)) := mul_nonneg (by linarith) (mul_nonneg hs (by linarith))
  have h5 : 0 ≤ m * (e - 2) := mul_nonneg hm (by linarith)
  nlinarith

private theorem ArithmeticSubmoduleCondition.impArithmetic {s l : ℕ} {y : Arithmetic.modularFormCard.LtImpl r}
    (h0 : y ∉ ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl} : Finset (Arithmetic.modularFormCard.LtImpl r))) (h1 : ∀ v j,
        y ≠ Arithmetic.modularFormCard.LtImpl.u v j) {N : ℕ}
    {a : ProjectiveVarietiesCondition (arithmeticInProof_62 r m)}
    (h : ArithmeticSubmoduleCondition p r s l m (Finsupp.single (elimInrArithmetic y) N + a)) :
    ArithmeticSubmoduleCondition p r s l m a := by
  refine h.imp (fun h => ?_) fun h v j hj => ?_
  · have e : asIdealEqP p (valuationLtOne_2 ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl} : Finset (Arithmetic.modularFormCard.LtImpl r)))
        (Finsupp.single (elimInrArithmetic (m := m) y) N) = 0 := by
      rw [asIdealEqP, Finsupp.weight_single]
      change N • (valuationLtOne_2 _ y * _) = 0
      simp [valuationLtOne_2, h0]
    rwa [mLeAdd, e, zero_add] at h
  · have ne : elimInrArithmetic (m := m) (Arithmetic.modularFormCard.LtImpl.u v j) ≠ elimInrArithmetic y :=
      fun e => h1 v j (congrArg (fun x => x.1.1) e).symm
    simpa [Finsupp.single_eq_of_ne ne] using h v j hj

theorem subfieldArithmetic (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (P : idealMvPowerSeries (PrimeFieldClosure p) (depInProof 2 (m + 1))) (Pt : idealMvPowerSeries (PrimeFieldClosure p) (arithmeticInProof_62 r m)) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hP : P ∈ submoduleInProof_14 p (PrimeFieldClosure p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ)
        : ℝ) s)
    (hE : ev (p := p) (PrimeFieldClosure p) (depInProof 2 (m + 1)) (arithmeticInProof_112 p (PrimeFieldClosure p) r m) P =
      (arithmeticInProof_86 p _ r m Arithmetic.modularFormCard.LtImpl.coeffGt * arithmeticInProof_86 p _ r m Arithmetic.modularFormCard.LtImpl.equivPerm_2) ^ arithmeticSubmodule
          r s l m * Pt) :
    ∀ a ∈ (isoLin p (PrimeFieldClosure p) r m Pt).support, ArithmeticSubmoduleCondition p r s l m a := by
  classical
  intro a ha
  have h1 := congrArg (isoLin p (PrimeFieldClosure p) r m) hE
  rw [isoLinEqAdd, aevalIdentity_10 _ _ P subset_rfl, powIdentity_243, powIdentity_243, map_mul,
    map_pow, map_mul, map_pow, map_pow, isoLinIdentity_3 (by simp) (by simp),
    isoLinIdentity_3 (by simp) (by simp), mul_pow, ← pow_mul, ← pow_mul,
    mul_assoc] at h1
  have h2 := finsuppMemSupport_4 (elimInrArithmetic Arithmetic.modularFormCard.LtImpl.coeffGt)
    (p ^ m * arithmeticSubmodule r s l m)
    (finsuppMemSupport_4 (elimInrArithmetic Arithmetic.modularFormCard.LtImpl.equivPerm_2) (p ^ m * arithmeticSubmodule r s
        l m) ha)
  rw [← h1] at h2
  refine .impArithmetic (y := Arithmetic.modularFormCard.LtImpl.equivPerm_2) (N := p ^ m * arithmeticSubmodule r s l m)
      (by simp) (by simp)
    (.impArithmetic (y := Arithmetic.modularFormCard.LtImpl.coeffGt) (N := p ^ m * arithmeticSubmodule r s l m)
        (by simp) (by simp) ?_)
  generalize Finsupp.single _ _ + (Finsupp.single _ _ + a) = a' at h2 ⊢
  obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.1 (support_sum h2)
  by_cases hd : 1 ≤ asIdealEqP p 1 I
  · left
    obtain ⟨b, -, c, hc, rfl⟩ := supportEqAdd hI
    have h3 := SigDepTheory.depMemSubmoduleDep_5 (dep := arithmeticInProof_62 r m) (fun _ => le_rfl)
      (depSubfield_7 (p := p) (K := PrimeFieldClosure p) (r := r) (m := m)) I
    rw [depEqAlgHom, AlgHom.id_apply] at h3
    have h4 := depIffSupport_3.1 h3 c hc
    have h5 := degreeNonneg (p := p) (SigDepTheory.valueNonneg_21 ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff,
        Arithmetic.modularFormCard.LtImpl.b0Impl} : Finset (Arithmetic.modularFormCard.LtImpl r))) b
    rw [mLeAdd]
    linarith
  · right
    intro v j hj
    obtain ⟨z, hz, hb⟩ := aevalIdentityIdentity_122 (p := p) (K := PrimeFieldClosure p) (m := m) v j
    have h3 := submoduleIffSig.1 ((pMemSubmodule.1 hP).2 v (ex r j) (by omega) (mulMemBall (by omega) j).2) I
    have h4 := coeffDvdSig_2
      (M := (ex r j - 1) * (Arithmetic.modularFormCard.submoduleInProof_26 m * (l - (2 * s + 1))) * p ^ m) z h3 (by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_sub hl]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := mulLtJ (T := Arithmetic.modularFormCard.submoduleInProof_26 m) (e := ex r j) (l := l) (s := s) (m := m) (x :=
          asIdealEqP p 1 I)
        (by rw [Arithmetic.modularFormCard.submoduleInProof_26]; push_cast; ring) (by exact_mod_cast hj) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (not_le.1 hd).le
      rw [Arithmetic.modularFormCard.submoduleInProof_26] at this ⊢
      push_cast at this ⊢
      linarith)
    rw [hz, aevalIdentityEqBottom, ← hb] at h4
    exact aLeH (h4.mul_right _) hI

end ExplicitBounds.DepRelTheory
