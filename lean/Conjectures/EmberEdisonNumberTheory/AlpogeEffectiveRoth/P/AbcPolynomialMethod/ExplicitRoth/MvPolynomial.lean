import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.ExplicitBoundsRothTheoremCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction

noncomputable section
namespace ExplicitBounds.RothTheorem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section idealDep_2
variable {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
  {f : WittVector p (idealMvPowerSeries K dep)}

omit [Fact p.Prime] in
theorem finsuppEqDep (v : elimInr dep) :
    asIdealEqP p 1 (Finsupp.single v 1) = (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 := by
  rw [asIdealEqP, Finsupp.weight_single, one_smul, Pi.one_apply, one_mul, natDegreeBound]

theorem depMemIdealDep_2 {t : ℝ} (ht : t ≤ 0) : (1 : idealMvPowerSeries K dep) ∈ idealDep_2 p K dep n f t := by
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨1, ?_, by simp⟩)
  rw [depIffSupport_3]
  intro a ha
  have h0 : a = 0 := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.1 ha) (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm h)])
  subst h0
  simpa [asIdealEqP] using ht

theorem qMemIdealDep_2 {t : ℝ} (ht : t ≤ 0) (Q : idealMvPowerSeries K dep) : Q ∈ idealDep_2 p K dep n f t := by
  simpa using (idealDep_2 p K dep n f t).mul_mem_left Q (depMemIdealDep_2 ht)

theorem depBound_17 {s t : ℝ} (h : s ≤ t) : idealDep_2 p K dep n f t ≤ idealDep_2 p K dep n f s := by
  unfold idealDep_2
  refine Ideal.span_mono (SetLike.coe_subset_coe.2 (Submodule.map_mono fun Q hQ => ?_))
  rw [depIffSupport_3] at hQ ⊢
  exact fun a ha => h.trans (hQ a ha)

theorem idealDepBound_3 (s t : ℝ) :
    idealDep_2 p K dep n f s * idealDep_2 p K dep n f t ≤ idealDep_2 p K dep n f (s + t) := by
  unfold idealDep_2
  rw [Ideal.span_mul_span']
  refine Ideal.span_mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨A * B, mulMemDep_4 hA hB, by simp⟩

theorem coeffMemIdealDep {j : ℕ} (hj : j < n) :
    f.coeff j ∈ idealDep_2 p K dep n f ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  refine Ideal.subset_span (Submodule.mem_map.2
    ⟨(X (⟨((), j), hj⟩ : elimInr (fun _ : Unit => n)) : idealMvPowerSeries K (fun _ : Unit => n)), ?_,
    by rw [AlgHom.toLinearMap_apply]; exact depEqCoeff _ _⟩)
  rw [depIffSupport_3]
  intro a ha
  erw [support_X, Finset.mem_singleton] at ha
  subst ha
  exact (finsuppEqDep (p := p) (dep := fun _ : Unit => n)
      (⟨((), j), hj⟩ : elimInr (fun _ : Unit => n))).ge

variable (p K dep n f) in
def addSubgroupDep_2 (t : ℝ) : AddSubgroup (idealMvPowerSeries (idealMvPowerSeries K dep) dep) where
  carrier := {G | ∀ J : ProjectiveVarietiesCondition dep, G.coeff J ∈ idealDep_2 p K dep n f (t - asIdealEqP p 1 J)}
  zero_mem' := by
    intro J
    rw [show (0 : idealMvPowerSeries (idealMvPowerSeries K dep) dep).coeff J = 0 from map_zero (lcoeff (idealMvPowerSeries K dep) J)]
    exact zero_mem _
  add_mem' := by
    intro G H hG hH J
    rw [show (G + H).coeff J = G.coeff J + H.coeff J from map_add (lcoeff (idealMvPowerSeries K dep) J) G H]
    exact add_mem (hG J) (hH J)
  neg_mem' := by
    intro G hG J
    rw [show (-G).coeff J = -G.coeff J from map_neg (lcoeff (idealMvPowerSeries K dep) J) G]
    exact neg_mem (hG J)

theorem depIff_8 {t : ℝ} {G : idealMvPowerSeries (idealMvPowerSeries K dep) dep} :
    G ∈ addSubgroupDep_2 p K dep n f t ↔ ∀ J : ProjectiveVarietiesCondition dep, G.coeff J ∈ idealDep_2 p K dep n f (t - asIdealEqP p 1 J) :=
        Iff.rfl

theorem gMemDep {t : ℝ} (ht : t ≤ 0)
    (G : idealMvPowerSeries (idealMvPowerSeries K dep) dep) : G ∈ addSubgroupDep_2 p K dep n f t :=
  depIff_8.2 fun J => qMemIdealDep_2
    (by linarith [degreeNonneg (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) J]) _

theorem depBound_22 {s t : ℝ} (h : s ≤ t) : addSubgroupDep_2 p K dep n f t ≤ addSubgroupDep_2 p K dep n f s :=
  fun _ hG => depIff_8.2 fun J => depBound_17 (by linarith) (depIff_8.1 hG J)

theorem mulMemDep_14 {s t : ℝ} {G H : idealMvPowerSeries (idealMvPowerSeries K dep) dep} (hG : G ∈ addSubgroupDep_2 p K dep n f s)
    (hH : H ∈ addSubgroupDep_2 p K dep n f t) : G * H ∈ addSubgroupDep_2 p K dep n f (s + t) := by
  classical
  rw [depIff_8]
  intro J
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hJImpl : x.1 + x.2 = J := by simpa using hx
  have hd : s + t - asIdealEqP p 1 J = (s - asIdealEqP p 1 x.1) + (t - asIdealEqP p 1 x.2) := by
    rw [← hJImpl, mLeAdd]
    ring
  rw [hd]
  exact idealDepBound_3 _ _ (Ideal.mul_mem_mul (depIff_8.1 hG x.1) (depIff_8.1 hH x.2))

theorem powMemDep_9 {t : ℝ} {G : idealMvPowerSeries (idealMvPowerSeries K dep) dep} (hG : G ∈ addSubgroupDep_2 p K dep n f t) (k : ℕ) :
    G ^ k ∈ addSubgroupDep_2 p K dep n f (k * t) := by
  induction k with
  | zero => exact gMemDep (by simp) _
  | succ k ih =>
    rw [pow_succ]
    have h := mulMemDep_14 ih hG
    rwa [show ((k + 1 : ℕ) : ℝ) * t = k * t + t by push_cast; ring]

theorem prodMemDep_4 {σ : Type} (s : Finset σ) (g : σ → idealMvPowerSeries (idealMvPowerSeries K dep) dep) (t : σ → ℝ)
    (h : ∀ i ∈ s, g i ∈ addSubgroupDep_2 p K dep n f (t i)) :
    ∏ i ∈ s, g i ∈ addSubgroupDep_2 p K dep n f (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact gMemDep (by simp) _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulMemDep_14 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end idealDep_2

section linear
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {α β : WittVector p (ResidueGeometry.PrimeFieldClosure p)}

variable (p n α β) in
def mvPolynomialInProof_29 : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n)) where
  F x := addSubgroupDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n α β) (-(x : ℝ) * p / (p : ℝ) ^ n)
  one := gMemDep (by simp) _
  mul := by
    intro x y a b ha hb
    have h := mulMemDep_14 ha hb
    have e : -((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n = -(x : ℝ) * p / (p : ℝ) ^ n + -(y : ℝ) * p /
        (p : ℝ) ^ n := by
      push_cast
      ring
    change a * b ∈ addSubgroupDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n α β)
        (-((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n)
    rw [e]
    exact h

theorem mvPolynomialEqSubfield (j : ℕ) : (mvPolynomialInProof_29 p n α β).F (-1 * (p : ℤ) ^ j) =
    addSubgroupDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n α β) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  change addSubgroupDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n α β)
      (-((-1 * (p : ℤ) ^ j : ℤ) : ℝ) * p / (p : ℝ) ^ n) = _
  congr 1
  push_cast
  ring

theorem mvPolynomialInProof_526 (m : ℕ) (a : WittVector p (idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n))) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 p n α β) 0 m a :=
  fun _ _ => gMemDep (by simp) _

theorem mvPolynomialAevalIdentity_3 (m : ℕ) (l : Fin 2) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 p n α β) (-1) m (aevalIdentity p (arithmeticRoth_2 n) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) l) := by
  intro j _
  rw [mvPolynomialEqSubfield]
  by_cases hj : j < n
  · have hc : (aevalIdentity p (arithmeticRoth_2 n) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) l).coeff j =
        (X (⟨(l, j), hj⟩ : elimInr (arithmeticRoth_2 n)) : idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n)) := by
      simp [aevalIdentity, arithmeticRoth_2, hj]
    rw [hc, depIff_8]
    intro J
    erw [coeff_X']
    split_ifs with hJImpl
    · subst hJImpl
      exact depMemIdealDep_2 (sub_nonpos.2
        (finsuppEqDep (p := p) (dep := arithmeticRoth_2 n) (⟨(l, j), hj⟩ : elimInr (arithmeticRoth_2 n))).ge)
    · exact zero_mem _
  · have hc : (aevalIdentity p (arithmeticRoth_2 n) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) l).coeff j = 0 := by
      simp [aevalIdentity, arithmeticRoth_2, hj]
    rw [hc]
    exact zero_mem _

theorem mvPolynomialWittVector_13 {m : ℕ} (hm : m < n) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 p n α β) (-1) m
      (WittVector.map (C : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) →+* idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n))
        (wittVectorSubfield p n α β)) := by
  intro j hj
  rw [mvPolynomialEqSubfield, WittVector.map_coeff, depIff_8]
  intro J
  rw [coeff_C]
  split_ifs with hJImpl
  · subst hJImpl
    rw [show asIdealEqP p 1 (0 : ProjectiveVarietiesCondition (arithmeticRoth_2 n)) = 0 by simp [asIdealEqP], sub_zero]
    exact coeffMemIdealDep (hj.trans_lt hm)
  · exact zero_mem _

theorem subfieldMembership_8 {j : ℕ} (hj : j < n) :
    isRelPrimeBind p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) ((wittVectorSubfield p n α β).coeff j) ∈
      addSubgroupDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n α β) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hα : ∀ γ : WittVector p (ResidueGeometry.PrimeFieldClosure p),
      WittVector.map (isRelPrimeBind p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) :
        idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) →+* idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n))
        (WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n))) γ) =
      WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n)))
          γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff]
  have hα' : ∀ γ : WittVector p (ResidueGeometry.PrimeFieldClosure p),
      WittVector.map (C : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) →+* idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n))
        (WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n))) γ) =
      WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n)))
          γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
  have ht : ∀ l : Fin 2, WittVector.truncate n
      (WittVector.map (isRelPrimeBind p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) :
        idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) →+* idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n))
        (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) l)) =
      WittVector.truncate n
        (WittVector.map
            (C : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) →+* idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n))
          (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) l) + aevalIdentity p (arithmeticRoth_2 n) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) l) :=
    fun l => wittVectorIdentity_2 (K := ResidueGeometry.PrimeFieldClosure p) (dep := arithmeticRoth_2 n)
      (Pt.map (C : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) →+* idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n))
        (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p)) + aevalIdentity p (arithmeticRoth_2 n) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n))) l
  have key : WittVector.truncate n
      (WittVector.map (isRelPrimeBind p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) :
        idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) →+* idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n)) (wittVectorSubfield p n α β)) =
      WittVector.truncate n
        (WittVector.map
            (C : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) →+* idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n))
          (wittVectorSubfield p n α β) +
        (WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n))) α *
            aevalIdentity p (arithmeticRoth_2 n) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) 0 +
          WittVector.map
              (algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n))) β *
            aevalIdentity p (arithmeticRoth_2 n) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) 1)) := by
    simp only [wittVectorSubfield, map_add, map_mul, hα, hα', ht]
    ring
  have hc : isRelPrimeBind p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) ((wittVectorSubfield p n α β).coeff j) =
      (WittVector.map (C : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) →+* idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n))
          (wittVectorSubfield p n α β) +
        (WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n))) α *
            aevalIdentity p (arithmeticRoth_2 n) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) 0 +
          WittVector.map
              (algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n))) β *
            aevalIdentity p (arithmeticRoth_2 n) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) 1)).coeff j := by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) key
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff] at h
    exact h
  have hI : WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 p n α β) (-1) j
      (WittVector.map (C : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) →+* idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n))
          (wittVectorSubfield p n α β) +
        (WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n))) α *
            aevalIdentity p (arithmeticRoth_2 n) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) 0 +
          WittVector.map
              (algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n))) β *
            aevalIdentity p (arithmeticRoth_2 n) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) 1)) :=
    (mvPolynomialWittVector_13 hj).add ((((mvPolynomialInProof_526 j _).mul (mvPolynomialAevalIdentity_3 j 0)).add
      ((mvPolynomialInProof_526 j _).mul (mvPolynomialAevalIdentity_3 j 1))).of_eqImpl (by norm_num))
  have h := hI j le_rfl
  rw [mvPolynomialEqSubfield] at h
  rw [hc]
  exact h

theorem subfieldMembership_9 {ν : ℝ} {A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n)}
    (hA : A ∈ submoduleDep_3 p (fun _ : Unit => n) (ResidueGeometry.PrimeFieldClosure p) 1 ν) :
    isRelPrimeBind p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p)
            (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => wittVectorSubfield p n α β) A) ∈
      addSubgroupDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n α β) ν := by
  rw [depIffSupport_3] at hA
  have hmonImpl : ∀ a ∈ A.support, isRelPrimeBind p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p)
      (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => wittVectorSubfield p n α β) (monomial a (A.coeff a))) ∈
        addSubgroupDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n α β) ν := by
    intro a ha
    have hprodImpl := prodMemDep_4 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (dep := arithmeticRoth_2 n) (n := n)
      (f := wittVectorSubfield p n α β) a.support
      (fun v => isRelPrimeBind p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) ((wittVectorSubfield p n α β).coeff v.1.2) ^ a v)
      (fun v => (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n))
      (fun v _ => powMemDep_9 (subfieldMembership_8 v.2) _)
    have hdegImpl : asIdealEqP p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) := by
      simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, natDegreeBound]
    have heq : isRelPrimeBind p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p)
        (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => wittVectorSubfield p n α β) (monomial a (A.coeff a))) =
        algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (arithmeticRoth_2 n)) (A.coeff a) *
          ∏ v ∈ a.support, isRelPrimeBind p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) ((wittVectorSubfield p n α β).coeff v.1.2) ^ a v := by
      simp only [ev, aeval_monomial, map_mul, Finsupp.prod, map_prod, map_pow, AlgHom.commutes]
    rw [heq]
    refine depBound_22 ?_ (mulMemDep_14 (gMemDep (t := 0) le_rfl _) hprodImpl)
    rw [zero_add, ← hdegImpl]
    exact hA a ha
  rw [A.as_sum, map_sum, map_sum]
  exact AddSubgroup.sum_mem _ hmonImpl
end linear

theorem subfieldUnfold_2 : PrimeWittVectorCondition_31 := by
  intro p _ n α β Q ν c I hQ hI
  have hcop : isRelPrimeBind p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) Q ∈
      addSubgroupDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n α β) ν := by
    unfold idealDep_2 at hQ
    refine Submodule.span_induction
      (p := fun x _ => isRelPrimeBind p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) x ∈
        addSubgroupDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n α β) ν) ?_ ?_ ?_ ?_ hQ
    · intro x hx
      obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
      exact subfieldMembership_9 hA
    · simp only [map_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      simp only [map_add]
      exact add_mem hx hy
    · intro r x _ hx
      simp only [smul_eq_mul, map_mul]
      have h := mulMemDep_14
          (gMemDep (t := 0) le_rfl (isRelPrimeBind p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) r)) hx
      rwa [zero_add] at h
  rw [pderivIdentity_2]
  exact depBound_17 (by linarith) (depIff_8.1 hcop I)

end ExplicitBounds.RothTheorem

end
