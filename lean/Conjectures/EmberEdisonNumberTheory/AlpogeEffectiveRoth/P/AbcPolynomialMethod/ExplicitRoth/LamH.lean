import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.Subfield2

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section lift
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {F : MvPolynomial (Fin 2) ℤ}

theorem subfieldIdentity_35 (hW : PrimeMvPolynomialCondition_17) {A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)} {t : ℝ}
    (hA : A ∈ idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield_2 p n F) t) :
    ∃ E₀ ∈ submoduleDep_3 p (explicitBoundsRothTheorem_4 n) (ResidueGeometry.PrimeFieldClosure p) (elimInProof_98 (explicitBoundsRothTheorem_5 0 1) 1) t,
        subfieldInProof_104 p n F E₀ = subfieldInProof_48 p n A := by
  have logHeightLeFinrank : (subfieldInProof_104 p n F).comp (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n) fun _ => wittVectorSubfield_10 p n) =
      (subfieldInProof_48 p n).comp
          (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n) fun _ => wittVectorSubfield_2 p n F) := by
    refine MvPolynomial.algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ev, ev, aeval_X, aeval_X]
    exact (subfieldEqCoeff_2 p n F u.2).trans (WittVector.map_coeff _ _ _)
  have hφ : ∀ u : elimInr fun _ : Unit => n, (wittVectorSubfield_10 p n).coeff u.1.2 ∈
      submoduleDep_2 p (explicitBoundsRothTheorem_4 n) (ResidueGeometry.PrimeFieldClosure p) (elimInProof_98 (explicitBoundsRothTheorem_5 0 1) 1)
              ((1 : Unit → ℝ) u.1.1 * natDegreeBound p u) := by
    intro u
    have h := coeffMemSubmoduleDep_14 (p := p) (n := n) hW 1 (w := elimInProof_98 (explicitBoundsRothTheorem_5 0 1) 1)
        (by simp [elimInProof_98, explicitBoundsRothTheorem_5])
      (by simp [elimInProof_98]) u.2
    rw [Nat.cast_one, one_mul] at h
    show _ ∈ submoduleDep_2 _ _ _ _ (1 * ((p : ℝ) ^ (u.1.2 + 1) / (p : ℝ) ^ n))
    rw [one_mul]
    exact h
  have hA' : A ∈ Submodule.span (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n))
      ((submoduleDep_3 p (fun _ : Unit => n) (ResidueGeometry.PrimeFieldClosure p) 1 t).map
        (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n) fun _ => wittVectorSubfield_2 p n F).toLinearMap : Set _) := hA
  clear hA
  induction hA' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 (SetLike.mem_coe.1 hx)
    exact ⟨ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => wittVectorSubfield_10 p n) q,
      aevalMemSubmoduleDep_3 (fun u => (wittVectorSubfield_10 p n).coeff u.1.2) 1 hφ hq, AlgHom.congr_fun logHeightLeFinrank q⟩
  | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    obtain ⟨E₂, h₂, e₂⟩ := hy
    exact ⟨E₁ + E₂, add_mem h₁ h₂, by rw [map_add, map_add, e₁, e₂]⟩
  | smul a x _ hx =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    have h₀ : subfieldInProof_89 p n a ∈ submoduleDep_3 p (explicitBoundsRothTheorem_4 n) (ResidueGeometry.PrimeFieldClosure p) (elimInProof_98
        (explicitBoundsRothTheorem_5 0 1) 1) 0 :=
      depIffSupport_3.2 fun b _ => degreeNonneg (elimNonneg (valueNonneg_228 le_rfl zero_le_one)
          zero_le_one) b
    have h₂ := mulMemDep_4 h₀ h₁
    rw [zero_add] at h₂
    exact ⟨subfieldInProof_89 p n a * E₁, h₂, by rw [map_mul, e₁, subfieldIdentity_20,
        smul_eq_mul, map_mul]⟩

theorem submoduleDepIdentity_4 (hW : PrimeMvPolynomialCondition_17) {d : ℕ} (hF : F.IsHomogeneous d)
    {A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)} {E t : ℝ} (hMulLeExp_5 : A ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 E)
    (hA : A ∈ idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield_2 p n F) t) :
    ∃ E₁, E₁ ∈ submoduleDep_2 p (explicitBoundsRothTheorem_4 n) (ResidueGeometry.PrimeFieldClosure p) (elimInProof_98 (explicitBoundsRothTheorem_5 1 d) d) E ∧
      E₁ ∈ submoduleDep_3 p (explicitBoundsRothTheorem_4 n) (ResidueGeometry.PrimeFieldClosure p) (elimInProof_98 (explicitBoundsRothTheorem_5 0 1) 1) t ∧
          subfieldInProof_104 p n F E₁ = subfieldInProof_48 p n A := by
  classical
  obtain ⟨E₀, distInProof_12, hψ⟩ := subfieldIdentity_35 hW hA
  have hvar : ∀ v, subfieldInProof_94 p n F v ∈ submoduleDep_2 p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (explicitBoundsRothTheorem_5
      1 d)
      (elimInProof_98 (explicitBoundsRothTheorem_5 1 d) d v.1.1 * natDegreeBound p v) := by
    rintro ⟨⟨_ | l, j⟩, hj⟩
    · rw [subfieldEqMvPolynomial_4]
      have h := mvPolynomialMemSubmoduleDep_4 (p := p) hW hF hj
      rw [mul_div_assoc] at h
      exact h
    · rw [subfieldIdentity_22]
      have h := SigDepTheory.depMemSubmoduleDep_2 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ω := explicitBoundsRothTheorem_5 1 d)
        (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
      rw [pow_one, Nat.cast_one, one_mul] at h
      exact h
  have htermImpl : ∀ (a : ProjectiveVarietiesCondition (explicitBoundsRothTheorem_4 n)) (x : ResidueGeometry.PrimeFieldClosure p), subfieldInProof_104 p n F (monomial a x) ∈
      submoduleDep_2 p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (explicitBoundsRothTheorem_5 1 d)
              (asIdealEqP p (elimInProof_98 (explicitBoundsRothTheorem_5 1 d) d) a) :=
    fun a x => aevalMemSubmoduleDep_4 _ _ hvar a x
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = ∑ a ∈ E₀.support.filter
      (fun a => asIdealEqP p (elimInProof_98 (explicitBoundsRothTheorem_5 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = ∑ a ∈ E₀.support.filter
      (fun a => ¬ asIdealEqP p (elimInProof_98 (explicitBoundsRothTheorem_5 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  have hsum : subfieldInProof_104 p n F S₁ + subfieldInProof_104 p n F S₂ = subfieldInProof_48 p n A := by
    rw [← map_add, hS₁, hS₂, Finset.sum_filter_add_sum_filter_not, ← E₀.as_sum, hψ]
  have h1 : subfieldInProof_104 p n F S₁ ∈ submoduleDep_2 p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (explicitBoundsRothTheorem_5 1 d) E := by
    rw [hS₁, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd : asIdealEqP p (elimInProof_98 (explicitBoundsRothTheorem_5 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact htermImpl a _
  have h2 : ∀ b ∈ (subfieldInProof_104 p n F S₂).support, asIdealEqP p (explicitBoundsRothTheorem_5 1 d) b ≠ E := by
    have hmem : subfieldInProof_104 p n F S₂ ∈ restrictSupport
        (ResidueGeometry.PrimeFieldClosure p) {b | asIdealEqP p (explicitBoundsRothTheorem_5 1 d) b ≠ E} := by
      rw [hS₂, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hd : ¬ asIdealEqP p (elimInProof_98 (explicitBoundsRothTheorem_5 1 d) d) a = E := (Finset.mem_filter.1 ha).2
      refine (mem_restrictSupport_iff _).2 fun b hb => ?_
      show asIdealEqP p (explicitBoundsRothTheorem_5 1 d) b ≠ E
      rw [depIffSupport_2.1 (htermImpl a _) b hb]
      exact hd
    exact fun b hb => (mem_restrictSupport_iff _).1 hmem (Finset.mem_coe.2 hb)
  have hembImpl : subfieldInProof_48 p n A ∈ submoduleDep_2 p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p)
      (explicitBoundsRothTheorem_5 1 d) E :=
    renameMemSubmoduleDep_2 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (dep := fun _ : Fin 3 => n) (naturalInProof_82 := arithmeticRoth_2 n)
      (φ := Fin.castSucc) (ω := explicitBoundsRothTheorem_5 1 d) (c := 1) (fun _ => rfl)
      (fun k => by fin_cases k <;> simp [explicitBoundsRothTheorem_5, Fin.ext_iff]) hMulLeExp_5
  have h3 : subfieldInProof_104 p n F S₂ = subfieldInProof_48 p n A - subfieldInProof_104 p n F S₁ := by
    rw [← hsum, add_sub_cancel_left]
  have h4 : subfieldInProof_104 p n F S₂ = 0 :=
    qEqZero_12 (h3 ▸ Submodule.sub_mem _ hembImpl h1) h2
  refine ⟨S₁, ?_, ?_, ?_⟩
  · rw [hS₁]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd : asIdealEqP p (elimInProof_98 (explicitBoundsRothTheorem_5 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact monomialMemDep_3 _ a _
  · rw [hS₁]
    exact Submodule.sum_mem _ fun a ha =>
      qMemSubmoduleDep_15 (monomialMemDep_3 _ a _) (depIffSupport_3.1 distInProof_12 a (Finset.mem_filter.1 ha).1)
  · rw [← hsum, h4, add_zero]

theorem subfieldMemSubmodule_7 {k : ℕ} {E : ℝ} (a : ProjectiveVarietiesCondition (explicitBoundsRothTheorem_4 n)) (x : ResidueGeometry.PrimeFieldClosure p)
    (h1 : 1 ≤ asIdealEqP p (elimInProof_98 0 1) a) (hk : asIdealEqP p (elimInProof_98 0 1) a ≤ k) (hE : asIdealEqP p
        (elimInProof_98 1 0) a ≤ E) :
    subfieldInProof_104 p n F (monomial a x) ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (mvPolynomialInProof_33 p n F) * submoduleDep p (fun _ : Fin 3 => n)
          (ResidueGeometry.PrimeFieldClosure p) 1 E := by
  have hrel : subfieldInProof_94 p n F =
      fun v => ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n) (mvPolynomialInProof_33 p n F) (subfieldInProof_101 p n v)
          * elimInr_36 p n v := rfl
  rw [subfieldInProof_104, hrel, aevalIdentity_277]
  refine Submodule.mul_mem_mul ?_ ?_
  · have hg : aeval
      (fun v => ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n) (mvPolynomialInProof_33 p n F) (subfieldInProof_101 p n v))
        (monomial a (1 : ResidueGeometry.PrimeFieldClosure p)) =
          ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n) (mvPolynomialInProof_33 p n F)
              (aeval (subfieldInProof_101 p n) (monomial a (1 : ResidueGeometry.PrimeFieldClosure p))) :=
      by simp only [aeval_monomial, Finsupp.prod, map_one, one_mul, map_prod, map_pow]
    have hφ : ∀ v, subfieldInProof_101 p n v ∈ submoduleDep_2 p (fun _ : Unit => n) (ResidueGeometry.PrimeFieldClosure p) 1
        (elimInProof_98 0 1 v.1.1 * natDegreeBound p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · have h := SigDepTheory.depMemSubmoduleDep_2 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (dep := fun _ : Unit => n)
          (ω := (1 : Unit → ℝ))
          ⟨((), j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
      · show (1 : idealMvPowerSeries _ _) ∈ submoduleDep_2 _ _ _ _ (0 * natDegreeBound p _)
        rw [zero_mul, ← C_1]
        exact depMemSubmoduleDep_12 _ 1
    have hq := aevalMemSubmoduleDep_4 (subfieldInProof_101 p n) (elimInProof_98 0 1) hφ a (1 : ResidueGeometry.PrimeFieldClosure p)
    have hmem : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n) (mvPolynomialInProof_33 p n F)
        (aeval (subfieldInProof_101 p n) (monomial a (1 : ResidueGeometry.PrimeFieldClosure p))) ∈
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (mvPolynomialInProof_33 p n F) :=
      Submodule.mem_map_of_mem
          (f := (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n) (mvPolynomialInProof_33 p n F)).toLinearMap)
        (Submodule.mem_inf.2 ⟨qMemSubmoduleDep_15 hq h1, pMemSubmoduleDep hq hk⟩)
    convert hmem using 1
  · have hx : ∀ v, elimInr_36 p n v ∈ submoduleDep_2 p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) 1
      (elimInProof_98 1 0 v.1.1 * natDegreeBound p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · show (1 : idealMvPowerSeries _ _) ∈ submoduleDep_2 _ _ _ _ (0 * natDegreeBound p _)
        rw [zero_mul, ← C_1]
        exact depMemSubmoduleDep_12 _ 1
      · have h := SigDepTheory.depMemSubmoduleDep_2 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (dep := fun _ : Fin 3 => n)
          (ω := (1 : Fin 3 → ℝ))
          ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
    exact pMemSubmoduleDep (aevalMemSubmoduleDep_4 _ _ hx a x) hE

end lift

theorem lamH0 (hW : PrimeMvPolynomialCondition_17) : PrimeMvPolynomialCondition_36 := by
  intro p _ n d k t F A E κ lam s τ hn hF hA naturalInProof_42 isIntegralInProof_181 hκ hlam hs h0 h0Impl h1 h1Impl h2 h2'
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hLamEqMulNonneg_2 : κ * lam = 0 := by
      have h := h2.trans h2'
      push_cast at h
      nlinarith [mul_nonneg hκ hlam]
    refine ⟨subfieldInProof_48 p n A, Submodule.mem_inf.2 ⟨?_, ?_⟩, by rw [sub_self]; exact zero_mem _⟩
    · exact pMemSubmoduleDep
        (renameMemSubmoduleDep_2 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (dep := fun _ : Fin 3 => n)
        (naturalInProof_82 := arithmeticRoth_2 n) (φ := Fin.castSucc) (ω := 1) (c := 1) (fun _ => rfl) (fun _ => rfl) hA) naturalInProof_42
    · have inlInProof_60 : ∀ l : Fin 2, τ (Fin.castSucc l) ≤ (1 + s) * lam * (1 : Fin 2 → ℝ) l := by
        intro l
        fin_cases l
        · simpa using h0Impl
        · simpa using h1Impl
      have hτ : A ∈ submoduleDep p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (fun l => τ (Fin.castSucc l))
          ((1 + s) * lam * E) :=
        depIffSupport.2 fun b hb => (supportIdentitySumLeSumLe inlInProof_60 b).trans_eq
            (by rw [mulIdentity_840, depIffSupport_2.1 hA b hb])
      have hr := SigDepTheory.renameMemSubmoduleDep (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (dep := fun _ : Fin 3 => n)
        (naturalInProof_37 := arithmeticRoth_2 n) (φ := Fin.castSucc) (fun _ => rfl) hτ
      refine qMemDep hr (le_of_eq ?_)
      have e : lam * ((1 + s) * E - κ * ((t : ℝ) - 1)) = (1 + s) * lam * E - κ * lam *
          ((t : ℝ) - 1) := by ring
      rw [e, hLamEqMulNonneg_2]
      ring
  · have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hLamEqMulNonneg_2 : 0 ≤ κ * lam := mul_nonneg hκ hlam
    obtain ⟨E₁, hCoeffMemExpBound, hCastSucc_8, hψ⟩ := submoduleDepIdentity_4 hW hF hA isIntegralInProof_181
    obtain ⟨L, hL⟩ : ∃ L, L = ∑ a ∈ E₁.support.filter (fun a => asIdealEqP p (elimInProof_98 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = ∑ a ∈ E₁.support.filter (fun a => ¬ asIdealEqP p (elimInProof_98 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    have hsplit : E₁ = L + H := by
      rw [hL, hH, Finset.sum_filter_add_sum_filter_not]
      exact E₁.as_sum
    have hT : ∀ a ∈ E₁.support, explicitBoundsRothTheorem_2 p n a (some 0) + explicitBoundsRothTheorem_2 p n a (some
        1) + d * explicitBoundsRothTheorem_2 p n a (some 2) +
        d * explicitBoundsRothTheorem_2 p n a none = E ∧ (t : ℝ) ≤ explicitBoundsRothTheorem_2 p n a (some 2) + explicitBoundsRothTheorem_2 p n a none := by
      intro a ha
      have e1 := elimEqAdd_7 (p := p) (n := n) (explicitBoundsRothTheorem_5 1 d) d a
      have e2 := elimEqAdd_7 (p := p) (n := n) (explicitBoundsRothTheorem_5 0 1) 1 a
      rw [aIdentity_82, aIdentity_86, bIdentity_24, depIffSupport_2.1 hCoeffMemExpBound a ha] at e1
      rw [aIdentity_82, aIdentity_86, bIdentity_24] at e2
      have ht := depIffSupport_3.1 hCastSucc_8 a ha
      rw [e2] at ht
      constructor <;> linarith
    have hg : ∀ a, asIdealEqP p (elimInProof_98 0
        1) a = explicitBoundsRothTheorem_2 p n a none := fun a => by rw [elimEqAdd_7]; simp
    have hxyz : ∀ a, asIdealEqP p (elimInProof_98 1 0) a = explicitBoundsRothTheorem_2 p n a (some 0) + explicitBoundsRothTheorem_2 p n a (some
        1) + explicitBoundsRothTheorem_2 p n a
        (some 2) :=
      fun a => by rw [elimEqAdd_7]; simp
    have honeImpl : ∀ a, asIdealEqP p (elimInProof_98 1 d) a =
        explicitBoundsRothTheorem_2 p n a (some 0) + explicitBoundsRothTheorem_2 p n a (some 1) + explicitBoundsRothTheorem_2 p n a (some
            2) + d * explicitBoundsRothTheorem_2 p n a none :=
      fun a => by rw [elimEqAdd_7]; simp
    have hVarsEqBy : ∀ v, subfieldInProof_94 p n F v ∈ submoduleDep p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) 1
        (elimInProof_98 1 d v.1.1 * natDegreeBound p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [subfieldEqMvPolynomial_4]
        have h := mvPolynomialMemSubmoduleDep_4 (p := p) hW hF hj
        rw [mul_div_assoc] at h
        refine qMemSubmoduleDep_17 (fun l => ?_) (pMemSubmoduleDep h le_rfl)
        unfold explicitBoundsRothTheorem_5
        split_ifs
        · simpa using hd1Impl
        · simp
      · rw [subfieldIdentity_22]
        have h := SigDepTheory.depMemSubmoduleDep_2 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ω := (1 : Fin 3 → ℝ))
          (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact pMemSubmoduleDep h le_rfl
    have hSubfieldMemSubmoduleDep : ∀ v, subfieldInProof_94 p n F v ∈ submoduleDep p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) τ
        (elimInProof_98 τ (d * (1 + s) * lam) v.1.1 * natDegreeBound p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [subfieldEqMvPolynomial_4]
        have h := mvPolynomialMemSubmoduleDep_4 (p := p) hW hF hj
        have hs' : (mvPolynomialInProof_33 p n F ()).coeff j ∈ submoduleDep p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p)
            (fun l => (1 + s) * lam * explicitBoundsRothTheorem_5 1 d l)
                ((1 + s) * lam * ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
          depIffSupport.2 fun b hb => by rw [mulIdentity_840, depIffSupport_2.1 h b hb]
        have hInrEqLog : ∀ l, τ l ≤ (1 + s) * lam * explicitBoundsRothTheorem_5 1 d l := by
          intro l
          unfold explicitBoundsRothTheorem_5
          split_ifs with hl
          · subst hl
            nlinarith
          · fin_cases l
            · simpa using h0Impl
            · simpa using h1Impl
            · exact absurd rfl hl
        refine qMemDep (qMemSubmoduleDep_17 hInrEqLog hs') (le_of_eq ?_)
        show _ = d * (1 + s) * lam * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
        ring
      · rw [subfieldIdentity_22]
        have h := SigDepTheory.depMemSubmoduleDep_2 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ω := τ)
          (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact pMemSubmoduleDep h le_rfl
    refine ⟨subfieldInProof_104 p n F L, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hEImpl := (hT a (Finset.mem_filter.1 ha).1).1
      refine qMemDep (aevalMemSubmoduleDep _ _ hVarsEqBy a _) ?_
      rw [honeImpl]
      nlinarith [valueNonneg_227 p n a (some 0), valueNonneg_227 p n a (some 1), valueNonneg_227 p
          n a (some 2),
        valueNonneg_227 p n a none, mul_nonneg (sub_nonneg.2 hd1Impl) (valueNonneg_227 p n a (some 2))]
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨ha1Impl, ha2Impl⟩ := Finset.mem_filter.1 ha
      obtain ⟨hEImpl, ht'⟩ := hT a ha1Impl
      have coefficientNormMvPolynomial : explicitBoundsRothTheorem_2 p n a none < 1 := by rw [← hg]; exact ha2Impl
      have hT0Impl := valueNonneg_227 p n a (some 0)
      have coefficientNormInProof := valueNonneg_227 p n a (some 1)
      have hT2Impl := valueNonneg_227 p n a (some 2)
      have hEquivIdentity_5 := valueNonneg_227 p n a none
      refine qMemDep (aevalMemSubmoduleDep _ _ hSubfieldMemSubmoduleDep a _) ?_
      rw [elimEqAdd_7, ← hEImpl]
      nlinarith [mul_le_mul_of_nonneg_right h0Impl hT0Impl, mul_le_mul_of_nonneg_right h1Impl coefficientNormInProof,
        mul_le_mul_of_nonneg_right h2' hT2Impl,
        mul_le_mul_of_nonneg_left (show (t : ℝ) - 1 ≤ explicitBoundsRothTheorem_2 p n a (some 2) by linarith) hLamEqMulNonneg_2]
    · have e : subfieldInProof_48 p n A - subfieldInProof_104 p n F L = subfieldInProof_104 p n F H := by
        rw [← hψ, hsplit, map_add, add_sub_cancel_left]
      rw [e, hH, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨ha1Impl, ha2Impl⟩ := Finset.mem_filter.1 ha
      obtain ⟨hEImpl, _⟩ := hT a ha1Impl
      have coefficientNormMvPolynomial : 1 ≤ explicitBoundsRothTheorem_2 p n a none := by rw [← hg]; exact not_lt.1 ha2Impl
      have hT0Impl := valueNonneg_227 p n a (some 0)
      have coefficientNormInProof := valueNonneg_227 p n a (some 1)
      have hT2Impl := valueNonneg_227 p n a (some 2)
      have hMulEqMulNonneg_98 : 0 ≤ (d : ℝ) * explicitBoundsRothTheorem_2 p n a (some 2) := mul_nonneg (by positivity) hT2Impl
      have hMulEqLeMulOfOneLeLeft_19 : explicitBoundsRothTheorem_2 p n a none ≤ d * explicitBoundsRothTheorem_2 p n a none := le_mul_of_one_le_left (by
          linarith) hd1Impl
      have hMulBound_62 : explicitBoundsRothTheorem_2 p n a (some 2) ≤ d * explicitBoundsRothTheorem_2 p n a (some
          2) := le_mul_of_one_le_left hT2Impl hd1Impl
      exact subfieldMemSubmodule_7 a _ (by rw [hg]; exact coefficientNormMvPolynomial) (by rw [hg]; linarith)
        (by rw [hxyz]; linarith)


end ExplicitBounds.RothTheorem
