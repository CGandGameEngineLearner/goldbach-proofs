import New.Derivatives.Vacuum.IntegralVacuum

/-!
# The frame of a theta model: the two-torsion clause, the content ideal and the vacuum fields

Let `k` be a totally real field, `P : Parameters k` and `s` a stage, `E = P.E s`. The structure
`ERH.ThetaModel P s` (`PhysicalThetaTransport.lean`) asks, in clause (ii) of its field `frame`, that
every two-torsion reading `ratShift γ₂ F_vac 0`, `2 γ₂ ∈ idealLattice E Unit`, of the normalised
vacuum theta function `F_vac = a • θ_vac` lie in the coefficient number field `K` of the model. This
file proves that the clause is a consequence of field 5 (`torsion_readings`) after `K` is enlarged
by finitely many algebraic numbers, that clause (i) follows from its case of rank one, and that
clause (iii) follows from the fields `upper` and `split_unit`, for every totally real `k`; it
builds the model from the remaining inputs.

## Main statements

* `New.numberField_sup_adjoin_finset`: a number field with finitely many algebraic numbers adjoined
  is a number field.
* `New.Parameters.finite_twoTorsion_readings`: for every scalar `a`, the set of two-torsion readings
  of `a • θ_vac` is finite (they are fourth roots of unity times the readings at `2 ^ rank`
  representatives of the half lattice modulo the lattice).
* `New.Parameters.exists_numberField_twoTorsion_readings`: if all rational readings of `a • θ_vac`
  are integral at every place above `2`, then every number field `K₀` lies in a number field `K`
  that contains all the two-torsion readings.
* `New.Parameters.jetSeriesPi_vacElem_eq_prod`, `exists_jetSeriesPi_vacElem_of_rank_one`: the
  vacuum of a standard space of rank `n` is a product of `n` rank-one vacua, so clause (i) of
  `frame` for all ranks follows from rank one.
* `New.Parameters.isAlgebraic_coeff_finHeisenbergOp_of_upper`: clause (iii) of `frame` (the jets
  of the translates of the vacuum are algebraic) from `upper`, `split_unit` and the existence of
  arbitrarily large primes that split completely in `E`.
* `ERH.ThetaModel.exists_of_torsion_readings`: a theta model with primitive content `v = 1` from
  clause (i) of `frame` in rank one over a number field `K₀`, the fields `upper`, `level`,
  `split_unit` over `K₀`, field 5 and arbitrarily large primes that split completely in `E`. Its
  coefficient field contains `K₀`, and its formal unit and coordinate change are those given.
* `ERH.VacuumDescent.CubicalFibreModel.exists_vacuumFields_of_halfIdeal_cubicalSection`: for a
  nonzero theta function `F` for the half-ideal lattice `P.halfIdealLattice s Unit` with torsion
  charts on a cubical model, the vacuum scalar `a` with `a • θ_vac = F`, field 5 for it, and
  clause (ii) of `frame` stated on the half-ideal lattice.
* `ERH.VacuumDescent.CubicalFibreModel.exists_thetaModel_of_cubicalSection`: the theta model whose
  vacuum theta function is the section `F` of a cubical model with torsion charts.
-/

noncomputable section

open NumberField ComplexConjugate

namespace New

/-- If finitely many algebraic numbers are adjoined to a number field inside `ℂ`, the result is a
number field. -/
theorem numberField_sup_adjoin_finset {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (T : Finset ℂ) (hT : ∀ z ∈ T, IsAlgebraic ℚ z) :
    NumberField ↥(K₀ ⊔ IntermediateField.adjoin ℚ (T : Set ℂ) : IntermediateField ℚ ℂ) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h_eq : (K₀ ⊔ IntermediateField.adjoin ℚ ((∅ : Finset ℂ) : Set ℂ) :
        IntermediateField ℚ ℂ) = K₀ := by
      simp
    rw [h_eq]
    infer_instance
  | insert a S ha ih =>
    have hS : ∀ z ∈ S, IsAlgebraic ℚ z := fun z hz ↦ hT z (Finset.mem_insert_of_mem hz)
    have hKS : NumberField ↥(K₀ ⊔ IntermediateField.adjoin ℚ (S : Set ℂ) :
        IntermediateField ℚ ℂ) := ih hS
    set L : IntermediateField ℚ ℂ := K₀ ⊔ IntermediateField.adjoin ℚ (S : Set ℂ)
    have ha_int : IsIntegral L a := ((hT a (Finset.mem_insert_self a S)).tower_top L).isIntegral
    have h_fin_L : FiniteDimensional L (IntermediateField.adjoin L ({a} : Set ℂ)) :=
      IntermediateField.adjoin.finiteDimensional ha_int
    have h_fin_Q : FiniteDimensional ℚ (IntermediateField.adjoin L ({a} : Set ℂ)) :=
      Module.Finite.trans L _
    have h_eq : (K₀ ⊔ IntermediateField.adjoin ℚ ((insert a S : Finset ℂ) : Set ℂ) :
        IntermediateField ℚ ℂ) = (IntermediateField.adjoin L ({a} : Set ℂ)).restrictScalars ℚ := by
      apply le_antisymm
      · refine sup_le ?_ ?_
        · intro z hz
          exact IntermediateField.algebraMap_mem _ (⟨z, (le_sup_left : K₀ ≤ L) hz⟩ : L)
        · rw [IntermediateField.adjoin_le_iff]
          intro z hz
          rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with rfl | hzS
          · exact IntermediateField.subset_adjoin L ({z} : Set ℂ) (Set.mem_singleton z)
          · exact IntermediateField.algebraMap_mem _
              (⟨z, (le_sup_right : IntermediateField.adjoin ℚ (S : Set ℂ) ≤ L)
                (IntermediateField.subset_adjoin ℚ (S : Set ℂ) hzS)⟩ : L)
      · intro z hz
        change z ∈ IntermediateField.adjoin L ({a} : Set ℂ) at hz
        let M : IntermediateField ℚ ℂ := K₀ ⊔ IntermediateField.adjoin ℚ ((insert a S : Finset ℂ) : Set ℂ)
        have hL_le : L ≤ M := sup_le le_sup_left
          ((IntermediateField.adjoin.mono ℚ _ _ (by
            intro x hx; exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hx)))).trans le_sup_right)
        have ha_mem : a ∈ M := (le_sup_right : IntermediateField.adjoin ℚ _ ≤ M)
          (IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.2 (Finset.mem_insert_self a S)))
        let ML : IntermediateField L ℂ :=
          { carrier := M
            mul_mem' := M.mul_mem
            one_mem' := M.one_mem
            add_mem' := M.add_mem
            zero_mem' := M.zero_mem
            inv_mem' := fun _ hx ↦ M.inv_mem hx
            algebraMap_mem' := fun c ↦ hL_le c.2 }
        have h_ad_le : IntermediateField.adjoin L ({a} : Set ℂ) ≤ ML :=
          IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 ha_mem)
        exact h_ad_le hz
    rw [h_eq]
    exact { to_charZero := inferInstance, to_finiteDimensional := h_fin_Q }

namespace Parameters

open Complex Fintype MvPowerSeries Space CMLattice Submodule ERH.VacuumDescent

section TwoTorsion

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- For every scalar `a`, the two-torsion readings `ratShift γ₂ (a • θ_vac) 0`,
`2 γ₂ ∈ idealLattice E Unit`, of the rank-one vacuum theta function of `E = P.E s` form a finite
set: each is a fourth root of unity times the reading at one of the `2 ^ rank` representatives of
the half lattice modulo the lattice. -/
theorem finite_twoTorsion_readings (P : Parameters k) (s : ℕ) (a : ℂ) :
    let F_vac := a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem
    {z : ℂ | ∃ γ₂ : Unit → P.E s, (2 : ℕ) • γ₂ ∈ idealLattice (P.E s) Unit ∧
      z = ratShift γ₂ F_vac 0}.Finite := by
  classical
  intro F_vac
  let V₁ := stdSpace (P.E s) Unit
  -- Use a `ℤ`-basis of the full-rank lattice `realLattice (P.E s) Unit` to split `2 • γ₂` mod `2`.
  let b := Module.Free.chooseBasis ℤ (realLattice (P.E s) Unit)
  let I_b := Module.Free.ChooseBasisIndex ℤ (realLattice (P.E s) Unit)
  let _ : Fintype I_b :=
    Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ (realLattice (P.E s) Unit))
  -- Lift each basis vector `b i ∈ realLattice` to a lattice vector `g_b i ∈ idealLattice`.
  choose g_b hg_b_mem hg_b_img using fun i : I_b ↦ (mem_realLattice.1 (b i).2)
  -- For each parity pattern `r : I_b → Fin 2`, form the half-lattice representative `rep r`.
  let rep (r : I_b → Fin 2) : Unit → P.E s :=
    fun u ↦ (2 : P.E s)⁻¹ * ∑ i : I_b, ((r i).val : P.E s) * g_b i u
  have h_img_inj : Function.Injective (realImage (E := P.E s) (n := Unit)) := by
    intro γ₁ γ₂ h
    funext u
    have h0 := congrFun h (P.basePlaceE s, u)
    simp only [realImage, realCoord, toAdele, Function.comp_apply] at h0
    have hsc : ((WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 (P.basePlaceE s)) ≠ 0 :=
      scaleIdele_fst_ne_zero (P.basePlaceE s)
    have hphi : Φ (P.basePlaceE s) (γ₁ u) = Φ (P.basePlaceE s) (γ₂ u) :=
      (div_left_inj₀ hsc).1 h0
    exact (Φ (P.basePlaceE s)).injective hphi
  -- Every `ratShift γ₂ F_vac 0` differs from `ratShift (rep r) F_vac 0` by a 4th root of unity!
  let roots4 : Finset ℂ := {1, -1, Complex.I, -Complex.I}
  refine (Set.finite_range fun p : (I_b → Fin 2) × roots4 ↦
    (p.2 : ℂ) * ratShift (rep p.1) F_vac 0).subset fun z hz ↦ ?_
  obtain ⟨γ₂, h2γ₂, rfl⟩ := hz
  have h2_mem : realImage ((2 : ℕ) • γ₂) ∈ realLattice (P.E s) Unit :=
    mem_realLattice.2 ⟨(2 : ℕ) • γ₂, h2γ₂, rfl⟩
  let c : I_b → ℤ := fun i ↦ b.repr ⟨realImage ((2 : ℕ) • γ₂), h2_mem⟩ i
  let q : I_b → ℤ := fun i ↦ c i / 2
  let r : I_b → Fin 2 := fun i ↦ ⟨(c i % 2).toNat, by omega⟩
  have hcr (i : I_b) : c i = 2 * q i + ((r i).val : ℤ) := by
    dsimp only [q, r]
    omega
  let lam : Unit → P.E s := fun u ↦ ∑ i : I_b, q i • g_b i u
  have hlam_mem : lam ∈ idealLattice (P.E s) Unit := by
    have hlam_eq : lam = ∑ i : I_b, q i • g_b i := by ext u; simp [lam]
    rw [hlam_eq]
    exact sum_mem fun i _ ↦ zsmul_mem (hg_b_mem i) (q i)
  have hγ₂_eq : γ₂ = rep r + lam := by
    apply h_img_inj
    have h_ri (γ : Unit → P.E s) (x : InfinitePlace (P.E s) × Unit) :
        realImage γ x = Φ x.1 (γ x.2) / (WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 x.1 := rfl
    have h2_eq : (2 : ℂ) • realImage γ₂ = (2 : ℂ) • realImage (rep r + lam) := by
      have h_lhs : (2 : ℂ) • realImage γ₂ = realImage ((2 : ℕ) • γ₂) := by
        ext x
        rw [Pi.smul_apply, smul_eq_mul, h_ri, h_ri, Pi.smul_apply, nsmul_eq_mul,
          map_mul, map_natCast, Nat.cast_ofNat, mul_div_assoc]
      have h_b_sum : realImage ((2 : ℕ) • γ₂) = ∑ i : I_b, c i • realImage (g_b i) := by
        have h1 : (⟨realImage ((2 : ℕ) • γ₂), h2_mem⟩ : realLattice (P.E s) Unit).1 =
            (∑ i : I_b, c i • b i : realLattice (P.E s) Unit).1 :=
          congrArg Subtype.val (b.sum_repr ⟨realImage ((2 : ℕ) • γ₂), h2_mem⟩).symm
        simpa [hg_b_img] using h1
      have h_rhs : (2 : ℂ) • realImage (rep r + lam) = ∑ i : I_b, c i • realImage (g_b i) := by
        ext x
        rw [Pi.smul_apply, smul_eq_mul, h_ri, Pi.add_apply, map_add, Finset.sum_apply]
        simp only [rep, lam, map_mul, map_inv₀, map_ofNat, map_sum, map_natCast, zsmul_eq_mul,
          map_intCast, Pi.smul_apply, h_ri]
        have h_num : (2 : ℂ) * ((2 : ℂ)⁻¹ * (∑ i : I_b, ((r i).val : ℂ) * Φ x.1 (g_b i x.2)) +
            ∑ i : I_b, (q i : ℂ) * Φ x.1 (g_b i x.2)) =
            ∑ i : I_b, (c i : ℂ) * Φ x.1 (g_b i x.2) := by
          rw [mul_add, ← mul_assoc, mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_mul,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hci : (c i : ℂ) = 2 * (q i : ℂ) + ((r i).val : ℂ) := by exact_mod_cast hcr i
          rw [hci]; ring
        rw [← mul_div_assoc, h_num, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_div_assoc]
      rw [h_lhs, h_b_sum, h_rhs]
    exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) h2_eq
  -- Compute `ratShift (rep r + lam) F_vac 0` via `V₁.entireTheta_rho` & `finHeisenbergOp`.
  have h_val (γ : Unit → P.E s) :
      ratShift γ F_vac 0 = a * V₁.vacElem (finVec (finiteImage (-γ))) := by
    have h_shift : entireTheta (V₁.ϱ (finVec (finiteImage (-γ))) V₁.vacElem) =
        ratShift γ (entireTheta V₁.vacElem) := by
      rw [V₁.entireTheta_rho, neg_neg]
    have h_smul : ratShift γ F_vac 0 = a * ratShift γ (entireTheta V₁.vacElem) 0 := by
      simp [F_vac, V₁, ratShift, thetaShift]
    rw [h_smul, ← h_shift]
    simp [entireTheta, Fock.realVac]
  let c_semi : ℂ := (stdLattice.semichar (finiteImage (-lam)))⁻¹
  let c_beta : ℂ :=
    (stdLattice.selfDualAddChar (P.E s)
      (stdLattice.half * (star (finiteImage (-lam)) ⬝ᵥ finiteImage (-rep r))))⁻¹
  have h_apply : ratShift γ₂ F_vac 0 = (c_beta * c_semi) * ratShift (rep r) F_vac 0 := by
    rw [hγ₂_eq, h_val (rep r + lam), h_val (rep r), neg_add, map_add]
    have h_fix : V₁.ϱ (finVec (finiteImage (-lam))) V₁.vacElem = c_semi • V₁.vacElem := by
      have h1 := V₁.finHeisenbergOp_vacElem (mem_idealLattice.1 (neg_mem hlam_mem))
      have hne : stdLattice.semichar (finiteImage (-lam)) ≠ 0 := by
        obtain ⟨k, -, hk⟩ := exists_semichar_finiteImage_eq_neg_one_zpow (neg_mem hlam_mem)
        rw [hk]; exact zpow_ne_zero k (by norm_num)
      have h2 := congrArg (c_semi • ·) h1
      simpa [c_semi, Space.finHeisenbergOp, smul_smul, inv_mul_cancel₀ hne] using h2
    have h_rho : V₁.ϱ (finVec (finiteImage (-rep r) + finiteImage (-lam))) V₁.vacElem =
        c_beta • V₁.ϱ (finVec (finiteImage (-rep r))) (V₁.ϱ (finVec (finiteImage (-lam))) V₁.vacElem) := by
      have h1 := V₁.rho_finVec_rho_finVec (finiteImage (-rep r)) (finiteImage (-lam)) V₁.vacElem
      have hne : stdLattice.selfDualAddChar (P.E s)
          (stdLattice.half * (star (finiteImage (-lam)) ⬝ᵥ finiteImage (-rep r))) ≠ 0 := by
        intro h0
        have hm := (stdLattice.selfDualAddChar (P.E s)).map_add_eq_mul
          (stdLattice.half * (star (finiteImage (-lam)) ⬝ᵥ finiteImage (-rep r)))
          (-(stdLattice.half * (star (finiteImage (-lam)) ⬝ᵥ finiteImage (-rep r))))
        rw [add_neg_cancel, AddChar.map_zero_eq_one, h0, zero_mul] at hm
        exact one_ne_zero hm
      have h_inv : c_beta * stdLattice.selfDualAddChar (P.E s)
          (stdLattice.half * (star (finiteImage (-lam)) ⬝ᵥ finiteImage (-rep r))) = 1 :=
        inv_mul_cancel₀ hne
      rw [h1, smul_smul, h_inv, one_smul]
    have h_eq_vac : V₁.vacElem (finVec (finiteImage (-rep r) + finiteImage (-lam))) =
        (c_beta * c_semi) * V₁.vacElem (finVec (finiteImage (-rep r))) := by
      rw [← theta_rho, h_rho, h_fix, map_smul, map_smul, map_smul, theta_rho]
      simp [smul_eq_mul, mul_assoc]
    rw [h_eq_vac]
    ring
  have h_semi_sq : c_semi ^ 2 = 1 := by
    obtain ⟨k, -, hk⟩ := exists_semichar_finiteImage_eq_neg_one_zpow (neg_mem hlam_mem)
    rw [show c_semi = (stdLattice.semichar (finiteImage (-lam)))⁻¹ from rfl, hk, inv_pow,
      ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, neg_one_sq, one_zpow, inv_one]
  have h_beta_four : c_beta ^ 4 = 1 := by
    have h2_rep : (2 : ℕ) • (-rep r) ∈ idealLattice (P.E s) Unit := by
      have h1 : (2 : ℕ) • rep r ∈ idealLattice (P.E s) Unit := by
        have h_sum_eq : (2 : ℕ) • rep r = ∑ i : I_b, ((r i).val : ℕ) • g_b i := by
          ext u
          simp only [Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul, rep, Nat.cast_ofNat,
            mul_inv_cancel_left₀ (two_ne_zero : (2 : P.E s) ≠ 0)]
          exact Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [h_sum_eq]
        exact sum_mem fun i _ ↦ nsmul_mem (hg_b_mem i) _
      simpa [smul_neg] using neg_mem h1
    have h4_mem : (4 : ℕ) • (stdLattice.half * (star (finiteImage (-lam)) ⬝ᵥ finiteImage (-rep r))) ∈
        Ô (P.E s) := by
      have h_2rep_std : (2 : ℕ) • finiteImage (-rep r) ∈ stdLattice (P.E s) Unit := by
        rw [← map_nsmul]; exact mem_idealLattice.1 h2_rep
      have h_lam_std : finiteImage (-lam) ∈ stdLattice (P.E s) Unit :=
        mem_idealLattice.1 (neg_mem hlam_mem)
      have h_eq : (4 : ℕ) • (stdLattice.half * (star (finiteImage (-lam)) ⬝ᵥ finiteImage (-rep r))) =
          star (finiteImage (-lam)) () * ((2 : ℕ) • finiteImage (-rep r)) () := by
        simp only [nsmul_eq_mul, dotProduct, Fintype.sum_unique, Pi.star_apply, Pi.smul_apply,
          Nat.cast_ofNat]
        have h2half : (2 : 𝔸f (P.E s)) * stdLattice.half = 1 := stdLattice.two_mul_half
        calc (4 : 𝔸f (P.E s)) * (stdLattice.half * (star (finiteImage (-lam) ()) * finiteImage (-rep r) ()))
            = (2 : 𝔸f (P.E s)) * ((2 : 𝔸f (P.E s)) * stdLattice.half) *
                (star (finiteImage (-lam) ()) * finiteImage (-rep r) ()) := by ring
          _ = (2 : 𝔸f (P.E s)) * (star (finiteImage (-lam) ()) * finiteImage (-rep r) ()) := by
                rw [h2half, mul_one]
          _ = star (finiteImage (-lam) ()) * (2 * finiteImage (-rep r) ()) := by ring
      rw [h_eq]
      exact mul_mem (star_mem_Ô (h_lam_std ())) (h_2rep_std ())
    have h4_one : stdLattice.selfDualAddChar (P.E s)
        (stdLattice.half * (star (finiteImage (-lam)) ⬝ᵥ finiteImage (-rep r))) ^ 4 = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      exact stdLattice.selfDualAddChar_eq_one_of_mem h4_mem
    rw [show c_beta = _ from rfl, inv_pow, h4_one, inv_one]
  have h_fac_four : (c_beta * c_semi) ^ 4 = 1 := by
    rw [mul_pow, h_beta_four, one_mul, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h_semi_sq, one_pow]
  have h_mem_roots4 : c_beta * c_semi ∈ roots4 := by
    have h_poly : ((c_beta * c_semi) - 1) * ((c_beta * c_semi) + 1) *
        ((c_beta * c_semi) - Complex.I) * ((c_beta * c_semi) + Complex.I) = 0 := by
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      linear_combination h_fac_four - ((c_beta * c_semi) ^ 2 - 1) * hI2
    simp only [mul_eq_zero] at h_poly
    rcases h_poly with (((h1 | h2) | h3) | h4)
    · simp [roots4, sub_eq_zero.1 h1]
    · simp [roots4, eq_neg_of_add_eq_zero_left h2]
    · simp [roots4, sub_eq_zero.1 h3]
    · simp [roots4, eq_neg_of_add_eq_zero_left h4]
  exact ⟨(r, ⟨c_beta * c_semi, h_mem_roots4⟩), h_apply.symm⟩

/-- If every rational reading of `a • θ_vac` is integral at every place above `2`, then every
number field `K₀` in `ℂ` lies in a number field `K` that contains all the two-torsion readings of
`a • θ_vac`: clause (ii) of the field `frame` of `ERH.ThetaModel` follows from its field 5. -/
theorem exists_numberField_twoTorsion_readings (P : Parameters k) (s : ℕ) (a : ℂ)
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    (h_two : ∀ [PadicPlace 2] (γ : Unit → P.E s),
      ‖(ιₚ (ratShift γ
        (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0) : ℂ_[2])‖ ≤ 1) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ K₀ ≤ K ∧
      ∀ γ₂ : Unit → P.E s, (2 : ℕ) • γ₂ ∈ idealLattice (P.E s) Unit →
        ratShift γ₂
          (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0 ∈ K := by
  classical
  let T₂ : Finset ℂ := (finite_twoTorsion_readings P s a).toFinset
  have hT₂_alg : ∀ z ∈ T₂, IsAlgebraic ℚ z := by
    intro z hz
    obtain ⟨γ₂, -, rfl⟩ := (finite_twoTorsion_readings P s a).mem_toFinset.1 hz
    exact New.isAlgebraic_of_norm_complexToCp_le (ℓ := 2) (c := 1) fun ι ↦ by
      let _ : PadicPlace 2 := ⟨complexToCp ι⟩
      exact h_two γ₂
  refine ⟨K₀ ⊔ IntermediateField.adjoin ℚ (T₂ : Set ℂ), numberField_sup_adjoin_finset T₂ hT₂_alg,
    le_sup_left, fun γ₂ h2 ↦ ?_⟩
  exact (le_sup_right : IntermediateField.adjoin ℚ (T₂ : Set ℂ) ≤ _)
    (IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.2
      ((finite_twoTorsion_readings P s a).mem_toFinset.2 ⟨γ₂, h2, rfl⟩)))

end TwoTorsion

section VacuumJets

open scoped Pointwise

private lemma taylorAtZero_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    taylorAtZero (fun t ↦ ∏ i ∈ s, f i t) = ∏ i ∈ s, taylorAtZero (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [taylorAtZero_const]
  | insert i s hi ih =>
    have h_eq : (fun t ↦ ∏ j ∈ insert i s, f j t) = fun t ↦ f i t * ∏ j ∈ s, f j t := by
      funext t; exact Finset.prod_insert hi
    have h_diff_rest : Differentiable ℂ (fun t ↦ ∏ j ∈ s, f j t) := by
      have h' : ∀ j ∈ s, Differentiable ℂ (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      fun_prop
    rw [h_eq, taylorAtZero_mul ((hf i (Finset.mem_insert_self i s)).analyticAt 0)
      (h_diff_rest.analyticAt 0),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), Finset.prod_insert hi]

/-- **Rank-`n` product factorization of `V.jetSeriesPi c V.vacElem` for ANY standard space `V` over
ANY CM field `E`:**
`V.jetSeriesPi c V.vacElem = ∏ i : n, rename (fun τ ↦ (τ, i)) ((stdSpace E Unit).jetSeriesPi c vacElem)`. -/
theorem jetSeriesPi_vacElem_eq_prod {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    (c : InfinitePlace E → ℂ) :
    V.jetSeriesPi c V.vacElem =
      ∏ i : n, MvPowerSeries.rename (fun p : InfinitePlace E × Unit ↦ (p.1, i))
        ((stdSpace E Unit).jetSeriesPi c (stdSpace E Unit).vacElem) := by
  have hε : ε = 1 := IsStd.signs_eq_one V
  subst hε
  refine mvPowerSeries_eq_of_forall_line fun v ↦ ?_
  let line : MvPowerSeries (InfinitePlace E × n) ℂ →+* PowerSeries ℂ :=
    (MvPowerSeries.rename fun _ ↦ ()).toRingHom.comp (MvPowerSeries.rescale v)
  let line1 (i : n) : MvPowerSeries (InfinitePlace E × Unit) ℂ →+* PowerSeries ℂ :=
    (MvPowerSeries.rename fun _ ↦ ()).toRingHom.comp
      (MvPowerSeries.rescale fun p : InfinitePlace E × Unit ↦ v (p.1, i))
  have h_line_V (U : MvPowerSeries (InfinitePlace E × n) ℂ) :
      line U = U.subst fun p ↦ v p • (PowerSeries.X : PowerSeries ℂ) := by
    simp [line, PowerSeries.X, MvPowerSeries.subst_comp_subst_apply, MvPowerSeries.rename_eq_subst,
      MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_smul, MvPowerSeries.subst_X,
      hasSubst_of_constantCoeff_zero]
  have h_line_1 (i : n) (U : MvPowerSeries (InfinitePlace E × Unit) ℂ) :
      line1 i U = U.subst fun p ↦ v (p.1, i) • (PowerSeries.X : PowerSeries ℂ) := by
    simp [line1, PowerSeries.X, MvPowerSeries.subst_comp_subst_apply, MvPowerSeries.rename_eq_subst,
      MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_smul, MvPowerSeries.subst_X,
      hasSubst_of_constantCoeff_zero]
  have h_line_rename (i : n) (U : MvPowerSeries (InfinitePlace E × Unit) ℂ) :
      line (MvPowerSeries.rename (fun p : InfinitePlace E × Unit ↦ (p.1, i)) U) = line1 i U := by
    rw [h_line_V, h_line_1, MvPowerSeries.rename_eq_subst,
      MvPowerSeries.subst_comp_subst_apply (.X_comp _)
        (hasSubst_of_constantCoeff_zero fun _ ↦ by simp [PowerSeries.X])]
    congr 1
    funext p
    exact MvPowerSeries.subst_X
      (hasSubst_of_constantCoeff_zero fun _ ↦ by simp [PowerSeries.X]) (p.1, i)
  have h_entire_prod (z : InfinitePlace E × n → ℂ) :
      entireTheta V.vacElem z =
        ∏ i : n, entireTheta (stdSpace E Unit).vacElem (fun p : InfinitePlace E × Unit ↦ z (p.1, i)) := by
    have h_vac_prod : V.vacElem (realVec z) =
        ∏ i : n, (stdSpace E Unit).vacElem (realVec fun p : InfinitePlace E × Unit ↦ z (p.1, i)) := by
      rw [V.vacElem_apply_eq_prod_lineTheta (fun y ↦ by simp [vecAtPoint, IsStd.point_eq_one, signedSpace])]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [(stdSpace E Unit).vacElem_apply_eq_prod_lineTheta (fun y ↦ by simp [vecAtPoint, stdSpace, signedSpace])]
      simp [realVec]
    have h_rvac_prod : Fock.realVac z =
        ∏ i : n, Fock.realVac (fun p : InfinitePlace E × Unit ↦ z (p.1, i)) := by
      simp only [Fock.realVac, ← Complex.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib,
        dotProduct, Fintype.sum_prod_type_right, Fintype.sum_unique]
      rfl
    rw [entireTheta, h_vac_prod, h_rvac_prod, ← Finset.prod_div_distrib]
    rfl
  have h_diff (i : n) : Differentiable ℂ (fun t : ℂ ↦
      entireTheta (stdSpace E Unit).vacElem
        (fun p : InfinitePlace E × Unit ↦ c p.1 * (t * v (p.1, i)))) :=
    (Space.isThetaFunction_vacElem (V := stdSpace E Unit)).differentiable.comp
      (differentiable_pi.2 fun p ↦ (differentiable_id.mul_const _).const_mul _)
  calc line (V.jetSeriesPi c V.vacElem)
      = taylorAtZero fun t : ℂ ↦ entireTheta V.vacElem (fun p ↦ c p.1 * (t * v p)) := by
        simp [taylor_line_eq_subst_jetSeriesPi V.vacElem_mem_finitePart, h_line_V, linearSeries,
          PowerSeries.X]
    _ = taylorAtZero fun t : ℂ ↦
          ∏ i : n, entireTheta (stdSpace E Unit).vacElem
            (fun p : InfinitePlace E × Unit ↦ c p.1 * (t * v (p.1, i))) := by
        congr 1; funext t; exact h_entire_prod _
    _ = ∏ i : n, taylorAtZero fun t : ℂ ↦
          entireTheta (stdSpace E Unit).vacElem
            (fun p : InfinitePlace E × Unit ↦ c p.1 * (t * v (p.1, i))) :=
        taylorAtZero_finset_prod Finset.univ _ fun i _ ↦ h_diff i
    _ = ∏ i : n, line1 i ((stdSpace E Unit).jetSeriesPi c (stdSpace E Unit).vacElem) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [taylor_line_eq_subst_jetSeriesPi (stdSpace E Unit).vacElem_mem_finitePart,
          h_line_1, linearSeries, PowerSeries.X]
    _ = line (∏ i : n, MvPowerSeries.rename (fun p : InfinitePlace E × Unit ↦ (p.1, i))
          ((stdSpace E Unit).jetSeriesPi c (stdSpace E Unit).vacElem)) := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ (h_line_rename i _).symm

/-- **Clause (i) of `frame` from rank one.** If the jets of the normalised rank-one vacuum
`a • θ_vac` at the scales `c` have coefficients in a subfield `K` of `ℂ`, then for every standard
space `V` of finite rank `n` the jets of `a ^ n • (vacuum of V)` have coefficients in `K`: the
vacuum of `V` is the product of `n` copies of the rank-one vacuum
(`jetSeriesPi_vacElem_eq_prod`). -/
theorem exists_jetSeriesPi_vacElem_of_rank_one {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    (c : InfinitePlace E → ℂ) (a : ℂ) (K : IntermediateField ℚ ℂ)
    (h : ∃ F₁ : MvPowerSeries (InfinitePlace E × Unit) K, F₁.map K.val.toRingHom =
      a • (stdSpace E Unit).jetSeriesPi c (stdSpace E Unit).vacElem) :
    ∃ F_K : MvPowerSeries (InfinitePlace E × n) K,
      F_K.map K.val.toRingHom = (a ^ Fintype.card n) • V.jetSeriesPi c V.vacElem := by
  obtain ⟨F₁, hF₁⟩ := h
  refine ⟨∏ i : n, MvPowerSeries.rename (fun p : InfinitePlace E × Unit ↦ (p.1, i)) F₁, ?_⟩
  rw [jetSeriesPi_vacElem_eq_prod V c, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_smul, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← MvPowerSeries.rename_map, hF₁, MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul,
    map_mul, MvPowerSeries.rename_C]

end VacuumJets

section PadicCoefficients

open scoped Pointwise

/-! Bounds for the `p`-adic norms of the coefficients of total degree less than `p` of products,
powers, renamings and substitutions of power series over `ℂ_[p]`. -/

lemma norm_mul_le_one_of_le_one {p : ℕ} [Fact p.Prime] {x y : ℂ_[p]}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hx (norm_nonneg y)).trans (by simpa using hy)

lemma norm_coeff_mul_le_one_of_lt {p : ℕ} [Fact p.Prime] {X : Type}
    {F G : MvPowerSeries X ℂ_[p]}
    (hF : ∀ α : X →₀ ℕ, α.degree < p → ‖MvPowerSeries.coeff α F‖ ≤ 1)
    (hG : ∀ α : X →₀ ℕ, α.degree < p → ‖MvPowerSeries.coeff α G‖ ≤ 1)
    {α : X →₀ ℕ} (hα : α.degree < p) :
    ‖MvPowerSeries.coeff α (F * G)‖ ≤ 1 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ab hab ↦ ?_
  have hsum : ab.1.degree + ab.2.degree = α.degree := by
    have hadd : ab.1 + ab.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
    rw [← hadd]
    change ab.1.sum (fun _ k ↦ k) + ab.2.sum (fun _ k ↦ k) = (ab.1 + ab.2).sum (fun _ k ↦ k)
    exact (Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).symm
  exact norm_mul_le_one_of_le_one (hF ab.1 (by omega)) (hG ab.2 (by omega))

lemma norm_coeff_pow_le_one_of_lt {p : ℕ} [Fact p.Prime] {X : Type}
    {F : MvPowerSeries X ℂ_[p]}
    (hF : ∀ α : X →₀ ℕ, α.degree < p → ‖MvPowerSeries.coeff α F‖ ≤ 1) (m : ℕ) :
    ∀ α : X →₀ ℕ, α.degree < p → ‖MvPowerSeries.coeff α (F ^ m)‖ ≤ 1 := by
  classical
  induction m with
  | zero =>
    intro α _
    rw [pow_zero, MvPowerSeries.coeff_one]
    split_ifs
    · simp
    · simp
  | succ m ih =>
    intro α hα
    rw [pow_succ]
    exact norm_coeff_mul_le_one_of_lt ih hF hα

lemma norm_coeff_prod_le_one_of_lt {p : ℕ} [Fact p.Prime] {X ι : Type}
    (s : Finset ι) {F : ι → MvPowerSeries X ℂ_[p]}
    (hF : ∀ i ∈ s, ∀ α : X →₀ ℕ, α.degree < p → ‖MvPowerSeries.coeff α (F i)‖ ≤ 1) :
    ∀ α : X →₀ ℕ, α.degree < p → ‖MvPowerSeries.coeff α (∏ i ∈ s, F i)‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro α _
    rw [Finset.prod_empty, MvPowerSeries.coeff_one]
    split_ifs
    · simp
    · simp
  | insert i s hi ih =>
    intro α hα
    rw [Finset.prod_insert hi]
    exact norm_coeff_mul_le_one_of_lt
      (hF i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)) hα

lemma norm_coeff_subst_valRing_le_one_of_lt {p : ℕ} [Fact p.Prime] {Z : Type} [Fintype Z]
    (F : MvPowerSeries Z (valRingCp p)) (G : Z → MvPowerSeries Z ℂ_[p])
    (hG0 : ∀ y : Z, MvPowerSeries.constantCoeff (G y) = 0)
    (hG_le : ∀ (y : Z) (β : Z →₀ ℕ), β.degree < p → ‖MvPowerSeries.coeff β (G y)‖ ≤ 1)
    {α : Z →₀ ℕ} (hα : α.degree < p) :
    ‖MvPowerSeries.coeff α ((F.map (valRingCp p).subtype).subst G)‖ ≤ 1 := by
  classical
  have hG : MvPowerSeries.HasSubst G := hasSubst_of_constantCoeff_zero hG0
  have h_coeff : MvPowerSeries.coeff α ((F.map (valRingCp p).subtype).subst G) =
      ∑ d ∈ (Finsupp.finite_of_degree_le α.degree).toFinset,
        ((MvPowerSeries.coeff d F : valRingCp p) : ℂ_[p]) *
          MvPowerSeries.coeff α (d.prod fun y k ↦ (G y) ^ k) := by
    rw [MvPowerSeries.coeff_subst hG]
    rw [finsum_eq_sum_of_support_subset _ (s := (Finsupp.finite_of_degree_le α.degree).toFinset)]
    · refine Finset.sum_congr rfl fun d _ ↦ by
        simp [MvPowerSeries.coeff_map, smul_eq_mul]
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      change d.degree ≤ α.degree
      by_contra h_gt
      push Not at h_gt
      have h_zero : MvPowerSeries.coeff α (d.prod fun y k ↦ (G y) ^ k) = 0 :=
        JetModuleCriterion.coeff_monomial_prod_eq_zero_of_degree_lt hG0 d h_gt
      exact hd (by rw [h_zero, smul_zero])
  rw [h_coeff]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ ↦ ?_
  refine norm_mul_le_one_of_le_one (MvPowerSeries.coeff d F).2 ?_
  rw [Finsupp.prod]
  exact norm_coeff_prod_le_one_of_lt d.support
    (fun y _ β hβ ↦ norm_coeff_pow_le_one_of_lt (hG_le y) (d y) β hβ) α hα

lemma norm_coeff_rename_le_one_of_lt {p : ℕ} [Fact p.Prime] {X Y : Type} [Fintype X]
    (f : X → Y) (hf : Function.Injective f) {F : MvPowerSeries X ℂ_[p]}
    (hF : ∀ α : X →₀ ℕ, α.degree < p → ‖MvPowerSeries.coeff α F‖ ≤ 1)
    {β : Y →₀ ℕ} (hβ : β.degree < p) :
    ‖MvPowerSeries.coeff β (MvPowerSeries.rename f F)‖ ≤ 1 := by
  classical
  have : Filter.TendstoCofinite f := ⟨hf.tendsto_cofinite⟩
  rw [MvPowerSeries.coeff_rename]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun α hα ↦ ?_
  have h_map : Finsupp.mapDomain f α = β := by
    simpa using hα
  have h_deg : α.degree = β.degree := by
    rw [← h_map]
    change α.sum (fun _ k ↦ k) = (Finsupp.mapDomain f α).sum (fun _ k ↦ k)
    exact (Finsupp.sum_mapDomain_index (h := fun _ k ↦ k) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).symm
  exact hF α (h_deg ▸ hβ)

end PadicCoefficients

section Constructor

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  (P : Parameters k) (s : ℕ) (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
  (a : ℂ) (ha : a ≠ 0) (s_upper : P.Φ s → ℂ) (hs_upper : ∀ τ : P.Φ s, s_upper τ ≠ 0)
  (U₀ : MvPowerSeries (P.Φ s) K₀) (hU₀ : MvPowerSeries.constantCoeff U₀ ≠ 0)
  (X₀ : P.Φ s → MvPowerSeries (P.Φ s) K₀)
  (hX₀ : ∀ τ : P.Φ s, MvPowerSeries.constantCoeff (X₀ τ) = 0)
  (hX_lin : IsUnit (Matrix.of fun τ τ' : P.Φ s ↦
    MvPowerSeries.coeff (Finsupp.single τ' 1) (X₀ τ)).det)
  (frame_one : ∃ F₁ : MvPowerSeries (P.Φ s × Unit) K₀, F₁.map K₀.val.toRingHom =
    a • (stdSpace (P.E s) Unit).jetSeriesPi s_upper (stdSpace (P.E s) Unit).vacElem)
  (upper :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space (P.E s) n ε) [V.IsStd] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {δ : 𝓞 P.F} {M : ℕ}, M ≠ 0 → δ * star δ = (M : 𝓞 P.F) →
    ¬ p ∣ M → ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k →
    ∀ {x : n → 𝔸f (P.E s)},
      (∀ (i : n) (w : FinPlace (P.E s)), ↑p ∈ w.asIdeal →
        Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s))
          (algebraMap P.F (P.E s) (δ : P.F)) * x i)) ≤ 1) →
      ∃ H : MvPowerSeries (P.Φ s × n) (valRingCp p),
        ((a ^ Fintype.card n • V.jetSeriesPi
            (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_upper τ)
            (V.finHeisenbergOp x V.vacElem)).map ιₚ) =
          (∏ i : n, (MvPowerSeries.rename (fun τ ↦ (τ, i))
            (U₀.map (ιₚ.comp K₀.val.toRingHom))) ^ M) *
          (H.map (valRingCp p).subtype).subst
            (fun y : P.Φ s × n ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2))
              ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom))))
  (level :
    ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ →
    (p = p₀ ∨ p = p₁) →
    SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
    β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
    Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
    ∀ (𝔪 : Modulus (P.E s)),
      𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
      ∀ (D : ℕ), 3 * D + 2 ≤ min p₀ p₁ →
      ∀ (c_v : ℂ_[p]), ‖c_v‖ = 1 →
        let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
        let c_ratio : ℂ_[p] := c_v / ιₚ D_β
        let f_pow : MvPowerSeries (P.Φ s × Fin 12 × Unit) ℂ_[p] :=
          ∏ b : Fin 12, MvPowerSeries.rename (fun τ ↦ (τ, b, ()))
            ((U₀.map (ιₚ.comp K₀.val.toRingHom)) ^ (p₀ * p₁))
        let X_12 : P.Φ s × Fin 12 × Unit → MvPowerSeries (P.Φ s × Fin 12 × Unit) ℂ_[p] :=
          fun y ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ()))
            ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom))
        Submodule.span (valRingCp p)
          (Set.range fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
            JetModuleCriterion.jetTrunc D
              (((a ^ 12 • ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
                  (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
                  (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12))
                    𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ))) =
        Submodule.map
          ((LinearMap.lsmul ℂ_[p] (JetModuleCriterion.JetSpace (P.Φ s × Fin 12 × Unit) D ℂ_[p])
            (c_ratio ^ 12)).restrictScalars (valRingCp p))
          (JetModuleCriterion.jetFrameLattice (R := valRingCp p) D f_pow (T := X_12)
            (fun y ↦ by
              change MvPowerSeries.constantCoeff
                (MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ()))
                  ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom))) = 0
              rw [MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map, hX₀, map_zero])))
  (split_unit :
    ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p],
    SplitsCompletely (P.E s) p →
    ‖ιₚ (K₀.val (MvPowerSeries.constantCoeff U₀))‖ = 1 ∧
    (∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (K₀.val (MvPowerSeries.coeff α U₀))‖ ≤ 1) ∧
    (∀ (τ : P.Φ s) (α : P.Φ s →₀ ℕ), α.degree < p →
      ‖ιₚ (K₀.val (MvPowerSeries.coeff α (X₀ τ)))‖ ≤ 1) ∧
    ‖ιₚ (K₀.val (Matrix.of fun τ τ' : P.Φ s ↦
      MvPowerSeries.coeff (Finsupp.single τ' 1) (X₀ τ)).det)‖ = 1)
  (h_split : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ SplitsCompletely (P.E s) p)
  (torsion_readings :
    ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
      ‖ιₚ (ratShift γ
        (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ 1)

omit [NumberField K₀] in
include hX₀ upper split_unit h_split in
/-- **Clause (iii) of `frame` from the fields `upper` and `split_unit`.** For every finite
translate `x` the jets of `a ^ n • (translate of the vacuum by x)` have algebraic coefficients.
At a large prime `p` that splits completely in `E`, is prime to the denominators of `x` and is
larger than the degree of the coefficient, `upper` (with `δ = 1`) writes the series as a product
of the unit and an integral series in the coordinates, and `split_unit` makes the coefficients
of degree less than `p` of both integral at every place above `p`; a complex number whose
conjugates are all `p`-integral is algebraic. -/
theorem isAlgebraic_coeff_finHeisenbergOp_of_upper
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd]
    (x : n → 𝔸f (P.E s)) (α : P.Φ s × n →₀ ℕ) :
    IsAlgebraic ℚ (MvPowerSeries.coeff α
      ((a ^ Fintype.card n) • V.jetSeriesPi s_upper (V.finHeisenbergOp x V.vacElem))) := by
  classical
  -- Collect the finitely many places where some coordinate `x i` is non-integral.
  have h_fin_bad (i : n) : {w : FinPlace (P.E s) | ¬ Valued.v (evalAt w (x i)) ≤ 1}.Finite :=
    Filter.eventually_cofinite.1 (x i).2
  let S_bad : Finset (FinPlace (P.E s)) :=
    Finset.univ.biUnion fun i : n ↦ (h_fin_bad i).toFinset
  let B : ℕ := max (max α.degree (P.q₁ s))
    (max P.d (max (NumberField.discr k).natAbs (S_bad.sup fun w ↦ w.q)))
  obtain ⟨p, hp_gt, hp_prime, hsplit⟩ := h_split B
  have : Fact p.Prime := ⟨hp_prime⟩
  have hα_lt : α.degree < p := by omega
  have hp_q₁ : ¬ p ∣ P.q₁ s := Nat.not_dvd_of_pos_of_lt (NeZero.pos (P.q₁ s)) (by omega)
  have hpd : p ≠ P.d := by omega
  have hp_disc : ¬ (p : ℤ) ∣ NumberField.discr k := by
    intro h
    have h1 : p ∣ (NumberField.discr k).natAbs := Int.natCast_dvd.1 h
    have hpos : 0 < (NumberField.discr k).natAbs := Int.natAbs_pos.2 (NumberField.discr_ne_zero k)
    have h2 := Nat.le_of_dvd hpos h1
    omega
  have hx_int (i : n) (w : FinPlace (P.E s)) (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal) :
      Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s))
        (algebraMap P.F (P.E s) ((1 : 𝓞 P.F) : P.F)) * x i)) ≤ 1 := by
    simp only [map_one, one_mul]
    by_contra h_gt
    have hw_bad : w ∈ S_bad :=
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, (h_fin_bad i).mem_toFinset.2 h_gt⟩
    have hw_q_le : w.q ≤ B := le_trans (Finset.le_sup (f := fun u : FinPlace (P.E s) ↦ u.q) hw_bad)
      (by omega)
    have hp_le_q : p ≤ w.q := by
      rw [hsplit.q_eq hw]
    omega
  refine New.isAlgebraic_of_norm_complexToCp_le (ℓ := p) (c := 1) fun ι ↦ ?_
  let _ : PadicPlace p := ⟨complexToCp ι⟩
  obtain ⟨H, hH⟩ := upper V (δ := 1) (M := 1) one_ne_zero (by simp)
    (fun h ↦ hp_prime.ne_one (Nat.dvd_one.1 h)) hp_q₁ hpd hp_disc hx_int
  obtain ⟨-, hU_le, hX_le, -⟩ := split_unit hsplit
  have h_eq : ((a ^ Fintype.card n • V.jetSeriesPi s_upper
      (V.finHeisenbergOp x V.vacElem)).map ιₚ) =
      (∏ i : n, MvPowerSeries.rename (fun τ ↦ (τ, i)) (U₀.map (ιₚ.comp K₀.val.toRingHom))) *
      (H.map (valRingCp p).subtype).subst
        (fun y : P.Φ s × n ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2))
          ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom))) := by
    simpa only [star_one, OneMemClass.coe_one, map_one, one_mul, pow_one] using hH
  change ‖ιₚ (MvPowerSeries.coeff α _)‖ ≤ 1
  rw [← MvPowerSeries.coeff_map, h_eq]
  refine norm_coeff_mul_le_one_of_lt (fun β hβ ↦ ?_) (fun β hβ ↦ ?_) hα_lt
  · refine norm_coeff_prod_le_one_of_lt Finset.univ (fun i _ γ hγ ↦ ?_) β hβ
    refine norm_coeff_rename_le_one_of_lt (fun τ ↦ (τ, i)) (fun _ _ h ↦ (Prod.mk.inj h).1)
      (fun δ hδ ↦ ?_) hγ
    rw [MvPowerSeries.coeff_map]
    exact hU_le δ hδ
  · refine norm_coeff_subst_valRing_le_one_of_lt H _ (fun y ↦ ?_) (fun y γ hγ ↦ ?_) hβ
    · rw [MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map, hX₀, map_zero]
    · refine norm_coeff_rename_le_one_of_lt (fun τ' ↦ (τ', y.2)) (fun _ _ h ↦ (Prod.mk.inj h).1)
        (fun δ hδ ↦ ?_) hγ
      rw [MvPowerSeries.coeff_map]
      exact hX_le y.1 δ hδ

include ha hs_upper hU₀ hX_lin frame_one upper level split_unit h_split torsion_readings

/-- **The theta model from the rank-one frame over a base field.**
Given clause (i) of `frame` in rank one over a number field `K₀` (the jets of the rank-one vacuum
have coefficients in `K₀`), the fields `upper`, `level` (for content of norm one) and `split_unit`
for a formal unit `U₀` and coordinate change `X₀` over `K₀`, field 5 (`torsion_readings`), and
arbitrarily large primes that split completely in `E`, there is a theta model with scalar `a`,
profile `s_upper` and primitive content `v = 1`. Its coefficient field `K` is `K₀` with the
finitely many two-torsion readings adjoined, and its `U`, `X` are `U₀`, `X₀` read in `K`. The
field `frame` (clause (i) in all ranks, clauses (ii) and (iii)) and the data `v`, `hv_ne` are
constructed, not assumed. -/
theorem _root_.ERH.ThetaModel.exists_of_torsion_readings :
    ∃ M : ERH.ThetaModel P s, M.a = a ∧ M.s_upper = s_upper ∧ M.v = 1 ∧ K₀ ≤ M.K ∧
      M.U.map M.K.val.toRingHom = U₀.map K₀.val.toRingHom ∧
      ∀ τ : P.Φ s, (M.X τ).map M.K.val.toRingHom = (X₀ τ).map K₀.val.toRingHom := by
  classical
  obtain ⟨K, hK_nf, hle, h_two⟩ :=
    exists_numberField_twoTorsion_readings P s a K₀ (fun γ ↦ torsion_readings 2 γ)
  let j : K₀ →+* K := (IntermediateField.inclusion hle).toRingHom
  have hj : K.val.toRingHom.comp j = K₀.val.toRingHom := rfl
  have hmap_val {σ : Type} (f : MvPowerSeries σ K₀) :
      (f.map j).map K.val.toRingHom = f.map K₀.val.toRingHom := by
    rw [MvPowerSeries.map_map, hj]
  have hmap {σ R : Type} [CommRing R] (g : ℂ →+* R) (f : MvPowerSeries σ K₀) :
      (f.map j).map (g.comp K.val.toRingHom) = f.map (g.comp K₀.val.toRingHom) := by
    rw [MvPowerSeries.map_map, RingHom.comp_assoc, hj]
  have hmat : (Matrix.of fun τ τ' : P.Φ s ↦
        MvPowerSeries.coeff (Finsupp.single τ' 1) ((X₀ τ).map j)) =
      j.mapMatrix (Matrix.of fun τ τ' : P.Φ s ↦
        MvPowerSeries.coeff (Finsupp.single τ' 1) (X₀ τ)) := by
    ext τ τ'
    simp [MvPowerSeries.coeff_map]
  have hdet : (Matrix.of fun τ τ' : P.Φ s ↦
        MvPowerSeries.coeff (Finsupp.single τ' 1) ((X₀ τ).map j)).det =
      j (Matrix.of fun τ τ' : P.Φ s ↦
        MvPowerSeries.coeff (Finsupp.single τ' 1) (X₀ τ)).det := by
    rw [hmat, ← RingHom.map_det]
  refine ⟨
    { K := K
      numberField_K := hK_nf
      a := a
      ha_ne := ha
      s_upper := s_upper
      hs_upper_ne := hs_upper
      v := 1
      hv_ne := one_ne_zero
      U := U₀.map j
      hU₀ := ?hU
      X := fun τ ↦ (X₀ τ).map j
      hX₀ := ?hX
      hX_lin := ?hlin
      frame := ⟨?hone, h_two, ?hthree⟩
      upper := ?hupper
      level := ?hlevel
      split_unit := ?hsplit
      torsion_readings := torsion_readings }, rfl, rfl, rfl, hle, hmap_val U₀,
    fun τ ↦ hmap_val (X₀ τ)⟩
  case hU =>
    rw [MvPowerSeries.constantCoeff_map]
    exact (map_ne_zero j).2 hU₀
  case hX =>
    intro τ
    rw [MvPowerSeries.constantCoeff_map, hX₀ τ, map_zero]
  case hlin =>
    rw [hdet]
    exact hX_lin.map j
  case hone =>
    intro n _ _ ε V _
    obtain ⟨F_K, hF_K⟩ := exists_jetSeriesPi_vacElem_of_rank_one V s_upper a K₀ frame_one
    exact ⟨F_K.map j, by rw [hmap_val, hF_K]⟩
  case hthree =>
    intro n _ _ ε V _ x α
    exact isAlgebraic_coeff_finHeisenbergOp_of_upper P s K₀ a s_upper U₀ X₀ hX₀ upper split_unit
      h_split V x α
  case hupper =>
    intro n _ _ ε V _ p _ _ δ M hM hδ hpM hpq hpd hdisc x hx
    obtain ⟨H, hH⟩ := upper V hM hδ hpM hpq hpd hdisc hx
    exact ⟨H, by simpa only [hmap] using hH⟩
  case hlevel =>
    intro p _ _ β p₀ p₁ hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 D hD c_v hc_v_le hc_v_eq
    have hc_v_norm : ‖c_v‖ = 1 := by
      have h1_le : 1 ≤ ‖c_v‖ := by
        have h1 := hc_v_le 1 (FractionalIdeal.one_mem_one _)
        simpa using h1
      obtain ⟨x, hx_mem, hx_eq⟩ := hc_v_eq
      obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 K))).1 hx_mem
      have hx_le : ‖ιₚ (K.val (algebraMap (𝓞 K) K r))‖ ≤ 1 := by
        have hint : IsIntegral ℤ (K.val (algebraMap (𝓞 K) K r)) :=
          r.2.map K.val.toRingHom.toIntAlgHom
        exact New.norm_iota_le_one_of_isIntegral hint p
      exact le_antisymm (hx_eq ▸ hx_le) h1_le
    simpa only [hmap] using
      level hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 D hD c_v hc_v_norm
  case hsplit =>
    intro p _ _ hsplit
    obtain ⟨h1, h2, h3, h4⟩ := split_unit hsplit
    refine ⟨?_, fun α hα ↦ ?_, fun τ α hα ↦ ?_, ?_⟩
    · rw [MvPowerSeries.constantCoeff_map]
      exact h1
    · rw [MvPowerSeries.coeff_map]
      exact h2 α hα
    · rw [MvPowerSeries.coeff_map]
      exact h3 τ α hα
    · rw [hdet]
      exact h4

omit torsion_readings in
/-- **The theta model of a cubical section.** Let `F = a • θ_vac` be the vacuum theta function
read on a cubical model over the integers of a field `L` through torsion charts `D` (so that all
its rational readings are integral, `CubicalFibreModel.torsion_readings`). Given clause (i) of
`frame` in rank one and the fields `upper`, `level`, `split_unit` over a number field `K₀`, and
arbitrarily large primes that split completely in `E`, there is a theta model with `F_vac = F`,
scalar `a`, profile `s_upper` and primitive content `v = 1`; field 5, the field `frame` and the
content data are constructed from the model. -/
theorem _root_.ERH.VacuumDescent.CubicalFibreModel.exists_thetaModel_of_cubicalSection
    {L : Type} [Field L] {σ : L →+* ℂ}
    {model : ERH.VacuumDescent.CubicalFibreModel (AlgebraicGeometry.Spec (CommRingCat.of (𝓞 L)))}
    {S : model.chart → PointFn model.X} (hS : model.line.IsSection S)
    {F : (P.Φ s × Unit → ℂ) → ℂ} (D : model.TorsionCharts (E := P.E s) σ F S)
    (hF : F = a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) :
    ∃ M : ERH.ThetaModel P s, M.F_vac = F ∧ M.a = a ∧ M.s_upper = s_upper ∧ M.v = 1 ∧ K₀ ≤ M.K ∧
      M.U.map M.K.val.toRingHom = U₀.map K₀.val.toRingHom ∧
      ∀ τ : P.Φ s, (M.X τ).map M.K.val.toRingHom = (X₀ τ).map K₀.val.toRingHom := by
  obtain ⟨M, hMa, h⟩ := ERH.ThetaModel.exists_of_torsion_readings P s K₀ a ha s_upper hs_upper
    U₀ hU₀ X₀ hX₀ hX_lin frame_one upper level split_unit h_split
    (ERH.VacuumDescent.CubicalFibreModel.torsion_readings P s a hS D hF)
  exact ⟨M, by rw [hF, ERH.ThetaModel.F_vac, hMa], hMa, h⟩

end Constructor

end Parameters

end New

namespace ERH.VacuumDescent.CubicalFibreModel

open AlgebraicGeometry NumberField New New.Space

/-- **The vacuum fields of the physical model, on the half-ideal lattice.** Let `F` be a nonzero
theta function for the half-ideal lattice `P.halfIdealLattice s Unit = (I⁻¹)`, `I =
P.halfIdealDenom s` (the period lattice of `ℂ^Φ / Φ(I⁻¹)`; it is the dictionary lattice by
`New.Parameters.idealLattice_eq_halfIdealLattice`), read on a cubical model through torsion charts.
Then `F = a • θ_vac` for a nonzero scalar `a`, every rational reading of `F` is integral at every
place (field 5 of `ERH.ThetaModel`), and every number field `K₀` lies in a number field containing
all the readings of `F` at the two-torsion of the half-ideal lattice (clause (ii) of `frame`). -/
theorem exists_vacuumFields_of_halfIdeal_cubicalSection {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {L : Type} [Field L] {σ : L →+* ℂ} {model : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    {S : model.chart → PointFn model.X} (hS : model.line.IsSection S)
    {F : (P.Φ s × Unit → ℂ) → ℂ} (hne : F ≠ 0)
    (hθ : IsThetaFunction (P.halfIdealLattice s Unit) F)
    (D : model.TorsionCharts (E := P.E s) σ F S) :
    ∃ a : ℂ, a ≠ 0 ∧
      F = a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
        ‖ιₚ (ratShift γ F 0)‖ ≤ 1) ∧
      ∀ (K₀ : IntermediateField ℚ ℂ) [NumberField K₀],
        ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ K₀ ≤ K ∧
          ∀ γ₂ : Unit → P.E s, (2 : ℕ) • γ₂ ∈ P.halfIdealLattice s Unit →
            ratShift γ₂ F 0 ∈ K := by
  obtain ⟨a, ⟨ha, rfl⟩, -⟩ := existsUnique_vacuumScalar_of_isThetaFunction hne
    ((P.isThetaFunction_idealLattice_iff F).2 hθ)
  have h5 := torsion_readings P s a hS D rfl
  refine ⟨a, ha, rfl, h5, fun K₀ _ ↦ ?_⟩
  obtain ⟨K, hK, hle, h2⟩ :=
    New.Parameters.exists_numberField_twoTorsion_readings P s a K₀ (fun γ ↦ h5 2 γ)
  exact ⟨K, hK, hle, fun γ₂ hγ₂ ↦
    h2 γ₂ ((New.Parameters.idealLattice_eq_halfIdealLattice (P := P) (s := s) Unit) ▸ hγ₂)⟩

end ERH.VacuumDescent.CubicalFibreModel
