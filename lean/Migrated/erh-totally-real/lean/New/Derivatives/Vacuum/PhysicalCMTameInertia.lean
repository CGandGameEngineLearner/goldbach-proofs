import Lib.ClassField.Local.ArtinMap
import Lib.Shimura.AbelianScheme.DivisionCongruence
import New.Derivatives.Vacuum.PhysicalCMDivisionGalois

/-! # Potentially unramified division points on the marked CM variety

After the first division level is rational, tame inertia at each higher
level is cyclic, with exponent at most the residue cardinality minus one.
The bound is independent of the level, so a single finite extension
kills inertia on all levels at once.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory New New.Variety NumberField Filter
open scoped Topology
namespace ERH.CMReduction

private theorem bounded_cyclic_tower {Γ : Type} [Group Γ] {M : ℕ → Type} [∀ n, Monoid (M n)]
    (ρ : ∀ n, Γ →* M n) (res : ∀ n b, n ≤ b → ∀ g h, ρ b g = ρ b h → ρ n g = ρ n h)
    (H : Subgroup Γ) (γ : Γ) {d : ℕ}
    (cyclic : ∀ n g, g ∈ H → ∃ i < d, ρ n g = ρ n (γ ^ i)) :
    ∃ N, ∀ g ∈ H, ρ N g = 1 → ∀ n, ρ n g = 1 := by
  classical
  have test (r : Fin d) : ∃ N, ρ N (γ ^ r.val) = 1 → ∀ n, ρ n (γ ^ r.val) = 1 := by
    by_cases h : ∀ n, ρ n (γ ^ r.val) = 1
    · exact ⟨0, fun _ ↦ h⟩
    · obtain ⟨n, hn⟩ := not_forall.mp h
      exact ⟨n, fun h ↦ (hn h).elim⟩
  choose b control using test
  let N := ∑ r, b r
  refine ⟨N, fun g hg hN n ↦ ?_⟩
  obtain ⟨i,hi,eqn⟩ := cyclic (max N n) g hg
  let r : Fin d := ⟨i,hi⟩
  have low := res N _ (le_max_left N n) _ _ eqn
  have eb : ρ (b r) (γ ^ r.val) = ρ (b r) 1 := by
    apply res _ N (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))
    exact low.symm.trans (hN.trans (map_one _).symm)
  exact (res n _ (le_max_right N n) _ _ eqn).trans (control r (eb.trans (map_one _)) n)

private theorem eventually_restrictScalars {K L : Type} [Field K] [Field L] [Algebra K L]
    (T : IntermediateField K L) [FiniteDimensional K T] {p : Gal(L/K) → Prop}
    (hp : ∀ᶠ g in 𝓝 1, p g) : ∀ᶠ h : Gal(L/T) in 𝓝 1, p (h.restrictScalars K) := by
  obtain ⟨D,fin,fixed⟩ := (krullTopology_mem_nhds_one_iff K L _).mp hp
  let U := T ⊔ D
  let V := IntermediateField.extendScalars (show T ≤ U from le_sup_left)
  have : FiniteDimensional K U := IntermediateField.finiteDimensional_sup _ _
  have : FiniteDimensional K V := inferInstanceAs (FiniteDimensional K U)
  have : FiniteDimensional T V := Module.Finite.right K T V
  filter_upwards [V.fixingSubgroup_isOpen.mem_nhds V.fixingSubgroup.one_mem] with g hg
  apply fixed
  exact (D.mem_fixingSubgroup_iff _).mpr fun x hx ↦ (V.mem_fixingSubgroup_iff g).mp hg x
    (show x ∈ U from (show D ≤ U from le_sup_right) hx)

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)

/-- Over one finite extension at each finite place, inertia fixes all
prime-power division points of the specified number-field group. The
auxiliary integer need only be positive and a unit at the chosen place. -/
theorem physicalDivision_potentially_unramified {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p)
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) X.hom)
    [Algebra K Ω] [IsAlgClosure K Ω] {v : FinPlace K} {A : ClosurePlace} (hA : IsPlaceOver A v)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (unit : A.valuation (ℓ : Ω) = 1) :
    ∃ T : IntermediateField K Ω, FiniteDimensional K T ∧
      ∀ g : Gal(Ω/T), g ∈ inertiaGroup Gal(Ω/T) A →
        ∀ n, divisionGalois (O := 𝓞 (P.E s)) X (ℓ ^ (n+1)) (g.restrictScalars K) = 1 := by
  classical
  let O := 𝓞 (P.E s)
  let f (m : ℕ) := divisionGalois (O := O) X m (L := Ω)
  have cont (m : ℕ) (hm : 0 < m) : ∀ᶠ g in 𝓝 1, f m g = 1 :=
    (physicalDivision_galois P s hp dim Ω m hm).2
  obtain ⟨T,fin,first⟩ := (krullTopology_mem_nhds_one_iff K Ω _).mp (cont ℓ hℓ)
  have : NumberField T := NumberField.of_module_finite K T
  have : IsGalois K Ω := {}
  obtain ⟨w,hw⟩ := exists_isPlaceOver_of_val_ne_one T (x := (v.q : Ω))
    (Nat.cast_ne_zero.mpr v.one_lt_q.ne_zero) hA.valuation_q_lt_one.ne
  let inc : Gal(Ω/T) →* Gal(Ω/K) := AlgEquiv.restrictScalarsHom K
  let ρ (n : ℕ) := (f (ℓ ^ (n+1))).comp inc
  have cyclic (n : ℕ) (g : Gal(Ω/T)) (hg : g ∈ inertiaGroup Gal(Ω/T) A) :
      ∃ i < w.q-1, ρ n g = ρ n (hw.tameGenerator.val ^ i) := by
    have comm (g h : Gal(Ω/T)) : Commute (ρ n g) (ρ n h) := by
      have scalar := (physicalDivision_galois P s hp dim Ω _ (pow_pos hℓ (n+1))).1
      obtain ⟨a,ha⟩ := scalar (inc g)
      obtain ⟨b,hb⟩ := scalar (inc h)
      apply LinearMap.ext
      intro x
      change f _ (inc g) (f _ (inc h) x) = f _ (inc h) (f _ (inc g) x)
      change ∀ x, f _ (inc g) x = a • x at ha
      change ∀ x, f _ (inc h) x = b • x at hb
      simp only [ha,hb,smul_comm a b]
    have near : ∀ᶠ g : Gal(Ω/T) in 𝓝 1, g ∈ inertiaGroup Gal(Ω/T) A → ρ n g = 1 :=
      (eventually_restrictScalars T (cont _ (pow_pos hℓ _))).mono fun _ h _ ↦ h
    have expn (g : Gal(Ω/T)) : ρ n g ^ (ℓ ^ n) = 1 :=
      divisionGalois_pow_eq_one X (first (T.fixingSubgroupEquiv.symm g).2) n
    have tame := hw.tame_inertia (ρ n) near
      (show A.valuation ((ℓ ^ n : ℕ) : Ω) = 1 by rw [Nat.cast_pow,map_pow,unit,one_pow])
      (fun g _ ↦ expn g)
    obtain ⟨i,hi⟩ := (tame ⟨g,hg⟩).1
    let γ := hw.tameGenerator.val
    obtain ⟨φ,hφ⟩ := hw.exists_isFrob Gal(Ω/T)
    have frob := (tame hw.tameGenerator).2 w.q φ hφ
    have eqp : ρ n γ = ρ n γ ^ w.q := by
      calc
        ρ n γ = ρ n γ * (ρ n φ * ρ n φ⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]
        _ = ρ n (φ * γ * φ⁻¹) := by rw [map_mul, map_mul, (comm φ γ).eq, mul_assoc]
        _ = _ := frob
    have prev : ρ n γ ^ (w.q-1) = 1 := by
      have hq : w.q - 1 + 1 = w.q := Nat.sub_add_cancel w.one_lt_q.le
      have E := congrArg (fun x ↦ x * ρ n γ⁻¹) eqp.symm
      have step : ρ n γ ^ w.q = ρ n γ ^ (w.q-1) * ρ n γ := (congrArg (fun b : ℕ ↦ ρ n γ ^ b) hq.symm).trans (pow_succ _ _)
      simpa only [step, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] using E
    exact ⟨i % (w.q-1),Nat.mod_lt _ (by have := w.one_lt_q; omega),
      hi.trans ((pow_eq_pow_mod i prev).trans (map_pow _ _ _).symm)⟩
  obtain ⟨N,all⟩ := bounded_cyclic_tower ρ (fun n b nb g h eqn ↦
    divisionGalois_eq_of_dvd X (pow_dvd_pow ℓ (Nat.succ_le_succ nb)) eqn)
    _ _ cyclic
  obtain ⟨D,fdD,fixed⟩ := (krullTopology_mem_nhds_one_iff K Ω _).mp
    (cont (ℓ ^ (N+1)) (pow_pos hℓ _))
  let U := T ⊔ D
  refine ⟨U,IntermediateField.finiteDimensional_sup _ _,fun g hg ↦ ?_⟩
  let j := (IntermediateField.inclusion (show T ≤ U from le_sup_left)).toRingHom
  let h : Gal(Ω/T) := { g.toRingEquiv with
    commutes' := fun x ↦ g.commutes (j x) }
  apply all h hg
  exact fixed ((D.mem_fixingSubgroup_iff _).mpr fun x hx ↦ g.commutes ⟨x,(show D ≤ U from le_sup_right) hx⟩)

/-- At every prime of the same descended group that has the cofinite good
open, choose a prime-to-residue-characteristic auxiliary prime and one
finite extension killing inertia on the entire tower of its division points. -/
theorem exists_cmVariety_good_open_potentially_unramified :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (X : Over (Spec (.of K)))
      (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 (P.E s)) X)
      (p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X),
      IsGroupBaseChange (R := 𝓞 (P.E s)) _ p ∧
      ∃ (W : (Spec (.of (𝓞 K))).Opens) (_ : Algebra K Ω),
        (W : Set (Spec (.of (𝓞 K))))ᶜ.Finite ∧
        (∀ v : FinPlace K, (⟨v.asIdeal,v.isPrime⟩ : PrimeSpectrum (𝓞 K)) ∈ W →
          ModelDescent.HasCompleteGoodModelAt X v) ∧
        ∀ v : FinPlace K, ∃ ℓ : ℕ, ℓ.Prime ∧ (placeOver v).valuation (ℓ : Ω) = 1 ∧
          ∃ T : IntermediateField K Ω, FiniteDimensional K T ∧
            ∀ g : Gal(Ω/T), g ∈ inertiaGroup Gal(Ω/T) (placeOver v) →
              ∀ n, divisionGalois (O := 𝓞 (P.E s)) X (ℓ ^ (n+1)) (g.restrictScalars K) = 1 := by
  obtain ⟨K,_,X,_,_,p,hp,_,W,_,_,_,_,_,_,_,finite,good⟩ :=
    VacuumDescent.CubicalFibreModel.exists_cmVariety_integral_good_open P s
  let _ := (IsAlgClosed.lift : K →ₐ[ℚ] Ω).toRingHom.toAlgebra
  have : IsAlgClosure K Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  have : IsSchemeTheoreticallyDominant (specMap K.val.toRingHom) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ K.val.injective
  have dim := ModelDescent.relativeDimension_of_complex_fibre X hp.isPullback (P.smoothOfRelativeDimension_cmVariety s)
  refine ⟨K,inferInstance,X,inferInstance,inferInstance,p,hp,W,inferInstance,finite,good,fun v ↦ ?_⟩
  have hv := FinPlace.isPlaceOver_placeOver v
  have aux : ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : 𝓞 K) ∉ v.asIdeal := by
    by_cases h : (2 : 𝓞 K) ∈ v.asIdeal
    · refine ⟨3,Nat.prime_three,fun h3 ↦ ?_⟩
      have h1 : (1 : 𝓞 K) ∈ v.asIdeal := by
        have hsub := v.asIdeal.sub_mem h3 h
        norm_num at hsub
        exact hsub
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    · exact ⟨2,Nat.prime_two,h⟩
  obtain ⟨ℓ,prime,unit⟩ := aux
  have hunit := hv.valuation_natCast_eq_one_iff.mpr unit
  exact ⟨ℓ,prime,hunit,physicalDivision_potentially_unramified P s hp dim hv ℓ prime.pos hunit⟩

end ERH.CMReduction
