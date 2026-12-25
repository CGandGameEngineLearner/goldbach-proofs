import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3

/-!
# RayClassPrimes

Existence of infinitely many rational primes `q` represented as `Algebra.norm ℚ (a + m * z)`
for `z ∈ O`, where `O` is an order in a number field `K`, `m > 0`, and `a ∈ O` is invertible
modulo `m * O`.

Uses `PrimeDensity.orthogonality` and `Thesis.assemblyStepLTheory` from `ArithThesis3`.
-/

namespace PrimeResidueSupply

open Filter NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith PrimeDensity CFT
open OAI.NumberTheory.ExtendedRiemannHypothesis

noncomputable section

/-! ## Section 1: Coset Version of `frequently_varpi_mem` -/

lemma frequently_varpi_mem_coset {K : Type} [Field K] [NumberField K]
    (U : Subgroup (Idele K)) (hu : IsOpen (U : Set (Idele K)))
    (hd : Idele.diag.range ≤ U) (g : Idele K) :
    ∃ᶠ v : FinPlace K in cofinite, v.deg = 1 ∧ g⁻¹ * varpi v ∈ U := by
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have : U.FiniteIndex := Idele.finiteIndex hu hd
  let A := Hecke.ann U
  have hpos : 0 < Nat.card A := by
    have hc : Nat.card A = U.index := Hecke.card_ann hu hd
    rw [hc]
    exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have : Finite A := (Nat.card_pos_iff.mp hpos).2
  let t := (Hecke.eval g).comp A.subtype
  have hm := orthogonality A.subtype A.subtype_injective t
  have hne : (Nat.card A : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  refine ((hm.degreeOne (by intro; split <;> simp)).frequently (inv_ne_zero hne)).mono ?_
  intro v hv
  simp only [ite_ne_right_iff] at hv
  refine ⟨hv.1, ?_⟩
  by_contra h
  obtain ⟨ψ, hψ, hne'⟩ := Hecke.separates hu hd h
  have hval := hv.2.1 ⟨ψ, Hecke.mem_ann.mpr hψ⟩
  change ψ (varpi v) = ψ g at hval
  apply hne'
  rw [map_mul, map_inv, hval, inv_mul_cancel₀]
  intro h0
  have h1 := congrArg (fun x => x * ψ g⁻¹) h0
  rw [← map_mul, mul_inv_cancel, map_one, zero_mul] at h1
  exact one_ne_zero h1

/-! ## Section 2: Local Congruence Subgroup at Finite Places -/

private lemma norm_eq_one_of_norm_sub_one_lt_one {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) {x : (Place.fin v).Completion} (hx : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have h1 : x = 1 + (x - 1) := by ring
  rw [h1]
  have hlt : ‖x - 1‖ < ‖(1 : (Place.fin v).Completion)‖ := by simpa using hx
  have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
  rw [norm_one, max_eq_left hx.le] at hmax
  exact hmax

private lemma finite_finPlace_norm_nat_lt_one {K : Type} [Field K] [NumberField K]
    (M : ℕ) (hM : 0 < M) :
    {v : FinPlace K | ‖(M : (Place.fin v).Completion)‖ < 1}.Finite := by
  have hsub : {v : FinPlace K | ‖(M : (Place.fin v).Completion)‖ < 1} ⊆
      ⋃ p ∈ M.primeFactors, {v : FinPlace K | v.resPrime.val = p} := by
    intro v hv
    have habv : v.abv (M : K) < 1 := by
      have heq : ‖(M : (Place.fin v).Completion)‖ = v.abv (M : K) := by
        simpa [Place.abv_fin] using (Place.norm_algebraMap (Place.fin v) (M : K))
      rwa [← heq]
    have hmem : (M : 𝓞 K) ∈ v.asIdeal := by
      have h1 : v.abv ((M : 𝓞 K) : K) < 1 := by simpa using habv
      by_contra hnot
      have habv1 : v.abv ((M : 𝓞 K) : K) = 1 := (v.abv_eq_one_iff (M : 𝓞 K)).mpr hnot
      linarith
    have hdvd : v.resPrime.val ∣ M := by
      have hunder : (M : ℤ) ∈ v.asIdeal.under ℤ := by
        simpa [Ideal.mem_comap] using hmem
      rw [v.under_int, Ideal.mem_span_singleton] at hunder
      exact Int.natCast_dvd_natCast.mp hunder
    exact Set.mem_iUnion₂.mpr ⟨v.resPrime.val, Nat.mem_primeFactors.mpr ⟨v.resPrime.property, hdvd, hM.ne'⟩, rfl⟩
  exact (M.primeFactors.finite_toSet.biUnion fun p _ => FinPlace.finite_resPrime K p).subset hsub

private def localCongrSubgroup {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) (M : ℕ) (hM : 0 < M) : Subgroup (Place.fin v).Completionˣ :=
  if hlt : ‖(M : (Place.fin v).Completion)‖ < 1 then
    { carrier := {u : (Place.fin v).Completionˣ |
        ‖(u : (Place.fin v).Completion) - 1‖ < ‖(M : (Place.fin v).Completion)‖}
      one_mem' := by
        simp only [Set.mem_ofPred_eq, Units.val_one, sub_self, norm_zero]
        exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hM.ne')
      mul_mem' := fun {u w} hu hw => by
        simp only [Set.mem_ofPred_eq] at hu hw ⊢
        have hw1 : ‖(w : (Place.fin v).Completion)‖ = 1 :=
          norm_eq_one_of_norm_sub_one_lt_one v (hw.trans hlt)
        have hsplit : (u * w : (Place.fin v).Completionˣ).val - 1 =
            ((u : (Place.fin v).Completion) - 1) * (w : (Place.fin v).Completion) +
              ((w : (Place.fin v).Completion) - 1) := by
          simp [Units.val_mul]; ring
        rw [hsplit]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hw)
        rw [norm_mul, hw1, mul_one]
        exact hu
      inv_mem' := fun {u} hu => by
        simp only [Set.mem_ofPred_eq] at hu ⊢
        have hu1 : ‖(u : (Place.fin v).Completion)‖ = 1 :=
          norm_eq_one_of_norm_sub_one_lt_one v (hu.trans hlt)
        have hsplit : ((u⁻¹ : (Place.fin v).Completionˣ) : (Place.fin v).Completion) - 1 =
            -((u⁻¹ : (Place.fin v).Completionˣ) : (Place.fin v).Completion) *
              ((u : (Place.fin v).Completion) - 1) := by
          rw [Units.val_inv_eq_inv_val]
          have hu0 : (u : (Place.fin v).Completion) ≠ 0 := u.ne_zero
          field_simp [hu0]; ring
        rw [hsplit, norm_mul, norm_neg, Units.val_inv_eq_inv_val, norm_inv, hu1, inv_one, one_mul]
        exact hu }
  else
    (Place.fin v).subgroup

private lemma isOpen_localCongrSubgroup {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) (M : ℕ) (hM : 0 < M) :
    IsOpen (localCongrSubgroup v M hM : Set (Place.fin v).Completionˣ) := by
  unfold localCongrSubgroup
  split_ifs with hlt
  · exact isOpen_lt (continuous_norm.comp (Units.continuous_val.sub continuous_const)) continuous_const
  · exact (Place.fin v).isOpen_subgroup

private def rayBox {K : Type} [Field K] [NumberField K] (M : ℕ) (hM : 0 < M) :
    Subgroup (Idele K) :=
  Idele.box fun w =>
    match w with
    | .fin v => localCongrSubgroup v M hM
    | .inf v => (Place.Infinity.sign v).ker

private lemma isOpen_rayBox {K : Type} [Field K] [NumberField K] (M : ℕ) (hM : 0 < M) :
    IsOpen (rayBox (K := K) M hM : Set (Idele K)) := by
  apply Idele.isOpen_box
  · intro w
    cases w with
    | fin v => exact isOpen_localCongrSubgroup v M hM
    | inf v => exact Place.Infinity.isOpen_ker_sign v
  · have hfin_div := finite_finPlace_norm_nat_lt_one (K := K) M hM
    have hfin_all : {w : Place K | match w with
        | .fin v => ‖(M : (Place.fin v).Completion)‖ < 1
        | .inf _ => True}.Finite := by
      have h1 : (Place.fin '' {v : FinPlace K | ‖(M : (Place.fin v).Completion)‖ < 1}).Finite :=
        hfin_div.image Place.fin
      have h2 : (Place.inf '' (Set.univ : Set (InfinitePlace K))).Finite :=
        Set.finite_univ.image Place.inf
      refine (h1.union h2).subset fun w hw => ?_
      cases w with
      | fin v => exact Or.inl ⟨v, hw, rfl⟩
      | inf v => exact Or.inr ⟨v, trivial, rfl⟩
    rw [Filter.eventually_cofinite]
    refine hfin_all.subset fun w hw => ?_
    cases w with
    | fin v =>
      by_contra hnot
      have hnot' : ¬ ‖(M : (Place.fin v).Completion)‖ < 1 := hnot
      apply hw
      change (Place.fin v).subgroup ≤ localCongrSubgroup v M hM
      unfold localCongrSubgroup
      rw [dite_eq_right (fun h => absurd h hnot')]
    | inf v => trivial

/-! ## Section 3: Positive Norm from Local Signs -/

private lemma norm_pos_of_forall_sign_eq_one {K : Type} [Field K] [NumberField K]
    {α : Kˣ} (hpos : ∀ v : InfinitePlace K, Place.Infinity.sign v (Idele.diag α (.inf v)) = 1) :
    0 < Algebra.norm ℚ (α : K) := by
  have hreal : (0 : ℝ) < (Algebra.norm ℚ (α : K) : ℝ) := by
    let v₀ : InfinitePlace ℚ := InfinitePlace.mk (Rat.castHom ℂ)
    have hv₀_real : v₀.IsReal := by
      rw [InfinitePlace.isReal_iff]
      ext x; simp [v₀]
    have hprod := Place.prod_norm (K := ℚ) (L := K) (v := Place.inf v₀) (α : K)
    have h1 := congrArg (Place.Infinity.equivReal hv₀_real) hprod
    rw [map_prod] at h1
    have hrhs : Place.Infinity.equivReal hv₀_real
        (algebraMap ℚ (Place.inf v₀).Completion (Algebra.norm ℚ (α : K))) =
        (Algebra.norm ℚ (α : K) : ℝ) := by
      have h1 : algebraMap ℚ (Place.inf v₀).Completion (Algebra.norm ℚ (α : K)) =
          ((Algebra.norm ℚ (α : K) : ℚ) : (Place.inf v₀).Completion) := rfl
      rw [h1, map_ratCast]
    rw [← h1.trans hrhs]
    apply Finset.prod_pos
    rintro ⟨wval, hcom⟩ _
    cases wval with
    | fin u => cases hcom
    | inf u =>
      have heq_norm := Place.Infinity.equivReal_norm hv₀_real hcom
        (algebraMap K (Place.inf u).Completion (α : K))
      have hpos_u : 0 < Algebra.norm ℝ (algebraMap K (Place.inf u).Completion (α : K)) :=
        (Place.Infinity.sign_eq_one u (Idele.diag α (.inf u))).mp (hpos u)
      exact heq_norm.symm ▸ hpos_u
  exact_mod_cast hreal

/-! ## Section 4: Main Ray Class Prime Existence in Number Field Orders -/

theorem exists_prime_norm_in_residue_class {K : Type} [Field K] [NumberField K]
    (M : ℕ) (hM : 0 < M) (a : K) (ha_int : IsIntegral ℤ a)
    (ha_cop : ∀ v : FinPlace K, ‖(M : (Place.fin v).Completion)‖ < 1 → v.abv a = 1)
    (N : ℕ) :
    ∃ (q : ℕ) (α : K), Nat.Prime q ∧ N < q ∧ IsIntegral ℤ α ∧
      IsIntegral ℤ ((α - a) / (M : K)) ∧ Algebra.norm ℚ α = (q : ℚ) := by
  classical
  have hM0 : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let S_fin : Finset (FinPlace K) := (finite_finPlace_norm_nat_lt_one (K := K) M hM).toFinset
  have hmem_S : ∀ v : FinPlace K, v ∈ S_fin ↔ ‖(M : (Place.fin v).Completion)‖ < 1 := fun v => by
    simp [S_fin]
  let g_val : ∀ w : Place K, w.Completionˣ := fun w =>
    match w with
    | .fin v =>
      if hv : ‖(M : (Place.fin v).Completion)‖ < 1 then
        have ha_ne : algebraMap K (Place.fin v).Completion a ≠ 0 := by
          intro h0
          have h1 := ha_cop v hv
          have heq : ‖algebraMap K (Place.fin v).Completion a‖ = v.abv a := by
            simp [Place.abv_fin]
          rw [h0, norm_zero] at heq
          linarith
        (Units.mk0 (algebraMap K (Place.fin v).Completion a) ha_ne)⁻¹
      else 1
    | .inf _ => 1
  let g : Idele K := ∏ v ∈ S_fin, Idele.single (.fin v) (g_val (.fin v))
  have hg_apply : ∀ w : Place K, g w = g_val w := fun w => by
    rw [Idele.prod_apply]
    cases w with
    | inf v =>
      simp only [g_val]
      apply Finset.prod_eq_one
      intro x _
      exact Idele.single_ne (by simp) _
    | fin v =>
      by_cases hv : v ∈ S_fin
      · rw [Finset.prod_eq_single_of_mem v hv (fun x _ hx => Idele.single_ne (by simp [hx.symm]) _),
          Idele.single_same]
      · have hnot : ¬ ‖(M : (Place.fin v).Completion)‖ < 1 := fun h => hv ((hmem_S v).mpr h)
        simp only [g_val, dite_eq_right (fun h => absurd h hnot)]
        apply Finset.prod_eq_one
        intro x hx
        exact Idele.single_ne (by intro heq; exact hv ((Place.fin.inj heq) ▸ hx)) _
  let U : Subgroup (Idele K) := rayBox M hM ⊔ Idele.diag.range
  have hU_open : IsOpen (U : Set (Idele K)) :=
    Subgroup.isOpen_mono le_sup_left (isOpen_rayBox M hM)
  have hfreq := frequently_varpi_mem_coset U hU_open le_sup_right g
  have ht : Tendsto (fun v : FinPlace K => v.resPrime.val) cofinite cofinite :=
    fun _ hs => Set.Finite.preimage' hs fun p _ => FinPlace.finite_resPrime K p
  rw [Nat.cofinite_eq_atTop] at ht
  have hnot_S : ∀ᶠ v : FinPlace K in cofinite, v ∉ S_fin :=
    Filter.eventually_cofinite.mpr (by simp)
  obtain ⟨v₀, ⟨hdeg, hmemU⟩, hgt, hv0_notS⟩ :=
    (hfreq.and_eventually ((ht.eventually (eventually_gt_atTop N)).and hnot_S)).exists
  rw [Subgroup.mem_sup] at hmemU
  obtain ⟨u, hu, _, ⟨α, rfl⟩, heq_id⟩ := hmemU
  -- At every place `w`: `u w * diag α w = (g w)⁻¹ * (varpi v₀) w`.
  have hplace : ∀ w : Place K, u w * Idele.diag α w = (g w)⁻¹ * (varpi v₀) w := fun w => by
    exact congrArg (fun x : Idele K => x w) heq_id
  -- 1. `α` is integral (`IsIntegral ℤ α`).
  have hα_abv : ∀ v : FinPlace K, v.abv (α : K) =
      if v = v₀ then v₀.step ^ (-1 : ℤ) else 1 := fun v => by
    have hw := hplace (.fin v)
    have hu_norm : ‖(u (.fin v) : (Place.fin v).Completion)‖ = 1 := by
      have hum := hu (.fin v)
      change u (.fin v) ∈ localCongrSubgroup v M hM at hum
      unfold localCongrSubgroup at hum
      split_ifs at hum with hlt
      · exact norm_eq_one_of_norm_sub_one_lt_one v (hum.trans hlt)
      · exact (Place.mem_subgroup_fin v _).mp hum
    have hg_norm : ‖(((g (.fin v))⁻¹ : (Place.fin v).Completionˣ) : (Place.fin v).Completion)‖ = 1 := by
      rw [hg_apply]
      dsimp only [g_val]
      split_ifs with hlt
      · rw [inv_inv]
        simpa [Place.abv_fin] using ha_cop v hlt
      · simp
    have hdiag_norm : ‖(Idele.diag α (.fin v) : (Place.fin v).Completion)‖ = v.abv (α : K) := by
      simp [Idele.diag_apply, Place.abv_fin]
    have hnorm_eq := congrArg (fun x : (Place.fin v).Completionˣ => ‖(x : (Place.fin v).Completion)‖) hw
    simp only [Units.val_mul, norm_mul, hu_norm, hg_norm, one_mul, hdiag_norm] at hnorm_eq
    rw [hnorm_eq]
    by_cases hv0 : v = v₀
    · subst hv0
      simp only [ite_true, varpi, Idele.single_same]
      have hord := v.ord_uniformizer
      simpa using (v.ord_eq_iff _ 1).mp hord
    · rw [ite_eq_right (fun h => absurd h hv0)]
      have hne_p : Place.fin v ≠ Place.fin v₀ := fun h => hv0 (Place.fin.inj h)
      simp only [varpi, Idele.single_ne hne_p, Units.val_one, norm_one]
  have hα_int : IsIntegral ℤ (α : K) := by
    rw [FinPlace.isIntegral_iff]
    intro v
    rw [hα_abv v]
    split_ifs with hv0
    · subst hv0
      have hstep : (1 : ℝ) < v.step := v.one_lt_step
      rw [zpow_neg_one]
      exact (inv_le_one₀ (by linarith)).mpr hstep.le
    · exact le_rfl
  -- 2. `(α - a) / M` is integral.
  have hdiff_int : IsIntegral ℤ (((α : K) - a) / (M : K)) := by
    rw [FinPlace.isIntegral_iff]
    intro v
    rw [map_div₀]
    by_cases hlt : ‖(M : (Place.fin v).Completion)‖ < 1
    · have hv_ne : v ≠ v₀ := fun h => hv0_notS (h ▸ (hmem_S v).mpr hlt)
      have hw := hplace (.fin v)
      rw [hg_apply, varpi, Idele.single_ne (by simp [hv_ne]), mul_one] at hw
      dsimp only [g_val] at hw
      rw [dif_pos hlt, inv_inv] at hw
      have hα_eq : (Idele.diag α (.fin v) : (Place.fin v).Completion) =
          algebraMap K (Place.fin v).Completion a * ((u (.fin v))⁻¹ : (Place.fin v).Completion) := by
        have h1 := congrArg (fun x => (u (.fin v))⁻¹ * x) hw
        simp only [inv_mul_cancel_left] at h1
        have h2 := congrArg Units.val h1
        simpa [Units.val_mul, mul_comm] using h2
      have hu_inv : (u (.fin v))⁻¹ ∈ localCongrSubgroup v M hM :=
        (localCongrSubgroup v M hM).inv_mem (hu (.fin v))
      unfold localCongrSubgroup at hu_inv
      rw [dif_pos hlt] at hu_inv
      have hsub_norm : v.abv ((α : K) - a) < v.abv (M : K) := by
        have h1 : v.abv ((α : K) - a) =
            ‖(Idele.diag α (.fin v) : (Place.fin v).Completion) - algebraMap K (Place.fin v).Completion a‖ := by
          rw [← Place.abv_fin, ← Place.norm_algebraMap (Place.fin v), map_sub]
          rfl
        have h2 : v.abv (M : K) = ‖(M : (Place.fin v).Completion)‖ := by
          rw [← Place.abv_fin, ← Place.norm_algebraMap (Place.fin v), map_natCast]
        rw [h1, h2, hα_eq]
        have hfac : algebraMap K (Place.fin v).Completion a *
              (((u (.fin v))⁻¹ : (Place.fin v).Completionˣ) : (Place.fin v).Completion) -
              algebraMap K (Place.fin v).Completion a =
            algebraMap K (Place.fin v).Completion a *
              ((((u (.fin v))⁻¹ : (Place.fin v).Completionˣ) : (Place.fin v).Completion) - 1) := by ring
        rw [← Units.val_inv_eq_inv_val, hfac, norm_mul]
        have ha1 : ‖algebraMap K (Place.fin v).Completion a‖ = 1 := by
          rw [Place.norm_algebraMap, Place.abv_fin]; exact ha_cop v hlt
        rw [ha1, one_mul]
        exact hu_inv
      have hM_pos : 0 < v.abv (M : K) := by
        have : ‖(M : (Place.fin v).Completion)‖ = v.abv (M : K) := by
          rw [← Place.abv_fin, ← Place.norm_algebraMap (Place.fin v), map_natCast]
        rw [← this]
        exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hM.ne')
      exact (div_le_one hM_pos).mpr hsub_norm.le
    · have hM_abv : v.abv (M : K) = 1 := by
        have hle : v.abv (M : K) ≤ 1 := (FinPlace.isIntegral_iff _).mp (isIntegral_natCast M) v
        have hge : 1 ≤ v.abv (M : K) := by
          have : ‖(M : (Place.fin v).Completion)‖ = v.abv (M : K) := by
            rw [← Place.abv_fin, ← Place.norm_algebraMap (Place.fin v), map_natCast]
          rw [← this]; linarith
        exact le_antisymm hle hge
      rw [hM_abv, div_one]
      exact (FinPlace.isIntegral_iff _).mp (hα_int.sub ha_int) v
  -- 3. `0 < Algebra.norm ℚ α`.
  have hα_pos : 0 < Algebra.norm ℚ (α : K) := by
    apply norm_pos_of_forall_sign_eq_one
    intro v
    have hw := hplace (.inf v)
    rw [hg_apply, varpi, Idele.single_ne (by simp), mul_one] at hw
    dsimp only [g_val] at hw
    rw [inv_one] at hw
    have hu_sign : Place.Infinity.sign v (u (.inf v)) = 1 := hu (.inf v)
    have hmul := congrArg (Place.Infinity.sign v) hw
    rw [map_mul, hu_sign, one_mul, map_one] at hmul
    exact hmul
  -- 4. `Algebra.norm ℚ α = v₀.resPrime.val`.
  have hdeg_split : v₀.e = 1 ∧ v₀.f = 1 := mul_eq_one.mp hdeg
  have hq_norm : v₀.asIdeal.absNorm = v₀.resPrime.val := by
    rw [v₀.absNorm_eq, hdeg_split.2, pow_one]
  let αO : 𝓞 K := ⟨(α : K), hα_int⟩
  have hspan : Ideal.span ({αO} : Set (𝓞 K)) = v₀.asIdeal := by
    have hu_id : Idele.ideal u = 1 := by
      rw [Idele.ideal_eq_one, Idele.mem_level]
      intro w _
      cases w with
      | inf _ => simp
      | fin v =>
        rw [Place.mem_subgroup_fin]
        have hum := hu (.fin v)
        change u (.fin v) ∈ localCongrSubgroup v M hM at hum
        unfold localCongrSubgroup at hum
        split_ifs at hum with hlt
        · exact norm_eq_one_of_norm_sub_one_lt_one v (hum.trans hlt)
        · exact (Place.mem_subgroup_fin v _).mp hum
    have hg_id : Idele.ideal g = 1 := by
      rw [Idele.ideal_eq_one, Idele.mem_level]
      intro w _
      cases w with
      | inf _ => simp
      | fin v =>
        rw [Place.mem_subgroup_fin, hg_apply]
        dsimp only [g_val]
        split_ifs with hlt
        · rw [Units.val_inv_eq_inv_val, norm_inv]
          have ha1 : ‖algebraMap K (Place.fin v).Completion a‖ = 1 := by
            rw [Place.norm_algebraMap, Place.abv_fin]; exact ha_cop v hlt
          simp [ha1]
        · simp
    have hid := congrArg Idele.ideal heq_id
    rw [map_mul, map_mul, map_inv, hu_id, hg_id, inv_one, one_mul, one_mul,
      Idele.ideal_diag, varpi, Idele.ideal_single, v₀.ord_uniformizer, zpow_one] at hid
    have hval := congrArg Units.val hid
    have hcoe : (Ideal.span ({αO} : Set (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
        (v₀.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
      rw [FractionalIdeal.coeIdeal_span_singleton]
      exact hval
    exact FractionalIdeal.coeIdeal_injective hcoe
  have hnorm_eq : Algebra.norm ℚ (α : K) = (v₀.resPrime.val : ℚ) := by
    have h1 : Int.natAbs (Algebra.norm ℤ αO) = Ideal.absNorm (Ideal.span ({αO} : Set (𝓞 K))) :=
      (Ideal.absNorm_span_singleton αO).symm
    rw [hspan, hq_norm] at h1
    have h2 : Algebra.norm ℚ (α : K) = (Algebra.norm ℤ αO : ℚ) := (Algebra.coe_norm_int αO).symm
    rw [h2] at hα_pos ⊢
    have hposZ : (0 : ℤ) < Algebra.norm ℤ αO := by exact_mod_cast hα_pos
    have hcastZ : Algebra.norm ℤ αO = (Int.natAbs (Algebra.norm ℤ αO) : ℤ) :=
      (Int.natAbs_of_nonneg hposZ.le).symm
    rw [hcastZ, h1]
    simp
  exact ⟨v₀.resPrime.val, (α : K), v₀.resPrime.property, hgt, hα_int, hdiff_int, hnorm_eq⟩

/-! ## Section 4: Order Wrapper `exists_prime_norm_in_order` -/

private lemma norm_int_congr_mod {K : Type} [Field K] [NumberField K]
    (b : ℕ) (x y w : 𝓞 K) (hxy : x - y = (b : 𝓞 K) * w) :
    ((Algebra.norm ℤ x : ℤ) : ZMod b) = ((Algebra.norm ℤ y : ℤ) : ZMod b) := by
  let B := Module.Free.chooseBasis ℤ (𝓞 K)
  have hx : Algebra.norm ℤ x = (LinearMap.toMatrix B B (Algebra.lmul ℤ (𝓞 K) x)).det := by
    rw [Algebra.norm_apply, LinearMap.det_toMatrix]
  have hy : Algebra.norm ℤ y = (LinearMap.toMatrix B B (Algebra.lmul ℤ (𝓞 K) y)).det := by
    rw [Algebra.norm_apply, LinearMap.det_toMatrix]
  rw [hx, hy]
  change (Int.castRingHom (ZMod b)) _ = (Int.castRingHom (ZMod b)) _
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  have hdiff : x = y + (b : 𝓞 K) * w := eq_add_of_sub_eq' hxy
  rw [hdiff, map_add, map_add, Matrix.add_apply, map_add]
  have hmul : Algebra.lmul ℤ (𝓞 K) ((b : 𝓞 K) * w) = (b : ℤ) • Algebra.lmul ℤ (𝓞 K) w := by
    ext z
    simp [mul_assoc]
  rw [hmul, map_smul, Matrix.smul_apply, smul_eq_mul, map_mul]
  simp

theorem exists_prime_norm_in_order {K : Type} [Field K] [NumberField K]
    (O : Subalgebra ℤ K) (hO_fin : Module.Finite ℤ O)
    (hO_full : ∀ x : K, ∃ d : ℕ, 0 < d ∧ (d : K) * x ∈ O)
    (m : ℕ) (hm : 0 < m) (a : K) (ha : a ∈ O)
    (ha_cop : ∃ u ∈ O, ∃ z ∈ O, a * u = 1 + (m : K) * z)
    (F : List (ℕ × ℕ)) (hF_prime : ∀ p ∈ F, p.1.Prime)
    (hF_cond : ∀ p ∈ F, p.1 ∣ m → ∃ v : ℤ, Algebra.norm ℚ a = v ∧ ∃ x : ZMod p.1, x ^ p.2 = v)
    (N : ℕ) :
    ∃ (q : ℕ) (z : K), q.Prime ∧ Odd q ∧ N < q ∧ z ∈ O ∧
      Algebra.norm ℚ (a + (m : K) * z) = q ∧
      ∀ p ∈ F, ∃ x : ZMod p.1, x ^ p.2 = q := by
  have hO_int : ∀ x ∈ O, IsIntegral ℤ x := fun x hx => by
    haveI : Algebra.IsIntegral ℤ O := Algebra.IsIntegral.of_finite ℤ O
    have h1 : IsIntegral ℤ (⟨x, hx⟩ : O) := Algebra.IsIntegral.isIntegral (⟨x, hx⟩ : O)
    exact h1.map (O.val)
  -- Conductor `f > 0` with `f * 𝓞 K ⊆ O`.
  have hex_f : ∃ f : ℕ, 0 < f ∧ ∀ y : K, IsIntegral ℤ y → (f : K) * y ∈ O := by
    obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 K)
    choose ds hds_pos hds_mem using fun g : G => hO_full (g.1 : K)
    let f : ℕ := ∏ g : G, ds g
    refine ⟨f, Finset.prod_pos fun g _ => hds_pos g, fun y hy => ?_⟩
    let yO : 𝓞 K := ⟨y, hy⟩
    have hy_mem : yO ∈ Submodule.span ℤ (G : Set (𝓞 K)) := by rw [hG]; trivial
    have hact : ∀ z : 𝓞 K, z ∈ Submodule.span ℤ (G : Set (𝓞 K)) → (f : K) * (z : K) ∈ O := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · intro g hg
        let sg : G := ⟨g, hg⟩
        obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem ds (Finset.mem_univ sg)
        change ((∏ g : G, ds g : ℕ) : K) * (g : K) ∈ O
        rw [hk, Nat.cast_mul, mul_comm (ds sg : K), mul_assoc]
        exact O.mul_mem (by simpa using O.algebraMap_mem (k : ℤ)) (hds_mem sg)
      · simp [O.zero_mem]
      · intro x1 x2 _ _ h1 h2
        simpa [mul_add] using O.add_mem h1 h2
      · intro r x1 _ h1
        have hsmul : (f : K) * ((r • x1 : 𝓞 K) : K) = (r : K) * ((f : K) * (x1 : K)) := by
          simp [Algebra.smul_def]; ring
        rw [hsmul]
        exact O.mul_mem (O.algebraMap_mem r) h1
    exact hact yO hy_mem
  obtain ⟨f, hf_pos, hf_mem⟩ := hex_f
  let S_cop : Finset ℕ := ((F.map Prod.fst).toFinset ∪ f.primeFactors).filter (fun b => ¬ b ∣ m)
  have hS_prime : ∀ b ∈ S_cop, b.Prime := by
    intro b hb
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hb).1 with h1 | h2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
      exact hF_prime p hp
    · exact Nat.prime_of_mem_primeFactors h2
  let B_cop : ℕ := ∏ b ∈ S_cop, b
  have hB_pos : 0 < B_cop := Finset.prod_pos fun b hb => (hS_prime b hb).pos
  have hcop_mB : Nat.Coprime m B_cop := by
    rw [Nat.coprime_prod_right_iff]
    intro b hb
    exact ((hS_prime b hb).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hb).2).symm
  have hbez := Nat.gcd_eq_gcd_ab m B_cop
  rw [hcop_mB.gcd_eq_one] at hbez
  let s : ℤ := Nat.gcdA m B_cop
  let t : ℤ := Nat.gcdB m B_cop
  have hst : (m : K) * (s : K) + (B_cop : K) * (t : K) = 1 := by
    have h1 : (m : ℤ) * s + (B_cop : ℤ) * t = 1 := by
      have h2 : (1 : ℤ) = (m : ℤ) * s + (B_cop : ℤ) * t := by simpa [s, t] using hbez
      linarith
    exact_mod_cast h1
  let a' : K := a + (m : K) * (s : K) * (1 - a)
  have ha'_O : a' ∈ O :=
    O.add_mem ha (O.mul_mem (O.mul_mem (by simpa using O.algebraMap_mem (m : ℤ)) (O.algebraMap_mem s)) (O.sub_mem O.one_mem ha))
  have ha'_int : IsIntegral ℤ a' := hO_int a' ha'_O
  have ha'_sub1 : a' - 1 = (B_cop : K) * ((t : K) * (a - 1)) := by
    have h1 : a' - 1 = (a - 1) * (1 - (m : K) * (s : K)) := by dsimp only [a']; ring
    have h2 : 1 - (m : K) * (s : K) = (B_cop : K) * (t : K) := by linear_combination -hst
    rw [h1, h2]; ring
  let M : ℕ := f * m * B_cop
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos hf_pos hm) hB_pos
  have ha'_cop : ∀ v : FinPlace K, ‖(M : (Place.fin v).Completion)‖ < 1 → v.abv a' = 1 := by
    intro v hv
    have hnorm_abv : ∀ x : K, ‖algebraMap K (Place.fin v).Completion x‖ = v.abv x := fun x => by
      rw [Place.norm_algebraMap, Place.abv_fin]
    have hvM : v.abv (M : K) < 1 := by
      rw [← hnorm_abv (M : K), map_natCast]; exact hv
    have hp_dvd : v.resPrime.val ∣ M := by
      by_contra hndvd
      have hnotmem : ((M : ℤ) : 𝓞 K) ∉ v.asIdeal := by
        intro hmem
        have hu : (M : ℤ) ∈ v.asIdeal.under ℤ := hmem
        rw [v.under_int, Ideal.mem_span_singleton] at hu
        exact hndvd (Int.natCast_dvd_natCast.mp hu)
      have h1 : v.abv (M : K) = 1 := by
        have hM_int : IsIntegral ℤ (M : K) := isIntegral_natCast M
        have hle : v.abv (M : K) ≤ 1 := (FinPlace.isIntegral_iff _).mp hM_int v
        by_contra hne
        have hlt : v.abv (M : K) < 1 := lt_of_le_of_ne hle hne
        have hmem := (v.abv_lt_one_iff ⟨(M : K), hM_int⟩).mp hlt
        have heq : (⟨(M : K), hM_int⟩ : 𝓞 K) = ((M : ℤ) : 𝓞 K) := Subtype.ext (by push_cast; rfl)
        exact hnotmem (heq ▸ hmem)
      linarith
    have habv_lt1_of_dvd : ∀ n : ℕ, v.resPrime.val ∣ n → v.abv (n : K) < 1 := by
      intro n hn
      have hmem : ((n : ℤ) : 𝓞 K) ∈ v.asIdeal := by
        have hu : (n : ℤ) ∈ v.asIdeal.under ℤ := by
          rw [v.under_int, Ideal.mem_span_singleton]
          exact Int.natCast_dvd_natCast.mpr hn
        exact hu
      have heq : ((n : ℤ) : 𝓞 K) = (⟨(n : K), isIntegral_natCast n⟩ : 𝓞 K) := Subtype.ext (by push_cast; rfl)
      exact (v.abv_lt_one_iff ⟨(n : K), isIntegral_natCast n⟩).mpr (heq ▸ hmem)
    by_cases hpm : v.resPrime.val ∣ m
    · obtain ⟨u, huO, z₀, hz₀O, hau⟩ := ha_cop
      have h1 : a' * u = 1 + (m : K) * (z₀ + (s : K) * (1 - a) * u) := by
        dsimp only [a']
        linear_combination hau
      have hint_w : IsIntegral ℤ (z₀ + (s : K) * (1 - a) * u) :=
        hO_int _ (O.add_mem hz₀O (O.mul_mem (O.mul_mem (O.algebraMap_mem s) (O.sub_mem O.one_mem ha)) huO))
      have hmw_lt : v.abv ((m : K) * (z₀ + (s : K) * (1 - a) * u)) < 1 := by
        rw [map_mul]
        calc v.abv (m : K) * v.abv (z₀ + (s : K) * (1 - a) * u)
            ≤ v.abv (m : K) * 1 := mul_le_mul_of_nonneg_left ((FinPlace.isIntegral_iff _).mp hint_w v) (v.abv.nonneg _)
          _ < 1 := by simpa using habv_lt1_of_dvd m hpm
      have hprod1 : v.abv (a' * u) = 1 := by
        rw [h1, ← hnorm_abv, map_add, map_one]
        apply norm_eq_one_of_norm_sub_one_lt_one v
        rw [add_sub_cancel_left, hnorm_abv]
        exact hmw_lt
      rw [map_mul] at hprod1
      have ha'le : v.abv a' ≤ 1 := (FinPlace.isIntegral_iff _).mp ha'_int v
      have hule : v.abv u ≤ 1 := (FinPlace.isIntegral_iff _).mp (hO_int u huO) v
      have ha'nn : 0 ≤ v.abv a' := v.abv.nonneg _
      nlinarith
    · have hpB : v.resPrime.val ∣ B_cop := by
        have hdisj : v.resPrime.val ∣ f ∨ v.resPrime.val ∣ B_cop := by
          rcases v.resPrime.property.dvd_mul.mp hp_dvd with hfm | hB
          · rcases v.resPrime.property.dvd_mul.mp hfm with hf' | hm'
            · exact Or.inl hf'
            · exact absurd hm' hpm
          · exact Or.inr hB
        rcases hdisj with hf' | hB
        · exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨v.resPrime.property, hf', hf_pos.ne'⟩), hpm⟩)
        · exact hB
      have hint_w : IsIntegral ℤ ((t : K) * (a - 1)) :=
        hO_int _ (O.mul_mem (O.algebraMap_mem t) (O.sub_mem ha O.one_mem))
      have hBw_lt : v.abv ((B_cop : K) * ((t : K) * (a - 1))) < 1 := by
        rw [map_mul]
        calc v.abv (B_cop : K) * v.abv ((t : K) * (a - 1))
            ≤ v.abv (B_cop : K) * 1 := mul_le_mul_of_nonneg_left ((FinPlace.isIntegral_iff _).mp hint_w v) (v.abv.nonneg _)
          _ < 1 := by simpa using habv_lt1_of_dvd B_cop hpB
      have ha'_eq : a' = 1 + (B_cop : K) * ((t : K) * (a - 1)) := eq_add_of_sub_eq' ha'_sub1
      rw [ha'_eq, ← hnorm_abv, map_add, map_one]
      apply norm_eq_one_of_norm_sub_one_lt_one v
      rw [add_sub_cancel_left, hnorm_abv]
      exact hBw_lt
  obtain ⟨q, α, hq_prime, hq_gt, hα_int, hdiff_int, hα_norm⟩ :=
    exists_prime_norm_in_residue_class M hM_pos a' ha'_int ha'_cop (max N 2)
  have hqN : N < q := lt_of_le_of_lt (le_max_left N 2) hq_gt
  have hq2 : 2 < q := lt_of_le_of_lt (le_max_right N 2) hq_gt
  have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
  let y : K := (α - a') / (M : K)
  have hfy_O : (f : K) * y ∈ O := hf_mem y hdiff_int
  have hα_sub_a' : α - a' = (m : K) * ((B_cop : K) * ((f : K) * y)) := by
    have hM_ne : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have h1 : α - a' = (M : K) * y := (mul_div_cancel₀ (α - a') hM_ne).symm
    rw [h1]
    simp only [M, Nat.cast_mul]
    ring
  let z : K := (s : K) * (1 - a) + (B_cop : K) * ((f : K) * y)
  have hz_O : z ∈ O :=
    O.add_mem (O.mul_mem (O.algebraMap_mem s) (O.sub_mem O.one_mem ha))
      (O.mul_mem (by simpa using O.algebraMap_mem (B_cop : ℤ)) hfy_O)
  have hα_eq : a + (m : K) * z = α := by
    dsimp only [z]
    linear_combination -hα_sub_a'
  refine ⟨q, z, hq_prime, hq_odd, hqN, hz_O, hα_eq.symm ▸ hα_norm, fun p hp => ?_⟩
  let αO : 𝓞 K := ⟨α, hα_int⟩
  have hq_int_norm : Algebra.norm ℤ αO = (q : ℤ) := by
    have h1 : (Algebra.norm ℤ αO : ℚ) = (q : ℚ) := by
      rw [Algebra.coe_norm_int]; exact hα_norm
    exact_mod_cast h1
  by_cases hbm : p.1 ∣ m
  · obtain ⟨v, hv_norm, x, hx⟩ := hF_cond p hp hbm
    let aO : 𝓞 K := ⟨a, hO_int a ha⟩
    have ha_int_norm : Algebra.norm ℤ aO = v := by
      have h1 : (Algebra.norm ℤ aO : ℚ) = (v : ℚ) := by
        rw [Algebra.coe_norm_int]; exact hv_norm
      exact_mod_cast h1
    obtain ⟨k, hk⟩ := hbm
    let wO : 𝓞 K := ⟨(k : K) * z, hO_int _ (O.mul_mem (by simpa using O.algebraMap_mem (k : ℤ)) hz_O)⟩
    have hdiff : αO - aO = (p.1 : 𝓞 K) * wO := by
      apply Subtype.ext
      change α - a = (p.1 : K) * ((k : K) * z)
      rw [← hα_eq, hk, Nat.cast_mul]
      ring
    have hmod := norm_int_congr_mod p.1 αO aO wO hdiff
    rw [hq_int_norm, ha_int_norm] at hmod
    refine ⟨x, ?_⟩
    rw [hx, ← hmod]
    simp
  · have hbB : p.1 ∣ B_cop :=
      Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hp)), hbm⟩)
    obtain ⟨k, hk⟩ := hbB
    let wO : 𝓞 K := ⟨(k : K) * ((m : K) * ((f : K) * y) + (t : K) * (a - 1)),
      hO_int _ (O.mul_mem (by simpa using O.algebraMap_mem (k : ℤ))
        (O.add_mem (O.mul_mem (by simpa using O.algebraMap_mem (m : ℤ)) hfy_O)
          (O.mul_mem (O.algebraMap_mem t) (O.sub_mem ha O.one_mem))))⟩
    have hdiff : αO - 1 = (p.1 : 𝓞 K) * wO := by
      apply Subtype.ext
      change α - 1 = (p.1 : K) * ((k : K) * ((m : K) * ((f : K) * y) + (t : K) * (a - 1)))
      have h1 : α - 1 = (α - a') + (a' - 1) := by ring
      rw [h1, hα_sub_a', ha'_sub1, hk, Nat.cast_mul]
      ring
    have hmod := norm_int_congr_mod p.1 αO 1 wO hdiff
    rw [hq_int_norm, map_one] at hmod
    refine ⟨1, ?_⟩
    rw [one_pow]
    simpa using hmod.symm

end

end PrimeResidueSupply
