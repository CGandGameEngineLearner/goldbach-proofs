import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_011
import Conjectures.CenterManuscripts.BaysDagger.B_000
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_008
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_013

section BaysSec_135




 




















































 

 public section

open NumberField.mixedEmbedding

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

namespace FinitePlace


 
theorem exists_apply_add_le_one (v₀ : FinitePlace K) (γ : K) :
    ∃ ξ : K, v₀ (ξ + γ) ≤ 1 ∧ ∀ w : FinitePlace K, w ≠ v₀ → w ξ ≤ 1 := by
  classical
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact ⟨0, by simp, fun w _ ↦ by simp⟩
  set T : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport hγ).toFinset.erase v₀
    with hT
  obtain ⟨s, hs₀, hsT⟩ := exists_apply_eq_one_forall_apply_le v₀ T (Finset.notMem_erase v₀ _)
    (ε := fun w ↦ (w γ)⁻¹) fun w _ ↦ inv_pos.2 ((pos_iff).2 hγ)
  have hsnot : s ∉ v₀.maximalIdeal.asIdeal := by
    rw [← FinitePlace.mk_eq_one_iff_notMem, ← apply_eq_mk_maximalIdeal]
    exact hs₀
  obtain ⟨a, p, hp, hap⟩ := v₀.maximalIdeal.isMaximal.exists_inv hsnot
  have hpv : v₀ (p : K) < 1 := by
    rw [apply_eq_mk_maximalIdeal]
    exact (FinitePlace.mk_lt_one_iff_mem _ _).2 hp
  have hγpos : 0 < v₀ γ := (pos_iff).2 hγ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hγpos) hpv
  set e : 𝓞 K := s * (a * ∑ i ∈ Finset.range N, p ^ i) with he
  have he1 : 1 - e = p ^ N := by
    rw [he, ← mul_assoc, mul_comm s a, show a * s = 1 - p by linear_combination hap,
      mul_neg_geom_sum]
    ring
  refine ⟨-(γ * e), ?_, fun w hw ↦ ?_⟩
  · have : -(γ * (e : K)) + γ = γ * ((p : K) ^ N) := by
      have := congrArg (fun z : 𝓞 K ↦ (z : K)) he1
      push_cast at this
      rw [← this]; ring
    rw [this, map_mul, map_pow]
    calc v₀ γ * v₀ (p : K) ^ N ≤ v₀ γ * (v₀ γ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hγpos.ne'
  · rw [FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply, map_mul, he]
    push_cast
    rw [map_mul]
    have hint : w ((a : K) * ∑ i ∈ Finset.range N, (p : K) ^ i) ≤ 1 := by
      have := apply_le_one w (a * ∑ i ∈ Finset.range N, p ^ i)
      push_cast at this
      exact this
    by_cases hwT : w ∈ T
    · have := hsT w hwT
      calc w γ * (w (s : K) * w ((a : K) * ∑ i ∈ Finset.range N, (p : K) ^ i))
          ≤ w γ * ((w γ)⁻¹ * 1) := by gcongr
        _ = 1 := by rw [mul_one, mul_inv_cancel₀ ((pos_iff).2 hγ).ne']
    · have hw1 : w γ = 1 := by
        by_contra h
        exact hwT (Finset.mem_erase.2 ⟨hw, (Set.Finite.mem_toFinset _).2 h⟩)
      rw [hw1, one_mul]
      calc w (s : K) * w ((a : K) * ∑ i ∈ Finset.range N, (p : K) ^ i) ≤ 1 * 1 := by
            gcongr
            exact apply_le_one w s
        _ = 1 := one_mul 1



 
theorem exists_forall_apply_add_le_one (Sfin : Finset (FinitePlace K)) (γ : FinitePlace K → K) :
    ∃ ξ : K, (∀ v : FinitePlace K, v ∉ Sfin → v ξ ≤ 1) ∧ ∀ v ∈ Sfin, v (ξ + γ v) ≤ 1 := by
  classical
  choose ξ hξ using fun v : FinitePlace K ↦ exists_apply_add_le_one v (γ v)
  refine ⟨∑ u ∈ Sfin, ξ u, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · exact apply_sum_le_of_forall_le v zero_le_one fun u hu ↦
      (hξ u).2 v fun h ↦ hv (h ▸ hu)
  · rw [← Finset.add_sum_erase Sfin ξ hv, add_right_comm]
    refine (v.add_le _ _).trans (max_le (hξ v).1 ?_)
    exact apply_sum_le_of_forall_le v zero_le_one fun u hu ↦
      (hξ u).2 v (Finset.ne_of_mem_erase hu).symm

end FinitePlace

namespace mixedEmbedding

open scoped Classical in
 
theorem normAtPlace_le_norm (w : InfinitePlace K) (z : mixedSpace K) :
    normAtPlace w z ≤ ‖z‖ := by
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w ↦ normAtPlace w z) (Finset.mem_univ w)

end mixedEmbedding




 
theorem exists_integer_forall_infinitePlace_add_le (t : InfinitePlace K → K) :
    ∃ a : 𝓞 K, ∀ w : InfinitePlace K,
      w ((a : K) + t w) ≤ Module.finrank ℚ K * reducedBasisBound K := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_house_le K
  set f : 𝓞 K →ₗ[ℤ] mixedSpace K :=
    ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap with hf
  have hinj : Function.Injective f := fun x y hxy ↦
    RingOfIntegers.coe_injective (mixedEmbedding_injective K hxy)
  set e : 𝓞 K ≃ₗ[ℤ] mixedEmbedding.integerLattice K := LinearEquiv.ofInjective f hinj
  set P := (b.map e).ofZLatticeBasis ℝ (mixedEmbedding.integerLattice K) with hP
  have hPi : ∀ i, P i = mixedEmbedding K (b i : K) := fun i ↦ by
    rw [hP, Module.Basis.ofZLatticeBasis_apply, Module.Basis.map_apply]
    rfl
  let z : mixedSpace K := (fun w ↦ (mixedEmbedding K (t w.1)).1 w,
    fun w ↦ (mixedEmbedding K (t w.1)).2 w)
  have hfl : (ZSpan.floor P z : mixedSpace K) ∈ mixedEmbedding.integerLattice K := by
    rw [← Module.Basis.ofZLatticeBasis_span ℝ (mixedEmbedding.integerLattice K) (b.map e)]
    exact (ZSpan.floor P z).2
  obtain ⟨a, ha⟩ := hfl
  refine ⟨-a, fun w ↦ ?_⟩
  have hz : normAtPlace w (z - mixedEmbedding K (a : K)) = w ((-a : 𝓞 K) + t w) := by
    have h' : ((-a : 𝓞 K) : K) + t w = t w - a := by push_cast; ring
    rw [h', ← normAtPlace_apply, map_sub (mixedEmbedding K)]
    rcases w.isReal_or_isComplex with hw | hw
    · rw [normAtPlace_apply_of_isReal hw, normAtPlace_apply_of_isReal hw]
      rfl
    · rw [normAtPlace_apply_of_isComplex hw, normAtPlace_apply_of_isComplex hw]
      rfl
  have hfr : z - mixedEmbedding K (a : K) = ZSpan.fract P z := by
    rw [ZSpan.fract_apply, ← ha]
    rfl
  rw [← hz, hfr]
  refine (normAtPlace_le_norm w _).trans ((ZSpan.norm_fract_le _ _).trans ?_)
  calc ∑ i, ‖P i‖ ≤ ∑ _i : Fin (Module.finrank ℚ K), reducedBasisBound K :=
        Finset.sum_le_sum fun i _ ↦ by rw [hPi, norm_mixedEmbedding_eq_house]; exact hb i
    _ = Module.finrank ℚ K * reducedBasisBound K := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]



 
theorem exists_forall_apply_add_le (Sfin : Finset (FinitePlace K)) (γ : AbsoluteValue K ℝ → K) :
    ∃ ξ : K, (∀ v : FinitePlace K, v ∉ Sfin → v ξ ≤ 1) ∧ (∀ v ∈ Sfin, v (ξ + γ v.1) ≤ 1) ∧
      ∀ w : InfinitePlace K, w (ξ + γ w.1) ≤ Module.finrank ℚ K * reducedBasisBound K := by
  obtain ⟨ξ₀, hξ₀, hξ₀S⟩ := FinitePlace.exists_forall_apply_add_le_one Sfin fun v ↦ γ v.1
  obtain ⟨a, ha⟩ := exists_integer_forall_infinitePlace_add_le fun w ↦ ξ₀ + γ w.1
  refine ⟨ξ₀ + a, fun v hv ↦ ?_, fun v hv ↦ ?_, fun w ↦ ?_⟩
  · exact (v.add_le _ _).trans (max_le (hξ₀ v hv) (FinitePlace.apply_le_one v a))
  · rw [add_right_comm]
    exact (v.add_le _ _).trans (max_le (hξ₀S v hv) (FinitePlace.apply_le_one v a))
  · convert ha w using 2
    ring

end NumberField
end
end BaysSec_135

section BaysSec_136




 











































 

public section

open IsDedekindDomain NumberField

namespace AbsoluteValue

section Action

variable {K F S : Type*} [CommSemiring K] [Semiring F] [Algebra K F] [Semiring S] [PartialOrder S]


 
instance instMulActionAlgEquiv : MulAction (F ≃ₐ[K] F) (AbsoluteValue F S) where
  smul σ w := w.comp (f := (σ.symm : F →+* F)) (EquivLike.injective σ.symm)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem smul_apply (σ : F ≃ₐ[K] F) (w : AbsoluteValue F S) (x : F) :
    (σ • w) x = w (σ.symm x) := rfl

end Action


 
theorem liesOver_smul {K F : Type*} [Field K] [Field F] [Algebra K F] {v : AbsoluteValue K ℝ}
    (w : AbsoluteValue F ℝ) [w.LiesOver v] (σ : F ≃ₐ[K] F) : (σ • w).LiesOver v :=
  ⟨AbsoluteValue.ext fun u => by
    change w (σ.symm (algebraMap K F u)) = v u
    rw [AlgEquiv.commutes, apply_algebraMap_of_liesOver (v := v) w u]⟩

end AbsoluteValue

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

 
theorem exists_smul_eq_of_liesOver_infinitePlace [IsGalois K F] (v : InfinitePlace K)
    (w w' : AbsoluteValue F ℝ) [w.LiesOver v.1] [w'.LiesOver v.1] :
    ∃ σ : F ≃ₐ[K] F, σ • w = w' := by
  obtain ⟨w₁, hw₁⟩ := exists_infinitePlace_eq_of_liesOver v w
  obtain ⟨w₁', hw₁'⟩ := exists_infinitePlace_eq_of_liesOver v w'
  have h₁ : w₁.LiesOver v := ⟨by rw [hw₁]; exact AbsoluteValue.LiesOver.under_eq w v.1⟩
  have h₁' : w₁'.LiesOver v := ⟨by rw [hw₁']; exact AbsoluteValue.LiesOver.under_eq w' v.1⟩
  obtain ⟨σ, hσ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq
    ((InfinitePlace.LiesOver.comap_eq w₁ v).trans (InfinitePlace.LiesOver.comap_eq w₁' v).symm)
  refine ⟨σ, AbsoluteValue.ext fun x => ?_⟩
  have hx : w₁ (σ.symm x) = w₁' x := by rw [← hσ]; rfl
  rw [AbsoluteValue.smul_apply, ← hw₁, ← hw₁']
  exact hx

 
theorem exists_smul_eq_of_liesOver_finitePlace [IsGalois K F] (v : FinitePlace K)
    (w w' : AbsoluteValue F ℝ) [w.LiesOver v.1] [w'.LiesOver v.1] :
    ∃ σ : F ≃ₐ[K] F, σ • w = w' := by
  obtain ⟨P, hP, hPw⟩ := exists_finitePlace_rpow_inv_eq_of_liesOver v w
  obtain ⟨Q, hQ, hQw⟩ := exists_finitePlace_rpow_inv_eq_of_liesOver v w'
  obtain ⟨τ, hτ⟩ := Ideal.exists_comap_galRestrict_eq (𝓞 K) K F (𝓞 F)
    (p := v.maximalIdeal.asIdeal) (P₁ := P.asIdeal) (P₂ := Q.asIdeal)
    ⟨P.isPrime, hP⟩ ⟨Q.isPrime, hQ⟩
  have hpos : ∀ R : HeightOneSpectrum (𝓞 F),
      (0 : ℝ) < (((R.asIdeal.ramificationIdx (𝓞 K) * R.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ))⁻¹ :=
    fun R => inv_pos.mpr (by
      exact_mod_cast Nat.mul_pos (R.asIdeal.ramificationIdx_pos (𝓞 K))
        (R.asIdeal.inertiaDeg_pos (𝓞 K)))
  have hlo : (τ.symm • w).LiesOver v.1 := AbsoluteValue.liesOver_smul w τ.symm
  obtain ⟨R, -, hRw⟩ := exists_finitePlace_rpow_inv_eq_of_liesOver v (τ.symm • w)
  have hgal : ∀ y : 𝓞 F,
      τ.symm.symm ((y : F)) = ((galRestrict (𝓞 K) K F (𝓞 F) τ y : 𝓞 F) : F) := by
    intro y
    rw [AlgEquiv.symm_symm, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap]
    exact (algebraMap_galRestrict_apply (𝓞 K) τ y).symm
  have hRQ : R = Q := by
    refine HeightOneSpectrum.ext (SetLike.ext fun y => ?_)
    rw [AbsoluteValue.mem_iff_apply_lt_one_of_rpow_eq (hpos R) hRw y, ← hτ, Ideal.mem_comap,
      AbsoluteValue.mem_iff_apply_lt_one_of_rpow_eq (hpos P) hPw]
    rw [AbsoluteValue.smul_apply, hgal y]
  refine ⟨τ.symm, AbsoluteValue.ext fun x => ?_⟩
  rw [hQw x, ← hRQ, ← hRw x]


 
theorem exists_smul_eq_of_liesOver [IsGalois K F] (v : AbsoluteValue K ℝ)
    (hv : IsInfinitePlace v ∨ IsFinitePlace v) (w w' : AbsoluteValue F ℝ)
    [w.LiesOver v] [w'.LiesOver v] : ∃ σ : F ≃ₐ[K] F, σ • w = w' := by
  rcases hv with h | h
  · obtain ⟨v', rfl⟩ := (isInfinitePlace_iff v).mp h
    exact exists_smul_eq_of_liesOver_infinitePlace v' w w'
  · obtain ⟨v', rfl⟩ := (isFinitePlace_iff v).mp h
    exact exists_smul_eq_of_liesOver_finitePlace v' w w'


 
theorem setOf_liesOver_eq_range_smul [IsGalois K F] (v : AbsoluteValue K ℝ)
    (hv : IsInfinitePlace v ∨ IsFinitePlace v) (w : AbsoluteValue F ℝ) [w.LiesOver v] :
    {w' : AbsoluteValue F ℝ | w'.LiesOver v} = Set.range fun σ : F ≃ₐ[K] F => σ • w := by
  ext w'
  constructor
  · intro hw'
    have : w'.LiesOver v := hw'
    exact exists_smul_eq_of_liesOver v hv w w'
  · rintro ⟨σ, rfl⟩
    exact AbsoluteValue.liesOver_smul w σ

end NumberField

section Examples

 

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]


 
example (w : AbsoluteValue K ℝ) (σ : K ≃ₐ[K] K) : σ • w = w :=
  AbsoluteValue.ext fun x => by simpa using congrArg w (σ.symm.commutes x)


 
example (w : AbsoluteValue F ℝ) (σ : F ≃ₐ[K] F) (hna : IsNonarchimedean (w : F → ℝ)) :
    IsNonarchimedean (((σ • w : AbsoluteValue F ℝ)) : F → ℝ) := fun x y => by
  rw [AbsoluteValue.smul_apply, AbsoluteValue.smul_apply, AbsoluteValue.smul_apply, map_add]
  exact hna (σ.symm x) (σ.symm y)



 
example (w : AbsoluteValue F ℝ) (σ τ : F ≃ₐ[K] F) (x : F) :
    ((σ * τ) • w) x = w (τ.symm (σ.symm x)) := rfl




 
example [IsGalois K F] (v : FinitePlace K) (w w' : AbsoluteValue F ℝ)
    [w.LiesOver v.1] [w'.LiesOver v.1] : ∃ σ : F ≃ₐ[K] F, σ • w = w' :=
  NumberField.exists_smul_eq_of_liesOver_finitePlace v w w'

end Examples
end
end BaysSec_136

section BaysSec_137




 







































































 

public section

open IsDedekindDomain NumberField Module

namespace NumberField.FinitePlace

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]


 
protected abbrev LiesOver (w : FinitePlace F) (v : FinitePlace K) : Prop :=
  w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal

variable (K) in
 
 noncomputable def localDegree (w : FinitePlace F) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)

theorem localDegree_pos (w : FinitePlace F) : 0 < w.localDegree K :=
  Nat.mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))

 
theorem apply_algebraMap (w : FinitePlace F) (v : FinitePlace K) [w.LiesOver v] (y : K) :
    w (algebraMap K F y) = v y ^ w.localDegree K := by
  conv_lhs => rw [← w.mk_maximalIdeal]
  rw [FinitePlace.mk_algebraMap v.maximalIdeal w.maximalIdeal y, v.mk_maximalIdeal]
  rfl

variable (F) in
 
def placesOver (v : FinitePlace K) : Set (FinitePlace F) := {w | w.LiesOver v}

theorem mem_placesOver {v : FinitePlace K} {w : FinitePlace F} :
    w ∈ placesOver F v ↔ w.LiesOver v := Iff.rfl

variable (F) in
 
theorem finite_placesOver (v : FinitePlace K) : (placesOver F v).Finite := by
  refine Set.Finite.subset
    ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 F) v.maximalIdeal.asIdeal).preimage
      (Function.Injective.injOn
        (HeightOneSpectrum.asIdeal_injective.comp FinitePlace.maximalIdeal_injective))) ?_
  exact fun w hw => ⟨w.maximalIdeal.isPrime, hw⟩

variable (F) in
 
noncomputable def placesOverFinset (v : FinitePlace K) : Finset (FinitePlace F) :=
  (finite_placesOver F v).toFinset

@[simp] theorem mem_placesOverFinset {v : FinitePlace K} {w : FinitePlace F} :
    w ∈ placesOverFinset F v ↔ w.LiesOver v := by
  rw [placesOverFinset, Set.Finite.mem_toFinset, mem_placesOver]

variable (F) in
 
theorem nonempty_placesOver (v : FinitePlace K) : (placesOver F v).Nonempty := by
  obtain ⟨Q, hQprime, hQover⟩ := Ideal.nonempty_primesOver (S := 𝓞 F) v.maximalIdeal.asIdeal
  have hQ : Q ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver v.maximalIdeal.ne_bot ⟨hQprime, hQover⟩
  refine ⟨FinitePlace.mk ⟨Q, hQprime, hQ⟩, ?_⟩
  change (FinitePlace.mk _).maximalIdeal.asIdeal.LiesOver _
  rw [FinitePlace.maximalIdeal_mk]
  exact hQover




 
theorem liesOver_val_iff_localDegree_eq_one (w : FinitePlace F) (v : FinitePlace K)
    [w.LiesOver v] : w.1.LiesOver v.1 ↔ w.localDegree K = 1 := by
  constructor
  · intro hlo
    obtain ⟨z, hzmem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
    have hzK0 : ((z : 𝓞 K) : K) ≠ 0 := fun hh => hz0 (by exact_mod_cast hh)
    have hb0 : 0 < v ((z : 𝓞 K) : K) := FinitePlace.pos_iff.mpr hzK0
    have hb1 : v ((z : 𝓞 K) : K) < 1 := by
      rw [← v.mk_maximalIdeal]
      exact (FinitePlace.mk_lt_one_iff_mem _ z).mpr hzmem
    have hres : w (algebraMap K F ((z : 𝓞 K) : K)) = v ((z : 𝓞 K) : K) :=
      AbsoluteValue.apply_algebraMap_of_liesOver (v := v.1) w.1 _
    rw [apply_algebraMap w v] at hres
    by_contra hne
    have hlt : v ((z : 𝓞 K) : K) ^ w.localDegree K < v ((z : 𝓞 K) : K) ^ 1 :=
      pow_lt_pow_right_of_lt_one₀ hb0 hb1 (by have := w.localDegree_pos (K := K); omega)
    rw [hres, pow_one] at hlt
    exact lt_irrefl _ hlt
  · intro h
    refine ⟨AbsoluteValue.ext fun y => ?_⟩
    change w (algebraMap K F y) = v y
    rw [apply_algebraMap w v, h, pow_one]


 
theorem sum_localDegree (v : FinitePlace K) :
    ∑ w ∈ placesOverFinset F v, w.localDegree K = finrank K F := by
  have : Fintype (v.maximalIdeal.asIdeal.primesOver (𝓞 F)) :=
    (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 F) v.maximalIdeal.asIdeal).fintype
  have : v.maximalIdeal.asIdeal.IsPrime := v.maximalIdeal.isPrime
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 F) F,
    ← Ideal.sum_ramification_inertia_eq_finrank v.maximalIdeal.asIdeal (𝓞 F)]
  refine Finset.sum_bij (fun w hw => (⟨w.maximalIdeal.asIdeal,
      w.maximalIdeal.isPrime, mem_placesOverFinset.mp hw⟩ :
      v.maximalIdeal.asIdeal.primesOver (𝓞 F)))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro w₁ h₁ w₂ h₂ h
    exact FinitePlace.maximalIdeal_injective
      (HeightOneSpectrum.asIdeal_injective (congrArg Subtype.val h))
  · intro q _
    have hq : (q : Ideal (𝓞 F)) ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver v.maximalIdeal.ne_bot q.2
    refine ⟨FinitePlace.mk ⟨(q : Ideal (𝓞 F)), q.2.1, hq⟩, ?_, ?_⟩
    · rw [mem_placesOverFinset]
      change (FinitePlace.mk _).maximalIdeal.asIdeal.LiesOver _
      rw [FinitePlace.maximalIdeal_mk]
      exact q.2.2
    · refine Subtype.ext ?_
      change (FinitePlace.mk _).maximalIdeal.asIdeal = _
      rw [FinitePlace.maximalIdeal_mk]
  · intro w hw
    rfl

 
theorem prod_apply_algebraMap (v : FinitePlace K) (y : K) :
    ∏ w ∈ placesOverFinset F v, w (algebraMap K F y) = v y ^ finrank K F := by
  rw [Finset.prod_congr rfl (fun w hw => by
      have : w.LiesOver v := mem_placesOverFinset.mp hw
      exact apply_algebraMap w v y), Finset.prod_pow_eq_pow_sum, sum_localDegree]

end NumberField.FinitePlace

namespace NumberField.InfinitePlace

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

variable (F) in
omit [NumberField K] in

 
theorem finite_placesOver (v : InfinitePlace K) : (placesOver F v).Finite := Set.toFinite _

variable (F) in
 
noncomputable def placesOverFinset (v : InfinitePlace K) : Finset (InfinitePlace F) :=
  (finite_placesOver F v).toFinset

omit [NumberField K] in
@[simp] theorem mem_placesOverFinset {v : InfinitePlace K} {w : InfinitePlace F} :
    w ∈ placesOverFinset F v ↔ w.LiesOver v := by
  rw [placesOverFinset, Set.Finite.mem_toFinset]
  exact Iff.rfl




 
theorem sum_mult (v : InfinitePlace K) :
    ∑ w ∈ placesOverFinset F v, w.mult = v.mult * finrank K F := by
  classical
  have hset : placesOverFinset F v = (placesOver F v).toFinset := by
    ext w
    rw [mem_placesOverFinset, Set.mem_toFinset]
    exact Iff.rfl
  rw [hset, ← sum_inertiaDeg_eq_finrank K F v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have : w.LiesOver v := by rw [Set.mem_toFinset] at hw; exact hw
  let := AbsoluteValue.Completion.algebraOfLiesOver v.1 w.1
  rw [inertiaDeg_eq_finrank, mult_mul_finrank]

 
theorem prod_apply_algebraMap_pow_mult (v : InfinitePlace K) (y : K) :
    ∏ w ∈ placesOverFinset F v, w (algebraMap K F y) ^ w.mult
      = (v y ^ v.mult) ^ finrank K F := by
  rw [Finset.prod_congr rfl (fun w hw => by
      have : w.LiesOver v := mem_placesOverFinset.mp hw
      rw [comp_of_comap_eq (LiesOver.comap_eq w v) y]),
    Finset.prod_pow_eq_pow_sum, sum_mult, pow_mul]

end NumberField.InfinitePlace

section Examples

 

open NumberField.FinitePlace NumberField.InfinitePlace

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]


 
example (v : FinitePlace K) : ∑ w ∈ placesOverFinset K v, w.localDegree K = 1 := by
  rw [sum_localDegree, Module.finrank_self]



 
example (w : FinitePlace F) (v : FinitePlace K) [w.LiesOver v] (h : w.localDegree K ≠ 1) :
    ¬ w.1.LiesOver v.1 := fun hlo => h ((liesOver_val_iff_localDegree_eq_one w v).mp hlo)


 
example (v : InfinitePlace K) (hv : v.IsComplex) (y : K) :
    ∏ w ∈ placesOverFinset F v, w (algebraMap K F y) ^ w.mult = v y ^ (2 * Module.finrank K F) := by
  rw [prod_apply_algebraMap_pow_mult, hv.mult_eq_two, pow_mul]


 
example (v : FinitePlace K) : (placesOverFinset F v).card ≤ Module.finrank K F := by
  rw [← sum_localDegree (F := F) v]
  simpa using Finset.card_nsmul_le_sum (placesOverFinset F v) (fun w => w.localDegree K) 1
    (fun w _ => w.localDegree_pos)

end Examples
end
end BaysSec_137

section BaysSec_138













 

open Real

namespace Matveev.Baker

 
def box (N L : ℕ) : Finset (Idx N) :=
  Finset.range (L + 1) ×ˢ (Fintype.piFinset fun _ : Fin N ↦ Finset.range (L + 1)) ×ˢ
    Finset.range (L + 1)

lemma mem_box {N L : ℕ} {j : Idx N} :
    j ∈ box N L ↔ j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L := by
  simp [box]

lemma card_box (N L : ℕ) : (box N L).card = (L + 1) ^ (N + 2) := by
  simp [box, Finset.card_product, Fintype.card_piFinset]
  ring

namespace Data

variable {N : ℕ} (D : Data N) {L : ℕ} {B : ℝ}

section Bounds

variable (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B) (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B)
  {j : Idx N} (hj : j ∈ box N L)
include hB hj

omit hB in
include hβ₀ in
lemma norm_c_le : ‖D.c j‖ ≤ (L + 1) * B := by
  have h := (mem_box.mp hj).2.2
  rw [c, norm_mul, Complex.norm_natCast]
  gcongr
  · exact_mod_cast h.trans (Nat.le_succ L)

include hβ in
lemma norm_γ_le (r : Fin N) : ‖D.γ j r‖ ≤ 2 * (L + 1) * B := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have h1' : ((j.2.1 r : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast (h1 r).trans (Nat.le_succ L)
  have h2' : ((j.2.2 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h2.trans (Nat.le_succ L)
  calc ‖D.γ j r‖ ≤ ‖((j.2.1 r : ℕ) : ℂ)‖ + ‖((j.2.2 : ℕ) : ℂ) * D.β r‖ := norm_add_le _ _
    _ ≤ (L + 1) + (L + 1) * B := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        gcongr
        exact hβ r
    _ ≤ 2 * (L + 1) * B := by nlinarith

include hβ hℓ in
lemma norm_P_le {T : ℕ} (m : Fin N → ℕ) (hm : ∑ r, m r ≤ T) :
    ‖D.P j m‖ ≤ (2 * (L + 1) * B ^ 2) ^ T := by
  have hbase : 1 ≤ 2 * ((L : ℝ) + 1) * B ^ 2 := by
    have : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  rw [P, norm_prod]
  calc ∏ r, ‖(D.γ j r * D.ℓ r) ^ m r‖ ≤ ∏ r, (2 * (L + 1) * B ^ 2) ^ m r := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ ?_
        rw [norm_pow, norm_mul]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        calc ‖D.γ j r‖ * ‖D.ℓ r‖ ≤ (2 * (L + 1) * B) * B :=
              mul_le_mul (norm_γ_le D hB hβ hj r) (hℓ r) (norm_nonneg _)
                (mul_nonneg (by positivity) (by linarith))
          _ = 2 * (L + 1) * B ^ 2 := by ring
    _ = (2 * (L + 1) * B ^ 2) ^ ∑ r, m r := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := pow_le_pow_right₀ hbase hm

include hβ hβ₀ hℓ in
lemma norm_W_le : ‖D.W j‖ ≤ 2 * (N + 1) * (L + 1) * B ^ 2 := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hc := norm_c_le D hβ₀ hj
  have hsum : ‖∑ r, D.γ j r * D.ℓ r‖ ≤ N * (2 * (L + 1) * B ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r, ‖D.γ j r * D.ℓ r‖ ≤ ∑ _r : Fin N, 2 * (L + 1) * B ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_mul]
          have := norm_γ_le D hB hβ hj r
          calc ‖D.γ j r‖ * ‖D.ℓ r‖ ≤ (2 * (L + 1) * B) * B := by gcongr; exact hℓ r
            _ = 2 * (L + 1) * B ^ 2 := by ring
      _ = N * (2 * (L + 1) * B ^ 2) := by simp
  calc ‖D.W j‖ ≤ ‖D.c j‖ + ‖∑ r, D.γ j r * D.ℓ r‖ := norm_add_le _ _
    _ ≤ (L + 1) * B + N * (2 * (L + 1) * B ^ 2) := add_le_add hc hsum
    _ ≤ 2 * (N + 1) * (L + 1) * B ^ 2 := by
        have h1 : B ≤ 2 * B ^ 2 := by nlinarith
        have h2 : (L + 1) * B ≤ (L + 1) * (2 * B ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        nlinarith

include hβ₀ in
 
lemma Qbar_le {T m₀ : ℕ} (hm₀ : m₀ ≤ T) {R : ℝ} (hR : 1 ≤ R) :
    ∑ μ ∈ Finset.range (m₀ + 1),
        ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ) ≤
      (T + 1) * (2 * (L + 1) * B) ^ T * R ^ L := by
  have hj1 := (mem_box.mp hj).1
  have hc := norm_c_le D hβ₀ hj
  have hLB : 1 ≤ ((L : ℝ) + 1) * B := one_le_mul_of_one_le_of_one_le (by
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith) hB
  have hterm : ∀ μ ∈ Finset.range (m₀ + 1),
      ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ) ≤
        (2 * (L + 1) * B) ^ T * R ^ L := by
    intro μ hμ
    rw [Finset.mem_range] at hμ
    have hch : ((m₀.choose μ : ℕ) : ℝ) ≤ 2 ^ m₀ := by exact_mod_cast Nat.choose_le_two_pow m₀ μ
    have hdesc : ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((L + 1) * B) ^ μ := by
      calc ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((L : ℝ) + 1) ^ μ := by
            exact_mod_cast (Nat.descFactorial_le_pow _ _).trans
              (Nat.pow_le_pow_left (hj1.trans (Nat.le_succ L)) _)
        _ ≤ ((L + 1) * B) ^ μ := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) hB
    have hX : (1 : ℝ) ≤ 2 * ((L + 1) * B) := by linarith
    calc ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ)
        ≤ 2 ^ m₀ * ((L + 1) * B) ^ μ * ((L + 1) * B) ^ (m₀ - μ) * R ^ L := by
          rw [Nat.cast_mul]
          gcongr
          omega
      _ = (2 * ((L + 1) * B)) ^ m₀ * R ^ L := by
          rw [mul_assoc (2 ^ m₀), ← pow_add, Nat.add_sub_cancel' (by omega), ← mul_pow]
      _ ≤ (2 * ((L + 1) * B)) ^ T * R ^ L := by
          gcongr
      _ = (2 * (L + 1) * B) ^ T * R ^ L := by ring
  calc _ ≤ ∑ _μ ∈ Finset.range (m₀ + 1), (2 * (L + 1) * B) ^ T * R ^ L := Finset.sum_le_sum hterm
    _ = ((m₀ : ℝ) + 1) * ((2 * (L + 1) * B) ^ T * R ^ L) := by simp
    _ ≤ ((T : ℝ) + 1) * ((2 * (L + 1) * B) ^ T * R ^ L) := by
        gcongr
    _ = _ := by ring

end Bounds



 
theorem norm_f_box_le_exp {B P X R : ℝ} (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B)
    (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B) (p : Idx N → ℂ) (hP : 0 < P)
    (hp : ∀ j ∈ box N L, ‖p j‖ ≤ P) {T m₀ : ℕ} {m : Fin N → ℕ} (hm : m₀ + ∑ r, m r ≤ T)
    (hR : 1 ≤ R) (hLX : (L : ℝ) + 1 ≤ X) (hTX : (T : ℝ) + 1 ≤ X) (hRX : R ≤ X) {z : ℂ}
    (hz : ‖z‖ ≤ R) :
    ‖D.f (box N L) p m₀ m z‖ ≤
      exp ((N + 3 + 2 * T + L) * log (4 * B ^ 2 * X) + log P +
        2 * (N + 1) * (L + 1) * B ^ 2 * R) := by
  have hB0 : 0 ≤ B := by linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hX1 : 1 ≤ X := by linarith
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  set E := 4 * B ^ 2 * X with hE
  have hE0 : 0 < E := by positivity
  have hLE : (L : ℝ) + 1 ≤ E := by nlinarith
  have hTE : (T : ℝ) + 1 ≤ E := by nlinarith
  have hRE : R ≤ E := by nlinarith
  have h2E : 2 * ((L : ℝ) + 1) * B ≤ E := by nlinarith
  have h2E' : 2 * ((L : ℝ) + 1) * B ^ 2 ≤ E := by nlinarith
  set Wb := 2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 with hWb
  set Bd := P * ((T + 1) * (2 * (L + 1) * B) ^ T * R ^ L) * (2 * (L + 1) * B ^ 2) ^ T *
    exp (Wb * R) with hBd
  have hterm : ∀ j ∈ box N L, ‖p j‖ * (∑ μ ∈ Finset.range (m₀ + 1),
      ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ)) *
      ‖D.P j m‖ * exp (R * ‖D.W j‖) ≤ Bd := by
    intro j hj
    have h1 := hp j hj
    have h2 := Qbar_le D hB hβ₀ hj (T := T) (m₀ := m₀) (by omega) hR
    have h3 := norm_P_le D hB hβ hℓ hj m (T := T) (by omega)
    have h4 := norm_W_le D hB hβ hβ₀ hℓ hj
    have hQ0 : 0 ≤ ∑ μ ∈ Finset.range (m₀ + 1),
        ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ) :=
      Finset.sum_nonneg fun μ _ ↦ mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
    have hexp : exp (R * ‖D.W j‖) ≤ exp (Wb * R) := by
      rw [exp_le_exp, mul_comm]
      exact mul_le_mul_of_nonneg_right h4 (by linarith)
    rw [hBd]
    gcongr
  calc ‖D.f (box N L) p m₀ m z‖ ≤ _ := D.norm_f_le (box N L) p m₀ m hz
    _ ≤ ∑ _j ∈ box N L, Bd := Finset.sum_le_sum hterm
    _ = ((L : ℝ) + 1) ^ (N + 2) * Bd := by
        rw [Finset.sum_const, card_box, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ E ^ (N + 2) * (P * (E * E ^ T * E ^ L) * E ^ T * exp (Wb * R)) := by
        rw [hBd]
        gcongr
    _ = E ^ (N + 3 + 2 * T + L) * P * exp (Wb * R) := by ring
    _ = _ := by
        have hpow : E ^ (N + 3 + 2 * T + L) = exp (((N + 3 + 2 * T + L : ℕ) : ℝ) * log E) := by
          rw [exp_nat_mul, exp_log hE0]
        rw [exp_add, exp_add, exp_log hP, hpow]
        push_cast
        ring_nf

end Data

end Matveev.Baker
end BaysSec_138

section BaysSec_139

open Filter

namespace Q475

 
theorem laurent_eventually_minimal {ι A : Type} (U : Ultrafilter ι)
    (f : A → ι → ℂ) (T : Finset A)
    (he : (∑ a ∈ T, germHom U (f a)) = 0)
    (hmin : ∀ R : Finset A, R ⊂ T → R.Nonempty →
      (∑ a ∈ R, germHom U (f a)) ≠ 0) :
    ∀ᶠ i in (U : Filter ι), (∑ a ∈ T, f a i) = 0 ∧
      (∀ R : Finset A, R ⊂ T → R.Nonempty → (∑ a ∈ R, f a i) ≠ 0) := by
  classical
  have hall : ∀ᶠ i in (U : Filter ι), ∀ R ∈ T.powerset,
      R ⊂ T → R.Nonempty → (∑ a ∈ R, f a i) ≠ 0 := by
    rw [eventually_all_finset]
    intro R _
    by_cases hr : R ⊂ T ∧ R.Nonempty
    · have h := hmin R hr.1 hr.2
      rw [← map_sum, germHom_ne_zero] at h
      filter_upwards [h] with i hi
      exact fun _ _ => by simpa only [Finset.sum_apply] using hi
    · exact Eventually.of_forall fun _ hR hne => (hr ⟨hR, hne⟩).elim
  rw [← map_sum, germHom_eq_zero] at he
  filter_upwards [he, hall] with i hi hsub
  refine ⟨?_, fun R hR => hsub R (Finset.mem_powerset.mpr hR.1) hR⟩
  simpa only [Finset.sum_apply] using hi


 
theorem laurent_linear {ι : Type} {n r : ℕ} (H : LaurentConstant)
    (U : Ultrafilter ι) (χ : (Fin n → ℤ) → Ultra U)
    (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0) (ζ : (Fin n → ℤ) → ℂ)
    (hformula : ∀ v, χ v = germHom U (fun i => ζ v * ∏ t, α t ^ (m i v t)))
    (hfree : ∀ v, v ≠ 0 → ∀ c : ℂ, χ v ≠ algebraMap ℂ (Ultra U) c)
    (h0 : χ 0 = 1) (hne : ∀ v, χ v ≠ 0) :
    ∀ (S : Finset (Fin n → ℤ)) (p : (Fin n → ℤ) → ℂ),
      (∃ u ∈ S, p u ≠ 0) → ∑ u ∈ S, algebraMap ℂ (Ultra U) (p u) * χ u ≠ 0 := by
  classical
  rintro S p ⟨u, hu, hp⟩ he
  have hterm : algebraMap ℂ (Ultra U) (p u) * χ u ≠ 0 := by
    refine mul_ne_zero ((map_ne_zero_iff _ (algebraMap ℂ (Ultra U)).injective).mpr hp) ?_
    by_cases h : u = 0
    · rw [h, h0]
      exact one_ne_zero
    · exact hne u
  obtain ⟨T, hT, hsum, hmin, v, hv, w, hw, hvw⟩ :=
    laurent_minimal (fun a => algebraMap ℂ (Ultra U) (p a) * χ a) S ⟨u, hu, hterm⟩ he
  let f := fun (a : Fin n → ℤ) (i : ι) => p a * (ζ a * ∏ t, α t ^ (m i a t))
  have hf (a : Fin n → ℤ) : germHom U (f a) = algebraMap ℂ (Ultra U) (p a) * χ a := by
    rw [hformula]
    rfl
  have hev := laurent_eventually_minimal U f T
    (by simpa only [hf] using hsum)
    (by simpa only [hf] using hmin)
  obtain ⟨B, hB⟩ := laurent_constant_values H α hα ζ p T hT v w hv hw
  have hfinite : ∀ᶠ i in (U : Filter ι), ∃ c : ↥B,
      ζ (v - w) * ∏ t, α t ^ (m i (v - w) t) = c.val := by
    filter_upwards [hev] with i hi
    exact ⟨⟨_, hB (m i) hi.1 hi.2⟩, rfl⟩
  obtain ⟨c, hc⟩ := Ultrafilter.eventually_exists_iff.mp hfinite
  apply hfree (v - w) (sub_ne_zero.mpr hvw) c.val
  rw [hformula, ← germHom_const, germHom_eq]
  exact hc

end Q475
end BaysSec_139

section BaysSec_140

namespace Q475

variable {ι : Type} {n r : ℕ}


 
theorem isAlgebraic_exponent_germ (U : Ultrafilter ι) (x : ι → ℂ)
    (y : Fin n → ι → ℂ) (β : Fin r → ℂ) (M : ι → Fin r → ℤ) (N : ℕ)
    (hy : ∀ i a, IsAlgebraic ℚ (y i a))
    (hβ : LinearIndependent (algebraicClosure ℚ ℂ) β)
    (hM : ∀ a, (N : ℂ) * x a = ∑ j, β j * (M a j : ℂ))
    (hx : IsAlgebraic (IntermediateField.adjoin ℂ (Set.range fun i => germHom U (y i)))
      (germHom U x)) (j : Fin r) :
    IsAlgebraic (IntermediateField.adjoin ℂ (Set.range fun i => germHom U (y i)))
      (germHom U (fun a => (M a j : ℂ))) := by
  let K := IntermediateField.adjoin ℂ (Set.range fun i => germHom U (y i))
  refine isAlgebraic_of_conjugate_sum (Set.range fun i => germHom U (y i))
    β (fun l => germHom U (fun a => (M a l : ℂ))) hβ ?_ ?_ j
  · intro σ
    refine ⟨germAut U σ, ?_, ?_, ?_⟩
    · intro z
      change germAut U σ (germHom U (fun _ => z)) = _
      rw [germAut_apply]
      rfl
    · intro l
      rw [germAut_apply]
      exact congrArg (germHom U) (baysFunext fun a => map_intCast σ (M a l))
    · rintro _ ⟨i, rfl⟩
      rw [germAut_apply]
      apply congrArg (germHom U)
      funext a
      exact σ.commutes (⟨y i a, mem_algebraicClosure_iff.mpr (hy i a)⟩ :
        algebraicClosure ℚ ℂ)
  · have hs : (∑ l, algebraMap ℂ (Ultra U) (β l) *
          germHom U (fun a => (M a l : ℂ))) =
        algebraMap ℂ (Ultra U) (N : ℂ) * germHom U x := by
      simp only [← germHom_const, ← map_mul, ← map_sum]
      apply congrArg (germHom U)
      funext a
      simpa only [Finset.sum_apply, Pi.mul_apply] using (hM a).symm
    rw [hs]
    have hN : IsAlgebraic K (algebraMap ℂ (Ultra U) (N : ℂ)) :=
      isAlgebraic_algebraMap (A := Ultra U)
        (⟨algebraMap ℂ (Ultra U) (N : ℂ), K.algebraMap_mem _⟩ : K)
    exact hN.mul hx

end Q475
end BaysSec_140

section BaysSec_141

namespace Q475

variable {n : ℕ}

private theorem bp141_translated_term (b : ExpBlock n) (z : Fin n → ℂ) (p : Point n)
    (u : Fin n → ℤ) :
    b.term (p.1, z * p.2) u = b.term p u * character u z := by
  simp only [ExpBlock.term, character, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
  ring


 
private theorem bp141_translated_subsum (V : Set (Point n)) (b : ExpBlock n) (z : Fin n → ℂ)
    (heq : ∀ T ⊆ b.support, (ExpBlock.mk T b.coeff).MinimalOn V →
      ∀ u ∈ T, ∀ w ∈ T, character u z = character w z)
    (p : V) (R : Finset (Fin n → ℤ)) (hR : R ⊆ b.support)
    (hz : ∀ q : V, (∑ u ∈ R, b.term q.val u) = 0) :
    (∑ u ∈ R, b.term (p.val.1, z * p.val.2) u) = 0 := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases hsplit : ∃ T : Finset (Fin n → ℤ), T ⊂ R ∧ T.Nonempty ∧
        (fun q : V => ∑ u ∈ T, b.term q.val u) = 0
    · obtain ⟨T, hT, ht, he⟩ := hsplit
      have heT (q : V) : (∑ u ∈ T, b.term q.val u) = 0 := congrFun he q
      have hd (q : V) : (∑ u ∈ R \ T, b.term q.val u) = 0 := by
        rw [Finset.sum_sdiff_eq_sub hT.1, hz q, heT q, sub_zero]
      rw [← Finset.sum_sdiff hT.1,
        ih (R \ T) (Finset.sdiff_ssubset hT.1 ht)
          (fun _ hu => hR (Finset.mem_sdiff.mp hu).1) hd,
        ih T hT (fun _ hu => hR (hT.1 hu)) heT, add_zero]
    rcases R.eq_empty_or_nonempty with hr | hr
    · simp [hr]
    obtain ⟨w, hw⟩ := hr
    have hconstant : ∀ u ∈ R, character u z = character w z := by
      by_cases hs : ∃ v, R = {v}
      · obtain ⟨v, rfl⟩ := hs
        intro u hu
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]
      have hm : (ExpBlock.mk R b.coeff).MinimalOn V := by
        refine ⟨⟨w, hw⟩, ?_, hz, fun T hT ht he => hsplit ⟨T, hT, ht, he⟩⟩
        intro u hu he
        have huR : ({u} : Finset (Fin n → ℤ)) ⊂ R :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.singleton_subset_iff.mpr hu, fun e => hs ⟨u, e.symm⟩⟩
        refine hsplit ⟨{u}, huR, Finset.singleton_nonempty u, ?_⟩
        funext q
        rw [Finset.sum_singleton]
        exact congrFun he q
      exact fun u hu => heq R hR hm u hu w hw
    calc
      _ = ∑ u ∈ R, b.term p.val u * character w z := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [bp141_translated_term, hconstant u hu]
      _ = 0 := by rw [← Finset.sum_mul, hz p, zero_mul]


 
theorem denominator_blocks (V : Set (Point n)) (ht : Toric V) (hc : ExpClosed V) :
    ∃ B : Finset (ExpBlock n), (∀ b ∈ B, b.MinimalOn V) ∧
      (∀ z : Fin n → ℂ, (∀ i, z i ≠ 0) →
        (∀ b ∈ B, ∀ u ∈ b.support, ∀ w ∈ b.support, character u z = character w z) →
        z ∈ pureStabilizer V) := by
  classical
  obtain ⟨E, hE⟩ := hc
  let B := (E.biUnion fun b => b.support.powerset.image
    (fun T => ExpBlock.mk T b.coeff)).filter fun c => c.MinimalOn V
  refine ⟨B, fun b hb => (Finset.mem_filter.mp hb).2, ?_⟩
  have hforward (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0)
      (heq : ∀ b ∈ B, ∀ u ∈ b.support, ∀ w ∈ b.support, character u z = character w z)
      (p : V) : (p.val.1, z * p.val.2) ∈ V := by
    apply (hE _ (fun i => mul_ne_zero (hz i) (ht p i))).mpr
    intro b hb
    refine bp141_translated_subsum V b z ?_ p b.support (Finset.Subset.refl _)
      (fun q => (hE q.val (ht q)).mp q.property b hb)
    intro T hT hm
    apply heq (ExpBlock.mk T b.coeff)
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨b, hb,
      Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr hT, rfl⟩⟩, hm⟩
  intro z hz heq
  refine ⟨hz, fun p => ⟨fun hp => hforward z hz heq ⟨p, hp⟩, ?_⟩⟩
  intro hp
  have hinv (u : Fin n → ℤ) : character u z⁻¹ = (character u z)⁻¹ := by
    simp only [character, Pi.inv_apply, inv_zpow, Finset.prod_inv_distrib]
  have hi : ∀ b ∈ B, ∀ u ∈ b.support, ∀ w ∈ b.support,
      character u z⁻¹ = character w z⁻¹ := by
    intro b hb u hu w hw
    rw [hinv, hinv, heq b hb u hu w hw]
  have hback : (p.1, z⁻¹ * (z * p.2)) ∈ V :=
    hforward z⁻¹ (fun i => inv_ne_zero (hz i)) hi ⟨_, hp⟩
  have hcancel : z⁻¹ * (z * p.2) = p.2 := by
    funext i
    simp only [Pi.mul_apply, Pi.inv_apply, inv_mul_cancel_left₀ (hz i)]
  rw [hcancel] at hback
  exact hback

end Q475
end BaysSec_141

section BaysSec_142

namespace Q475

 
theorem denominator_basis {n r : ℕ} (β : Fin r → ℂ) (x : Fin n → ℂ)
    (hx : ∀ i, x i ∈ Submodule.span ℚ (Set.range β)) :
    ∃ Q : Fin n → Fin r → ℚ, x = rationalPoint β Q := by
  have h (i : Fin n) : ∃ c : Fin r → ℚ, ∑ j, c j • β j = x i :=
    (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hx i)
  choose Q hQ using h
  exact ⟨Q, funext fun i => (hQ i).symm⟩


 
theorem denominator_fg {n r : ℕ} (β : Fin r → ℂ) (N : ℕ) (hN : 0 < N) :
    ∃ (γ : Fin r → ℂ) (Λ : AddSubgroup (Fin n → ℂ)), Λ.FG ∧
      ∀ Q : Fin n → Fin r → ℚ, (∀ i j, ∃ a : ℤ, (N : ℚ) * Q i j = a) →
        rationalPoint β Q ∈ Λ ∧
          ∃ M : Fin n → Fin r → ℤ, ∀ i, rationalPoint β Q i = ∑ j, (M i j : ℂ) * γ j := by
  classical
  let γ (j : Fin r) := β j / (N : ℂ)
  let g (p : Fin n × Fin r) (i : Fin n) := if p.1 = i then γ p.2 else 0
  let Λ := AddSubgroup.closure (Set.range g)
  refine ⟨γ, Λ, (AddSubgroup.fg_iff Λ).mpr ⟨Set.range g, rfl, Set.finite_range g⟩, ?_⟩
  intro Q hQ
  choose M hM using hQ
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hrep (i : Fin n) : rationalPoint β Q i = ∑ j, (M i j : ℂ) * γ j := by
    unfold rationalPoint
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : (N : ℂ) * (Q i j : ℂ) = (M i j : ℂ) := by
      exact_mod_cast hM i j
    rw [Rat.smul_def, ← hc, mul_comm (N : ℂ), mul_assoc, mul_div_cancel₀ _ hn]
  refine ⟨?_, M, hrep⟩
  have heq : rationalPoint β Q = ∑ j, ∑ i, M i j • g (i, j) := by
    funext k
    rw [hrep]
    simp [Finset.sum_apply, g, zsmul_eq_mul, mul_ite]
  rw [heq]
  refine Λ.sum_mem fun j _ => Λ.sum_mem fun i _ => ?_
  exact Λ.zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self (i, j))) _

end Q475
end BaysSec_142

section BaysSec_143

open Filter
namespace Q475

variable {n : ℕ}

theorem denominator_eval_mem (V : Set (Point n)) (P : MvPolynomial (Fin n) ℂ) :
    (fun p : V => MvPolynomial.eval p.val.1 P) ∈ coord V := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact (coord V).algebraMap_mem a
  | add P Q hP hQ =>
    simp only [MvPolynomial.eval_add]
    exact add_mem hP hQ
  | mul_X P i hP =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    have hi : (fun p : V => p.val.1 i) ∈ coord V :=
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))
    exact mul_mem hP hi

theorem denominator_term_mem (V : Set (Point n)) (b : ExpBlock n) (u : Fin n → ℤ) :
    (fun p : V => b.term p.val u) ∈ coord V := by
  have hu : (fun p : V => character u p.val.2) ∈ coord V :=
    Algebra.subset_adjoin (Or.inr ⟨u, rfl⟩)
  exact mul_mem (denominator_eval_mem V (b.coeff u)) hu

theorem denominator_subsum_mem (V : Set (Point n)) (b : ExpBlock n)
    (R : Finset (Fin n → ℤ)) :
    (fun p : V => ∑ u ∈ R, b.term p.val u) ∈ coord V := by
  have he : (fun p : V => ∑ u ∈ R, b.term p.val u) =
      ∑ u ∈ R, (fun p : V => b.term p.val u) := by
    funext p
    rw [Finset.sum_apply]
  rw [he]
  exact (coord V).sum_mem (fun u _ => denominator_term_mem V b u)

 
theorem denominator_generic (V : Set (Point n)) (Λ : AddSubgroup (Fin n → ℂ))
    (U : Ultrafilter (Hits V Λ))
    (hU : ∀ f : V → ℂ, f ∈ coord V → f ≠ 0 →
      ∀ᶠ a in (U : Filter (Hits V Λ)), f (hit V Λ a) ≠ 0)
    (b : ExpBlock n) (hb : b.MinimalOn V) :
    ∀ᶠ a in (U : Filter (Hits V Λ)), b.Minimal (hit V Λ a).val := by
  classical
  have hterm : ∀ᶠ a in (U : Filter (Hits V Λ)), ∀ u ∈ b.support,
      b.term (hit V Λ a).val u ≠ 0 := by
    rw [eventually_all_finset]
    exact fun u hu => hU _ (denominator_term_mem V b u) (hb.2.1 u hu)
  have hsub : ∀ᶠ a in (U : Filter (Hits V Λ)), ∀ R ∈ b.support.powerset,
      R ⊂ b.support → R.Nonempty → (∑ u ∈ R, b.term (hit V Λ a).val u) ≠ 0 := by
    rw [eventually_all_finset]
    intro R _
    by_cases hR : R ⊂ b.support ∧ R.Nonempty
    · exact (hU _ (denominator_subsum_mem V b R) (hb.2.2.2 R hR.1 hR.2)).mono
        fun _ ha _ _ => ha
    · exact Eventually.of_forall fun _ hs hn => (hR ⟨hs, hn⟩).elim
  filter_upwards [hterm, hsub] with a ha hs
  exact ⟨hb.1, ha, hb.2.2.1 (hit V Λ a),
    fun R hR => hs R (Finset.mem_powerset.mpr hR.1) hR⟩

end Q475
end BaysSec_143

section BaysSec_144

noncomputable section
namespace Q475






 
def Gunaydin : Prop :=
  ∀ {I : Type} {n r k : ℕ} (S : Finset I), S.Nonempty →
    ∀ (p : I → MvPolynomial (Fin k) ℂ)
      (d : (Fin n → Fin r → ℚ) →ₗ[ℚ] (Fin k → ℂ))
      (l : I → (Fin n → Fin r → ℚ) →ₗ[ℚ] ℂ),
    ∃ N : ℕ, 0 < N ∧ ∀ Q : Fin n → Fin r → ℚ,
      (∑ u ∈ S, MvPolynomial.eval (d Q) (p u) * Complex.exp (l u Q)) = 0 →
      (∀ R : Finset I, R ⊂ S → R.Nonempty →
        (∑ u ∈ R, MvPolynomial.eval (d Q) (p u) * Complex.exp (l u Q)) ≠ 0) →
      ∃ b : Fin n → Fin r → ℚ, (∀ i j, ∃ a : ℤ, (N : ℚ) * b i j = a) ∧
        ∀ u ∈ S, ∀ w ∈ S, l u (Q - b) = l w (Q - b)

variable {n r : ℕ}

def rationalPointLinear (β : Fin r → ℂ) :
    (Fin n → Fin r → ℚ) →ₗ[ℚ] (Fin n → ℂ) where
  toFun := rationalPoint β
  map_add' Q R := by
    funext i
    simp only [rationalPoint, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a Q := by
    funext i
    simp only [rationalPoint, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_assoc]

def exponentLinear (β : Fin r → ℂ) (u : Fin n → ℤ) :
    (Fin n → Fin r → ℚ) →ₗ[ℚ] ℂ where
  toFun Q := ∑ i, (u i : ℂ) * rationalPointLinear β Q i
  map_add' Q R := by
    simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a Q := by
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, mul_smul_comm]

theorem exponentLinear_formula (β : Fin r → ℂ) (u : Fin n → ℤ)
    (Q : Fin n → Fin r → ℚ) :
    exponentLinear β u Q = ∑ j, (∑ i, (u i : ℚ) * Q i j) • β j := by
  change (∑ i, (u i : ℂ) * ∑ j, Q i j • β j) = _
  simp only [Rat.smul_def, Finset.mul_sum, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem exponentLinear_graph (β : Fin r → ℂ) (u : Fin n → ℤ)
    (Q : Fin n → Fin r → ℚ) :
    Complex.exp (exponentLinear β u Q) =
      character u (graph (rationalPoint β Q)).2 := by
  change Complex.exp (∑ i, (u i : ℂ) * rationalPoint β Q i) =
    ∏ i, Complex.exp (rationalPoint β Q i) ^ u i
  rw [Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ => Complex.exp_int_mul _ _

theorem exponentLinear_difference (β : Fin r → ℂ) (hli : LinearIndependent ℚ β)
    (u w : Fin n → ℤ) (Q b : Fin n → Fin r → ℚ)
    (h : exponentLinear β u (Q - b) = exponentLinear β w (Q - b)) (j : Fin r) :
    (∑ i, ((u i - w i : ℤ) : ℚ) * Q i j) =
      ∑ i, ((u i - w i : ℤ) : ℚ) * b i j := by
  rw [exponentLinear_formula, exponentLinear_formula] at h
  let c := fun t => ∑ i, ((u i - w i : ℤ) : ℚ) * (Q i t - b i t)
  have hc : ∑ t, c t • β t = 0 := by
    simp only [c, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sub_smul]
    exact sub_eq_zero.mpr h
  have hz := Fintype.linearIndependent_iff.mp hli c hc j
  simpa only [c, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hz

end Q475
end
end BaysSec_144

section BaysSec_145

namespace Q475

theorem dual_coordinate_sum {n : ℕ} (φ : Module.Dual ℚ (Fin n → ℚ))
    (v : Fin n → ℚ) :
    φ v = ∑ i, v i * φ (Pi.single i 1) := by
  have expand : (∑ i, v i • (Pi.single i 1 : Fin n → ℚ)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    φ v = φ (∑ i, v i • (Pi.single i 1 : Fin n → ℚ)) := congrArg φ expand.symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]


 
theorem character_dual_exp {n : ℕ} (φ : Module.Dual ℚ (Fin n → ℚ))
    (s : ℝ) (u : Fin n → ℤ) :
    character u (fun i => Complex.exp ((s * (φ (Pi.single i 1) : ℝ) : ℝ) : ℂ)) =
      Complex.exp ((s * (φ (fun i => (u i : ℚ)) : ℝ) : ℝ) : ℂ) := by
  rw [dual_coordinate_sum φ]
  simp only [character, ← Complex.exp_int_mul, ← Complex.exp_sum]
  apply congrArg Complex.exp
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _


 
theorem denominator_span {n : ℕ} (V : Set (Point n)) (B : Finset (ExpBlock n))
    (hfin : (pureStabilizer V).Finite)
    (hst : ∀ z : Fin n → ℂ, (∀ i, z i ≠ 0) →
      (∀ b ∈ B, ∀ u ∈ b.support, ∀ w ∈ b.support, character u z = character w z) →
      z ∈ pureStabilizer V) :
    Submodule.span ℚ (blockDifferences B) = ⊤ := by
  apply top_unique
  intro x _
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  let z : ℝ → Fin n → ℂ := fun s i =>
    Complex.exp ((s * (φ (Pi.single i 1) : ℝ) : ℝ) : ℂ)
  have hz (s : ℝ) : z s ∈ pureStabilizer V := by
    apply hst (z s) (fun _ => Complex.exp_ne_zero _)
    intro b hb u hu w hw
    have heq : φ (fun i => (u i : ℚ)) = φ (fun i => (w i : ℚ)) := by
      rw [← sub_eq_zero, ← map_sub]
      apply hφ
      apply Submodule.subset_span
      refine ⟨b, hb, u, hu, w, hw, ?_⟩
      funext i
      simp only [Pi.sub_apply, Int.cast_sub]
    dsimp only [z]
    rw [character_dual_exp, character_dual_exp, heq]
  rw [dual_coordinate_sum φ x]
  apply Finset.sum_eq_zero
  intro i _
  suffices φ (Pi.single i 1) = 0 by rw [this, mul_zero]
  by_contra hne
  have hreal : (φ (Pi.single i 1) : ℝ) ≠ 0 := by exact_mod_cast hne
  have hinj : Function.Injective z := by
    intro s t h
    have hi := congrFun h i
    dsimp only [z] at hi
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.ofReal_inj,
      Real.exp_eq_exp] at hi
    exact mul_right_cancel₀ hreal hi
  exact Set.infinite_of_injective_forall_mem hinj hz hfin

end Q475
end BaysSec_145

section BaysSec_146

namespace Q475


 
private theorem bp146_eigenvalue_subsum {A X : Type} (T : X → X) (c : A → ℂ)
    (a : ℂ) (S : Finset A) (f : A → X → ℂ)
    (heigen : ∀ i x, f i (T x) = c i * f i x)
    (hsum : ∀ x, (∑ i ∈ S, f i x) = 0) :
    ∀ x, (∑ i ∈ S with c i = a, f i x) = 0 := by
  classical
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases h : ∀ i ∈ S, c i = a
    · rw [Finset.filter_true_of_mem h]
      exact hsum
    push Not at h
    obtain ⟨j, hj, hja⟩ := h
    let g := fun (i : A) (x : X) => (c i - c j) * f i x
    have hg (i : A) (x : X) : g i (T x) = c i * g i x := by
      unfold g
      rw [heigen, mul_left_comm]
    have hzero (x : X) : (∑ i ∈ S.erase j, g i x) = 0 := by
      have hall : (∑ i ∈ S, g i x) = 0 := by
        calc
          _ = ∑ i ∈ S, (f i (T x) - c j * f i x) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            unfold g
            rw [heigen, sub_mul]
          _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
            hsum (T x), hsum x, mul_zero, sub_zero]
      rw [← Finset.add_sum_erase _ _ hj] at hall
      have hj0 : g j x = 0 := by simp [g]
      rwa [hj0, zero_add] at hall
    have hfilter : (S.erase j).filter (fun i => c i = a) =
        S.filter (fun i => c i = a) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun hi => ⟨hi.1.2, hi.2⟩, fun hi =>
        ⟨⟨fun e => hja (e ▸ hi.2), hi.1⟩, hi.2⟩⟩
    intro x
    have hsmall := ih (S.erase j) (Finset.erase_ssubset hj) g hg hzero x
    rw [hfilter] at hsmall
    apply (mul_eq_zero.mp (show (a - c j) * (∑ i ∈ S with c i = a, f i x) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr hja.symm)
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) hsmall
    intro i hi
    unfold g
    rw [(Finset.mem_filter.mp hi).2]


 
theorem stabilizer_blocks {n : ℕ} (V : Set (Point n)) (b : ExpBlock n)
    (hb : b.MinimalOn V) (z : Fin n → ℂ) (hz : z ∈ pureStabilizer V) :
    ∀ u ∈ b.support, ∀ w ∈ b.support, character u z = character w z := by
  classical
  let T : V → V := fun p => ⟨(p.val.1, z * p.val.2), (hz.2 p.val).mp p.property⟩
  let f := fun (u : Fin n → ℤ) (p : V) => b.term p.val u
  have heigen (u : Fin n → ℤ) (p : V) : f u (T p) = character u z * f u p := by
    simp only [f, T, ExpBlock.term, character, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
    ring
  intro u hu w hw
  by_contra h
  let R := b.support.filter fun v => character v z = character u z
  have hR : R ⊂ b.support := by
    refine ⟨Finset.filter_subset _ _, fun hsub => h ?_⟩
    exact (Finset.mem_filter.mp (hsub hw)).2.symm
  apply hb.2.2.2 R hR ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
  funext p
  exact bp146_eigenvalue_subsum T (fun v => character v z) (character u z)
    b.support f heigen hb.2.2.1 p

end Q475
end BaysSec_146

section BaysSec_147

namespace Q475


 
theorem stabilizer_dimension {n : ℕ} (V : Set (Point n)) (ht : Toric V)
    (hd : DimLE V n) (z : ℝ → Fin n → ℂ) (i : Fin n)
    (hinj : Function.Injective (fun s => z s i)) (hz : ∀ s, z s ∈ pureStabilizer V)
    (f : Fin n → V → ℂ) (hf : ∀ j, f j ∈ coord V) (hind : AlgebraicIndependent ℂ f)
    (hinv : ∀ s j (p : V), f j ⟨(p.val.1, z s * p.val.2), ((hz s).2 p.val).mp p.property⟩ =
      f j p) : False := by
  let π := fun p : V => fun j => f j p
  let g := fun (j : Fin n) (v : Fin n → ℂ) => v j
  let u := fun p : V => p.val.2 i
  have hfiber (p : V) : Set.Infinite (u '' {q | π q = π p}) := by
    have hu : Function.Injective (fun s => z s i * p.val.2 i) := by
      intro s t h
      exact hinj (mul_right_cancel₀ (ht p i) h)
    apply (Set.infinite_range_of_injective hu).mono
    rintro _ ⟨s, rfl⟩
    exact ⟨⟨(p.val.1, z s * p.val.2), ((hz s).2 p.val).mp p.property⟩,
      funext fun j => hinv s j p, rfl⟩
  let F : Fin (n+1) → V → ℂ := Fin.cons u f
  have hF : AlgebraicIndependent ℂ F :=
    independent_cons_of_infinite_fibers π g u hind hfiber
  have hm (j : Fin (n+1)) : F j ∈ coord V := by
    cases j using Fin.cases with
    | zero =>
      rw [show F 0 = u from rfl]
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    | succ j =>
      simpa only [F, Fin.cons_succ] using hf j
  apply hd (F ∘ (finSuccEquiv n).symm) (fun t => hm _)
  exact hF.comp _ (finSuccEquiv n).symm.injective

end Q475
end BaysSec_147

section BaysSec_148

namespace Q475


 
theorem stabilizer_finite_full {n : ℕ} (V : Set (Point n)) (B : Finset (ExpBlock n))
    (hfull : Submodule.span ℚ (blockDifferences B) = ⊤)
    (h : ∀ z ∈ pureStabilizer V, ∀ b ∈ B, ∀ u ∈ b.support, ∀ w ∈ b.support,
      character u z = character w z) : (pureStabilizer V).Finite := by
  classical
  have hspan (v : Fin n → ℚ) (hv : v ∈ Submodule.span ℚ (blockDifferences B)) :
      ∃ N : ℕ, 0 < N ∧ ∃ u : Fin n → ℤ, (∀ i, (u i : ℚ) = (N : ℚ) * v i) ∧
        ∀ z ∈ pureStabilizer V, character u z = 1 := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, u, hu, w, hw, rfl⟩ := hx
      refine ⟨1, one_pos, u - w, by simp, ?_⟩
      intro z hz
      have hwz : character w z ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hz.1 i)
      have he : character (u - w) z = character u z / character w z := by
        simp only [character, Pi.sub_apply, zpow_sub₀ (hz.1 _), Finset.prod_div_distrib]
      rw [he, h z hz b hb u hu w hw, div_self hwz]
    | zero => exact ⟨1, one_pos, 0, by simp, by simp [character]⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨M, hM, u, hu, hzu⟩ := ihx
      obtain ⟨N, hN, w, hw, hzw⟩ := ihy
      refine ⟨M * N, mul_pos hM hN, fun i => u i * (N : ℤ) + w i * (M : ℤ), ?_, ?_⟩
      · intro i
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
          Pi.add_apply, hu, hw]
        ring
      · intro z hz
        simp only [character, zpow_add₀ (hz.1 _), zpow_mul, Finset.prod_mul_distrib,
          Finset.prod_zpow]
        change character u z ^ (N : ℤ) * character w z ^ (M : ℤ) = 1
        rw [hzu z hz, hzw z hz, one_zpow, one_zpow, one_mul]
    | smul q x _ ih =>
      obtain ⟨N, hN, u, hu, hzu⟩ := ih
      refine ⟨q.den * N, mul_pos q.den_pos hN, fun i => u i * q.num, ?_, ?_⟩
      · intro i
        have hq : q * (q.den : ℚ) = q.num :=
          (eq_div_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)).mp (Rat.num_div_den q).symm
        rw [Int.cast_mul, hu, ← hq, Nat.cast_mul, Pi.smul_apply, smul_eq_mul]
        ring
      · intro z hz
        simp only [character, zpow_mul, Finset.prod_zpow]
        change character u z ^ q.num = 1
        rw [hzu z hz, one_zpow]
  have hcoord (i : Fin n) : ∃ N : ℕ, 0 < N ∧ ∀ z ∈ pureStabilizer V, z i ^ N = 1 := by
    obtain ⟨N, hN, u, hu, hzu⟩ := hspan (fun k => if k = i then 1 else 0)
      (by rw [hfull]; trivial)
    refine ⟨N, hN, ?_⟩
    intro z hz
    have he := hzu z hz
    unfold character at he
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)] at he
    · have hi : u i = (N : ℤ) := by
        have hi' : (u i : ℚ) = N := by simpa using hu i
        exact_mod_cast hi'
      simpa only [hi, zpow_natCast] using he
    · intro k _ hki
      have hk : u k = 0 := by
        have hk' : (u k : ℚ) = 0 := by simpa [hki] using hu k
        exact_mod_cast hk'
      rw [hk, zpow_zero]
  choose N hN using hcoord
  let f : pureStabilizer V → ∀ i : Fin n, ↥(Polynomial.nthRootsFinset (N i) (1 : ℂ)) :=
    fun z i => ⟨z.val i, (Polynomial.mem_nthRootsFinset (hN i).1 (1 : ℂ)).mpr
      ((hN i).2 z.val z.property)⟩
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective f ?_
  intro z w he
  exact Subtype.ext (baysFunext fun i => congrArg Subtype.val (congrFun he i))

end Q475
end BaysSec_148

section BaysSec_149

namespace Q475



 
theorem fg_gamma_values {n : ℕ} (Γ : AddSubgroup (Fin n → ℂ)) (hfg : Γ.FG)
    (B : Finset (ExpBlock n)) :
    ∃ V : Submodule (algebraicClosure ℚ ℂ) ℂ, V.FG ∧
      (∀ x ∈ Γ, ∀ b ∈ B, ∀ u ∈ b.support, MvPolynomial.eval x (b.coeff u) ∈ V) ∧
      ∃ (r : ℕ) (g : Fin r → ℂ), (∀ j, g j ≠ 0) ∧
        ∀ x ∈ Γ, ∀ i, ∃ m : Fin r → ℤ, Complex.exp (x i) = ∏ j, g j ^ m j := by
  classical
  obtain ⟨S, hS, hfin⟩ := (AddSubgroup.fg_iff Γ).mp hfg
  let : Fintype ↥S := hfin.fintype
  let e := Fintype.equivFin (↥S × Fin n)
  let β : Fin (Fintype.card (↥S × Fin n)) → ℂ :=
    fun j => (e.symm j).1.val (e.symm j).2
  have hspan (R : Type) [CommRing R] [Algebra R ℂ]
      (x : Fin n → ℂ) (hx : x ∈ Γ) (i : Fin n) :
      x i ∈ Submodule.span R (Set.range β) := by
    rw [← hS] at hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      refine Submodule.subset_span ⟨e (⟨x, hx⟩, i), ?_⟩
      simp only [β, Equiv.symm_apply_apply]
    | zero => simp
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | neg x _ hx => exact Submodule.neg_mem _ hx
  let W := Submodule.span (algebraicClosure ℚ ℂ) (Set.range β)
  have hW : W.FG := Submodule.fg_span (Set.finite_range β)
  let P : (Σ b : ↥B, ↥b.val.support) → MvPolynomial (Fin n) ℂ :=
    fun a => a.1.val.coeff a.2.val
  obtain ⟨V, hV, hmem⟩ := fg_polynomial_family_values W hW P
  refine ⟨V, hV, ?_, _, fun j => Complex.exp (β j), fun _ => Complex.exp_ne_zero _, ?_⟩
  · intro x hx b hb u hu
    exact hmem x (hspan (algebraicClosure ℚ ℂ) x hx) ⟨⟨b, hb⟩, ⟨u, hu⟩⟩
  · intro x hx i
    obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hspan ℤ x hx i)
    refine ⟨m, ?_⟩
    rw [← hm, Complex.exp_sum]
    exact Finset.prod_congr rfl fun j _ => by rw [zsmul_eq_mul, Complex.exp_int_mul]

end Q475
end BaysSec_149

section BaysSec_150

namespace Q475


 
theorem lift_block {n : ℕ} (F : IntermediateField (algebraicClosure ℚ ℂ) ℂ)
    (V : Submodule (algebraicClosure ℚ ℂ) F) (b : ExpBlock n) (x : Fin n → ℂ)
    (hmin : b.Minimal (graph x))
    (ha : ∀ u ∈ b.support, ∃ z ∈ V, (z : ℂ) = MvPolynomial.eval x (b.coeff u))
    (y : Fin n → F) (hy : ∀ i, (y i : ℂ) = Complex.exp (x i)) :
    ∃ a : ↥b.support → F, (∀ u, a u ≠ 0) ∧ (∀ u, a u ∈ V) ∧
      (∑ u : ↥b.support, a u * (∏ i, y i ^ u.val i)) = 0 ∧
      ∀ s : Finset ↥b.support, s.Nonempty → s ≠ Finset.univ →
        ∑ u ∈ s, a u * (∏ i, y i ^ u.val i) ≠ 0 := by
  classical
  choose a haV hcoe using fun u : ↥b.support => ha u.val u.property
  have hterm (u : ↥b.support) :
      algebraMap F ℂ (a u * (∏ i, y i ^ u.val i)) = b.term (graph x) u.val := by
    simp only [map_mul, map_prod, map_zpow₀, IntermediateField.algebraMap_apply,
      hcoe, hy, ExpBlock.term, graph, character]
  have hsum (s : Finset ↥b.support) :
      algebraMap F ℂ (∑ u ∈ s, a u * (∏ i, y i ^ u.val i)) =
      ∑ u ∈ s.image Subtype.val, b.term (graph x) u := by
    rw [map_sum, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    exact Finset.sum_congr rfl fun u _ => hterm u
  refine ⟨a, ?_, haV, ?_, ?_⟩
  · intro u hu
    apply hmin.2.1 u.val u.property
    rw [← hterm u, hu, zero_mul, map_zero]
  · have hfull : (Finset.univ : Finset ↥b.support).image Subtype.val = b.support := by
      ext u
      constructor
      · intro hu
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
        exact v.property
      · intro hu
        exact Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩
    apply (algebraMap F ℂ).injective
    rw [hsum, hfull, hmin.2.2.1, map_zero]
  · intro s hne hproper hz
    have hsub : s.image Subtype.val ⊂ b.support := by
      constructor
      · intro u hu
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
        exact v.property
      · intro h
        apply hproper
        apply Finset.Subset.antisymm (Finset.subset_univ _)
        intro u _
        obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (h u.property)
        exact (Subtype.ext he : v = u) ▸ hv
    apply hmin.2.2.2 _ hsub (hne.image _)
    rw [← hsum, hz, map_zero]

end Q475
end BaysSec_150

section BaysSec_151

namespace Q475


 
theorem blockDifferences_zero {n : ℕ} (B : Finset (ExpBlock n))
    (hspan : Submodule.span ℚ (blockDifferences B) = ⊤) (z : Fin n → ℤ)
    (hz : ∀ b ∈ B, ∀ u ∈ b.support, ∀ w ∈ b.support,
      ∑ i, (u i - w i) * z i = 0) : z = 0 := by
  have hann (v : Fin n → ℚ) (hv : v ∈ Submodule.span ℚ (blockDifferences B)) :
      dotProduct v (fun i => (z i : ℚ)) = 0 := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, u, hu, w, hw, rfl⟩ := hx
      simpa only [dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_zero] using
        congrArg (fun a : ℤ => (a : ℚ)) (hz b hb u hu w hw)
    | zero => exact zero_dotProduct _
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  funext i
  have hi := hann (Pi.single i 1) (by rw [hspan]; exact Submodule.mem_top)
  rw [single_one_dotProduct] at hi
  exact Int.cast_eq_zero.mp hi

end Q475
end BaysSec_151

section BaysSec_152

namespace Q475

 
private theorem bp152_polynomial_exp_block {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    ∃ b : ExpBlock n, ∀ p : Point n, b.total p = evalPoint p P := by
  classical
  let u (d : (Fin n ⊕ Fin n) →₀ ℕ) : Fin n → ℤ := fun i => d (Sum.inr i)
  let c (d : (Fin n ⊕ Fin n) →₀ ℕ) : MvPolynomial (Fin n) ℂ :=
    MvPolynomial.C (P.coeff d) * ∏ i : Fin n, MvPolynomial.X i ^ d (Sum.inl i)
  refine ⟨⟨P.support.image u, fun v => ∑ d ∈ P.support, if u d = v then c d else 0⟩, ?_⟩
  intro p
  simp only [ExpBlock.total, ExpBlock.term, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm, evalPoint, MvPolynomial.aeval_eq_eval,
    MvPolynomial.eval_eq' (Sum.elim p.1 p.2) P]
  refine Finset.sum_congr rfl ?_
  intro d hd
  rw [Finset.sum_eq_single_of_mem (u d) (Finset.mem_image_of_mem u hd)]
  · simp [c, character, u, Fintype.prod_sum_type, mul_assoc]
  · intro v _ hv
    rw [ite_eq_right (Ne.symm hv), map_zero, zero_mul]

theorem denominator_closed {n : ℕ} (V : Set (Point n)) (hc : TorusClosed V) :
    ExpClosed V := by
  classical
  obtain ⟨F, hF⟩ := hc
  choose b hb using (bp152_polynomial_exp_block (n := n))
  refine ⟨F.image b, ?_⟩
  intro p hp
  rw [hF p, and_iff_right hp]
  constructor
  · intro h B hB
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hB
    rw [hb P p]
    exact h P hP
  · intro h P hP
    rw [← hb P p]
    exact h (b P) (Finset.mem_image_of_mem b hP)

end Q475
end BaysSec_152

section BaysSec_153

noncomputable section
namespace Q475
variable {n m : ℕ} (V : Set (Point n)) (f : V → ℂ)

theorem addForm_mem_coord (u : Fin n → ℤ) :
    (fun p : V => addForm u p.val.1) ∈ coord V := by
  have he : (fun p : V => addForm u p.val.1) =
      ∑ i, algebraMap ℂ (V → ℂ) (u i : ℂ) * (fun p : V => p.val.1 i) := by
    funext p
    simp only [Finset.sum_apply, Pi.mul_apply]
    rfl
  rw [he]
  apply Subalgebra.sum_mem
  intro i _
  apply mul_mem ((coord V).algebraMap_mem _)
  exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))

theorem character_mem_coord (u : Fin n → ℤ) :
    (fun p : V => character u p.val.2) ∈ coord V :=
  Algebra.subset_adjoin (Or.inr ⟨u, rfl⟩)

theorem rowCoord_le_coord (A : Fin m → Fin n → ℤ) : rowCoord V A ≤ coord V := by
  apply Algebra.adjoin_le
  rintro _ (⟨u, _, rfl⟩ | ⟨u, _, rfl⟩)
  · exact addForm_mem_coord V u
  · exact character_mem_coord V u

theorem rab_pull_ne_zero (hi : Irred V) (hf : f ∈ coord V) (hn : f ≠ 0)
    (g : V → ℂ) (hg : g ∈ coord V) (h : g ≠ 0) : g ∘ rabProj V f ≠ 0 := by
  intro hz
  apply hi.2 f g hf hg hn h
  funext p
  change f p * g p = 0
  by_cases hp : f p = 0
  · exact mul_eq_zero.mpr (.inl hp)
  let q : Point (n+1) := (Fin.cons 1 p.val.1, Fin.cons (f p) p.val.2)
  have hq : q ∈ rab V f := by
    refine ⟨p.property, hp, ?_⟩
    change f p = 1 * f p
    exact (one_mul _).symm
  have hg0 : g p = 0 := congrFun hz (⟨q,hq⟩ : rab V f)
  exact mul_eq_zero.mpr (.inr hg0)

def rabPull : (V → ℂ) →ₐ[ℂ] (rab V f → ℂ) where
  toFun g := g ∘ rabProj V f
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl
  commutes' _ := rfl

theorem rab_pull_independent (hi : Irred V) (hf : f ∈ coord V) (hn : f ≠ 0)
    (g : Fin m → V → ℂ) (hg : ∀ i, g i ∈ coord V) (ha : AlgebraicIndependent ℂ g) :
    AlgebraicIndependent ℂ (fun i => g i ∘ rabProj V f) := by
  have hle : Algebra.adjoin ℂ (Set.range g) ≤ coord V := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact hg i
  apply ha.map (f := rabPull V f)
  intro x hx y hy he
  by_contra h
  exact rab_pull_ne_zero V f hi hf hn (x-y) ((coord V).sub_mem (hle hx) (hle hy))
    (sub_ne_zero.mpr h) (show rabPull V f (x-y) = 0 by rw [map_sub, he, sub_self])

theorem rab_pull_row {l : ℕ} (A : Fin m → Fin (n+1) → ℤ) (B : Fin l → Fin n → ℤ)
    (h : ∀ u ∈ Submodule.span ℤ (Set.range B), (Fin.cons 0 u : Fin (n+1) → ℤ) ∈
      Submodule.span ℤ (Set.range A))
    (g : V → ℂ) (hg : g ∈ rowCoord V B) :
    g ∘ rabProj V f ∈ rowCoord (rab V f) A := by
  suffices rowCoord V B ≤ (rowCoord (rab V f) A).comap (rabPull V f) from this hg
  apply Algebra.adjoin_le
  rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
  · change (fun w : rab V f => addForm u (rabProj V f w).val.1) ∈ rowCoord (rab V f) A
    apply Algebra.subset_adjoin
    refine Or.inl ⟨_, h u hu, ?_⟩
    funext w
    simp [addForm, Fin.sum_univ_succ, rabProj, tailPoint]
  · change (fun w : rab V f => character u (rabProj V f w).val.2) ∈ rowCoord (rab V f) A
    apply Algebra.subset_adjoin
    refine Or.inr ⟨_, h u hu, ?_⟩
    funext w
    simp [character, Fin.prod_univ_succ, rabProj, tailPoint]

end Q475
end
end BaysSec_153

section BaysSec_154

noncomputable section
open scoped Classical
namespace Q475
variable {n : ℕ}

def KummerGeneric (V : Set (Point n)) : Prop :=
  ∀ m : ℕ, 0 < m → Irred {p : Point n |
    ((fun i => (m : ℂ) * p.1 i), (fun i => p.2 i ^ m)) ∈ V}

structure PerfectRotund (V : Set (Point n)) : Prop where
  toric : Toric V
  closed : TorusClosed V
  irred : Irred V
  addFree : AddFree V
  multFree : MultFree V
  rotund : Rotund V
  dim : DimLE V n
  strict : StrictRotund V
  kummer : KummerGeneric V

def DefinedOverBase (V : Set (Point n)) (s : Finset ℂ) : Prop :=
  ∃ F : Finset (MvPolynomial (Fin n ⊕ Fin n) ℂ),
    (∀ p : Point n, p ∈ V ↔ (∀ i, p.2 i ≠ 0) ∧ ∀ P ∈ F, evalPoint p P = 0) ∧
    ∀ P ∈ F, ∀ u ∈ P.support, P.coeff u ∈ graphField s

theorem strong_extension_for (hSC : Schanuel) (Γ : Submodule ℚ ℂ) (hΓ : Γ.FG)
    (V : Set (Point n)) (hc : TorusClosed V) (extra : Finset ℂ) :
    ∃ s : Finset ℂ, Γ ≤ rationalSpan s ∧ extra ⊆ s ∧ StrongBase s ∧ DefinedOverBase V s := by
  obtain ⟨F, hF⟩ := hc
  let params := F.biUnion fun P => P.support.image (fun u => P.coeff u)
  obtain ⟨s, hs, hp, hstr⟩ := strong_extension hSC Γ hΓ (extra ∪ params)
  refine ⟨s, hs, Finset.subset_union_left.trans hp, hstr, F, hF, ?_⟩
  intro P hP u hu
  apply IntermediateField.subset_adjoin
  left
  exact hp (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨P, hP, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩))

def DenseDependent (V : Set (Point n)) (Γ : Submodule ℚ ℂ) : Prop :=
  ∀ f : V → ℂ, f ∈ coord V → f ≠ 0 →
    ∃ x : Fin n → ℂ, ∃ hv : graph x ∈ V, ¬ FullRankOver Γ x ∧ f ⟨graph x, hv⟩ ≠ 0

def DenseIndependent (V : Set (Point n)) (Γ : Submodule ℚ ℂ) : Prop :=
  ∀ f : V → ℂ, f ∈ coord V → f ≠ 0 →
    ∃ x : Fin n → ℂ, ∃ hv : graph x ∈ V, FullRankOver Γ x ∧ f ⟨graph x, hv⟩ ≠ 0

def SEAC : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (Γ : Submodule ℚ ℂ), Γ.FG →
    ∀ V : Set (Point n), PerfectRotund V →
      ∃ x : Fin n → ℂ, graph x ∈ V ∧ FullRankOver Γ x

theorem independent_dense_of_not_dependent (V : Set (Point n)) (Γ : Submodule ℚ ℂ)
    (hi : Irred V) (hd : DenseGraph V ⊤) (h : ¬ DenseDependent V Γ) :
    DenseIndependent V Γ := by
  classical
  intro f hf hf0
  by_contra hfail
  apply h
  intro g hg hg0
  obtain ⟨x, _, hv, hx⟩ :=
    hd (f * g) (mul_mem hf hg) (hi.2 f g hf hg hf0 hg0)
  refine ⟨x, hv, ?_, right_ne_zero_of_mul hx⟩
  exact fun hr => hfail ⟨x, hv, hr, left_ne_zero_of_mul hx⟩

end Q475
end
end BaysSec_154
