import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_000
import Conjectures.CenterManuscripts.BaysDagger.B_021
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_015
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_023
import Conjectures.CenterManuscripts.BaysDagger.B_023
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_024

section BaysSec_206




 














































































 

 public section

open Height IsDedekindDomain NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open scoped Real

namespace NumberField.SUnit

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in





 
theorem exists_forall_abs_log_sub_le (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (a : InfinitePlace K → ℝ) (b : S → ℝ), ∑ w, a w + ∑ v, b v = 0 →
      ∃ u : ↥((S : Set (HeightOneSpectrum (𝓞 K))).unit K),
        (∀ w : InfinitePlace K, |(w.mult : ℝ) * Real.log (w ((u : Kˣ) : K)) - a w| ≤ R) ∧
        ∀ v : S, |Real.log (FinitePlace.mk v.1 ((u : Kˣ) : K)) - b v| ≤ R := by
  set Λ := unitLattice S
  let b₀ := Module.Free.chooseBasis ℤ Λ
  let B := b₀.ofZLatticeBasis ℝ Λ
  set R₀ : ℝ := ∑ i, ‖B i‖ with hR₀
  have hR₀0 : 0 ≤ R₀ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  set M : ℕ := Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S)
  refine ⟨(M + 1) * R₀, by positivity, fun a b hab ↦ ?_⟩
  set t : logSpace S := Sum.elim (fun w ↦ a w.1) b with ht
  have hmem : (ZSpan.floor B t : logSpace S) ∈ Λ := by
    have h := (ZSpan.floor B t).2
    have hs : Submodule.span ℤ (Set.range B) = Λ := b₀.ofZLatticeBasis_span ℝ Λ
    exact hs.le h
  obtain ⟨u, hu⟩ := mem_unitLattice_iff.1 hmem
  set ℓ : logSpace S := (ZSpan.floor B t : logSpace S)
  have hdist : ∀ j, |t j - ℓ j| ≤ R₀ := by
    intro j
    have h1 : ‖t - ℓ‖ ≤ R₀ := by
      have := ZSpan.norm_fract_le B t
      rwa [ZSpan.fract_apply] at this
    have h2 := norm_le_pi_norm (t - ℓ) j
    simp only [Pi.sub_apply, Real.norm_eq_abs] at h2
    linarith
  refine ⟨Additive.toMul u, fun w ↦ ?_, fun v ↦ ?_⟩
  · have hle : R₀ ≤ (M + 1) * R₀ := le_mul_of_one_le_left hR₀0 (by norm_cast; omega)
    by_cases hw : w = w₀
    · subst hw
      have hsum := sum_logEmbedding_eq (S := S) (Additive.toMul u)
      simp only [ofMul_toMul] at hsum
      have hu' : (logEmbedding S u : logSpace S) = ℓ := hu
      rw [hu'] at hsum
      have hsplit : a w₀ = -∑ j, t j := by
        rw [Fintype.sum_sum_type, ht]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hab
        linarith
      have hsum' : ((w₀ : InfinitePlace K).mult : ℝ) * Real.log (w₀ (((Additive.toMul u :
          ↥((S : Set (HeightOneSpectrum (𝓞 K))).unit K)) : Kˣ) : K)) = -∑ j, ℓ j := by
        rw [hsum]; ring
      rw [hsum', hsplit]
      have : |∑ j, (t j - ℓ j)| ≤ M * R₀ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun j _ ↦ hdist j).trans ?_
        simp [M]
      rw [Finset.sum_sub_distrib] at this
      rw [show -∑ j, ℓ j - -∑ j, t j = ∑ j, t j - ∑ j, ℓ j by ring]
      nlinarith
    · have := hdist (Sum.inl ⟨w, hw⟩)
      rw [← hu] at this
      change |a w - logEmbedding S (Additive.ofMul (Additive.toMul u)) (Sum.inl ⟨w, hw⟩)| ≤ R₀
        at this
      rw [abs_sub_comm, logEmbedding_apply_inl] at this
      linarith
  · have := hdist (Sum.inr v)
    rw [← hu] at this
    change |b v - logEmbedding S (Additive.ofMul (Additive.toMul u)) (Sum.inr v)| ≤ R₀ at this
    rw [abs_sub_comm, logEmbedding_apply_inr] at this
    linarith [this, le_mul_of_one_le_left hR₀0 (by norm_cast; omega : (1:ℝ) ≤ M + 1)]


end NumberField.SUnit

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]



 
theorem exists_forall_abs_log_apply_sub_le (Sfin : Finset (FinitePlace K)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (a : InfinitePlace K → ℝ) (b : FinitePlace K → ℝ),
      ∑ w, a w + ∑ v ∈ Sfin, b v = 0 →
      ∃ u : K, u ≠ 0 ∧ (∀ v : FinitePlace K, v ∉ Sfin → v u = 1) ∧
        (∀ w : InfinitePlace K, |(w.mult : ℝ) * Real.log (w u) - a w| ≤ R) ∧
        ∀ v ∈ Sfin, |Real.log (v u) - b v| ≤ R := by
  classical
  set S : Finset (HeightOneSpectrum (𝓞 K)) := Sfin.image FinitePlace.maximalIdeal with hS
  have hmemS : ∀ v : FinitePlace K, v.maximalIdeal ∈ S ↔ v ∈ Sfin := by
    intro v
    rw [hS, Finset.mem_image]
    refine ⟨fun ⟨w, hw, hwv⟩ ↦ ?_, fun h ↦ ⟨v, h, rfl⟩⟩
    rwa [← FinitePlace.mk_maximalIdeal v, ← hwv, FinitePlace.mk_maximalIdeal]
  obtain ⟨R, hR0, hR⟩ := SUnit.exists_forall_abs_log_sub_le S
  refine ⟨R, hR0, fun a b hab ↦ ?_⟩
  have hsum : ∑ v : S, b (FinitePlace.mk v.1) = ∑ v ∈ Sfin, b v := by
    rw [Finset.sum_coe_sort S (fun p ↦ b (FinitePlace.mk p)), hS,
      Finset.sum_image fun v _ w _ h ↦ by
        rw [← FinitePlace.mk_maximalIdeal v, h, FinitePlace.mk_maximalIdeal]]
    simp [FinitePlace.mk_maximalIdeal]
  obtain ⟨u, hinf, hfin⟩ := hR a (fun v ↦ b (FinitePlace.mk v.1)) (by rw [hsum]; exact hab)
  refine ⟨((u : Kˣ) : K), Units.ne_zero _, fun v hv ↦ ?_, hinf, fun v hv ↦ ?_⟩
  · have h := (Set.mem_unit_iff_finitePlace _ (u : Kˣ)).1 u.2 v.maximalIdeal
      (by simpa [hmemS] using hv)
    rwa [FinitePlace.mk_maximalIdeal] at h
  · have h := hfin ⟨v.maximalIdeal, (hmemS v).2 hv⟩
    simpa [FinitePlace.mk_maximalIdeal] using h


variable {ι : Type*}



 



 
theorem mulHeight_eq_prod_of_forall_iSup_eq_one {Sfin : Finset (FinitePlace K)} {x : ι → K}
    (hx : x ≠ 0) (h : ∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v (x i) = 1) :
    mulHeight x = (∏ w : InfinitePlace K, (⨆ i, w (x i)) ^ w.mult) * ∏ v ∈ Sfin, ⨆ i, v (x i) := by
  rw [NumberField.mulHeight_eq hx]
  congr 1
  exact finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ by
    by_contra hvS
    exact hv (h v hvS)




 
theorem logHeightAff_le_sum_posLog [Finite ι] {Sfin : Finset (FinitePlace K)} {x : ι → K}
    (h : ∀ v : FinitePlace K, v ∉ Sfin → ∀ i, v (x i) ≤ 1) :
    logHeightAff x ≤ ∑ w : InfinitePlace K, w.mult * log⁺ (⨆ i, w (x i)) +
      ∑ v ∈ Sfin, log⁺ (⨆ i, v (x i)) := by
  set z : Option ι → K := fun o ↦ o.elim 1 x with hz
  have hbdd : ∀ f : Option ι → ℝ, BddAbove (Set.range f) := fun f ↦ Finite.bddAbove_range f
  have hone : ∀ v : AbsoluteValue K ℝ, 1 ≤ ⨆ o, v (z o) := fun v ↦
    le_ciSup_of_le (hbdd _) none (by simp [hz])
  have honeI : ∀ w : InfinitePlace K, 1 ≤ ⨆ o, w (z o) := fun w ↦ hone w.1
  have honeF : ∀ v : FinitePlace K, 1 ≤ ⨆ o, v (z o) := fun v ↦ hone v.1
  have hle : ∀ v : AbsoluteValue K ℝ, (⨆ o, v (z o)) ≤ max 1 (⨆ i, v (x i)) := by
    intro v
    refine ciSup_le fun o ↦ ?_
    cases o with
    | none => simp [hz]
    | some i =>
      exact le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) i le_rfl)
  have hfin : ∀ v : FinitePlace K, v ∉ Sfin → ⨆ o, v (z o) = 1 := by
    intro v hv
    refine le_antisymm (ciSup_le fun o ↦ ?_) (hone v.1)
    cases o with
    | none => simp [hz]
    | some i => exact h v hv i
  have hlog : ∀ v : AbsoluteValue K ℝ, Real.log (⨆ o, v (z o)) ≤ log⁺ (⨆ i, v (x i)) := by
    intro v
    rw [Real.posLog_eq_log_max_one (Real.iSup_nonneg fun i ↦ v.nonneg _)]
    exact Real.log_le_log (by linarith [hone v]) (hle v)
  rw [logHeightAff_eq_log_mulHeightAff, mulHeightAff,
    mulHeight_eq_prod_of_forall_iSup_eq_one (optionElim_one_ne_zero x) hfin,
    Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ (by linarith [honeI w]))
      (Finset.prod_ne_zero_iff.2 fun v _ ↦ by linarith [honeF v]),
    Real.log_prod (fun w _ ↦ pow_ne_zero _ (by linarith [honeI w])),
    Real.log_prod (fun v _ ↦ by linarith [honeF v])]
  simp only [Real.log_pow]
  gcongr with w _ v _
  · exact hlog w.1
  · exact hlog v.1




 
theorem exists_finset_superset_forall_exists_iSup_eq_one (Sfin : Finset (FinitePlace K)) :
    ∃ Sfin' : Finset (FinitePlace K), Sfin ⊆ Sfin' ∧
      ∀ {ι : Type*} [Finite ι] (x : ι → K), x ≠ 0 →
        ∃ t : K, t ≠ 0 ∧ ∀ v : FinitePlace K, v ∉ Sfin' → ⨆ i, v ((t • x) i) = 1 := by
  classical
  obtain ⟨T, hST, hTfin, hTprin⟩ := exists_finite_superset_isPrincipalIdealRing
    ((Sfin.image FinitePlace.maximalIdeal : Finset _) : Set (HeightOneSpectrum (𝓞 K)))
    (Finset.finite_toSet _)
  refine ⟨hTfin.toFinset.image FinitePlace.mk, fun v hv ↦ ?_, fun {ι} _ x hx ↦ ?_⟩
  · refine Finset.mem_image.2 ⟨v.maximalIdeal, hTfin.mem_toFinset.2 (hST ?_),
      FinitePlace.mk_maximalIdeal v⟩
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv)
  have : IsPrincipalIdealRing ↥(T.integer K) := hTprin
  obtain ⟨c, hc0, hprim⟩ := exists_isPrimitive_mul T hx
  refine ⟨c, hc0, fun v hv ↦ ?_⟩
  have hvT : v.maximalIdeal ∉ hTfin.toFinset := fun h ↦
    hv (Finset.mem_image.2 ⟨_, h, FinitePlace.mk_maximalIdeal v⟩)
  have h := iSup_mk_eq_one_of_isPrimitive hTfin.toFinset (by rwa [hTfin.coe_toFinset]) hvT
  simpa [FinitePlace.mk_maximalIdeal] using h



 

omit [NumberField K] in
private theorem bp206_mul_posLog_le {m t B : ℝ} (hB : 0 ≤ B) (h : m * Real.log t ≤ B) :
    m * log⁺ t ≤ B := by
  change m * max 0 (Real.log t) ≤ B
  rcases le_total (Real.log t) 0 with ht | ht
  · rw [max_eq_left ht, mul_zero]; exact hB
  · rwa [max_eq_right ht]



 
theorem exists_forall_logHeightAff_smul_le (Sfin : Finset (FinitePlace K)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} [Finite ι] (x : ι → K), x ≠ 0 →
      (∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v (x i) = 1) →
      ∃ u : K, u ≠ 0 ∧ (∀ v : FinitePlace K, v ∉ Sfin → v u = 1) ∧
        logHeight x ≤ logHeightAff (u • x) ∧ logHeightAff (u • x) ≤ logHeight x + C := by
  obtain ⟨R, hR0, hR⟩ := exists_forall_abs_log_apply_sub_le Sfin
  refine ⟨R * (Fintype.card (InfinitePlace K) + Sfin.card), by positivity, ?_⟩
  intro ι _ x hx hprim
  have _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have hpos : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ i, v (x i) := fun v ↦
    lt_of_lt_of_le (v.pos hi₀) (le_ciSup_of_le (Finite.bddAbove_range _) i₀ le_rfl)
  set h : ℝ := logHeight x with hh
  have hh0 : 0 ≤ h := logHeight_nonneg x
  have hH : h = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ i, w (x i)) +
      ∑ v ∈ Sfin, Real.log (⨆ i, v (x i)) := by
    rw [hh, logHeight_eq_log_mulHeight, mulHeight_eq_prod_of_forall_iSup_eq_one hx hprim,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ (hpos w.1).ne')
        (Finset.prod_ne_zero_iff.2 fun v _ ↦ (hpos v.1).ne'),
      Real.log_prod (fun w _ ↦ pow_ne_zero _ (hpos w.1).ne'),
      Real.log_prod (fun v _ ↦ (hpos v.1).ne')]
    simp only [Real.log_pow]
  set D : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) + Sfin.card with hD
  have hD0 : 0 < D := by
    have : (0 : ℝ) < ∑ w : InfinitePlace K, (w.mult : ℝ) :=
      Finset.sum_pos (fun w _ ↦ by exact_mod_cast w.mult_pos) Finset.univ_nonempty
    positivity
  set a : InfinitePlace K → ℝ := fun w ↦ w.mult / D * h - w.mult * Real.log (⨆ i, w (x i))
  set b : FinitePlace K → ℝ := fun v ↦ h / D - Real.log (⨆ i, v (x i))
  have hab : ∑ w, a w + ∑ v ∈ Sfin, b v = 0 := by
    simp only [a, b, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.sum_div]
    have : (∑ w : InfinitePlace K, (w.mult : ℝ)) / D * h + Sfin.card * (h / D) = h := by
      field_simp
      ring
    linarith
  obtain ⟨u, hu0, huS, hinf, hfin⟩ := hR a b hab
  refine ⟨u, hu0, huS, ?_, ?_⟩
  · rw [hh, ← logHeight_smul_eq_logHeight x hu0]
    exact logHeight_le_logHeightAff _
  have hsup : ∀ v : AbsoluteValue K ℝ, (⨆ i, v ((u • x) i)) = v u * ⨆ i, v (x i) := by
    intro v
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact (Real.mul_iSup_of_nonneg (v.nonneg u) _).symm
  have hsupI : ∀ w : InfinitePlace K, (⨆ i, w ((u • x) i)) = w u * ⨆ i, w (x i) :=
    fun w ↦ hsup w.1
  have hsupF : ∀ v : FinitePlace K, (⨆ i, v ((u • x) i)) = v u * ⨆ i, v (x i) :=
    fun v ↦ hsup v.1
  have hposI : ∀ w : InfinitePlace K, 0 < ⨆ i, w (x i) := fun w ↦ hpos w.1
  have hposF : ∀ v : FinitePlace K, 0 < ⨆ i, v (x i) := fun v ↦ hpos v.1
  have hint : ∀ v : FinitePlace K, v ∉ Sfin → ∀ i, v ((u • x) i) ≤ 1 := by
    intro v hv i
    rw [Pi.smul_apply, smul_eq_mul, map_mul, huS v hv, one_mul, ← hprim v hv]
    exact le_ciSup_of_le (Finite.bddAbove_range _) i le_rfl
  refine (logHeightAff_le_sum_posLog hint).trans ?_
  have hI : ∀ w : InfinitePlace K, (w.mult : ℝ) * log⁺ (⨆ i, w ((u • x) i)) ≤
      w.mult / D * h + R := by
    intro w
    refine bp206_mul_posLog_le (by positivity) ?_
    rw [hsupI w]
    have hw := hinf w
    rw [abs_le] at hw
    have : Real.log (w u * ⨆ i, w (x i)) = Real.log (w u) + Real.log (⨆ i, w (x i)) :=
      Real.log_mul (w.pos_iff.2 hu0).ne' (hposI w).ne'
    rw [this]
    simp only [a] at hw
    linarith
  have hF : ∀ v ∈ Sfin, log⁺ (⨆ i, v ((u • x) i)) ≤ h / D + R := by
    intro v hv
    have := bp206_mul_posLog_le (m := 1) (by positivity) (t := ⨆ i, v ((u • x) i))
      (B := h / D + R) ?_
    · simpa using this
    rw [hsupF v, one_mul]
    have hw := hfin v hv
    rw [abs_le] at hw
    have : Real.log (v u * ⨆ i, v (x i)) = Real.log (v u) + Real.log (⨆ i, v (x i)) :=
      Real.log_mul (FinitePlace.pos_iff.2 hu0).ne' (hposF v).ne'
    rw [this]
    simp only [b] at hw
    linarith
  calc ∑ w : InfinitePlace K, (w.mult : ℝ) * log⁺ (⨆ i, w ((u • x) i)) +
        ∑ v ∈ Sfin, log⁺ (⨆ i, v ((u • x) i))
      ≤ ∑ w : InfinitePlace K, ((w.mult : ℝ) / D * h + R) + ∑ v ∈ Sfin, (h / D + R) := add_le_add (Finset.sum_le_sum fun w _ ↦ hI w) (Finset.sum_le_sum hF)
    _ = h + R * (Fintype.card (InfinitePlace K) + Sfin.card) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        rw [← Finset.sum_mul, ← Finset.sum_div]
        have : (∑ w : InfinitePlace K, (w.mult : ℝ)) / D * h + Sfin.card * (h / D) = h := by
          field_simp
          ring
        linarith



 



 
theorem InfinitePlace.abs_mult_mul_log_le_logHeight₁ (w : InfinitePlace K) {α : K} (hα : α ≠ 0) :
    |(w.mult : ℝ) * Real.log (w α)| ≤ logHeight₁ α := by
  have key : ∀ β : K, β ≠ 0 → (w.mult : ℝ) * Real.log (w β) ≤ logHeight₁ β := by
    intro β hβ
    have h := prod_apply_le_mulHeight₁ {w} ∅ hβ
    simp only [Finset.prod_singleton, Finset.prod_empty, mul_one] at h
    rw [logHeight₁_eq_log_mulHeight₁, ← Real.log_pow]
    exact Real.log_le_log (pow_pos (w.pos_iff.2 hβ) _) h
  rw [abs_le]
  refine ⟨?_, key α hα⟩
  have h := key α⁻¹ (inv_ne_zero hα)
  rw [map_inv₀, Real.log_inv, logHeight₁_inv] at h
  linarith


 
theorem FinitePlace.abs_log_le_logHeight₁ (v : FinitePlace K) {α : K} (hα : α ≠ 0) :
    |Real.log (v α)| ≤ logHeight₁ α := by
  have key : ∀ β : K, β ≠ 0 → Real.log (v β) ≤ logHeight₁ β := by
    intro β hβ
    have h := prod_apply_le_mulHeight₁ ∅ {v} hβ
    simp only [Finset.prod_singleton, Finset.prod_empty, one_mul] at h
    rw [logHeight₁_eq_log_mulHeight₁]
    exact Real.log_le_log (FinitePlace.pos_iff.2 hβ) h
  rw [abs_le]
  refine ⟨?_, key α hα⟩
  have h := key α⁻¹ (inv_ne_zero hα)
  rw [map_inv₀, Real.log_inv, logHeight₁_inv] at h
  linarith

end NumberField
end
section BaysRootTmp_206_444
open NumberField
open Height IsDedekindDomain NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open scoped Real
variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*}
omit [NumberField K] in
theorem LinearMap.apply_eq_sum_mul_basisFun [Fintype ι] (l : (ι → K) →ₗ[K] K)
    (y : ι → K) : l y = ∑ j, l (Pi.basisFun K ι j) * y j := by
  conv_lhs => rw [← (Pi.basisFun K ι).sum_repr y]
  simp [map_sum, mul_comm]




 
end BaysRootTmp_206_444
section
open Height IsDedekindDomain NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open scoped Real
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*}

theorem exists_forall_logHeight₁_apply_smul_le [Finite ι] (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Module.Dual K (ι → K)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ι → K, x ≠ 0 →
      (∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v (x i) = 1) →
      ∃ u : K, u ≠ 0 ∧ (∀ v : FinitePlace K, v ∉ Sfin → v u = 1) ∧
        (∀ (w : InfinitePlace K) (i : ι), logHeight₁ (L w.1 i (u • x)) ≤ logHeight x + C) ∧
        ∀ v ∈ Sfin, ∀ i : ι, logHeight₁ (L v.1 i (u • x)) ≤ logHeight x + C := by
  let _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨C₀, hC₀, h₀⟩ := exists_forall_logHeightAff_smul_le Sfin
  set A : ℝ := ∑ w : InfinitePlace K, ∑ i, logHeightAff (fun j ↦ L w.1 i (Pi.basisFun K ι j)) +
    ∑ v ∈ Sfin, ∑ i, logHeightAff (fun j ↦ L v.1 i (Pi.basisFun K ι j)) with hA
  have hA0 : ∀ l : Module.Dual K (ι → K), 0 ≤ logHeightAff (fun j ↦ l (Pi.basisFun K ι j)) :=
    fun l ↦ logHeightAff_nonneg _
  have hAI : ∀ (w : InfinitePlace K) i, logHeightAff (fun j ↦ L w.1 i (Pi.basisFun K ι j)) ≤ A := by
    intro w i
    refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun v _ ↦
      Finset.sum_nonneg fun i _ ↦ hA0 _))
    refine le_trans ?_ (Finset.single_le_sum (fun w _ ↦ Finset.sum_nonneg fun i _ ↦ hA0 _)
      (Finset.mem_univ w))
    exact Finset.single_le_sum (fun i _ ↦ hA0 _) (Finset.mem_univ i)
  have hAF : ∀ v ∈ Sfin, ∀ i, logHeightAff (fun j ↦ L v.1 i (Pi.basisFun K ι j)) ≤ A := by
    intro v hv i
    refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun w _ ↦
      Finset.sum_nonneg fun i _ ↦ hA0 _))
    refine le_trans ?_ (Finset.single_le_sum (fun v _ ↦ Finset.sum_nonneg fun i _ ↦ hA0 _) hv)
    exact Finset.single_le_sum (fun i _ ↦ hA0 _) (Finset.mem_univ i)
  have hA00 : 0 ≤ A := add_nonneg (Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun i _ ↦ hA0 _)
    (Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun i _ ↦ hA0 _)
  set B : ℝ := totalWeight K * Real.log (Fintype.card ι) with hB
  have hB0 : 0 ≤ B := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [hB]
    · exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))
  refine ⟨B + A + C₀, by positivity, fun x hx hprim ↦ ?_⟩
  have hι : Nonempty ι := by
    obtain ⟨i, -⟩ := Function.ne_iff.mp hx
    exact ⟨i⟩
  obtain ⟨u, hu0, huS, -, hle⟩ := h₀ x hx hprim
  have key : ∀ l : Module.Dual K (ι → K), logHeightAff (fun j ↦ l (Pi.basisFun K ι j)) ≤ A →
      logHeight₁ (l (u • x)) ≤ logHeight x + (B + A + C₀) := by
    intro l hl
    rw [LinearMap.apply_eq_sum_mul_basisFun]
    have h := logHeight₁_sum_mul_le (fun j ↦ l (Pi.basisFun K ι j)) (u • x)
    rw [Nat.card_eq_fintype_card] at h
    linarith
  exact ⟨u, hu0, huS, fun w i ↦ key _ (hAI w i), fun v hv i ↦ key _ (hAF v hv i)⟩

end NumberField

section Tests

open NumberField

 
private theorem bp206_Rat_finitePlace_apply_two_of_ne {v : FinitePlace ℚ}
    (hv : v ≠ Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes)) : v 2 = 1 := by
  obtain ⟨q, hq, hvq⟩ := Rat.exists_prime_padic_eq v
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hv (Subtype.ext (hvq.trans (Rat.finitePlace_val ⟨2, Nat.prime_two⟩).symm))
  rw [FinitePlace.coe_apply, hvq, Rat.AbsoluteValue.padic_eq_padicNorm]
  have : padicNorm q (2 : ℕ) = 1 := (padicNorm.nat_eq_one_iff 2).2 fun h ↦
    hq2 ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).1 h)
  exact_mod_cast this




 
example (C : ℝ) : ∃ x : Fin 1 → ℚ, x ≠ 0 ∧
    (∀ v : FinitePlace ℚ,
      v ∉ ({Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes)} : Finset (FinitePlace ℚ)) →
      ⨆ i, v (x i) = 1) ∧
    Height.logHeight x + C < Height.logHeightAff x := by
  obtain ⟨k, hk⟩ := exists_nat_gt (C / Real.log 2)
  refine ⟨![((2 ^ k : ℕ) : ℚ)], by simp, fun v hv ↦ ?_, ?_⟩
  · rw [ciSup_unique]
    have h2 := bp206_Rat_finitePlace_apply_two_of_ne (Finset.notMem_singleton.1 hv)
    simp [map_pow, h2]
  · rw [Height.logHeight_eq_zero_of_subsingleton, Height.logHeightAff_fin_one,
      Rat.logHeight₁_natCast, Nat.cast_pow, Real.log_pow, zero_add]
    have := (div_lt_iff₀ (Real.log_pos one_lt_two)).1 hk
    push_cast
    linarith



 
example : Height.mulHeight (![2, 2] : Fin 2 → ℚ) <
    (∏ w : InfinitePlace ℚ, (⨆ i, w ((![2, 2] : Fin 2 → ℚ) i)) ^ w.mult) *
      ∏ v ∈ (∅ : Finset (FinitePlace ℚ)), ⨆ i, v ((![2, 2] : Fin 2 → ℚ) i) := by
  have h1 : (![2, 2] : Fin 2 → ℚ) = (2 : ℚ) • (1 : Fin 2 → ℚ) := by
    ext i; fin_cases i <;> simp
  have h2 : ∀ w : InfinitePlace ℚ, (⨆ i, w ((![2, 2] : Fin 2 → ℚ) i)) = 2 := by
    intro w
    have hw : ∀ i : Fin 2, w ((![2, 2] : Fin 2 → ℚ) i) = 2 := by
      intro i
      rw [Subsingleton.elim w Rat.infinitePlace]
      fin_cases i <;> simp [Rat.infinitePlace_apply]
    simp only [hw, ciSup_const]
  rw [h1, Height.mulHeight_smul_eq_mulHeight _ two_ne_zero, Height.mulHeight_one, ← h1,
    Finset.prod_empty, mul_one]
  simp only [h2]
  rw [Fintype.prod_subsingleton _ Rat.infinitePlace]
  exact one_lt_pow₀ one_lt_two Rat.infinitePlace.mult_ne_zero

 
example : |Real.log (Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes) 2)| =
    Height.logHeight₁ (2 : ℚ) := by
  have hv : Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes) (2 : ℚ) =
      ((padicNorm 2 (2 : ℚ) : ℚ) : ℝ) := Rat.finitePlace_apply _ 2
  rw [hv]
  have h1 : padicNorm 2 (2 : ℚ) = 2⁻¹ := by
    have := padicNorm.padicNorm_p_of_prime (p := 2)
    exact_mod_cast this
  have h2 : Height.logHeight₁ (2 : ℚ) = Real.log 2 := by
    have := Rat.logHeight₁_natCast 2
    exact_mod_cast this
  rw [h1, h2]
  push_cast
  rw [Real.log_inv, abs_neg, abs_of_pos (Real.log_pos one_lt_two)]

end Tests
end
end BaysSec_206

section BaysSec_207














 

open Real Filter Metric NumberField

namespace Matveev.Baker

 
noncomputable def lemma5Const (N k : ℕ) (B : ℝ) : ℝ :=
  k ^ 2 + (N + 4) * (8 * B ^ 2 + (k + k ^ 2 + 1)) + 1 + 4 * (N + 1) * B ^ 2 + 1



 
lemma lemma5_numerics {N k : ℕ} (hk : 1 ≤ k) {x B L P : ℝ} (hx : 1 ≤ x) (hB : 1 ≤ B)
    (hL : L = x ^ (2 * k - 2)) (hP : log P ≤ x ^ (3 * k)) :
    (k : ℝ) ^ 2 * x ^ (k ^ 2 + 1) +
        (((N : ℝ) + 3 + 2 * 0 + L) * log (4 * B ^ 2 * (2 * x ^ (k + k ^ 2 + 1))) + log P +
          2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 * x ^ (k + k ^ 2 + 1)) + x ^ (k ^ 2) ≤
      lemma5Const N k B * x ^ (3 * k + k ^ 2 - 1) := by
  unfold lemma5Const
  set e := 3 * k + k ^ 2 - 1 with he
  have hx0 : 0 ≤ x := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx
  have hL0 : 0 ≤ L := hL ▸ pow_nonneg hx0 _
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hkk2 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hkk : (k : ℝ) + (k : ℝ) ^ 2 + 1 = ((k + k ^ 2 + 1 : ℕ) : ℝ) := by push_cast; ring
  
  have hΛ0 : 0 ≤ log (4 * B ^ 2 * (2 * x ^ (k + k ^ 2 + 1))) :=
    log_nonneg (by nlinarith [hpow1 (k + k ^ 2 + 1), one_le_pow₀ hB (n := 2)])
  have hΛ : log (4 * B ^ 2 * (2 * x ^ (k + k ^ 2 + 1))) ≤
      (8 * B ^ 2 + ((k : ℝ) + k ^ 2 + 1)) * x := by
    rw [show 4 * B ^ 2 * (2 * x ^ (k + k ^ 2 + 1)) = (8 * B ^ 2) * x ^ (k + k ^ 2 + 1) by ring,
      log_mul (by positivity) (by have := hpow1 (k + k ^ 2 + 1); positivity), log_pow, ← hkk]
    have h1 : log (8 * B ^ 2) ≤ 8 * B ^ 2 := log_le_self (by positivity)
    have h3 : ((k : ℝ) + k ^ 2 + 1) * log x ≤ ((k : ℝ) + k ^ 2 + 1) * x :=
      mul_le_mul_of_nonneg_left (log_le_self hx0) (by positivity)
    have h4 : 8 * B ^ 2 ≤ 8 * B ^ 2 * x := le_mul_of_one_le_right (by positivity) hx
    nlinarith
  
  have p1 : (k : ℝ) ^ 2 * x ^ (k ^ 2 + 1) ≤ (k : ℝ) ^ 2 * x ^ e :=
    mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) (by positivity)
  have p2 : ((N : ℝ) + 3 + 2 * 0 + L) * log (4 * B ^ 2 * (2 * x ^ (k + k ^ 2 + 1))) ≤
      ((N : ℝ) + 4) * (8 * B ^ 2 + ((k : ℝ) + k ^ 2 + 1)) * x ^ e := by
    have hA : (N : ℝ) + 3 + 2 * 0 + L ≤ ((N : ℝ) + 4) * x ^ (2 * k - 2) := by
      have := hpow1 (2 * k - 2)
      rw [hL]; nlinarith
    calc ((N : ℝ) + 3 + 2 * 0 + L) * log (4 * B ^ 2 * (2 * x ^ (k + k ^ 2 + 1)))
        ≤ (((N : ℝ) + 4) * x ^ (2 * k - 2)) * ((8 * B ^ 2 + ((k : ℝ) + k ^ 2 + 1)) * x) :=
          mul_le_mul hA hΛ hΛ0 (by positivity)
      _ = ((N : ℝ) + 4) * (8 * B ^ 2 + ((k : ℝ) + k ^ 2 + 1)) * x ^ (2 * k - 2 + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) (by positivity)
  have p3 : log P ≤ x ^ e := hP.trans (hmono _ _ (by omega))
  have p4 : 2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 * x ^ (k + k ^ 2 + 1) ≤
      4 * ((N : ℝ) + 1) * B ^ 2 * x ^ e := by
    have h1 : L + 1 ≤ 2 * x ^ (2 * k - 2) := by rw [hL]; linarith [hpow1 (2 * k - 2)]
    have h2 : x ^ (2 * k - 2) * x ^ (k + k ^ 2 + 1) = x ^ e := by
      rw [← pow_add]; congr 1; omega
    calc 2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 * x ^ (k + k ^ 2 + 1)
        ≤ 2 * ((N : ℝ) + 1) * (2 * x ^ (2 * k - 2)) * B ^ 2 * x ^ (k + k ^ 2 + 1) := by gcongr
      _ = 4 * ((N : ℝ) + 1) * B ^ 2 * (x ^ (2 * k - 2) * x ^ (k + k ^ 2 + 1)) := by ring
      _ = _ := by rw [h2]
  have p5 : x ^ (k ^ 2) ≤ x ^ e := hmono _ _ (by omega)
  nlinarith

namespace Data

variable {N : ℕ} (D : Data N)




 
theorem lemma5 {k : ℕ} (hk : 1 ≤ k) {B : ℝ} (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B)
    (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ p : Idx N → ℤ,
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) →
      D.Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ (k + k ^ 2))
        (t ^ (2 * k) / 2 ^ (k ^ 2)) →
      ∀ j ≤ t ^ (k ^ 2), ‖iteratedDeriv j (D.f (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ))
        0 0) 0‖ ≤ exp (-(t : ℝ) ^ (k ^ 2)) := by
  have hev1 : ∀ᶠ t : ℕ in atTop, 2 ^ (k ^ 2 + 1) ≤ t := eventually_ge_atTop _
  have hev2 : ∀ᶠ t : ℕ in atTop, 7 ≤ t := eventually_ge_atTop _
  have hev3 : ∀ᶠ t : ℕ in atTop, 2 ^ (k ^ 2 + 1) * lemma5Const N k B ≤ (t : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hev4 : ∀ᶠ t : ℕ in atTop, 2 * exp 1 + 1 ≤ (t : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hev1, hev2, hev3, hev4] with t ht1 ht2 ht3 ht4
  intro p hp hvan j hj
  set x : ℝ := ((t : ℕ) : ℝ) with hx_def
  have hx7 : 7 ≤ x := by rw [hx_def]; exact_mod_cast ht2
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx1 h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx1
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hkk2 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  
  set Pn : ℕ := ⌊exp (x ^ (3 * k))⌋₊ with hPn
  have hPn1 : 1 ≤ Pn := Nat.le_floor (by simpa using one_le_exp (by positivity))
  have hPnle : (Pn : ℝ) ≤ exp (x ^ (3 * k)) := Nat.floor_le (exp_pos _).le
  have hPn0 : (0 : ℝ) < Pn := by exact_mod_cast hPn1
  have hlogP : log Pn ≤ x ^ (3 * k) := by simpa using log_le_log hPn0 hPnle
  have hpP : ∀ j ∈ box N (t ^ (2 * k - 2)), ‖((p j : ℤ) : ℂ)‖ ≤ Pn := fun j hj' ↦ by
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast Nat.le_floor (hp j hj')
  
  set X : ℝ := 2 * x ^ (k + k ^ 2 + 1) with hX
  have hLcast : ((t ^ (2 * k - 2) : ℕ) : ℝ) = x ^ (2 * k - 2) := by push_cast; rfl
  have hLX : ((t ^ (2 * k - 2) : ℕ) : ℝ) + 1 ≤ X := by
    rw [hLcast, hX]; linarith [hmono (2 * k - 2) (k + k ^ 2 + 1) (by omega), hpow1 (k + k ^ 2 + 1)]
  have hTX : ((0 : ℕ) : ℝ) + 1 ≤ X := by
    rw [hX]; push_cast; linarith [hpow1 (k + k ^ 2 + 1)]
  have hRX : x ^ (k + k ^ 2 + 1) ≤ X := by rw [hX]; linarith [hpow1 (k + k ^ 2 + 1)]
  set U : ℝ := ((N : ℝ) + 3 + 2 * ((0 : ℕ) : ℝ) + ((t ^ (2 * k - 2) : ℕ) : ℝ)) *
      log (4 * B ^ 2 * X) + log Pn +
    2 * ((N : ℝ) + 1) * (((t ^ (2 * k - 2) : ℕ) : ℝ) + 1) * B ^ 2 * x ^ (k + k ^ 2 + 1) with hU
  have hbound : ∀ z ∈ closedBall (0 : ℂ) (x ^ (k + k ^ 2 + 1)),
      ‖D.f (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) 0 0 z‖ ≤ exp U := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact D.norm_f_box_le_exp hB hβ hβ₀ hℓ _ hPn0 hpP (T := 0) (by simp) (hpow1 _) hLX hTX hRX hz
  have hX1 : 1 ≤ X := by simpa using hTX
  have hU0 : 0 ≤ U := by
    refine add_nonneg (add_nonneg (mul_nonneg (by positivity)
      (log_nonneg (one_le_mul_of_one_le_of_one_le (by nlinarith [one_le_pow₀ hB (n := 2)])
        hX1)))
      (log_nonneg (by exact_mod_cast hPn1))) (by positivity)
  
  have hsch : ∀ w : ℂ, ‖w‖ ≤ x ^ (k + k ^ 2) →
      ‖D.f (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) 0 0 w‖ ≤
        exp U * (2 * x ^ (k + k ^ 2) / (x ^ (k + k ^ 2 + 1) - x ^ (k + k ^ 2))) ^
          (t ^ (k + k ^ 2) * (t ^ (2 * k) / 2 ^ (k ^ 2))) := fun w hw ↦
    D.norm_f_le_of_vanishes hvan (s := t ^ (2 * k) / 2 ^ (k ^ 2)) (m₀ := 0) (m := 0) (by simp)
      (pow_pos hx0 _) (by push_cast; exact le_rfl)
      (by rw [show x ^ (k + k ^ 2 + 1) = x ^ (k + k ^ 2) * x from pow_succ _ _]
          nlinarith [pow_pos hx0 (k + k ^ 2)]) (one_le_exp hU0) hbound hw
  have hcauchy := norm_iteratedDeriv_le_of_differentiable
    (D.differentiable_f (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) 0 0) j (c := 0)
    zero_lt_one (fun z hz ↦ hsch z (by
      rw [mem_sphere, dist_zero_right] at hz; rw [hz]; exact hpow1 _))
  refine hcauchy.trans ?_
  rw [one_pow, div_one]
  
  set Lg := log ((x - 1) / 2) with hLg_def
  have hLg1 : 1 ≤ Lg := by
    have h := log_le_log (exp_pos 1) (by linarith : exp 1 ≤ (x - 1) / 2)
    rwa [log_exp] at h
  have hq : 2 * x ^ (k + k ^ 2) / (x ^ (k + k ^ 2 + 1) - x ^ (k + k ^ 2)) = exp (-Lg) := by
    rw [exp_neg, hLg_def, exp_log (by linarith)]
    have : x ^ (k + k ^ 2 + 1) - x ^ (k + k ^ 2) = x ^ (k + k ^ 2) * (x - 1) := by ring
    rw [this]
    field_simp
  
  have hfact : (j.factorial : ℝ) ≤ exp ((k : ℝ) ^ 2 * x ^ (k ^ 2 + 1)) := by
    have h1 : j.factorial ≤ (t ^ (k ^ 2)) ^ (t ^ (k ^ 2)) :=
      (Nat.factorial_le_pow j).trans ((Nat.pow_le_pow_left hj _).trans
        (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hj))
    have h1' : (j.factorial : ℝ) ≤ (x ^ (k ^ 2)) ^ (t ^ (k ^ 2)) := by
      rw [hx_def]; exact_mod_cast h1
    refine h1'.trans ?_
    rw [← exp_log (by positivity : (0 : ℝ) < (x ^ (k ^ 2)) ^ (t ^ (k ^ 2))), exp_le_exp, log_pow,
      log_pow]
    have h2 : ((t ^ (k ^ 2) : ℕ) : ℝ) = x ^ (k ^ 2) := by push_cast; rfl
    rw [h2]
    have h3 : log x ≤ x := log_le_self hx0.le
    calc x ^ (k ^ 2) * (((k ^ 2 : ℕ) : ℝ) * log x) ≤ x ^ (k ^ 2) * (((k ^ 2 : ℕ) : ℝ) * x) := by
          gcongr
      _ = (k : ℝ) ^ 2 * x ^ (k ^ 2 + 1) := by push_cast; ring
  
  have hs_lower : x ^ (2 * k) / 2 ^ (k ^ 2 + 1) ≤ ((t ^ (2 * k) / 2 ^ (k ^ 2) : ℕ) : ℝ) := by
    have h1 := Nat.lt_mul_div_succ (b := 2 ^ (k ^ 2)) (t ^ (2 * k)) (by positivity)
    have h2 : 2 * 2 ^ (k ^ 2) ≤ t ^ (2 * k) := by
      calc 2 * 2 ^ (k ^ 2) = 2 ^ (k ^ 2 + 1) := by ring
        _ ≤ t := ht1
        _ ≤ t ^ (2 * k) := Nat.le_self_pow (by omega) t
    have h1' : (x ^ (2 * k)) < 2 ^ (k ^ 2) * (((t ^ (2 * k) / 2 ^ (k ^ 2) : ℕ) : ℝ) + 1) := by
      rw [hx_def]; exact_mod_cast h1
    have h2' : 2 * 2 ^ (k ^ 2) ≤ x ^ (2 * k) := by rw [hx_def]; exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ (k ^ 2 + 1) = 2 * 2 ^ (k ^ 2) := by ring
    rw [this]
    nlinarith
  have hnum := lemma5_numerics (N := N) hk hx1 hB hLcast hlogP
  have hC0 : 0 ≤ lemma5Const N k B := by unfold lemma5Const; positivity
  have hgain : lemma5Const N k B * x ^ (3 * k + k ^ 2 - 1) ≤
      ((t ^ (k + k ^ 2) * (t ^ (2 * k) / 2 ^ (k ^ 2)) : ℕ) : ℝ) * Lg := by
    have hxe : x ^ (k + k ^ 2) * x ^ (2 * k) = x * x ^ (3 * k + k ^ 2 - 1) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    have hpe := pow_pos hx0 (3 * k + k ^ 2 - 1)
    calc lemma5Const N k B * x ^ (3 * k + k ^ 2 - 1)
        ≤ (x / 2 ^ (k ^ 2 + 1)) * x ^ (3 * k + k ^ 2 - 1) := by
          gcongr
          rw [le_div_iff₀ (by positivity)]; linarith
      _ = x ^ (k + k ^ 2) * (x ^ (2 * k) / 2 ^ (k ^ 2 + 1)) := by rw [mul_div_assoc', hxe]; ring
      _ ≤ x ^ (k + k ^ 2) * ((t ^ (2 * k) / 2 ^ (k ^ 2) : ℕ) : ℝ) := by gcongr
      _ = ((t ^ (k + k ^ 2) * (t ^ (2 * k) / 2 ^ (k ^ 2)) : ℕ) : ℝ) := by
          rw [hx_def]; push_cast; ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hLg1
  rw [hq, ← exp_nat_mul, ← exp_add]
  calc (j.factorial : ℝ) * exp (U + ↑(t ^ (k + k ^ 2) * (t ^ (2 * k) / 2 ^ (k ^ 2))) * -Lg)
      ≤ exp ((k : ℝ) ^ 2 * x ^ (k ^ 2 + 1)) *
          exp (U + ↑(t ^ (k + k ^ 2) * (t ^ (2 * k) / 2 ^ (k ^ 2))) * -Lg) := by gcongr
    _ ≤ exp (-x ^ (k ^ 2)) := by
        rw [← exp_add, exp_le_exp]
        rw [hU] at *
        push_cast at hnum hgain ⊢
        linarith

end Data

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}




 
theorem lemma2_to_lemma5 (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {δ : ℕ} (hδ : 0 < δ) {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
    (iα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (iαn : IsIntegral ℤ ((δ : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
    (gα : ∀ r, house ((δ : K) * A.α r) ≤ G) (gαn : house ((δ : K) * A.αn) ≤ G)
    (gβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (gβ₀ : house ((δ : K) * A.β₀) ≤ G)
    {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, Height.logHeight₁ (A.α r) ≤ B) (hαn : Height.logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, Height.logHeight₁ (A.β r) ≤ B) (hβ₀ : Height.logHeight₁ A.β₀ ≤ B)
    {k : ℕ} (hk : 2 * N + 5 ≤ k) :
    ∀ᶠ t : ℕ in atTop, ∃ p : Idx N → ℤ, (∃ j ∈ box N (t ^ (2 * k - 2)), p j ≠ 0) ∧
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) ∧
      ∀ j ≤ t ^ (k ^ 2), ‖iteratedDeriv j ((A.toData σ ℓ).f (box N (t ^ (2 * k - 2)))
        (fun j ↦ (p j : ℂ)) 0 0) 0‖ ≤ exp (-(t : ℝ) ^ (k ^ 2)) := by
  filter_upwards [lemma2_lemma4 hℓ hℓn hrel hδ hG hδG iα iαn iβ iβ₀ gα gαn gβ gβ₀ hB hβc hβ₀c
    hℓc hlogℓ hα hαn hβ hβ₀ hk,
    (A.toData σ ℓ).lemma5 (by omega : 1 ≤ k) hB hβc hβ₀c hℓc] with t h24 h5
  obtain ⟨p, hp0, hpb, hpv⟩ := h24
  exact ⟨p, hp0, hpb, h5 p hpb (hpv (k ^ 2) le_rfl)⟩

end AlgData

end Matveev.Baker
end BaysSec_207

section BaysSec_208




 
















































































 

public section

open Finset Matrix Module NumberField Real exteriorPower

namespace Matrix



 

section Defs

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {ι : Type*} [Fintype ι] {m r : ℕ}




 
 def restrictScalars (e : Basis (Fin r) K F) (A : Matrix (Fin m) ι F) :
    Matrix (Fin m × Fin r) ι K :=
  Matrix.of fun p j ↦ e.repr (A p.1 j) p.2

omit [Fintype ι] in
theorem restrictScalars_apply (e : Basis (Fin r) K F) (A : Matrix (Fin m) ι F)
    (p : Fin m × Fin r) (j : ι) :
    restrictScalars e A p j = e.repr (A p.1 j) p.2 := rfl


 
 noncomputable def mulVecRestrict (A : Matrix (Fin m) ι F) :
    (ι → K) →ₗ[K] (Fin m → F) :=
  (LinearMap.restrictScalars K A.mulVecLin).comp ((Algebra.linearMap K F).compLeft ι)

theorem mulVecRestrict_apply (A : Matrix (Fin m) ι F) (x : ι → K) :
    mulVecRestrict A x = A.mulVec fun j ↦ algebraMap K F (x j) := rfl


 
theorem mulVec_restrictScalars (e : Basis (Fin r) K F) (A : Matrix (Fin m) ι F) (x : ι → K) :
    (restrictScalars e A).mulVec x
      = fun p ↦ e.repr (A.mulVec (fun j ↦ algebraMap K F (x j)) p.1) p.2 := by
  funext q
  have h : A.mulVec (fun j ↦ algebraMap K F (x j)) q.1 = ∑ j, x j • A q.1 j := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def, mul_comm]
  rw [h, map_sum]
  simp only [map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, restrictScalars_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

 
theorem ker_mulVecLin_restrictScalars (e : Basis (Fin r) K F) (A : Matrix (Fin m) ι F) :
    LinearMap.ker (restrictScalars e A).mulVecLin
      = LinearMap.ker (mulVecRestrict (K := K) A) := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVecRestrict_apply,
    mulVec_restrictScalars e A x]
  constructor
  · intro h
    funext i
    refine (map_eq_zero_iff e.repr e.repr.injective).1 ?_
    ext t
    simpa using congrFun h (i, t)
  · intro h
    funext p
    rw [h]
    simp

end Defs



 

section Rank

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [FiniteDimensional K F]
variable {ι : Type*} [Fintype ι] {m : ℕ}





 
theorem finrank_range_mulVecRestrict_le (A : Matrix (Fin m) ι F) :
    finrank K (LinearMap.range (mulVecRestrict (K := K) A)) ≤ finrank K F * A.rank := by
  have hle : LinearMap.range (mulVecRestrict (K := K) A)
      ≤ (LinearMap.range A.mulVecLin).restrictScalars K := by
    rintro _ ⟨x, rfl⟩
    exact ⟨fun j ↦ algebraMap K F (x j), rfl⟩
  refine (Submodule.finrank_mono hle).trans (le_of_eq ?_)
  exact (Module.finrank_mul_finrank K F ↥(LinearMap.range A.mulVecLin)).symm



 
theorem le_finrank_ker_mulVecRestrict (A : Matrix (Fin m) ι F) :
    Fintype.card ι - finrank K F * A.rank
      ≤ finrank K (LinearMap.ker (mulVecRestrict (K := K) A)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (mulVecRestrict (K := K) A)
  rw [Module.finrank_fintype_fun_eq_card] at h
  have := finrank_range_mulVecRestrict_le (K := K) A
  omega

end Rank



 

section Conjugate

variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
variable {ι : Type*} [Fintype ι] {m r : ℕ}


 
 def conjugate (σ : Fin r → (F →ₐ[K] L)) (A : Matrix (Fin m) ι F) :
    Matrix (Fin m × Fin r) ι L :=
  Matrix.of fun p j ↦ σ p.2 (A p.1 j)


 
 noncomputable def embMatrix (e : Basis (Fin r) K F) (σ : Fin r → (F →ₐ[K] L)) :
    Matrix (Fin r) (Fin r) L :=
  Matrix.of fun u t ↦ σ u (e t)

 
 noncomputable def blockEmbMatrix (e : Basis (Fin r) K F) (σ : Fin r → (F →ₐ[K] L))
    (m : ℕ) : Matrix (Fin m × Fin r) (Fin m × Fin r) L :=
  Matrix.of fun p q ↦ if p.1 = q.1 then embMatrix e σ p.2 q.2 else 0

omit [Fintype ι] in
theorem det_blockEmbMatrix (e : Basis (Fin r) K F) (σ : Fin r → (F →ₐ[K] L)) :
    (blockEmbMatrix e σ m).det = (embMatrix e σ).det ^ m := by
  have h : blockEmbMatrix e σ m
      = (Matrix.blockDiagonal fun _ : Fin m ↦ embMatrix e σ).submatrix
          (Equiv.prodComm (Fin m) (Fin r)) (Equiv.prodComm (Fin m) (Fin r)) := by
    ext p q
    simp [blockEmbMatrix, Matrix.blockDiagonal_apply, Equiv.prodComm]
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

omit [Fintype ι] in

 
theorem conjugate_eq_blockEmbMatrix_mul (e : Basis (Fin r) K F) (σ : Fin r → (F →ₐ[K] L))
    (A : Matrix (Fin m) ι F) :
    conjugate σ A = blockEmbMatrix e σ m * (restrictScalars e A).map (algebraMap K L) := by
  ext p j
  have hbasis : σ p.2 (A p.1 j)
      = ∑ t, σ p.2 (e t) * algebraMap K L (e.repr (A p.1 j) t) := by
    conv_lhs => rw [← e.sum_repr (A p.1 j)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [map_smul, Algebra.smul_def, mul_comm]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [blockEmbMatrix, Matrix.of_apply, ite_mul, zero_mul, Matrix.map_apply,
    restrictScalars_apply, conjugate, embMatrix]
  rw [Finset.sum_eq_single p.1 (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
  simpa using hbasis

omit [Fintype ι] in
 
theorem span_range_row_conjugate (e : Basis (Fin r) K F) (σ : Fin r → (F →ₐ[K] L))
    (hM : IsUnit (embMatrix e σ).det) (A : Matrix (Fin m) ι F) :
    Submodule.span L (Set.range (conjugate σ A).row)
      = Submodule.span L (Set.range ((restrictScalars e A).map (algebraMap K L)).row) := by
  rw [conjugate_eq_blockEmbMatrix_mul e]
  exact Matrix.span_range_row_mul (by rw [det_blockEmbMatrix]; exact hM.pow m) _

end Conjugate

end Matrix



 

namespace Submodule

section BaseChange

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {ι : Type*}

 
theorem comp_algebraMap_mem_span {μ : Type*} {v : μ → (ι → K)} {x : ι → K}
    (hx : x ∈ Submodule.span K (Set.range v)) :
    (algebraMap K L ∘ x) ∈ Submodule.span L (Set.range fun l ↦ algebraMap K L ∘ v l) := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨l, rfl⟩ := hy; exact Submodule.subset_span ⟨l, rfl⟩
  | zero =>
      rw [show (algebraMap K L ∘ (0 : ι → K)) = 0 from funext fun j ↦ by simp]
      exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
      rw [show (algebraMap K L ∘ (y + z))
        = (algebraMap K L ∘ y) + (algebraMap K L ∘ z) from funext fun j ↦ by simp]
      exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
      rw [show (algebraMap K L ∘ (c • y))
        = algebraMap K L c • (algebraMap K L ∘ y) from funext fun j ↦ by simp [Algebra.smul_def]]
      exact Submodule.smul_mem _ _ hy


 
theorem span_range_comp_algebraMap_eq {μ ν : Type*} {v : μ → (ι → K)} {w : ν → (ι → K)}
    (h : Submodule.span K (Set.range v) = Submodule.span K (Set.range w)) :
    Submodule.span L (Set.range fun l ↦ algebraMap K L ∘ v l)
      = Submodule.span L (Set.range fun l ↦ algebraMap K L ∘ w l) := by
  refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le] <;> rintro _ ⟨l, rfl⟩
  · exact comp_algebraMap_mem_span (h ▸ Submodule.subset_span ⟨l, rfl⟩)
  · exact comp_algebraMap_mem_span (h ▸ Submodule.subset_span ⟨l, rfl⟩)

end BaseChange

section Height

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}



 
theorem arakelovMulHeight_span_range_comp_algebraMap_rpow {v : Fin k → (ι → K)}
    (hv : LinearIndependent K v) :
    (Submodule.span L (Set.range fun l ↦ algebraMap K L ∘ v l)).arakelovMulHeight
        ^ (finrank ℚ L : ℝ)⁻¹
      = (Submodule.span K (Set.range v)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
  have hp : plucker k (fun l ↦ algebraMap K L ∘ v l) = algebraMap K L ∘ plucker k v :=
    plucker_comp_ringHom _ k v
  have hind : LinearIndependent L (fun l ↦ algebraMap K L ∘ v l) := by
    by_contra hcon
    have h0 := (plucker_eq_zero_iff k _).2 hcon
    rw [hp] at h0
    exact plucker_ne_zero hv (baysFunext fun s ↦ FaithfulSMul.algebraMap_injective K L
      (by simpa using congrFun h0 s))
  rw [Submodule.arakelovMulHeight_span_range hind, Submodule.arakelovMulHeight_span_range hv, hp]
  exact NumberField.arakelovMulHeight_rpow_comp (algebraMap K L) (plucker k v)

end Height

end Submodule



 

namespace Matrix

section Relative

variable {K F L : Type*} [Field K] [Field F] [Field L]
  [NumberField K] [NumberField F] [NumberField L] [Algebra K F] [Algebra K L]
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m r : ℕ}

 
theorem arakelovMulHeight_span_restrictScalars_rpow_le
    (e : Basis (Fin r) K F) (σ : Fin r → (F →ₐ[K] L)) (hM : IsUnit (embMatrix e σ).det)
    (A : Matrix (Fin m) ι F) :
    (Submodule.span K (Set.range (restrictScalars e A).row)).arakelovMulHeight
        ^ (finrank ℚ K : ℝ)⁻¹
      ≤ ∏ i, (NumberField.arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ r := by
  set B := restrictScalars e A with hBdef
  set W := Submodule.span K (Set.range B.row) with hWdef
  set b := Module.finBasis K W with hbdef
  set v : Fin (finrank K W) → (ι → K) := fun l ↦ ((b l : ι → K)) with hvdef
  have hvind : LinearIndependent K v := Submodule.linearIndependent_coe_basis b
  have hvspan : Submodule.span K (Set.range v) = W := Submodule.span_range_coe_basis b
  have hbc : Submodule.span L (Set.range fun l ↦ algebraMap K L ∘ v l)
      = Submodule.span L (Set.range (B.map (algebraMap K L)).row) :=
    Submodule.span_range_comp_algebraMap_eq (v := v) (w := B.row) (by rw [hvspan])
  calc W.arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹
      = (Submodule.span L (Set.range fun l ↦ algebraMap K L ∘ v l)).arakelovMulHeight
          ^ (finrank ℚ L : ℝ)⁻¹ := by
        rw [Submodule.arakelovMulHeight_span_range_comp_algebraMap_rpow hvind, hvspan]
    _ = (Submodule.span L (Set.range (conjugate σ A).row)).arakelovMulHeight
          ^ (finrank ℚ L : ℝ)⁻¹ := by rw [hbc, span_range_row_conjugate e σ hM]
    _ ≤ (∏ p, NumberField.arakelovMulHeight (conjugate σ A p)) ^ (finrank ℚ L : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Submodule.arakelovMulHeight_pos _).le
          (Submodule.arakelovMulHeight_span_range_le_prod _) (by positivity)
    _ = ∏ p, NumberField.arakelovMulHeight (conjugate σ A p) ^ (finrank ℚ L : ℝ)⁻¹ :=
        (Real.finsetProd_rpow _ _ (fun p _ ↦ (NumberField.arakelovMulHeight_pos _).le) _).symm
    _ = ∏ i, (NumberField.arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ r := by
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hstep : ∀ t : Fin r,
            NumberField.arakelovMulHeight (conjugate σ A (i, t)) ^ (finrank ℚ L : ℝ)⁻¹
              = NumberField.arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹ := fun t ↦
          NumberField.arakelovMulHeight_rpow_comp (σ t).toRingHom (A i)
        rw [Finset.prod_congr rfl fun t _ ↦ hstep t, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]

end Relative

section Exists

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m r : ℕ}

open IntermediateField in



 
theorem arakelovMulHeight_span_restrictScalars_rpow_le'
    (e : Basis (Fin r) K F) (A : Matrix (Fin m) ι F) :
    (Submodule.span K (Set.range (restrictScalars e A).row)).arakelovMulHeight
        ^ (finrank ℚ K : ℝ)⁻¹
      ≤ ∏ i, (NumberField.arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ r := by
  classical
  have : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hcard : Fintype.card (F →ₐ[K] AlgebraicClosure K) = r := by
    rw [AlgHom.card K F (AlgebraicClosure K), Module.finrank_eq_card_basis e, Fintype.card_fin]
  let τ : Fin r ≃ (F →ₐ[K] AlgebraicClosure K) := (Fintype.equivFinOfCardEq hcard).symm
  have hfr : ∀ i : Fin r, FiniteDimensional K ↥((τ i).fieldRange) := fun i ↦
    (AlgEquiv.ofInjectiveField (τ i)).toLinearEquiv.finiteDimensional
  let L : IntermediateField K (AlgebraicClosure K) := ⨆ i : Fin r, (τ i).fieldRange
  have : FiniteDimensional K ↥L := inferInstance
  have : IsScalarTower ℚ K ↥L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : FiniteDimensional ℚ ↥L := Module.Finite.trans K ↥L
  have : NumberField ↥L := ⟨⟩
  let σ : Fin r → (F →ₐ[K] ↥L) := fun i ↦ (τ i).codRestrict L.toSubalgebra
    (fun x ↦ le_iSup (fun i : Fin r ↦ ((τ i).fieldRange : IntermediateField K _)) i ⟨x, rfl⟩)
  have hσ : ∀ i x, algebraMap ↥L (AlgebraicClosure K) (σ i x) = τ i x := fun i x ↦ rfl
  have hdet : (embMatrix e τ).det ≠ 0 := by
    have h2 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two K (AlgebraicClosure K) (⇑e) τ
    have hd : Algebra.discr K (⇑e) ≠ 0 := Algebra.discr_not_zero_of_basis K e
    have ht : embMatrix e τ
        = (Algebra.embeddingsMatrixReindex K (AlgebraicClosure K) (⇑e) τ)ᵀ := by
      ext u t
      simp [embMatrix, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix]
    rw [ht, Matrix.det_transpose]
    intro h0
    rw [h0] at h2
    exact hd ((map_eq_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).1
      (by simpa using h2))
  have hM : IsUnit (embMatrix e σ).det := by
    have hmap : (embMatrix e σ).map (algebraMap ↥L (AlgebraicClosure K)) = embMatrix e τ := by
      ext u t
      simp [embMatrix, hσ]
    have hval : algebraMap ↥L (AlgebraicClosure K) (embMatrix e σ).det = (embMatrix e τ).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap]
    refine isUnit_iff_ne_zero.2 fun h0 ↦ hdet ?_
    rw [← hval, h0, map_zero]
  exact arakelovMulHeight_span_restrictScalars_rpow_le e σ hM A

end Exists

end Matrix

end
end BaysSec_208
