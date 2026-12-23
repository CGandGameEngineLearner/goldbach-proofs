import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_038
import Conjectures.CenterManuscripts.BaysDagger.B_003
import Conjectures.CenterManuscripts.BaysDagger.B_019
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_038
import Conjectures.CenterManuscripts.BaysDagger.B_028
import Conjectures.CenterManuscripts.BaysDagger.B_026
import Conjectures.CenterManuscripts.BaysDagger.B_038
import Conjectures.CenterManuscripts.BaysDagger.B_001
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_012

section BaysSec_252




 
























































 

 public section

open Finset Module NumberField

namespace NumberField

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Classical in

 
noncomputable def conjSystem (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w' : AbsoluteValue K ℝ → AbsoluteValue E ℝ) (L : AbsoluteValue K ℝ → ι → Dual E (ι → E))
    (U : AbsoluteValue E ℝ) : ι → Dual E (ι → E) :=
  if h : ∃ p : InfinitePlace K × InfinitePlace E × (E ≃ₐ[K] E),
      p.1 ∈ Sinf ∧ p.2.1.1 = U ∧ ∀ z : E, p.2.1 (p.2.2 z) = w' p.1.1 z then
    fun i ↦ (L h.choose.1.1 i).compRingHom (h.choose.2.2 : E →+* E)
  else if h' : ∃ p : FinitePlace K × FinitePlace E × (E ≃ₐ[K] E),
      p.1 ∈ Sfin ∧ p.2.1.1 = U ∧
        ∀ z : E, p.2.1 (p.2.2 z) = w' p.1.1 z ^ p.2.1.localDegree K then
    fun i ↦ (L h'.choose.1.1 i).compRingHom (h'.choose.2.2 : E →+* E)
  else fun i ↦ LinearMap.proj i

variable {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
  {w' : AbsoluteValue K ℝ → AbsoluteValue E ℝ} {L : AbsoluteValue K ℝ → ι → Dual E (ι → E)}

 
set_option maxHeartbeats 800000 in
theorem exists_conjSystem_inf [IsGalois K E] (hw : ∀ v ∈ Sinf, (w' v.1).LiesOver v.1)
    {v : InfinitePlace K} (hv : v ∈ Sinf) {V : InfinitePlace E} (hV : V.LiesOver v) :
    ∃ σ : E ≃ₐ[K] E, (∀ z : E, V (σ z) = w' v.1 z) ∧
      conjSystem Sinf Sfin w' L V.1 = fun i ↦ (L v.1 i).compRingHom (σ : E →+* E) := by
  classical
  have hlo := hw v hv
  obtain ⟨σ₀, hσ₀⟩ := InfinitePlace.exists_algEquiv_apply_eq v (w' v.1) V hV
  have hex : ∃ p : InfinitePlace K × InfinitePlace E × (E ≃ₐ[K] E),
      p.1 ∈ Sinf ∧ p.2.1.1 = V.1 ∧ ∀ z : E, p.2.1 (p.2.2 z) = w' p.1.1 z :=
    ⟨(v, V, σ₀), hv, rfl, hσ₀⟩
  obtain ⟨hv', hVV, hrel⟩ := hex.choose_spec
  set p := hex.choose with hp
  have hlo' := hw p.1 hv'
  have hVeq : p.2.1 = V := Subtype.ext hVV
  have hveq : p.1 = v := by
    refine Subtype.ext (AbsoluteValue.ext fun y ↦ ?_)
    have h1 : p.2.1 (algebraMap K E y) = w' p.1.1 (algebraMap K E y) := by
      have := hrel (algebraMap K E y)
      rwa [AlgEquiv.commutes] at this
    rw [hVeq] at h1
    have h2 : w' p.1.1 (algebraMap K E y) = p.1 y :=
      congrFun (congrArg (fun (a : AbsoluteValue K ℝ) ↦ (a : K → ℝ))
        (AbsoluteValue.LiesOver.under_eq (w' p.1.1) p.1.1 (K := K))) y
    have h3 : V (algebraMap K E y) = v y :=
      congrFun (congrArg (fun (a : AbsoluteValue K ℝ) ↦ (a : K → ℝ))
        (AbsoluteValue.LiesOver.under_eq V.1 v.1 (K := K))) y
    rw [h2] at h1
    rw [← InfinitePlace.coe_apply, ← InfinitePlace.coe_apply, ← h1, h3]
  refine ⟨p.2.2, fun z ↦ ?_, ?_⟩
  · rw [← hVeq, ← hveq]; exact hrel z
  · rw [show conjSystem Sinf Sfin w' L V.1
        = fun i ↦ (L hex.choose.1.1 i).compRingHom (hex.choose.2.2 : E →+* E) by
      rw [conjSystem]
      split
      · rfl
      · exact absurd hex ‹_›, ← hp, hveq]


 
set_option maxHeartbeats 800000 in
theorem exists_conjSystem_fin [IsGalois K E] (hw : ∀ v ∈ Sfin, (w' v.1).LiesOver v.1)
    {v : FinitePlace K} (hv : v ∈ Sfin) {V : FinitePlace E} (hV : V.LiesOver v) :
    ∃ σ : E ≃ₐ[K] E, (∀ z : E, V (σ z) = w' v.1 z ^ V.localDegree K) ∧
      conjSystem Sinf Sfin w' L V.1 = fun i ↦ (L v.1 i).compRingHom (σ : E →+* E) := by
  classical
  have hVv := hV
  have hlo := hw v hv
  obtain ⟨σ₀, hσ₀⟩ := FinitePlace.exists_algEquiv_apply_eq v (w' v.1) V hV
  have hnoinf : ¬ ∃ p : InfinitePlace K × InfinitePlace E × (E ≃ₐ[K] E),
      p.1 ∈ Sinf ∧ p.2.1.1 = V.1 ∧ ∀ z : E, p.2.1 (p.2.2 z) = w' p.1.1 z := by
    rintro ⟨p, -, hpv, -⟩
    exact InfinitePlace.val_ne_finitePlace_val p.2.1 V hpv
  have hex : ∃ p : FinitePlace K × FinitePlace E × (E ≃ₐ[K] E),
      p.1 ∈ Sfin ∧ p.2.1.1 = V.1 ∧
        ∀ z : E, p.2.1 (p.2.2 z) = w' p.1.1 z ^ p.2.1.localDegree K :=
    ⟨(v, V, σ₀), hv, rfl, hσ₀⟩
  obtain ⟨hv', hVV, hrel⟩ := hex.choose_spec
  set p := hex.choose with hp
  have hlo' := hw p.1 hv'
  have hVeq : p.2.1 = V := Subtype.ext hVV
  have he : 0 < V.localDegree K := V.localDegree_pos
  have hveq : p.1 = v := by
    refine Subtype.ext (AbsoluteValue.ext fun y ↦ ?_)
    have h1 : V (algebraMap K E y) = w' p.1.1 (algebraMap K E y) ^ V.localDegree K := by
      have := hrel (algebraMap K E y)
      rwa [AlgEquiv.commutes, hVeq] at this
    have h2 : w' p.1.1 (algebraMap K E y) = p.1 y :=
      congrFun (congrArg (fun (a : AbsoluteValue K ℝ) ↦ (a : K → ℝ))
        (AbsoluteValue.LiesOver.under_eq (w' p.1.1) p.1.1 (K := K))) y
    have h3 : V (algebraMap K E y) = v y ^ V.localDegree K := V.apply_algebraMap v y
    rw [h2, h3] at h1
    exact (pow_left_inj₀ (apply_nonneg _ _) (apply_nonneg _ _) he.ne').1 h1.symm
  refine ⟨p.2.2, fun z ↦ ?_, ?_⟩
  · rw [← hVeq, ← hveq]; exact hrel z
  · rw [show conjSystem Sinf Sfin w' L V.1
        = fun i ↦ (L hex.choose.1.1 i).compRingHom (hex.choose.2.2 : E →+* E) by
      rw [conjSystem]
      split
      · exact absurd ‹_› hnoinf
      · rfl, ← hp, hveq]




 
set_option maxHeartbeats 800000 in
theorem conjSystem_apply_inf [IsGalois K E] (hw : ∀ v ∈ Sinf, (w' v.1).LiesOver v.1)
    {v : InfinitePlace K} (hv : v ∈ Sinf) {V : InfinitePlace E} (hV : V.LiesOver v)
    (i : ι) (x : ι → K) :
    V (conjSystem Sinf Sfin w' L V.1 i (fun j ↦ algebraMap K E (x j)))
      = w' v.1 (L v.1 i (fun j ↦ algebraMap K E (x j))) := by
  obtain ⟨σ, hσ, heq⟩ := exists_conjSystem_inf (Sfin := Sfin) (L := L) hw hv hV
  have hfix : (fun j ↦ algebraMap K E (x j)) = fun j ↦ (σ : E →+* E) (algebraMap K E (x j)) := by
    funext j
    exact (AlgEquiv.commutes σ (x j)).symm
  have hval : ((L v.1 i).compRingHom (σ : E →+* E)) (fun j ↦ algebraMap K E (x j))
      = σ (L v.1 i (fun j ↦ algebraMap K E (x j))) := by
    conv_lhs => rw [hfix]
    exact Module.Dual.compRingHom_comp (L v.1 i) (σ : E →+* E) _
  rw [heq, hval]
  exact hσ _


 
set_option maxHeartbeats 800000 in
theorem conjSystem_apply_fin [IsGalois K E] (hw : ∀ v ∈ Sfin, (w' v.1).LiesOver v.1)
    {v : FinitePlace K} (hv : v ∈ Sfin) {V : FinitePlace E} (hV : V.LiesOver v)
    (i : ι) (x : ι → K) :
    V (conjSystem Sinf Sfin w' L V.1 i (fun j ↦ algebraMap K E (x j)))
      = w' v.1 (L v.1 i (fun j ↦ algebraMap K E (x j))) ^ V.localDegree K := by
  obtain ⟨σ, hσ, heq⟩ := exists_conjSystem_fin (Sinf := Sinf) (L := L) hw hv hV
  have hfix : (fun j ↦ algebraMap K E (x j)) = fun j ↦ (σ : E →+* E) (algebraMap K E (x j)) := by
    funext j
    exact (AlgEquiv.commutes σ (x j)).symm
  have hval : ((L v.1 i).compRingHom (σ : E →+* E)) (fun j ↦ algebraMap K E (x j))
      = σ (L v.1 i (fun j ↦ algebraMap K E (x j))) := by
    conv_lhs => rw [hfix]
    exact Module.Dual.compRingHom_comp (L v.1 i) (σ : E →+* E) _
  rw [heq, hval]
  exact hσ _

 
set_option maxHeartbeats 800000 in
theorem linearIndependent_conjSystem_inf [IsGalois K E] (hw : ∀ v ∈ Sinf, (w' v.1).LiesOver v.1)
    (hL : ∀ v ∈ Sinf, LinearIndependent E (L v.1))
    {v : InfinitePlace K} (hv : v ∈ Sinf) {V : InfinitePlace E} (hV : V.LiesOver v) :
    LinearIndependent E (conjSystem Sinf Sfin w' L V.1) := by
  obtain ⟨σ, -, heq⟩ := exists_conjSystem_inf (Sfin := Sfin) (L := L) hw hv hV
  rw [heq]
  exact Module.Dual.linearIndependent_compRingHom (hL v hv) _

 
set_option maxHeartbeats 800000 in
theorem linearIndependent_conjSystem_fin [IsGalois K E] (hw : ∀ v ∈ Sfin, (w' v.1).LiesOver v.1)
    (hL : ∀ v ∈ Sfin, LinearIndependent E (L v.1))
    {v : FinitePlace K} (hv : v ∈ Sfin) {V : FinitePlace E} (hV : V.LiesOver v) :
    LinearIndependent E (conjSystem Sinf Sfin w' L V.1) := by
  obtain ⟨σ, -, heq⟩ := exists_conjSystem_fin (Sinf := Sinf) (L := L) hw hv hV
  rw [heq]
  exact Module.Dual.linearIndependent_compRingHom (hL v hv) _


open scoped Classical in

 
set_option maxHeartbeats 800000 in
theorem pairwiseDisjoint_placesOverFinset_inf (S : Finset (InfinitePlace K)) :
    (S : Set (InfinitePlace K)).PairwiseDisjoint (InfinitePlace.placesOverFinset E) := by
  intro v _ v' _ hne
  simp only [Function.onFun, Finset.disjoint_left]
  intro V hV hV'
  rw [InfinitePlace.mem_placesOverFinset] at hV hV'
  have h1 : V.1.under K = v.1 := by have := hV; exact AbsoluteValue.LiesOver.under_eq V.1 v.1
  have h2 : V.1.under K = v'.1 := by have := hV'; exact AbsoluteValue.LiesOver.under_eq V.1 v'.1
  exact hne (Subtype.ext (h1.symm.trans h2))

open scoped Classical in

 
set_option maxHeartbeats 800000 in
theorem pairwiseDisjoint_placesOverFinset_fin (S : Finset (FinitePlace K)) :
    (S : Set (FinitePlace K)).PairwiseDisjoint (FinitePlace.placesOverFinset E) := by
  intro v _ v' _ hne
  simp only [Function.onFun, Finset.disjoint_left]
  intro V hV hV'
  rw [FinitePlace.mem_placesOverFinset] at hV hV'
  have h1 : v.maximalIdeal.asIdeal = V.maximalIdeal.asIdeal.under (𝓞 K) := hV.over
  have h2 : v'.maximalIdeal.asIdeal = V.maximalIdeal.asIdeal.under (𝓞 K) := hV'.over
  exact hne (FinitePlace.maximalIdeal_injective
    (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective (h1.trans h2.symm)))

open scoped Classical in


 
set_option maxHeartbeats 800000 in
theorem approxProd_conjSystem [IsGalois K E] [Nonempty ι]
    (hwI : ∀ v ∈ Sinf, (w' v.1).LiesOver v.1) (hwF : ∀ v ∈ Sfin, (w' v.1).LiesOver v.1)
    (x : ι → K) :
    approxProd (Sinf.biUnion (InfinitePlace.placesOverFinset E))
        (Sfin.biUnion (FinitePlace.placesOverFinset E)) (fun V ↦ V)
        (conjSystem Sinf Sfin w' L) (fun j ↦ algebraMap K E (x j))
      = approxProd Sinf Sfin w' L x ^ Module.finrank K E := by
  set y : ι → E := fun j ↦ algebraMap K E (x j) with hy
  have hyy : (fun j ↦ algebraMap E E (y j)) = y := by funext j; simp
  simp only [approxProd, hyy]
  rw [mul_pow]
  congr 1
  · rw [Finset.prod_biUnion (pairwiseDisjoint_placesOverFinset_inf (E := E) Sinf),
      ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hfac : ∀ V ∈ InfinitePlace.placesOverFinset E v,
        (∏ i, V.1 (conjSystem Sinf Sfin w' L V.1 i y) / ⨆ j, V (y j)) ^ V.mult
          = (∏ i, w' v.1 (L v.1 i y) / ⨆ j, v (x j)) ^ V.mult := by
      intro V hVmem
      rw [InfinitePlace.mem_placesOverFinset] at hVmem
      have hsup : (⨆ j, V (y j)) = ⨆ j, v (x j) := by
        have hfun : (fun j ↦ V (y j)) = fun j ↦ v (x j) := by
          funext j
          have := hVmem
          exact congrFun (congrArg (fun (a : AbsoluteValue K ℝ) ↦ (a : K → ℝ))
            (AbsoluteValue.LiesOver.under_eq V.1 v.1 (K := K))) (x j)
        rw [hfun]
      congr 1
      rw [hsup]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [show V.1 (conjSystem Sinf Sfin w' L V.1 i y) = V (conjSystem Sinf Sfin w' L V.1 i y)
          from rfl, conjSystem_apply_inf hwI hv hVmem i x]
    rw [Finset.prod_congr rfl hfac, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult, pow_mul]
  · rw [Finset.prod_biUnion (pairwiseDisjoint_placesOverFinset_fin (E := E) Sfin),
      ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hfac : ∀ W ∈ FinitePlace.placesOverFinset E v,
        (∏ i, W.1 (conjSystem Sinf Sfin w' L W.1 i y) / ⨆ j, W (y j))
          = (∏ i, w' v.1 (L v.1 i y) / ⨆ j, v (x j)) ^ W.localDegree K := by
      intro W hWmem
      rw [FinitePlace.mem_placesOverFinset] at hWmem
      have := hWmem
      have hsup : (⨆ j, W (y j)) = (⨆ j, v (x j)) ^ W.localDegree K := by
        have hfun : (fun j ↦ W (y j)) = fun j ↦ v (x j) ^ W.localDegree K := by
          funext j
          exact W.apply_algebraMap v (x j)
        rw [hfun, Real.iSup_pow_eq (fun j ↦ apply_nonneg _ _)]
      rw [hsup, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [show W.1 (conjSystem Sinf Sfin w' L W.1 i y) = W (conjSystem Sinf Sfin w' L W.1 i y)
          from rfl, conjSystem_apply_fin hwF hv hWmem i x, div_pow]
    rw [Finset.prod_congr rfl hfac, Finset.prod_pow_eq_pow_sum, FinitePlace.sum_localDegree]

end NumberField
end
end BaysSec_252

section BaysSec_253




 






































































 

 public section

open Height Module

namespace AbsoluteValue

variable {K : Type*} [Field K]

 
set_option maxHeartbeats 800000 in
theorem liesOver_self (v : AbsoluteValue K ℝ) : v.LiesOver v :=
  ⟨AbsoluteValue.ext fun _ ↦ rfl⟩

end AbsoluteValue

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}



 


 
private theorem bp253_InfinitePlace_coe_ne_coe (w : InfinitePlace K) (v : FinitePlace K) :
    w.1 ≠ v.1 := by
  intro h
  have h2 := FinitePlace.add_le v 1 1
  change v.1 (1 + 1) ≤ max (v.1 1) (v.1 1) at h2
  have h3 : w.1 (1 + 1) = 2 := by
    have := w.map_natCast 2
    rw [Nat.cast_ofNat, Nat.cast_ofNat] at this
    rw [one_add_one_eq_two]
    exact this
  rw [← h, h3, map_one, max_self] at h2
  norm_num at h2

omit [NumberField K] in
 
set_option maxHeartbeats 800000 in
theorem linearIndependent_proj [Finite ι] :
    LinearIndependent K fun i : ι ↦ (LinearMap.proj i : Dual K (ι → K)) := by
  let _i : Fintype ι := Fintype.ofFinite ι
  classical
  refine linearIndependent_iff'.2 fun s g hg i hi ↦ ?_
  have := congrArg (fun f : Dual K (ι → K) ↦ f (Pi.single i 1)) hg
  simpa [Finset.sum_apply, Pi.single_apply, hi] using this

variable {F : Type*} [Field F] [Algebra K F]

omit [NumberField K] in
 
set_option maxHeartbeats 800000 in
theorem prod_proj_div_iSup_le_one [Fintype ι] (W : AbsoluteValue F ℝ)
    (v : AbsoluteValue K ℝ) [W.LiesOver v] (x : ι → K) :
    ∏ i, W ((LinearMap.proj i : Dual F (ι → F)) fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j) ≤ 1 := by
  refine Finset.prod_le_one₀ (fun i _ ↦ div_nonneg (W.nonneg _)
    (Real.iSup_nonneg fun j ↦ v.nonneg _)) fun i _ ↦ ?_
  rw [LinearMap.proj_apply, AbsoluteValue.apply_algebraMap_of_liesOver (v := v) W]
  exact div_le_one_of_le₀ (le_ciSup_of_le (Finite.bddAbove_range _) i le_rfl)
    (Real.iSup_nonneg fun j ↦ v.nonneg _)


 
set_option maxHeartbeats 800000 in
theorem approxProd_le_approxProd_of_subset [Fintype ι] {Sinf Sinf' : Finset (InfinitePlace K)}
    {Sfin Sfin' : Finset (FinitePlace K)} (hinf : Sinf ⊆ Sinf') (hfin : Sfin ⊆ Sfin')
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) {L L' : AbsoluteValue K ℝ → ι → Dual F (ι → F)}
    (hLinf : ∀ v ∈ Sinf, L' v.1 = L v.1) (hLfin : ∀ v ∈ Sfin, L' v.1 = L v.1) (x : ι → K)
    (hnewInf : ∀ v ∈ Sinf', v ∉ Sinf →
      ∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) ≤ 1)
    (hnewFin : ∀ v ∈ Sfin', v ∉ Sfin →
      ∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) ≤ 1) :
    approxProd Sinf' Sfin' w L' x ≤ approxProd Sinf Sfin w L x := by
  classical
  have hfac : ∀ (v : AbsoluteValue K ℝ) (M : ι → Dual F (ι → F)),
      (0 : ℝ) ≤ ∏ i, w v (M i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) := fun v M ↦
    Finset.prod_nonneg fun i _ ↦ div_nonneg (AbsoluteValue.nonneg _ _)
      (Real.iSup_nonneg fun j ↦ v.nonneg _)
  have e1 : ∏ v ∈ Sinf, (∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j)) ^ v.mult = ∏ v ∈ Sinf, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j)) ^ v.mult := Finset.prod_congr rfl fun v hv ↦ by rw [hLinf v hv]
  have e2 : ∏ v ∈ Sfin, ∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) =
      ∏ v ∈ Sfin, ∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) :=
    Finset.prod_congr rfl fun v hv ↦ by rw [hLfin v hv]
  unfold approxProd
  rw [← Finset.prod_sdiff hinf, ← Finset.prod_sdiff hfin, e1, e2]
  have h1 : ∏ v ∈ Sinf' \ Sinf,
      (∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)) ^ v.mult ≤ 1 :=
    Finset.prod_le_one₀ (fun v _ ↦ pow_nonneg (hfac _ _) _) fun v hv ↦
      pow_le_one₀ (hfac _ _) (hnewInf v (Finset.mem_sdiff.1 hv).1 (Finset.mem_sdiff.1 hv).2)
  have h2 : ∏ v ∈ Sfin' \ Sfin,
      ∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) ≤ 1 :=
    Finset.prod_le_one₀ (fun v _ ↦ hfac _ _) fun v hv ↦
      hnewFin v (Finset.mem_sdiff.1 hv).1 (Finset.mem_sdiff.1 hv).2
  have h3 : 0 ≤ ∏ v ∈ Sinf, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j)) ^ v.mult := Finset.prod_nonneg fun v _ ↦ pow_nonneg (hfac _ _) _
  have h4 : 0 ≤ ∏ v ∈ Sfin, ∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j) := Finset.prod_nonneg fun v _ ↦ hfac _ _
  calc _ ≤ (1 * ∏ v ∈ Sinf, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
        ⨆ j, v (x j)) ^ v.mult) * (1 * ∏ v ∈ Sfin, ∏ i, w v.1 (L v.1 i fun j ↦
          algebraMap K F (x j)) / ⨆ j, v (x j)) := by
        gcongr
        · exact mul_nonneg (Finset.prod_nonneg fun v _ ↦ hfac _ _) h4
    _ = _ := by rw [one_mul, one_mul]





 
set_option maxHeartbeats 800000 in
theorem exists_finset_superset_forall_approxProd_le [Fintype ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent K (L v.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) :
    ∃ Sfin' : Finset (FinitePlace K), Sfin ⊆ Sfin' ∧
      (∀ x : ι → K, x ≠ 0 → ∃ t : K, t ≠ 0 ∧
        ∀ v : FinitePlace K, v ∉ Sfin' → ⨆ i, v ((t • x) i) = 1) ∧
      ∃ L' : AbsoluteValue K ℝ → ι → Dual K (ι → K),
        (∀ v ∈ Sinf, L' v.1 = L v.1) ∧ (∀ v ∈ Sfin, L' v.1 = L v.1) ∧
        (∀ w : InfinitePlace K, LinearIndependent K (L' w.1)) ∧
        (∀ v ∈ Sfin', LinearIndependent K (L' v.1)) ∧
        ∀ x : ι → K,
          approxProd Finset.univ Sfin' (fun v ↦ v) L' x ≤ approxProd Sinf Sfin (fun v ↦ v) L x := by
  classical
  obtain ⟨Sfin', hsub, hprim⟩ := exists_finset_superset_forall_exists_iSup_eq_one Sfin
  set P : Set (AbsoluteValue K ℝ) := (fun w : InfinitePlace K ↦ w.1) '' (Sinf : Set _) ∪
    (fun v : FinitePlace K ↦ v.1) '' (Sfin : Set _) with hP
  set L' : AbsoluteValue K ℝ → ι → Dual K (ι → K) := fun v ↦
    if v ∈ P then L v else fun i ↦ LinearMap.proj i with hL'
  have hPI : ∀ w : InfinitePlace K, w.1 ∈ P ↔ w ∈ Sinf := by
    intro w
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨w, h, rfl⟩⟩
    rcases h with ⟨w', hw', h⟩ | ⟨v, -, h⟩
    · rwa [← Subtype.ext h]
    · exact absurd h.symm (bp253_InfinitePlace_coe_ne_coe w v)
  have hPF : ∀ v : FinitePlace K, v.1 ∈ P ↔ v ∈ Sfin := by
    intro v
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨v, h, rfl⟩⟩
    rcases h with ⟨w, -, h⟩ | ⟨v', hv', h⟩
    · exact absurd h (bp253_InfinitePlace_coe_ne_coe w v)
    · rwa [← Subtype.ext h]
  have hL'I : ∀ w : InfinitePlace K, L' w.1 = if w ∈ Sinf then L w.1 else
      fun i ↦ LinearMap.proj i := fun w ↦ by simp only [hL', hPI]
  have hL'F : ∀ v : FinitePlace K, L' v.1 = if v ∈ Sfin then L v.1 else
      fun i ↦ LinearMap.proj i := fun v ↦ by simp only [hL', hPF]
  refine ⟨Sfin', hsub, fun x hx ↦ hprim x hx, L', fun v hv ↦ by simp [hL'I, hv],
    fun v hv ↦ by simp [hL'F, hv], fun w ↦ ?_, fun v _ ↦ ?_, fun x ↦ ?_⟩
  · rw [hL'I]
    split_ifs with hw
    · exact hLInf w hw
    · exact linearIndependent_proj
  · rw [hL'F]
    split_ifs with hv
    · exact hLFin v hv
    · exact linearIndependent_proj
  · refine approxProd_le_approxProd_of_subset (Finset.subset_univ _) hsub _
      (fun v hv ↦ by simp [hL'I, hv]) (fun v hv ↦ by simp [hL'F, hv]) x
      (fun v _ hv ↦ ?_) (fun v _ hv ↦ ?_)
    · have := AbsoluteValue.liesOver_self v.1
      simp only [hL'I, hv, ↓reduceIte]
      exact prod_proj_div_iSup_le_one (F := K) _ v.1 x
    · have := AbsoluteValue.liesOver_self v.1
      simp only [hL'F, hv, ↓reduceIte]
      exact prod_proj_div_iSup_le_one (F := K) _ v.1 x



 

omit [NumberField K] in
private theorem bp253_log_prod_div_eq {W V κ : Type*} [Fintype W] [Fintype κ] (S : Finset V)
    (m : W → ℕ) (a : W → κ → ℝ) (s : W → ℝ) (b : V → κ → ℝ) (t : V → ℝ)
    (ha : ∀ w i, 0 < a w i) (hs : ∀ w, 0 < s w) (hb : ∀ v ∈ S, ∀ i, 0 < b v i)
    (ht : ∀ v ∈ S, 0 < t v) :
    Real.log ((∏ w, (∏ i, a w i / s w) ^ m w) * ∏ v ∈ S, ∏ i, b v i / t v) =
      (∑ w, (m w : ℝ) * ∑ i, Real.log (a w i) + ∑ v ∈ S, ∑ i, Real.log (b v i)) -
        Fintype.card κ * (∑ w, (m w : ℝ) * Real.log (s w) + ∑ v ∈ S, Real.log (t v)) := by
  have hfa : ∀ w, 0 < ∏ i, a w i / s w := fun w ↦
    Finset.prod_pos fun i _ ↦ div_pos (ha w i) (hs w)
  have hfb : ∀ v ∈ S, 0 < ∏ i, b v i / t v := fun v hv ↦
    Finset.prod_pos fun i _ ↦ div_pos (hb v hv i) (ht v hv)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ (hfa w).ne')
      (Finset.prod_ne_zero_iff.2 fun v hv ↦ (hfb v hv).ne'),
    Real.log_prod (fun w _ ↦ pow_ne_zero _ (hfa w).ne'),
    Real.log_prod (fun v hv ↦ (hfb v hv).ne')]
  have e1 : ∀ w, Real.log ((∏ i, a w i / s w) ^ m w) =
      m w * ∑ i, Real.log (a w i) - Fintype.card κ * (m w * Real.log (s w)) := by
    intro w
    rw [Real.log_pow, Real.log_prod fun i _ ↦ (div_pos (ha w i) (hs w)).ne']
    simp only [Real.log_div (ha w _).ne' (hs w).ne', Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have e2 : ∀ v ∈ S, Real.log (∏ i, b v i / t v) =
      ∑ i, Real.log (b v i) - Fintype.card κ * Real.log (t v) := by
    intro v hv
    rw [Real.log_prod fun i _ ↦ (div_pos (hb v hv i) (ht v hv)).ne']
    simp only [Real.log_div (hb v hv _).ne' (ht v hv).ne', Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun w _ ↦ e1 w, Finset.sum_congr rfl e2, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

 
set_option maxHeartbeats 800000 in
theorem approxProd_univ_self_eq [Fintype ι] (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (y : ι → K) :
    approxProd Finset.univ Sfin (fun v ↦ v) L y =
      (∏ w : InfinitePlace K, (∏ i, w (L w.1 i y) / ⨆ j, w (y j)) ^ w.mult) *
        ∏ v ∈ Sfin, ∏ i, v (L v.1 i y) / ⨆ j, v (y j) := by
  simp only [approxProd, Algebra.algebraMap_self, RingHom.id_apply]
  rfl

 
set_option maxHeartbeats 800000 in
theorem approxProd_univ_self_pos [Fintype ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {y : ι → K} (hy : y ≠ 0)
    (hLI : ∀ (w : InfinitePlace K) i, L w.1 i y ≠ 0) (hLF : ∀ v ∈ Sfin, ∀ i, L v.1 i y ≠ 0) :
    0 < approxProd Finset.univ Sfin (fun v ↦ v) L y := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy
  have hpos : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ i, v (y i) := fun v ↦
    lt_of_lt_of_le (v.pos hi₀) (le_ciSup_of_le (Finite.bddAbove_range _) i₀ le_rfl)
  rw [approxProd_univ_self_eq]
  refine mul_pos (Finset.prod_pos fun w _ ↦ pow_pos (Finset.prod_pos fun i _ ↦
    div_pos (w.pos_iff.2 (hLI w i)) (hpos w.1)) _) (Finset.prod_pos fun v hv ↦
    Finset.prod_pos fun i _ ↦ div_pos (FinitePlace.pos_iff.2 (hLF v hv i)) (hpos v.1))



 
set_option maxHeartbeats 800000 in
theorem log_approxProd_eq [Fintype ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {y : ι → K} (hy : y ≠ 0)
    (hprim : ∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v (y i) = 1)
    (hLI : ∀ (w : InfinitePlace K) i, L w.1 i y ≠ 0) (hLF : ∀ v ∈ Sfin, ∀ i, L v.1 i y ≠ 0) :
    Real.log (approxProd Finset.univ Sfin (fun v ↦ v) L y) =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L w.1 i y)) +
        ∑ v ∈ Sfin, ∑ i, Real.log (v (L v.1 i y))) - Fintype.card ι * logHeight y := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy
  have hpos : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ i, v (y i) := fun v ↦
    lt_of_lt_of_le (v.pos hi₀) (le_ciSup_of_le (Finite.bddAbove_range _) i₀ le_rfl)
  have hposI : ∀ w : InfinitePlace K, 0 < ⨆ i, w (y i) := fun w ↦ hpos w.1
  have hposF : ∀ v : FinitePlace K, 0 < ⨆ i, v (y i) := fun v ↦ hpos v.1
  have hH : logHeight y = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ i, w (y i)) +
      ∑ v ∈ Sfin, Real.log (⨆ i, v (y i)) := by
    rw [logHeight_eq_log_mulHeight, mulHeight_eq_prod_of_forall_iSup_eq_one hy hprim,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ (hposI w).ne')
        (Finset.prod_ne_zero_iff.2 fun v _ ↦ (hposF v).ne'),
      Real.log_prod (fun w _ ↦ pow_ne_zero _ (hposI w).ne'),
      Real.log_prod (fun v _ ↦ (hposF v).ne')]
    simp only [Real.log_pow]
  rw [approxProd_univ_self_eq, hH]
  exact bp253_log_prod_div_eq (W := InfinitePlace K) (V := FinitePlace K) (κ := ι) Sfin
    (fun w : InfinitePlace K ↦ w.mult) (fun (w : InfinitePlace K) (i : ι) ↦ w (L w.1 i y))
    (fun w : InfinitePlace K ↦ ⨆ j, w (y j)) (fun (v : FinitePlace K) (i : ι) ↦ v (L v.1 i y))
    (fun v : FinitePlace K ↦ ⨆ j, v (y j)) (fun w i ↦ w.pos_iff.2 (hLI w i)) hposI
    (fun v hv i ↦ FinitePlace.pos_iff.2 (hLF v hv i)) (fun v _ ↦ hposF v)



 

omit [NumberField K] in
private theorem bp253_finite_setOf_forall_notMem_eq_zero {α κ : Type*} [Finite κ] {P : Set α}
    (hP : P.Finite) (G : Finset ℝ) :
    {c : α → κ → ℝ | (∀ v ∉ P, ∀ i, c v i = 0) ∧ ∀ v ∈ P, ∀ i, c v i ∈ G}.Finite := by
  have : Finite P := hP.to_subtype
  refine Set.Finite.of_finite_image (f := fun c (v : P) (i : κ) ↦ c v i) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ : P ↦ Set.univ.pi fun _ : κ ↦ (G : Set ℝ))
      fun v ↦ Set.Finite.pi fun i ↦ G.finite_toSet).subset ?_
    rintro _ ⟨c, ⟨-, hc⟩, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe]
    exact fun v i ↦ hc v v.2 i
  · intro c hc c' hc' h
    funext v i
    by_cases hv : v ∈ P
    · exact congrFun (congrFun h ⟨v, hv⟩) i
    · rw [hc.1 v hv i, hc'.1 v hv i]

omit [NumberField K] in
private theorem bp253_rpow_div_log_eq {Q a : ℝ} (hQ : 1 < Q) (ha : 0 < a) :
    Q ^ (Real.log a / Real.log Q) = a := by
  rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ (Real.log_pos hQ).ne',
    Real.exp_log ha]





 
set_option maxHeartbeats 800000 in
theorem exists_finset_forall_exists_smul_mem_approxDomain [Fintype ι]
    (Sfin : Finset (FinitePlace K))
    (hS : ∀ x : ι → K, x ≠ 0 → ∃ t : K, t ≠ 0 ∧
      ∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v ((t • x) i) = 1)
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒞 : Finset (AbsoluteValue K ℝ → ι → ℝ), (∀ c ∈ 𝒞, approxWeight Sfin c ≤ -ε / 2) ∧
      ∃ Q₀ : ℝ, ∀ x : ι → K, x ≠ 0 →
        (∀ (w : InfinitePlace K) (i : ι), L w.1 i x ≠ 0) → (∀ v ∈ Sfin, ∀ i, L v.1 i x ≠ 0) →
        approxProd Finset.univ Sfin (fun v ↦ v) L x ≤
          mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        Q₀ ≤ mulHeight x →
        ∃ c ∈ 𝒞, ∃ t : K, t ≠ 0 ∧ t • x ∈ approxDomain Sfin L c (mulHeight x) := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_forall_logHeight₁_apply_smul_le Sfin L
  set n : ℕ := Fintype.card ι with hn
  set D : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) + Sfin.card with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * n * D / ε < N := exists_nat_gt _
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hnD : n * D / N ≤ ε / 2 := by
    rw [div_le_iff₀ hN0]
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  set G : Finset ℝ := (Finset.Icc (-(2 * N : ℤ)) (2 * N)).image fun k : ℤ ↦ (k : ℝ) / N with hG
  set P : Set (AbsoluteValue K ℝ) := Set.range (fun w : InfinitePlace K ↦ w.1) ∪
    (fun v : FinitePlace K ↦ v.1) '' (Sfin : Set (FinitePlace K)) with hP
  have hPfin : P.Finite := (Set.finite_range _).union (Sfin.finite_toSet.image _)
  set 𝒞' : Set (AbsoluteValue K ℝ → ι → ℝ) := {c | ((∀ v ∉ P, ∀ i, c v i = 0) ∧
    ∀ v ∈ P, ∀ i, c v i ∈ G) ∧ approxWeight Sfin c ≤ -ε / 2} with h𝒞'
  have h𝒞 : 𝒞'.Finite := (bp253_finite_setOf_forall_notMem_eq_zero hPfin G).subset fun c hc ↦ hc.1
  refine ⟨h𝒞.toFinset, fun c hc ↦ (h𝒞.mem_toFinset.1 hc).2, max 2 (Real.exp C), ?_⟩
  intro x hx hLI hLF happ hQ
  set Q : ℝ := mulHeight x with hQdef
  have hQ1 : 1 < Q := by linarith [le_trans (le_max_left _ _) hQ]
  have hlogQ : C ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact le_trans (le_max_right _ _) hQ
  have hlogQpos : 0 < Real.log Q := Real.log_pos hQ1
  obtain ⟨t₁, ht₁, hprim₁⟩ := hS x hx
  have hx' : t₁ • x ≠ 0 := smul_ne_zero ht₁ hx
  obtain ⟨u, hu0, huS, hHI, hHF⟩ := hC (t₁ • x) hx' hprim₁
  set s : K := u * t₁ with hsdef
  have hs : s ≠ 0 := mul_ne_zero hu0 ht₁
  have hyx : u • t₁ • x = s • x := smul_smul u t₁ x
  rw [hyx] at hHI hHF
  have hlogx' : logHeight (t₁ • x) = Real.log Q := by
    rw [logHeight_smul_eq_logHeight x ht₁, logHeight_eq_log_mulHeight]
  rw [hlogx'] at hHI hHF
  have hprim : ∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v ((s • x) i) = 1 := by
    intro v hv
    have : ∀ i, v ((s • x) i) = v ((t₁ • x) i) := fun i ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, hsdef, mul_assoc, map_mul, huS v hv, one_mul]
    simp only [this]
    exact hprim₁ v hv
  have hsx : s • x ≠ 0 := smul_ne_zero hs hx
  have hLIy : ∀ (w : InfinitePlace K) i, L w.1 i (s • x) ≠ 0 := fun w i ↦ by
    rw [map_smul, smul_eq_mul]; exact mul_ne_zero hs (hLI w i)
  have hLFy : ∀ v ∈ Sfin, ∀ i, L v.1 i (s • x) ≠ 0 := fun v hv i ↦ by
    rw [map_smul, smul_eq_mul]; exact mul_ne_zero hs (hLF v hv i)
  have hbI : ∀ (w : InfinitePlace K) i, |Real.log (w (L w.1 i (s • x)))| ≤ Real.log Q + C := by
    intro w i
    refine le_trans ?_ ((w.abs_mult_mul_log_le_logHeight₁ (hLIy w i)).trans (hHI w i))
    rw [abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast w.mult_pos)
  have hbF : ∀ v ∈ Sfin, ∀ i, |Real.log (v (L v.1 i (s • x)))| ≤ Real.log Q + C := fun v hv i ↦
    (v.abs_log_le_logHeight₁ (hLFy v hv i)).trans (hHF v hv i)
  have hratio : ∀ a : ℝ, |Real.log a| ≤ Real.log Q + C → |Real.log a / Real.log Q| ≤ 2 := by
    intro a ha
    rw [abs_div, abs_of_pos hlogQpos, div_le_iff₀ hlogQpos]
    linarith
  have hround : ∀ r : ℝ, r ≤ (⌈N * r⌉ : ℝ) / N ∧ (⌈N * r⌉ : ℝ) / N ≤ r + 1 / N := by
    intro r
    constructor
    · rw [le_div_iff₀ hN0, mul_comm]; exact Int.le_ceil _
    · rw [div_le_iff₀ hN0, add_mul, one_div, inv_mul_cancel₀ hN0.ne', mul_comm]
      exact (Int.ceil_lt_add_one _).le
  have hgrid : ∀ r : ℝ, |r| ≤ 2 → (⌈N * r⌉ : ℝ) / N ∈ G := by
    intro r hr
    rw [abs_le] at hr
    refine Finset.mem_image.2 ⟨⌈N * r⌉, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
    · rw [Int.le_ceil_iff]
      push_cast; nlinarith
    · refine Int.ceil_le.2 ?_
      push_cast; nlinarith
  set g : AbsoluteValue K ℝ → ι → ℝ := fun v i ↦
    (⌈N * (Real.log (v (L v i (s • x))) / Real.log Q)⌉ : ℝ) / N with hg
  set c : AbsoluteValue K ℝ → ι → ℝ := fun v i ↦ if v ∈ P then g v i else 0 with hc
  have hcI : ∀ (w : InfinitePlace K) i, c w.1 i = g w.1 i := fun w i ↦
    ite_eq_left_iff.2 fun h ↦ absurd (Or.inl ⟨w, rfl⟩) h
  have hcF : ∀ v ∈ Sfin, ∀ i, c v.1 i = g v.1 i := fun v hv i ↦
    ite_eq_left_iff.2 fun h ↦ absurd (Or.inr ⟨v, hv, rfl⟩) h
  
  have hsum : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L w.1 i (s • x))) +
      ∑ v ∈ Sfin, ∑ i, Real.log (v (L v.1 i (s • x))) ≤ -ε * Real.log Q := by
    have h1 := log_approxProd_eq hsx hprim hLIy hLFy
    have h2 : approxProd Finset.univ Sfin (fun v ↦ v) L (s • x) =
        approxProd Finset.univ Sfin (fun v ↦ v) L x :=
      approxProd_smul Finset.univ Sfin (fun v ↦ v) (fun v _ ↦ AbsoluteValue.liesOver_self v.1)
        (fun v _ ↦ AbsoluteValue.liesOver_self v.1) L x hs
    have h3 : Real.log (approxProd Finset.univ Sfin (fun v ↦ v) L (s • x)) ≤
        (-(n : ℝ) - ε) * Real.log Q := by
      rw [← Real.log_rpow (by linarith)]
      exact Real.log_le_log (approxProd_univ_self_pos hsx hLIy hLFy) (h2 ▸ happ)
    rw [h1, logHeight_smul_eq_logHeight x hs, logHeight_eq_log_mulHeight] at h3
    linarith
  have hwt : approxWeight Sfin c ≤ -ε / 2 := by
    have hle : approxWeight Sfin c ≤
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ i, (Real.log (w (L w.1 i (s • x))) / Real.log Q + 1 / N) +
        ∑ v ∈ Sfin, ∑ i, (Real.log (v (L v.1 i (s • x))) / Real.log Q + 1 / N) := by
      unfold approxWeight
      simp only [hcI]
      rw [Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun i _ ↦ hcF v hv i]
      gcongr with w _ i _ v _ i _
      · exact (hround _).2
      · exact (hround _).2
    have heq : ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ i, (Real.log (w (L w.1 i (s • x))) / Real.log Q + 1 / N) +
        ∑ v ∈ Sfin, ∑ i, (Real.log (v (L v.1 i (s • x))) / Real.log Q + 1 / N) =
        (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L w.1 i (s • x))) +
          ∑ v ∈ Sfin, ∑ i, Real.log (v (L v.1 i (s • x)))) / Real.log Q + n * D / N := by
      have e1 : ∀ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ i, (Real.log (w (L w.1 i (s • x))) / Real.log Q + 1 / N) =
          (w.mult * ∑ i, Real.log (w (L w.1 i (s • x)))) / Real.log Q + n / N * w.mult := by
        intro w
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← hn]
        ring
      have e2 : ∀ v : FinitePlace K,
          ∑ i, (Real.log (v (L v.1 i (s • x))) / Real.log Q + 1 / N) =
          (∑ i, Real.log (v (L v.1 i (s • x)))) / Real.log Q + n / N := by
        intro v
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← hn]
        ring
      rw [Finset.sum_congr rfl fun w _ ↦ e1 w, Finset.sum_congr rfl fun v _ ↦ e2 v,
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hD]
      ring
    have hdiv : (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L w.1 i (s • x))) +
          ∑ v ∈ Sfin, ∑ i, Real.log (v (L v.1 i (s • x)))) / Real.log Q ≤ -ε := by
      rw [div_le_iff₀ hlogQpos]; linarith
    linarith
  refine ⟨c, h𝒞.mem_toFinset.2 ⟨⟨fun v hv i ↦ ite_eq_right_iff.2 fun h ↦ absurd h hv,
    fun v hv i ↦ ?_⟩, hwt⟩, s, hs,
    fun w i ↦ ?_, fun v hv i ↦ ?_, fun v hv j ↦ ?_⟩
  · simp only [hc, hv, ↓reduceIte]
    rcases hv with ⟨w, rfl⟩ | ⟨v, hv, rfl⟩
    · exact hgrid _ (hratio _ (hbI w i))
    · exact hgrid _ (hratio _ (hbF v hv i))
  · rw [hcI]
    calc w (L w.1 i (s • x)) = Q ^ (Real.log (w (L w.1 i (s • x))) / Real.log Q) :=
          (bp253_rpow_div_log_eq hQ1 (w.pos_iff.2 (hLIy w i))).symm
      _ ≤ Q ^ g w.1 i := Real.rpow_le_rpow_of_exponent_le hQ1.le (hround _).1
  · rw [hcF v hv]
    calc v (L v.1 i (s • x)) = Q ^ (Real.log (v (L v.1 i (s • x))) / Real.log Q) :=
          (bp253_rpow_div_log_eq hQ1 (FinitePlace.pos_iff.2 (hLFy v hv i))).symm
      _ ≤ Q ^ g v.1 i := Real.rpow_le_rpow_of_exponent_le hQ1.le (hround _).1
  · rw [← hprim v hv]
    exact le_ciSup_of_le (Finite.bddAbove_range _) j le_rfl







 
set_option maxHeartbeats 800000 in
theorem exists_forall_approxProd_le_imp [Fintype ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent K (L v.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Sfin' : Finset (FinitePlace K), Sfin ⊆ Sfin' ∧
      ∃ L' : AbsoluteValue K ℝ → ι → Dual K (ι → K),
        (∀ v ∈ Sinf, L' v.1 = L v.1) ∧ (∀ v ∈ Sfin, L' v.1 = L v.1) ∧
        (∀ w : InfinitePlace K, LinearIndependent K (L' w.1)) ∧
        (∀ v ∈ Sfin', LinearIndependent K (L' v.1)) ∧
        ∃ 𝒞 : Finset (AbsoluteValue K ℝ → ι → ℝ), (∀ c ∈ 𝒞, approxWeight Sfin' c ≤ -ε / 2) ∧
          ∃ Q₀ : ℝ, ∀ x : ι → K, x ≠ 0 →
            approxProd Sinf Sfin (fun v ↦ v) L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
            Q₀ ≤ mulHeight x →
            (∃ (w : InfinitePlace K) (i : ι), L' w.1 i x = 0) ∨
              (∃ v ∈ Sfin', ∃ i, L' v.1 i x = 0) ∨
              ∃ c ∈ 𝒞, ∃ t : K, t ≠ 0 ∧ t • x ∈ approxDomain Sfin' L' c (mulHeight x) := by
  obtain ⟨Sfin', hsub, hprim, L', hLI, hLF, hIndI, hIndF, hle⟩ :=
    exists_finset_superset_forall_approxProd_le Sinf Sfin L hLInf hLFin
  obtain ⟨𝒞, h𝒞, Q₀, hQ₀⟩ := exists_finset_forall_exists_smul_mem_approxDomain Sfin' hprim L' hε
  refine ⟨Sfin', hsub, L', hLI, hLF, hIndI, hIndF, 𝒞, h𝒞, Q₀, fun x hx happ hQ ↦ ?_⟩
  by_cases hI : ∃ (w : InfinitePlace K) (i : ι), L' w.1 i x = 0
  · exact Or.inl hI
  by_cases hF : ∃ v ∈ Sfin', ∃ i, L' v.1 i x = 0
  · exact Or.inr (Or.inl hF)
  push Not at hI hF
  exact Or.inr (Or.inr (hQ₀ x hx hI hF ((hle x).trans happ) hQ))

end NumberField
end
end BaysSec_253

section BaysSec_254




 







































































 

 public section

open Finset Height Module

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

open scoped Classical in






 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_of_approxProd_le [Nontrivial ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent K (L v.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin (fun v ↦ v) L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  
  obtain ⟨Sfin', hsub, L', hLI, hLF, hIndI, hIndF, 𝒞, h𝒞, Qstart, hQstart⟩ :=
    exists_forall_approxProd_le_imp Sinf Sfin L hLInf hLFin hε
  
  have hfam : ∀ c : AbsoluteValue K ℝ → ι → ℝ, ∃ (T : Finset (Submodule K (ι → K))) (Q : ℝ),
      c ∈ 𝒞 → ((∀ W ∈ T, W ≠ ⊤) ∧ ∀ Q' ≥ Q, ∃ W ∈ T, approxDomain Sfin' L' c Q' ⊆ W) := by
    intro c
    by_cases hc : c ∈ 𝒞
    · obtain ⟨T, hT, Q, hQ⟩ := exists_finset_submodule_forall_approxDomain_subset hIndI hIndF
        (lt_of_le_of_lt (h𝒞 c hc) (by linarith))
      exact ⟨T, Q, fun _ ↦ ⟨hT, hQ⟩⟩
    · exact ⟨∅, 0, fun h ↦ absurd h hc⟩
  choose Tc Qc hTc using hfam
  obtain ⟨Qmax, hQmax⟩ := (𝒞.image Qc).exists_le
  set Q₀ : ℝ := max Qstart Qmax with hQ₀
  
  set Kinf : Finset (Submodule K (ι → K)) :=
    (Finset.univ : Finset (InfinitePlace K × ι)).image
      fun p ↦ LinearMap.ker (L' p.1.1 p.2) with hKinf
  set Kfin : Finset (Submodule K (ι → K)) :=
    (Sfin' ×ˢ (Finset.univ : Finset ι)).image fun p ↦ LinearMap.ker (L' p.1.1 p.2) with hKfin
  
  have hNor : {P : Projectivization K (ι → K) | Projectivization.mulHeight P ≤ Q₀}.Finite :=
    Projectivization.finite_setOfPred_mulHeight_le Q₀
  set Tsmall : Finset (Submodule K (ι → K)) :=
    (hNor.image Projectivization.submodule).toFinset with hTsmall
  refine ⟨Kinf ∪ Kfin ∪ Tsmall ∪ 𝒞.biUnion Tc, ?_, ?_⟩
  · intro W hW
    simp only [Finset.mem_union, Finset.mem_biUnion] at hW
    rcases hW with ((hW | hW) | hW) | ⟨c, hc, hW⟩
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hW
      exact fun h ↦ (hIndI p.1).ne_zero p.2 (LinearMap.ker_eq_top.1 h)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hW
      exact fun h ↦ (hIndF p.1 (Finset.mem_product.1 hp).1).ne_zero p.2 (LinearMap.ker_eq_top.1 h)
    · rw [hTsmall, Set.Finite.mem_toFinset] at hW
      obtain ⟨P, -, rfl⟩ := hW
      intro h
      have h1 : finrank K (P.submodule) = 1 := by
        rw [Projectivization.submodule_eq]
        exact finrank_span_singleton P.rep_ne_zero
      rw [h] at h1
      have htop : finrank K (⊤ : Submodule K (ι → K)) = Fintype.card ι := by
        simp [finrank_top]
      have h2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card
      omega
    · exact (hTc c hc).1 W hW
  · intro x hx happ
    rcases le_or_gt (mulHeight x) Q₀ with hsmall | hlarge
    
    · refine ⟨(Projectivization.mk K x hx).submodule, ?_, ?_⟩
      · simp only [Finset.mem_union]
        refine Or.inl (Or.inr ?_)
        rw [hTsmall, Set.Finite.mem_toFinset]
        exact ⟨Projectivization.mk K x hx, by
          simpa [Projectivization.mulHeight_mk] using hsmall, rfl⟩
      · rw [Projectivization.submodule_mk]
        exact Submodule.mem_span_singleton_self x
    
    · have hQs : Qstart ≤ mulHeight x := le_trans (le_max_left _ _) hlarge.le
      rcases hQstart x hx happ hQs with ⟨w, i, h⟩ | ⟨v, hv, i, h⟩ | ⟨c, hc, t, ht, hmem⟩
      · exact ⟨LinearMap.ker (L' w.1 i), by
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(w, i), Finset.mem_univ _, rfl⟩))), h⟩
      · exact ⟨LinearMap.ker (L' v.1 i), by
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2
            ⟨(v, i), Finset.mem_product.2 ⟨hv, Finset.mem_univ _⟩, rfl⟩))), h⟩
      · have hQc : Qc c ≤ mulHeight x :=
          le_trans (le_trans (hQmax _ (Finset.mem_image.2 ⟨c, hc, rfl⟩)) (le_max_right _ _))
            hlarge.le
        obtain ⟨W, hWT, hWsub⟩ := (hTc c hc).2 (mulHeight x) hQc
        refine ⟨W, by
          simp only [Finset.mem_union, Finset.mem_biUnion]
          exact Or.inr ⟨c, hc, hWT⟩, ?_⟩
        have hxt : t • x ∈ W := hWsub hmem
        have := W.smul_mem t⁻¹ hxt
        rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this



 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_setOf_approxProd_le_subset [Nontrivial ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent K (L v.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      {x : ι → K | x ≠ 0 ∧ approxProd Sinf Sfin (fun v ↦ v) L x ≤
          mulHeight x ^ (-(Fintype.card ι : ℝ) - ε)} ⊆ ⋃ W ∈ T, (W : Set (ι → K)) := by
  obtain ⟨T, hT, hx⟩ := exists_finset_submodule_of_approxProd_le Sinf Sfin L hLInf hLFin hε
  refine ⟨T, hT, fun x hxmem ↦ ?_⟩
  obtain ⟨W, hWT, hxW⟩ := hx x hxmem.1 hxmem.2
  exact Set.mem_biUnion hWT hxW

end NumberField
end
end BaysSec_254

section BaysSec_255




 


































































 

 public section

open Finset Height Module NumberField

namespace NumberField

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
variable {ι : Type*} [Fintype ι]

section Galois

open scoped Classical in




 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_of_approxProd_le_of_isGalois [Nontrivial ι] [IsGalois K E]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w' : AbsoluteValue K ℝ → AbsoluteValue E ℝ)
    (hwI : ∀ v ∈ Sinf, (w' v.1).LiesOver v.1) (hwF : ∀ v ∈ Sfin, (w' v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual E (ι → E))
    (hLI : ∀ v ∈ Sinf, LinearIndependent E (L v.1))
    (hLF : ∀ v ∈ Sfin, LinearIndependent E (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin w' L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  classical
  have hne : Nonempty ι := ⟨Classical.arbitrary ι⟩
  obtain ⟨T', hT', hcov⟩ := exists_finset_submodule_of_approxProd_le
    (K := E) (ι := ι) (Sinf.biUnion (InfinitePlace.placesOverFinset E))
    (Sfin.biUnion (FinitePlace.placesOverFinset E)) (conjSystem Sinf Sfin w' L)
    (fun V hV ↦ by
      obtain ⟨v, hv, hVv⟩ := Finset.mem_biUnion.1 hV
      exact linearIndependent_conjSystem_inf hwI hLI hv (InfinitePlace.mem_placesOverFinset.1 hVv))
    (fun V hV ↦ by
      obtain ⟨v, hv, hVv⟩ := Finset.mem_biUnion.1 hV
      exact linearIndependent_conjSystem_fin hwF hLF hv (FinitePlace.mem_placesOverFinset.1 hVv))
    hε
  set φ : (ι → K) →ₗ[K] (ι → E) :=
    LinearMap.pi fun j ↦ (Algebra.linearMap K E).comp (LinearMap.proj j) with hφ
  refine ⟨T'.image fun W ↦ (W.restrictScalars K).comap φ, ?_, ?_⟩
  · intro W hW
    obtain ⟨W', hW'T, rfl⟩ := Finset.mem_image.1 hW
    intro h
    refine hT' W' hW'T (top_le_iff.1 ?_)
    have hsingle : ∀ j : ι, (Pi.single j (1 : E)) ∈ W' := by
      intro j
      have hx : (Pi.single j (1 : K)) ∈ (W'.restrictScalars K).comap φ := by rw [h]; trivial
      have hval : φ (Pi.single j (1 : K)) = Pi.single j (1 : E) := by
        funext k
        by_cases hk : k = j
        · subst hk; simp [hφ]
        · simp [hφ, Pi.single_eq_of_ne hk]
      rw [Submodule.mem_comap, Submodule.restrictScalars_mem, hval] at hx
      exact hx
    rw [← (Pi.basisFun E ι).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa [Pi.basisFun_apply] using hsingle j
  · intro x hx hbound
    have hyne : (fun j ↦ algebraMap K E (x j)) ≠ 0 := by
      intro h
      refine hx (baysFunext fun j ↦ ?_)
      have := congrFun h j
      exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K E)).1 this
    have hH : (1 : ℝ) ≤ mulHeight x := Height.one_le_mulHeight x
    have hnn : 0 ≤ approxProd Sinf Sfin w' L x := approxProd_nonneg _ _ _ _ _
    have hle : approxProd (Sinf.biUnion (InfinitePlace.placesOverFinset E))
        (Sfin.biUnion (FinitePlace.placesOverFinset E)) (fun V ↦ V)
        (conjSystem Sinf Sfin w' L) (fun j ↦ algebraMap K E (x j))
        ≤ mulHeight (fun j ↦ algebraMap K E (x j)) ^ (-(Fintype.card ι : ℝ) - ε) := by
      rw [approxProd_conjSystem hwI hwF x,
        show mulHeight (fun j ↦ algebraMap K E (x j)) = mulHeight x ^ finrank K E from
          (NumberField.mulHeight_pow_finrank (L := E) x).symm,
        ← Real.rpow_natCast (mulHeight x) (finrank K E), ← Real.rpow_mul (by linarith),
        mul_comm, Real.rpow_mul (by linarith), Real.rpow_natCast]
      exact pow_le_pow_left₀ hnn hbound _
    obtain ⟨W', hW'T, hmem⟩ := hcov _ hyne hle
    exact ⟨(W'.restrictScalars K).comap φ, Finset.mem_image.2 ⟨W', hW'T, rfl⟩, hmem⟩

end Galois

section Extension

variable {F : Type*} [Field F] [NumberField F] [Algebra K F]

open scoped Classical in







 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_of_approxProd_le_extension [Nontrivial ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwI : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwF : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLI : ∀ v ∈ Sinf, LinearIndependent F (L v.1))
    (hLF : ∀ v ∈ Sfin, LinearIndependent F (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin w L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  classical
  set E := IntermediateField.normalClosure K F (AlgebraicClosure F) with hE
  have hfd : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
  have hnf : NumberField E := ⟨⟩
  have hext : ∀ u : AbsoluteValue K ℝ, ∃ W : AbsoluteValue E ℝ,
      ((∃ v ∈ Sinf, u = v.1) ∨ (∃ v ∈ Sfin, u = v.1)) →
        W.LiesOver u ∧ ∀ z : F, W (algebraMap F E z) = w u z := by
    intro u
    by_cases h : (∃ v ∈ Sinf, u = v.1) ∨ (∃ v ∈ Sfin, u = v.1)
    · have hplace : IsInfinitePlace u ∨ IsFinitePlace u := by
        rcases h with ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩
        · exact Or.inl v.isInfinitePlace
        · exact Or.inr v.isFinitePlace
      have hlo : (w u).LiesOver u := by
        rcases h with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
        · exact hwI v hv
        · exact hwF v hv
      obtain ⟨W, hW⟩ := exists_liesOver_of_liesOver (F' := E) u hplace (w u)
      have hWF : ∀ z : F, W (algebraMap F E z) = w u z := fun z ↦
        congrFun (congrArg (fun (a : AbsoluteValue F ℝ) ↦ (a : F → ℝ))
          (AbsoluteValue.LiesOver.under_eq W (w u) (K := F))) z
      have hwK : ∀ y : K, w u (algebraMap K F y) = u y := fun y ↦
        congrFun (congrArg (fun (a : AbsoluteValue K ℝ) ↦ (a : K → ℝ))
          (AbsoluteValue.LiesOver.under_eq (w u) u (K := K))) y
      refine ⟨W, fun _ ↦ ⟨⟨AbsoluteValue.ext fun y ↦ ?_⟩, hWF⟩⟩
      change W (algebraMap K E y) = u y
      rw [IsScalarTower.algebraMap_apply K F E y, hWF, hwK]
    · exact ⟨(Classical.arbitrary (InfinitePlace E)).1, fun h' ↦ absurd h' h⟩
  choose w' hw using hext
  set L' : AbsoluteValue K ℝ → ι → Dual E (ι → E) :=
    fun u i ↦ (L u i).compRingHom (algebraMap F E) with hL'
  have hval : ∀ u : AbsoluteValue K ℝ, ((∃ v ∈ Sinf, u = v.1) ∨ (∃ v ∈ Sfin, u = v.1)) →
      ∀ (i : ι) (x : ι → K), w' u (L' u i fun j ↦ algebraMap K E (x j))
        = w u (L u i fun j ↦ algebraMap K F (x j)) := by
    intro u hu i x
    have hcomp : (fun j ↦ algebraMap K E (x j))
        = fun j ↦ algebraMap F E (algebraMap K F (x j)) := by
      funext j
      rw [IsScalarTower.algebraMap_apply K F E]
    have hstep : L' u i (fun j ↦ algebraMap K E (x j))
        = algebraMap F E (L u i fun j ↦ algebraMap K F (x j)) := by
      rw [hL', hcomp]
      exact Module.Dual.compRingHom_comp (L u i) (algebraMap F E) _
    rw [hstep, (hw u hu).2]
  have hEq : ∀ x : ι → K, approxProd Sinf Sfin w' L' x = approxProd Sinf Sfin w L x := by
    intro x
    simp only [approxProd]
    congr 1
    · exact Finset.prod_congr rfl fun v hv ↦ by
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦ by rw [hval v.1 (Or.inl ⟨v, hv, rfl⟩) i x]
    · exact Finset.prod_congr rfl fun v hv ↦
        Finset.prod_congr rfl fun i _ ↦ by rw [hval v.1 (Or.inr ⟨v, hv, rfl⟩) i x]
  obtain ⟨T, hT, hcov⟩ := exists_finset_submodule_of_approxProd_le_of_isGalois (E := E)
    Sinf Sfin w' (fun v hv ↦ (hw v.1 (Or.inl ⟨v, hv, rfl⟩)).1)
    (fun v hv ↦ (hw v.1 (Or.inr ⟨v, hv, rfl⟩)).1) L'
    (fun v hv ↦ Module.Dual.linearIndependent_compRingHom (hLI v hv) _)
    (fun v hv ↦ Module.Dual.linearIndependent_compRingHom (hLF v hv) _) hε
  exact ⟨T, hT, fun x hx hb ↦ hcov x hx (by rw [hEq x]; exact hb)⟩



 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_setOf_approxProd_le_extension_subset [Nontrivial ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwI : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwF : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLI : ∀ v ∈ Sinf, LinearIndependent F (L v.1))
    (hLF : ∀ v ∈ Sfin, LinearIndependent F (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      {x : ι → K | x ≠ 0 ∧ approxProd Sinf Sfin w L x ≤
          mulHeight x ^ (-(Fintype.card ι : ℝ) - ε)} ⊆ ⋃ W ∈ T, (W : Set (ι → K)) := by
  classical
  obtain ⟨T, hT, hx⟩ := exists_finset_submodule_of_approxProd_le_extension Sinf Sfin w hwI hwF
    L hLI hLF hε
  refine ⟨T, hT, fun x hxmem ↦ ?_⟩
  obtain ⟨W, hWT, hxW⟩ := hx x hxmem.1 hxmem.2
  exact Set.mem_biUnion hWT hxW

end Extension

section Examples

 



 
example [Nontrivial ι] (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (hLI : ∀ v ∈ Sinf, LinearIndependent K (L v.1))
    (hLF : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin (fun v ↦ v) L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W :=
  exists_finset_submodule_of_approxProd_le_extension (F := K) Sinf Sfin (fun v ↦ v)
    (fun _ _ ↦ ⟨AbsoluteValue.ext fun _ ↦ rfl⟩) (fun _ _ ↦ ⟨AbsoluteValue.ext fun _ ↦ rfl⟩)
    L hLI hLF hε

end Examples

end NumberField
end
end BaysSec_255

section BaysSec_256




 




































































 

 public section

open Module Finset Height NumberField

namespace Rat

 
set_option maxHeartbeats 800000 in
theorem mulHeight_intCast_le_iSup {ι : Type*} (v : InfinitePlace ℚ) {x : ι → ℤ}
    (hx : (fun i ↦ (x i : ℚ)) ≠ 0) :
    mulHeight (fun i ↦ (x i : ℚ)) ≤ ⨆ i, v ((x i : ℚ)) := by
  have harch : (∏ u : InfinitePlace ℚ, (⨆ i, u ((x i : ℚ))) ^ u.mult) = ⨆ i, v ((x i : ℚ)) := by
    rw [Fintype.prod_unique]
    have hd : (default : InfinitePlace ℚ) = Rat.infinitePlace := Subsingleton.elim _ _
    rw [hd, NumberField.InfinitePlace.IsReal.mult_eq_one Rat.isReal_infinitePlace, pow_one]
    exact congrArg _ (baysFunext fun i ↦ by rw [Subsingleton.elim Rat.infinitePlace v])
  have hfin : (∏ᶠ u : FinitePlace ℚ, ⨆ i, u ((x i : ℚ))) ≤ 1 := by
    by_cases H : Function.HasFiniteMulSupport fun u : FinitePlace ℚ ↦ ⨆ i, u ((x i : ℚ))
    · calc (∏ᶠ u : FinitePlace ℚ, ⨆ i, u ((x i : ℚ))) ≤ ∏ᶠ _ : FinitePlace ℚ, (1 : ℝ) :=
            finprod_le_finprod₀ H
              (fun u ↦ Real.iSup_nonneg fun i ↦ AbsoluteValue.nonneg _ _) (by fun_prop)
              fun u ↦ Real.iSup_le (fun i ↦ u.apply_intCast_le_one (x i)) zero_le_one
        _ = 1 := finprod_one
    · rw [finprod_of_not_hasFiniteMulSupport H]
  rw [NumberField.mulHeight_eq hx, harch]
  calc (⨆ i, v ((x i : ℚ))) * ∏ᶠ u : FinitePlace ℚ, ⨆ i, u ((x i : ℚ))
      ≤ (⨆ i, v ((x i : ℚ))) * 1 :=
        mul_le_mul_of_nonneg_left hfin (Real.iSup_nonneg fun i ↦ AbsoluteValue.nonneg _ _)
    _ = _ := mul_one _

end Rat

namespace Module.Dual

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

 
noncomputable def sumForm (a : ι → F) : Dual F (ι → F) := ∑ k, a k • LinearMap.proj k

omit [DecidableEq ι] in
@[simp] theorem sumForm_apply (a y : ι → F) : sumForm a y = ∑ k, a k * y k := by
  simp [sumForm, LinearMap.sum_apply]

 
noncomputable def projWithSum (a : ι → F) (j : ι) : ι → Dual F (ι → F) :=
  fun i ↦ if i = j then sumForm a else LinearMap.proj i

@[simp] theorem projWithSum_self (a : ι → F) (j : ι) : projWithSum a j j = sumForm a := by
  simp [projWithSum]

set_option maxHeartbeats 800000 in
theorem projWithSum_of_ne {a : ι → F} {j i : ι} (h : i ≠ j) :
    projWithSum a j i = LinearMap.proj i := by
  simp [projWithSum, h]

 
set_option maxHeartbeats 800000 in
theorem linearIndependent_projWithSum {a : ι → F} {j : ι} (hj : a j ≠ 0) :
    LinearIndependent F (projWithSum a j) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hterm : ∀ k i : ι, g i • (projWithSum a j i) (Pi.single k 1)
      = if i = j then g j * a k else if i = k then g i else 0 := by
    intro k i
    by_cases hij : i = j
    · subst hij
      simp [Pi.single_apply, eq_comm]
    · simp [projWithSum_of_ne hij, hij, Pi.single_apply, eq_comm]
  have hev : ∀ k : ι, (∑ i, if i = j then g j * a k else if i = k then g i else 0) = 0 := by
    intro k
    have h : (∑ i, g i • projWithSum a j i) (Pi.single k 1) = 0 := by rw [hg]; simp
    rw [LinearMap.sum_apply] at h
    simp only [LinearMap.smul_apply] at h
    refine Eq.trans ?_ h
    exact Finset.sum_congr rfl fun i _ ↦ (hterm k i).symm
  have hj0 : g j = 0 := by
    have h := hev j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
    rw [ite_eq_left rfl, Finset.sum_eq_zero (fun i hi ↦ by
      rw [ite_eq_right (Finset.mem_erase.mp hi).1, ite_eq_right (Finset.mem_erase.mp hi).1]), add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hj
  intro k
  by_cases hk : k = j
  · rw [hk]; exact hj0
  · have h := hev k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
    rw [ite_eq_left rfl, hj0, zero_mul, zero_add] at h
    rw [Finset.sum_congr rfl (fun i hi ↦ by
      rw [ite_eq_right (Finset.mem_erase.mp hi).1]), Finset.sum_ite_eq' (Finset.univ.erase j) k g,
      ite_eq_left (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)] at h
    exact h

end Module.Dual

namespace Rat

variable {F : Type*} [Field F] [NumberField F] {ι : Type*} [Fintype ι] [DecidableEq ι]



 
set_option maxHeartbeats 800000 in
theorem approxProd_projWithSum_le (W : AbsoluteValue F ℝ) (hW : W.LiesOver Rat.infinitePlace.1)
    (a : ι → F) (j : ι) {x : ι → ℤ} (hx : (fun i ↦ (x i : ℚ)) ≠ 0) :
    approxProd {Rat.infinitePlace} (∅ : Finset (FinitePlace ℚ)) (fun _ ↦ W)
        (fun _ ↦ Module.Dual.projWithSum a j) (fun i ↦ (x i : ℚ))
      ≤ W (∑ k, a k * algebraMap ℚ F (x k)) / ⨆ i, Rat.infinitePlace ((x i : ℚ)) := by
  set M : ℝ := ⨆ i, Rat.infinitePlace ((x i : ℚ)) with hM
  have hMnn : 0 ≤ M := Real.iSup_nonneg fun i ↦ AbsoluteValue.nonneg _ _
  have hMpos : 0 < M := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (AbsoluteValue.pos _ hi₀) (Finite.le_ciSup_of_le i₀ le_rfl)
  have hval : ∀ i : ι, W (algebraMap ℚ F ((x i : ℚ))) = Rat.infinitePlace ((x i : ℚ)) := by
    intro i
    have : W.LiesOver Rat.infinitePlace.1 := hW
    rw [AbsoluteValue.apply_algebraMap_of_liesOver (v := Rat.infinitePlace.1) W ((x i : ℚ))]
    rfl
  have hne : Nonempty ι := ⟨(Function.ne_iff.mp hx).choose⟩
  rw [approxProd, Finset.prod_singleton, Finset.prod_empty, mul_one,
    NumberField.InfinitePlace.IsReal.mult_eq_one Rat.isReal_infinitePlace, pow_one]
  have hdiv : (∏ i, W ((Module.Dual.projWithSum a j i) fun k ↦ algebraMap ℚ F ((x k : ℚ))) /
        ⨆ k, Rat.infinitePlace ((x k : ℚ)))
      = (∏ i, W ((Module.Dual.projWithSum a j i) fun k ↦ algebraMap ℚ F ((x k : ℚ))))
          / M ^ Fintype.card ι := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  rw [hdiv]
  have hsplit : (∏ i, W ((Module.Dual.projWithSum a j i) fun k ↦ algebraMap ℚ F ((x k : ℚ))))
      = W (∑ k, a k * algebraMap ℚ F ((x k : ℚ)))
        * ∏ i ∈ Finset.univ.erase j, W (algebraMap ℚ F ((x i : ℚ))) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Module.Dual.projWithSum_self,
      Module.Dual.sumForm_apply]
    refine congrArg _ (Finset.prod_congr rfl fun i hi ↦ ?_)
    rw [Module.Dual.projWithSum_of_ne (Finset.mem_erase.mp hi).1]
    rfl
  rw [hsplit]
  have hprodle : (∏ i ∈ Finset.univ.erase j, W (algebraMap ℚ F ((x i : ℚ))))
      ≤ M ^ (Fintype.card ι - 1) := by
    calc (∏ i ∈ Finset.univ.erase j, W (algebraMap ℚ F ((x i : ℚ))))
        ≤ ∏ _i ∈ Finset.univ.erase j, M := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ W.nonneg _) fun i _ ↦ ?_
          rw [hval i]
          exact Finite.le_ciSup_of_le i le_rfl
      _ = M ^ (Fintype.card ι - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hpow : M ^ Fintype.card ι = M ^ (Fintype.card ι - 1) * M := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hpow]
  calc (W (∑ k, a k * algebraMap ℚ F ((x k : ℚ)))
        * ∏ i ∈ Finset.univ.erase j, W (algebraMap ℚ F ((x i : ℚ))))
          / (M ^ (Fintype.card ι - 1) * M)
      ≤ (W (∑ k, a k * algebraMap ℚ F ((x k : ℚ))) * M ^ (Fintype.card ι - 1))
          / (M ^ (Fintype.card ι - 1) * M) := by gcongr
    _ = W (∑ k, a k * algebraMap ℚ F ((x k : ℚ))) / M := by
        rw [mul_comm (M ^ (Fintype.card ι - 1)) M,
          mul_div_mul_right _ _ (by positivity : M ^ (Fintype.card ι - 1) ≠ 0)]

omit [DecidableEq ι] in



 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_of_sumForm_le [Nontrivial ι]
    (W : AbsoluteValue F ℝ) (hW : W.LiesOver Rat.infinitePlace.1)
    (a : ι → F) {j : ι} (hj : a j ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℚ (ι → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x : ι → ℤ, (fun i ↦ (x i : ℚ)) ≠ 0 →
        W (∑ k, a k * algebraMap ℚ F (x k))
            ≤ mulHeight (fun i ↦ (x i : ℚ)) ^ (-(Fintype.card ι - 1 : ℝ) - ε) →
        ∃ V ∈ T, (fun i ↦ (x i : ℚ)) ∈ V := by
  classical
  obtain ⟨T, hTproper, hTmem⟩ := NumberField.exists_finset_submodule_of_approxProd_le_extension
    (K := ℚ) (F := F) {Rat.infinitePlace} ∅ (fun _ ↦ W)
    (fun v hv ↦ by rw [Finset.mem_singleton.mp hv]; exact hW)
    (fun v hv ↦ absurd hv (Finset.notMem_empty v))
    (fun _ ↦ Module.Dual.projWithSum a j)
    (fun _ _ ↦ Module.Dual.linearIndependent_projWithSum hj)
    (fun _ _ ↦ Module.Dual.linearIndependent_projWithSum hj) hε
  refine ⟨T, hTproper, fun x hx hle ↦ hTmem _ hx ?_⟩
  set H : ℝ := mulHeight (fun i ↦ (x i : ℚ)) with hH
  set M : ℝ := ⨆ i, Rat.infinitePlace ((x i : ℚ)) with hM
  have hHpos : 0 < H := mulHeight_pos _
  have hMnn : 0 ≤ M := Real.iSup_nonneg fun i ↦ AbsoluteValue.nonneg _ _
  have hHM : H ≤ M := mulHeight_intCast_le_iSup Rat.infinitePlace hx
  have hexp : (-(Fintype.card ι - 1 : ℝ) - ε) = (-(Fintype.card ι : ℝ) - ε) + 1 := by ring
  rw [hexp, Real.rpow_add hHpos, Real.rpow_one] at hle
  calc approxProd {Rat.infinitePlace} (∅ : Finset (FinitePlace ℚ)) (fun _ ↦ W)
        (fun _ ↦ Module.Dual.projWithSum a j) (fun i ↦ (x i : ℚ))
      ≤ W (∑ k, a k * algebraMap ℚ F (x k)) / M := approxProd_projWithSum_le W hW a j hx
    _ ≤ (H ^ (-(Fintype.card ι : ℝ) - ε) * H) / M := by gcongr
    _ ≤ (H ^ (-(Fintype.card ι : ℝ) - ε) * H) / H := by gcongr
    _ = H ^ (-(Fintype.card ι : ℝ) - ε) := mul_div_cancel_right₀ _ hHpos.ne'

end Rat

namespace Complex

 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_of_norm_sum_le {ι : Type*} [Fintype ι]
    [Nontrivial ι] {α : ι → ℂ} (hα : ∀ i, IsAlgebraic ℚ (α i)) {j : ι} (hj : α j ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℚ (ι → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x : ι → ℤ, (fun i ↦ (x i : ℚ)) ≠ 0 →
        ‖∑ k, α k * (x k : ℂ)‖
            ≤ mulHeight (fun i ↦ (x i : ℚ)) ^ (-(Fintype.card ι - 1 : ℝ) - ε) →
        ∃ V ∈ T, (fun i ↦ (x i : ℚ)) ∈ V := by
  classical
  have hfin : Finite (Set.range α) := (Set.finite_range α).to_subtype
  set F := IntermediateField.adjoin ℚ (Set.range α) with hFdef
  have hFD : FiniteDimensional ℚ F :=
    IntermediateField.finiteDimensional_adjoin
      (fun z hz ↦ by obtain ⟨i, rfl⟩ := hz; exact (hα i).isIntegral)
  have : NumberField F := {}
  have hmem : ∀ i, α i ∈ F := fun i ↦
    IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)
  set a : ι → F := fun i ↦ ⟨α i, hmem i⟩ with ha
  set W : AbsoluteValue F ℝ :=
    (NormedField.toAbsoluteValue ℂ).comp (algebraMap F ℂ).injective with hWdef
  have hWapply : ∀ z : F, W z = ‖(algebraMap F ℂ) z‖ := fun z ↦ rfl
  have hW : W.LiesOver Rat.infinitePlace.1 := by
    refine ⟨AbsoluteValue.ext fun q ↦ ?_⟩
    rw [AbsoluteValue.under_def, AbsoluteValue.comp_apply, hWapply,
      ← IsScalarTower.algebraMap_apply ℚ F ℂ, ← NumberField.InfinitePlace.coe_apply,
      Rat.infinitePlace_apply]
    simp
  obtain ⟨T, hT, hmemT⟩ := Rat.exists_finset_submodule_of_sumForm_le W hW a (j := j)
    (by simpa [ha, Subtype.ext_iff] using hj) hε
  refine ⟨T, hT, fun x hx hle ↦ hmemT x hx ?_⟩
  have hvalue : W (∑ k, a k * algebraMap ℚ F (x k)) = ‖∑ k, α k * (x k : ℂ)‖ := by
    rw [hWapply, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [map_mul, ← IsScalarTower.algebraMap_apply ℚ F ℂ]
    simp [ha]
  rw [hvalue]
  exact hle

end Complex
end
end BaysSec_256
