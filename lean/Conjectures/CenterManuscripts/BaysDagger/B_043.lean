import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_042
import Conjectures.CenterManuscripts.BaysDagger.B_041
import Conjectures.CenterManuscripts.BaysDagger.B_042
import Conjectures.CenterManuscripts.BaysDagger.B_041
import Conjectures.CenterManuscripts.BaysDagger.B_042
import Conjectures.CenterManuscripts.BaysDagger.B_001
import Conjectures.CenterManuscripts.BaysDagger.B_042
import Conjectures.CenterManuscripts.BaysDagger.B_042
import Conjectures.CenterManuscripts.BaysDagger.B_001
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_033
import Conjectures.CenterManuscripts.BaysDagger.B_037

section BaysSec_271

namespace Q475
open NumberField IsDedekindDomain Height Module Polynomial
variable {K : Type} [Field K] [NumberField K] {I : Type} [Fintype I]

set_option maxHeartbeats 800000 in
theorem support_places {r : ℕ} (α : Fin r → Kˣ) (p : I → K[X]) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ t, α t ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) ∧
      ∀ i (d : ℤ), (p i).eval (d : K) ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K := by
  classical
  choose T hT using fun i ↦ exists_finset_mem_unit (α i)
  obtain ⟨S,hs,hc⟩ := exists_finset_forall_mem_integer (Finset.univ.biUnion T)
    (fun c : Σ i, Fin ((p i).natDegree + 1) ↦ (p c.1).coeff c.2)
  refine ⟨S,fun t => mem_unit_of_subset ?_ (hT t),?_⟩
  · exact fun x hx => hs (Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,hx⟩)
  intro i d
  rw [eval_eq_sum_range]
  exact sum_mem fun n hn => mul_mem (hc ⟨i,⟨n,Finset.mem_range.mp hn⟩⟩) (pow_mem (intCast_mem _ d) n)

set_option maxHeartbeats 800000 in
theorem support_growth (f : I → K[X]) :
    ∃ C ≥ (1 : ℝ), ∃ N : ℕ, ∀ i (t : ℤ),
      mulHeight₁ ((f i).eval (t : K)) ≤ C * (2 + ‖t‖) ^ N := by
  choose C hC h using fun i ↦ (f i).exists_pos_forall_mulHeight₁_eval_le (K := K)
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ ↦ (hC i).le
  refine ⟨1 + ∑ i, C i, by linarith, finrank ℚ K * ∑ i, (f i).natDegree, fun i t ↦ ?_⟩
  have hr : 1 ≤ 2 + ‖t‖ := by linarith [norm_nonneg t]
  have ht : max |(t : ℝ)| 1 ≤ 2 + ‖t‖ := max_le (by rw [Int.norm_eq_abs]; linarith) hr
  refine (h i (t : K)).trans ?_
  rw [mulHeight₁_intCast, ← pow_mul]
  refine mul_le_mul ?_ ((pow_le_pow_left₀ (by positivity) ht _).trans
    (pow_le_pow_right₀ hr (Nat.mul_le_mul_left _
      (Finset.single_le_sum (f := fun i ↦ (f i).natDegree) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i))))) (by positivity) (by linarith)
  have := Finset.single_le_sum (f := C) (fun i _ ↦ (hC i).le) (Finset.mem_univ i)
  linarith

set_option maxHeartbeats 800000 in
theorem support_log_bound {B C : ℝ} (hB : 1 ≤ B) (hC : 1 ≤ C) (N m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 2 ≤ t →
      Real.log (B * (C * t ^ N) ^ m) + 2 ≤ D * Real.log t := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hb := Real.log_nonneg hB
  have hc := Real.log_nonneg hC
  refine ⟨(Real.log B + m * Real.log C + 2) / Real.log 2 + m * N,by positivity,?_⟩
  intro t ht
  have hp : 0 < t := by linarith
  have hb' : 0 < B := by linarith
  have hc' : 0 < C := by linarith
  rw [Real.log_mul hb'.ne' (by positivity),Real.log_pow,Real.log_mul hc'.ne' (by positivity),Real.log_pow]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num : (0:ℝ)<2) ht)
    (by positivity : 0 ≤ (Real.log B + m * Real.log C + 2) / Real.log 2)
  rw [div_mul_cancel₀ _ h2.ne'] at h
  linarith
end Q475
end BaysSec_271

section BaysSec_272




 
























































 

 public section

open IsDedekindDomain Height Module

namespace NumberField

universe u

variable {K : Type*} [Field K] [NumberField K]








 
def EvertseBound (S : Finset (HeightOneSpectrum (𝓞 K))) (ι : Type*) [Fintype ι] : Prop :=
  ∀ (T : Set (AbsoluteValue K ℝ)) (ε : ℝ), 0 < ε → ∃ C > 0, ∀ x : ι → K,
    (∀ i, IsIntegral ℤ (x i)) → (∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, x i ≠ 0) →
      C * (placeProd S T (fun v ↦ ⨆ i, v (x i)) * (⨆ i, house (x i)) ^ (-ε)) ≤
        (∏ i, placeProd S Set.univ (fun v ↦ v (x i))) * placeProd S T (fun v ↦ v (∑ i, x i))

variable (S : Finset (HeightOneSpectrum (𝓞 K)))


 
set_option maxHeartbeats 800000 in
theorem evertseBound_of_subsingleton (ι : Type*) [Fintype ι] [Subsingleton ι] :
    EvertseBound S ι := by
  intro T ε hε
  refine ⟨1, one_pos, fun x hint hnv ↦ ?_⟩
  have hR : 0 ≤ (∏ i, placeProd S Set.univ (fun v ↦ v (x i))) *
      placeProd S T (fun v ↦ v (∑ i, x i)) :=
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ placeProd_nonneg S _ fun v _ ↦ apply_nonneg _ _)
      (placeProd_nonneg S _ fun v _ ↦ apply_nonneg _ _)
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [Real.iSup_of_isEmpty, Real.zero_rpow (neg_ne_zero.mpr hε.ne'), mul_zero, mul_zero]
    exact hR
  · have : Unique ι := uniqueOfSubsingleton i₀
    have hx0 : x i₀ ≠ 0 := by simpa using hnv {i₀} (by simp)
    simp only [ciSup_unique, Fintype.prod_unique, Fintype.sum_unique, one_mul,
      Subsingleton.elim default i₀]
    have hh : 1 ≤ house (x i₀) := one_le_house_of_isIntegral (hint i₀) hx0
    have hP : 0 ≤ placeProd S T (fun v ↦ v (x i₀)) :=
      placeProd_nonneg S _ fun v _ ↦ apply_nonneg _ _
    calc placeProd S T (fun v ↦ v (x i₀)) * house (x i₀) ^ (-ε)
        ≤ 1 * placeProd S T (fun v ↦ v (x i₀)) := by
          rw [one_mul]
          exact mul_le_of_le_one_right hP (Real.rpow_le_one_of_one_le_of_nonpos hh (by linarith))
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_placeProd_univ S (hint i₀) hx0) hP





 
set_option maxHeartbeats 800000 in
theorem exists_pos_of_shorter_sum {ι : Type u} [Fintype ι] [DecidableEq ι]
    (IH : ∀ (κ : Type u) [Fintype κ], Fintype.card κ < Fintype.card ι → EvertseBound S κ)
    (T Q : Set (AbsoluteValue K ℝ)) (β : ι → K) {J : Finset ι} (hJ : J.Nonempty)
    (hJu : J ≠ Finset.univ) (hβ : ∀ i ∈ J, β i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ x : ι → K, (∀ i, IsIntegral ℤ (x i)) →
      (∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, x i ≠ 0) →
      ∑ i, x i = ∑ i ∈ J, β i * x i → (∀ I ⊆ J, I.Nonempty → ∑ i ∈ I, β i * x i ≠ 0) →
      (∀ v ∈ T ∩ Q, ⨆ i : J, v (x i) = ⨆ i, v (x i)) →
      (∀ v ∈ T \ Q, ⨆ i : ↥Jᶜ, v (x i) = ⨆ i, v (x i)) →
      C * (placeProd S T (fun v ↦ ⨆ i, v (x i)) * (⨆ i, house (x i)) ^ (-ε)) ≤
        (∏ i, placeProd S Set.univ (fun v ↦ v (x i))) * placeProd S T (fun v ↦ v (∑ i, x i)) := by
  classical
  
  obtain ⟨D, hD, hDint⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image β)
  set δ : K := (D : K) with hδ
  have hδ0 : δ ≠ 0 := by simpa [hδ] using hD
  have hγint : ∀ i, IsIntegral ℤ (δ * β i) := fun i ↦ by
    simpa [zsmul_eq_mul, hδ] using hDint (β i) (by simp)
  have hγ0 : ∀ i ∈ J, δ * β i ≠ 0 := fun i hi ↦ mul_ne_zero hδ0 (hβ i hi)
  have hδint : IsIntegral ℤ δ := by rw [hδ]; exact isIntegral_algebraMap
  
  have hJne : Nonempty J := hJ.to_subtype
  have hJc : Jᶜ.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]
  have hJcne : Nonempty ↥Jᶜ := hJc.to_subtype
  have hcardJ : Fintype.card J < Fintype.card ι := by
    rw [Fintype.card_coe]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hJu)
  have hcardJc : Fintype.card ↥Jᶜ < Fintype.card ι := by
    rw [Fintype.card_coe]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (Finset.compl_ne_univ_iff_nonempty
      J |>.mpr hJ))
  obtain ⟨C₁, hC₁, h₁⟩ := IH J hcardJ T (ε / 2) (by positivity)
  obtain ⟨C₂, hC₂, h₂⟩ := IH ↥Jᶜ hcardJc (T \ Q) (ε / 2) (by positivity)
  
  set m : AbsoluteValue K ℝ → ℝ := fun v ↦ ⨅ i : J, v (δ * β i) with hm
  have hmpos : ∀ v, 0 < m v := fun v ↦ by
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i : J ↦ v (δ * β i))
    change 0 < ⨅ i : J, v (δ * β i)
    rw [← hi]
    exact AbsoluteValue.pos v (hγ0 i i.2)
  set Pm := placeProd S T m with hPm
  have hPm0 : 0 < Pm := placeProd_pos S T fun v _ ↦ hmpos v
  set A := ∏ i : J, placeProd S Set.univ (fun v ↦ v (δ * β i)) with hA
  have hA0 : 0 < A := Finset.prod_pos fun i _ ↦ placeProd_pos S _ fun v _ ↦
    AbsoluteValue.pos v (hγ0 i i.2)
  set Pδ := placeProd S T (fun v ↦ v δ) with hPδ
  have hPδ0 : 0 < Pδ := placeProd_pos S T fun v _ ↦ AbsoluteValue.pos v hδ0
  set B := ⨆ i : J, house (δ * β i) with hB
  have hB1 : 1 ≤ B := by
    obtain ⟨i⟩ := hJne
    exact one_le_iSup_house (x := fun i : J ↦ δ * β i) (i := i) (hγint i) (hγ0 i i.2)
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  set k : AbsoluteValue K ℝ → ℝ := fun v ↦ ∑ i ∈ J, v (β i - 1) with hk
  set K' := max 1 (placeProd S (T \ Q) k) with hK'
  have hK'0 : 0 < K' := zero_lt_one.trans_le (le_max_left _ _)
  set a := C₁ * Pm * B ^ (-(ε / 2)) with ha
  have ha0 : 0 < a := by positivity
  set b := A * Pδ with hb
  have hb0 : 0 < b := mul_pos hA0 hPδ0
  refine ⟨a / b * C₂ / K', by positivity, fun x hint hnv hsum hnvJ hmaxJ hmaxJc ↦ ?_⟩
  
  have hx0 : ∀ i, x i ≠ 0 := fun i ↦ by simpa using hnv {i} (by simp)
  set M : AbsoluteValue K ℝ → ℝ := fun v ↦ ⨆ i, v (x i) with hM
  have hM0 : ∀ v, 0 < M v := fun v ↦ by
    obtain ⟨i⟩ := hJne
    exact (AbsoluteValue.pos v (hx0 i)).trans_le
      (le_ciSup (f := fun j ↦ v (x j)) (Finite.bddAbove_range _) i)
  set MJ : AbsoluteValue K ℝ → ℝ := fun v ↦ ⨆ i : J, v (x i) with hMJ
  have hMJ0 : ∀ v, 0 ≤ MJ v := fun v ↦ Real.iSup_nonneg fun i ↦ apply_nonneg _ _
  set h := ⨆ i, house (x i) with hh
  have hh1 : 1 ≤ h := by
    obtain ⟨i⟩ := hJne
    exact one_le_iSup_house (hint i) (hx0 i)
  have hh0 : 0 < h := zero_lt_one.trans_le hh1
  set h' := h ^ (-(ε / 2)) with hh'
  have hh'0 : 0 < h' := Real.rpow_pos_of_pos hh0 _
  set U := ∏ i, placeProd S Set.univ (fun v ↦ v (x i)) with hU
  set UJ := ∏ i : J, placeProd S Set.univ (fun v ↦ v (x i)) with hUJ
  set UJc := ∏ i : ↥Jᶜ, placeProd S Set.univ (fun v ↦ v (x i)) with hUJc
  have hUJc0 : 0 ≤ UJc :=
    Finset.prod_nonneg fun i _ ↦ placeProd_nonneg S _ fun v _ ↦ apply_nonneg _ _
  have hUsplit : UJ * UJc = U := by
    rw [hUJ, hUJc, hU, Finset.prod_coe_sort J (fun i ↦ placeProd S Set.univ (fun v ↦ v (x i))),
      Finset.prod_coe_sort Jᶜ (fun i ↦ placeProd S Set.univ (fun v ↦ v (x i))),
      Finset.prod_mul_prod_compl]
  set Psum := placeProd S T (fun v ↦ v (∑ i, x i)) with hPsum
  
  set z : J → K := fun i ↦ δ * β i * x i with hz
  have hzint : ∀ i, IsIntegral ℤ (z i) := fun i ↦ (hγint i).mul (hint i)
  have hzsub : ∀ I : Finset J, ∑ i ∈ I, z i = δ * ∑ i ∈ I.map (Function.Embedding.subtype _),
      β i * x i := fun I ↦ by
    rw [Finset.sum_map, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [hz, mul_assoc]
  have hmapJ : ∀ I : Finset J, I.map (Function.Embedding.subtype _) ⊆ J := fun I i hi ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
    exact j.2
  have hznv : ∀ I : Finset J, I.Nonempty → ∑ i ∈ I, z i ≠ 0 := fun I hI ↦ by
    rw [hzsub]
    exact mul_ne_zero hδ0 (hnvJ _ (hmapJ I) (hI.map))
  have H₁ := h₁ z hzint hznv
  have hzsum : ∑ i, z i = δ * ∑ i, x i := by
    rw [hzsub Finset.univ, hsum]
    congr 1
    exact Finset.sum_bij (fun i _ ↦ i) (fun i hi ↦ hmapJ Finset.univ hi)
      (fun _ _ _ _ h ↦ h) (fun i hi ↦ ⟨i, by simpa using hi, rfl⟩) fun _ _ ↦ rfl
  have hRHS₁ : (∏ i, placeProd S Set.univ (fun v ↦ v (z i))) *
      placeProd S T (fun v ↦ v (∑ i, z i)) = A * UJ * (Pδ * Psum) := by
    rw [hzsum]
    simp only [hz, map_mul, placeProd_mul, Finset.prod_mul_distrib, hA, hUJ, hPδ, hPsum]
  have hLM : Pm * placeProd S T MJ ≤ placeProd S T (fun v ↦ ⨆ i, v (z i)) := by
    rw [hPm, ← placeProd_mul]
    refine placeProd_le_placeProd S T (fun v _ ↦ mul_nonneg (hmpos v).le (hMJ0 v)) fun v _ ↦ ?_
    rw [hMJ, Real.mul_iSup_of_nonneg (hmpos v).le]
    refine ciSup_mono (Finite.bddAbove_range _) fun i ↦ ?_
    rw [hz, map_mul]
    exact mul_le_mul_of_nonneg_right
      (ciInf_le (f := fun i : J ↦ v (δ * β i)) (Finite.bddBelow_range _) i) (apply_nonneg _ _)
  have hzh : (⨆ i, house (z i)) ≤ B * h := ciSup_le fun i ↦
    (house_mul_le _ _).trans (mul_le_mul (le_ciSup (f := fun i : J ↦ house (δ * β i))
      (Finite.bddAbove_range _) i) (house_le_iSup_house x i.1) (house_nonneg _) hB0.le)
  have hzh0 : 0 < ⨆ i, house (z i) := by
    obtain ⟨i⟩ := hJne
    exact zero_lt_one.trans_le (one_le_iSup_house (hzint i) (mul_ne_zero (hγ0 i i.2) (hx0 i)))
  have hzrpow : B ^ (-(ε / 2)) * h' ≤ (⨆ i, house (z i)) ^ (-(ε / 2)) := by
    rw [hh', ← Real.mul_rpow hB0.le hh0.le]
    exact Real.rpow_le_rpow_of_nonpos hzh0 hzh (by linarith)
  have E₁ : a * UJc * placeProd S T MJ * h' ≤ b * (U * Psum) := by
    have H : C₁ * (Pm * placeProd S T MJ) * (B ^ (-(ε / 2)) * h') ≤ A * UJ * (Pδ * Psum) := by
      rw [← hRHS₁]
      calc C₁ * (Pm * placeProd S T MJ) * (B ^ (-(ε / 2)) * h')
          ≤ C₁ * placeProd S T (fun v ↦ ⨆ i, v (z i)) * (⨆ i, house (z i)) ^ (-(ε / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hLM hC₁.le) hzrpow
              (mul_pos (Real.rpow_pos_of_pos hB0 _) hh'0).le
              (mul_nonneg hC₁.le (placeProd_nonneg S _ fun v _ ↦
                Real.iSup_nonneg fun i ↦ apply_nonneg _ _))
        _ ≤ _ := by rw [mul_assoc]; exact H₁
    calc a * UJc * placeProd S T MJ * h'
        = UJc * (C₁ * (Pm * placeProd S T MJ) * (B ^ (-(ε / 2)) * h')) := by rw [ha]; ring
      _ ≤ UJc * (A * UJ * (Pδ * Psum)) := mul_le_mul_of_nonneg_left H hUJc0
      _ = b * (U * Psum) := by rw [hb, ← hUsplit]; ring
  
  have hsplitJ : placeProd S T MJ =
      placeProd S (T ∩ Q) M * placeProd S (T \ Q) MJ := by
    rw [← placeProd_inter_mul_diff S T Q MJ, placeProd_congr S (T ∩ Q) hmaxJ]
  
  set xc : ↥Jᶜ → K := fun i ↦ x i with hxc
  have hxcnv : ∀ I : Finset ↥Jᶜ, I.Nonempty → ∑ i ∈ I, xc i ≠ 0 := fun I hI ↦ by
    rw [show ∑ i ∈ I, xc i = ∑ i ∈ I.map (Function.Embedding.subtype _), x i by
      rw [Finset.sum_map]; rfl]
    exact hnv _ hI.map
  have H₂ := h₂ xc (fun i ↦ hint i) hxcnv
  have hcsum : ∑ i, xc i = ∑ i ∈ J, (β i - 1) * x i := by
    rw [hxc, Finset.sum_coe_sort Jᶜ (fun i ↦ x i)]
    have h := Finset.sum_compl_add_sum J x
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
    rw [← hsum]
    linear_combination h
  have hcle : placeProd S (T \ Q) (fun v ↦ v (∑ i, xc i)) ≤
      K' * placeProd S (T \ Q) MJ := by
    calc placeProd S (T \ Q) (fun v ↦ v (∑ i, xc i))
        ≤ placeProd S (T \ Q) (fun v ↦ k v * MJ v) := by
          refine placeProd_le_placeProd S _ (fun v _ ↦ apply_nonneg _ _) fun v _ ↦ ?_
          rw [hcsum, hk, Finset.sum_mul]
          refine (AbsoluteValue.sum_le _ _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
          rw [map_mul]
          exact mul_le_mul_of_nonneg_left
            (le_ciSup (f := fun i : J ↦ v (x i)) (Finite.bddAbove_range _) ⟨i, hi⟩)
            (apply_nonneg _ _)
      _ = placeProd S (T \ Q) k * placeProd S (T \ Q) MJ := placeProd_mul S _ _ _
      _ ≤ K' * placeProd S (T \ Q) MJ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (placeProd_nonneg S _ fun v _ ↦ hMJ0 v)
  have hch : (⨆ i, house (xc i)) ≤ h := ciSup_le fun i ↦ house_le_iSup_house x i.1
  have hch0 : 0 < ⨆ i, house (xc i) := by
    obtain ⟨i⟩ := hJcne
    exact zero_lt_one.trans_le (one_le_iSup_house (x := xc) (i := i) (hint i) (hx0 i))
  have E₂ : C₂ * placeProd S (T \ Q) M * h' ≤ K' * (UJc * placeProd S (T \ Q) MJ) := by
    have hMc : placeProd S (T \ Q) (fun v ↦ ⨆ i, v (xc i)) = placeProd S (T \ Q) M :=
      placeProd_congr S _ hmaxJc
    rw [hMc] at H₂
    calc C₂ * placeProd S (T \ Q) M * h'
        ≤ C₂ * placeProd S (T \ Q) M * (⨆ i, house (xc i)) ^ (-(ε / 2)) := by
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hch0 hch (by linarith))
            (mul_nonneg hC₂.le (placeProd_nonneg S _ fun v _ ↦ (hM0 v).le))
      _ ≤ UJc * placeProd S (T \ Q) (fun v ↦ v (∑ i, xc i)) := by
          rw [← mul_assoc] at H₂; exact H₂
      _ ≤ UJc * (K' * placeProd S (T \ Q) MJ) := mul_le_mul_of_nonneg_left hcle hUJc0
      _ = K' * (UJc * placeProd S (T \ Q) MJ) := by ring
  
  have hP1 : 0 ≤ placeProd S (T ∩ Q) M := placeProd_nonneg S _ fun v _ ↦ (hM0 v).le
  have hsplitM : placeProd S T M = placeProd S (T ∩ Q) M * placeProd S (T \ Q) M :=
    (placeProd_inter_mul_diff S T Q M).symm
  have hhε : h ^ (-ε) = h' * h' := by
    rw [hh', ← Real.rpow_add hh0]
    congr 1
    ring
  have E₂' : C₂ * placeProd S (T \ Q) M * h' / K' ≤ UJc * placeProd S (T \ Q) MJ := by
    rw [div_le_iff₀ hK'0]
    linarith
  calc a / b * C₂ / K' * (placeProd S T M * h ^ (-ε))
      = a / b * placeProd S (T ∩ Q) M * h' * (C₂ * placeProd S (T \ Q) M * h' / K') := by
        rw [hsplitM, hhε]
        ring
    _ ≤ a / b * placeProd S (T ∩ Q) M * h' * (UJc * placeProd S (T \ Q) MJ) :=
        mul_le_mul_of_nonneg_left E₂' (mul_nonneg (mul_nonneg (by positivity) hP1) hh'0.le)
    _ = a * UJc * placeProd S T MJ * h' / b := by
        rw [hsplitJ]
        ring
    _ ≤ b * (U * Psum) / b := div_le_div_of_nonneg_right E₁ hb0.le
    _ = U * Psum := by field_simp





 
set_option maxHeartbeats 800000 in
theorem evertseBound_of_forall_lt {ι : Type u} [Fintype ι] [Nontrivial ι]
    (IH : ∀ (κ : Type u) [Fintype κ], Fintype.card κ < Fintype.card ι → EvertseBound S κ) :
    EvertseBound S ι := by
  classical
  intro T ε hε
  set T' := T ∩ relevantPlaces S with hT'
  have hT'fin : T'.Finite := (finite_relevantPlaces S).subset Set.inter_subset_right
  
  set Rs : Set (AbsoluteValue K ℝ → Option ι) := {r | ∀ v, (r v).isSome ↔ v ∈ T'} with hRs
  have hRsfin : Rs.Finite := by
    have : Finite T' := hT'fin.to_subtype
    refine (Set.finite_range fun g : T' → ι ↦
      fun v ↦ if h : v ∈ T' then some (g ⟨v, h⟩) else none).subset fun r hr ↦ ?_
    refine ⟨fun v ↦ (r v.1).get ((hr v.1).mpr v.2), funext fun v ↦ ?_⟩
    by_cases h : v ∈ T'
    · simp [h]
    · simp only [h, dite_false]
      exact (Option.not_isSome_iff_eq_none.mp fun h' ↦ h ((hr v).mp h')).symm
  have hf : ∀ x : ι → K, 0 ≤ placeProd S T' (fun v ↦ ⨆ i, v (x i)) * (⨆ i, house (x i)) ^ (-ε) :=
    fun x ↦ mul_nonneg (placeProd_nonneg S _ fun v _ ↦ Real.iSup_nonneg fun i ↦ apply_nonneg _ _)
      (Real.rpow_nonneg (Real.iSup_nonneg fun i ↦ house_nonneg _) _)
  
  have key : ∀ r ∈ Rs, ∃ C > 0, ∀ x : ι → K,
      ((∀ i, IsIntegral ℤ (x i)) ∧ (∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, x i ≠ 0) ∧
        ∀ v i, r v = some i → v (x i) = ⨆ j, v (x j)) →
      C * (placeProd S T' (fun v ↦ ⨆ i, v (x i)) * (⨆ i, house (x i)) ^ (-ε)) ≤
        (∏ i, placeProd S Set.univ (fun v ↦ v (x i))) *
          placeProd S T' (fun v ↦ v (∑ i, x i)) := by
    intro r hr
    have hTr : {w | (r w).isSome} = T' := Set.ext fun v ↦ hr v
    obtain ⟨Ws, hWs, hcov⟩ := exists_finset_submodule_of_prod_placeProd_le S r hε
    rw [hTr] at hcov
    
    have hrel : ∀ W ∈ Ws, ∃ β : ι → K, ∃ j, β j = 0 ∧ ∀ y ∈ W, ∑ i, y i = ∑ i, β i * y i := by
      intro W hW
      obtain ⟨f, hf0, hWf⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (hWs W hW))
      set c : ι → K := fun i ↦ f fun j ↦ if i = j then 1 else 0 with hc
      obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
        by_contra! h
        exact hf0 (LinearMap.ext fun y ↦ by
          rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
          exact Finset.sum_eq_zero fun i _ ↦ by
            rw [smul_eq_mul, show (f fun j ↦ if i = j then 1 else 0) = 0 from h i, mul_zero])
      refine ⟨fun i ↦ 1 - c i / c j, j, by simp [hj], fun y hy ↦ ?_⟩
      have h0 : ∑ i, y i * c i = 0 := by
        have h := LinearMap.mem_ker.mp (hWf hy)
        rw [LinearMap.pi_apply_eq_sum_univ] at h
        simpa [smul_eq_mul, hc] using h
      calc ∑ i, y i = ∑ i, y i - (∑ i, y i * c i) / c j := by rw [h0, zero_div, sub_zero]
        _ = ∑ i, (1 - c i / c j) * y i := by
            rw [Finset.sum_div, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by field_simp
    choose! β j hβj hβW using hrel
    
    set Q : Finset ι → Set (AbsoluteValue K ℝ) := fun J ↦ {v | ∃ i ∈ J, r v = some i} with hQ
    have hA : ∀ p : Submodule K (ι → K) × Finset ι,
        p ∈ ((Ws ×ˢ Finset.univ : Finset (Submodule K (ι → K) × Finset ι)) : Set _) →
        ∃ C > 0, ∀ x : ι → K,
          ((∀ i, IsIntegral ℤ (x i)) ∧ (∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, x i ≠ 0) ∧
            ∑ i, x i = ∑ i ∈ p.2, β p.1 i * x i ∧
            (∀ I ⊆ p.2, I.Nonempty → ∑ i ∈ I, β p.1 i * x i ≠ 0) ∧
            (∀ v ∈ T' ∩ Q p.2, ⨆ i : p.2, v (x i) = ⨆ i, v (x i)) ∧
            (∀ v ∈ T' \ Q p.2, ⨆ i : ↥p.2ᶜ, v (x i) = ⨆ i, v (x i)) ∧
            (p.2.Nonempty ∧ p.2 ≠ Finset.univ ∧ ∀ i ∈ p.2, β p.1 i ≠ 0)) →
          C * (placeProd S T' (fun v ↦ ⨆ i, v (x i)) * (⨆ i, house (x i)) ^ (-ε)) ≤
            (∏ i, placeProd S Set.univ (fun v ↦ v (x i))) *
              placeProd S T' (fun v ↦ v (∑ i, x i)) := by
      intro p _
      by_cases hc : p.2.Nonempty ∧ p.2 ≠ Finset.univ ∧ ∀ i ∈ p.2, β p.1 i ≠ 0
      · obtain ⟨C, hC, hCx⟩ := exists_pos_of_shorter_sum S IH T' (Q p.2) (β p.1) hc.1 hc.2.1
          hc.2.2 hε
        exact ⟨C, hC, fun x hx ↦ hCx x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
          hx.2.2.2.2.2.1⟩
      · exact ⟨1, one_pos, fun x hx ↦ absurd hx.2.2.2.2.2.2 hc⟩
    obtain ⟨C₀, hC₀, hC₀x⟩ := exists_pos_forall_le_of_finite (Finset.finite_toSet _) hf hA
    refine ⟨min 1 C₀, lt_min one_pos hC₀, fun x ⟨hint, hnv, hrx⟩ ↦ ?_⟩
    have hx0 : ∀ i, x i ≠ 0 := fun i ↦ by simpa using hnv {i} (by simp)
    by_cases hsmall : (∏ i, placeProd S Set.univ (fun v ↦ v (x i))) *
        placeProd S T' (fun v ↦ v (∑ i, x i)) ≤
          placeProd S T' (fun v ↦ ⨆ i, v (x i)) * (⨆ i, house (x i)) ^ (-ε)
    · obtain ⟨W, hW, hxW⟩ := hcov x hint hx0 hrx hsmall
      have hsumW := hβW W hW x hxW
      obtain ⟨J, -, hJsum, hJnv⟩ :=
        exists_subset_sum_eq_forall_ne_zero (fun i ↦ β W i * x i) Finset.univ
      have hJβ : ∀ i ∈ J, β W i ≠ 0 := fun i hi h0 ↦
        hJnv {i} (by simpa using hi) (by simp) (by simp [h0])
      have hjJ : j W ∉ J := fun h ↦ hJβ _ h (hβj W hW)
      have hJne : J.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        refine hnv Finset.univ Finset.univ_nonempty ?_
        rw [hsumW, ← hJsum, h, Finset.sum_empty]
      have hJu : J ≠ Finset.univ := fun h ↦ hjJ (h ▸ Finset.mem_univ _)
      have hmaxJ : ∀ v ∈ T' ∩ Q J, ⨆ i : J, v (x i) = ⨆ i, v (x i) := by
        rintro v ⟨-, i, hi, hri⟩
        have : Nonempty J := ⟨⟨i, hi⟩⟩
        refine le_antisymm (ciSup_le fun l ↦
          le_ciSup (f := fun j ↦ v (x j)) (Finite.bddAbove_range _) l.1) ?_
        rw [← hrx v i hri]
        exact le_ciSup (f := fun l : J ↦ v (x l)) (Finite.bddAbove_range _) ⟨i, hi⟩
      have hmaxJc : ∀ v ∈ T' \ Q J, ⨆ i : ↥Jᶜ, v (x i) = ⨆ i, v (x i) := by
        rintro v ⟨hvT, hvQ⟩
        obtain ⟨i, hri⟩ := Option.isSome_iff_exists.mp ((hr v).mpr hvT)
        have hiJ : i ∈ Jᶜ := Finset.mem_compl.mpr fun hi ↦ hvQ ⟨i, hi, hri⟩
        have : Nonempty ↥Jᶜ := ⟨⟨i, hiJ⟩⟩
        refine le_antisymm (ciSup_le fun l ↦
          le_ciSup (f := fun j ↦ v (x j)) (Finite.bddAbove_range _) l.1) ?_
        rw [← hrx v i hri]
        exact le_ciSup (f := fun l : ↥Jᶜ ↦ v (x l)) (Finite.bddAbove_range _) ⟨i, hiJ⟩
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (hf x)).trans
        (hC₀x x ⟨(W, J), by simp [hW], hint, hnv, hsumW.trans hJsum.symm, hJnv, hmaxJ, hmaxJc,
          hJne, hJu, hJβ⟩)
    · push Not at hsmall
      calc min 1 C₀ * (placeProd S T' (fun v ↦ ⨆ i, v (x i)) * (⨆ i, house (x i)) ^ (-ε))
          ≤ 1 * (placeProd S T' (fun v ↦ ⨆ i, v (x i)) * (⨆ i, house (x i)) ^ (-ε)) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (hf x)
        _ ≤ _ := by rw [one_mul]; exact hsmall.le
  
  obtain ⟨C, hC, hCx⟩ := exists_pos_forall_le_of_finite hRsfin hf key
  refine ⟨C, hC, fun x hint hnv ↦ ?_⟩
  rw [← placeProd_inter_relevantPlaces S T, ← placeProd_inter_relevantPlaces S T (fun v ↦ v _)]
  set rx : AbsoluteValue K ℝ → Option ι := fun v ↦ if v ∈ T' then
    some (Classical.choose (exists_eq_ciSup_of_finite (f := fun i ↦ v (x i)))) else none
    with hrx
  refine hCx x ⟨rx, fun v ↦ ?_, hint, hnv, fun v i h ↦ ?_⟩
  · by_cases hv : v ∈ T' <;> simp [hrx, hv]
  · by_cases hv : v ∈ T'
    · simp only [hrx, hv, ↓reduceIte, Option.some.injEq] at h
      rw [← h]
      exact Classical.choose_spec (exists_eq_ciSup_of_finite (f := fun i ↦ v (x i)))
    · simp [hrx, hv] at h

 
set_option maxHeartbeats 800000 in
theorem evertseBound (ι : Type u) [Fintype ι] : EvertseBound S ι := by
  suffices H : ∀ (n : ℕ) (κ : Type u) [Fintype κ], Fintype.card κ = n → EvertseBound S κ from
    H _ ι rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro κ _ hκ
    rcases subsingleton_or_nontrivial κ with hκs | hκn
    · exact evertseBound_of_subsingleton S κ
    · exact evertseBound_of_forall_lt S fun κ' _ h ↦ ih _ (hκ ▸ h) κ' rfl









 
set_option maxHeartbeats 800000 in
theorem exists_pos_forall_placeProd_le (ι : Type*) [Fintype ι] {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (T : Set (AbsoluteValue K ℝ)) (x : ι → K), (∀ i, IsIntegral ℤ (x i)) →
      (∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, x i ≠ 0) →
      C * placeProd S T (fun v ↦ ⨆ i, v (x i)) * (⨆ i, house (x i)) ^ (-ε) ≤
        (∏ i, placeProd S Set.univ (fun v ↦ v (x i))) *
          placeProd S T (fun v ↦ v (∑ i, x i)) := by
  have hf : ∀ p : Set (AbsoluteValue K ℝ) × (ι → K),
      0 ≤ placeProd S p.1 (fun v ↦ ⨆ i, v (p.2 i)) * (⨆ i, house (p.2 i)) ^ (-ε) :=
    fun p ↦ mul_nonneg (placeProd_nonneg S _ fun v _ ↦ Real.iSup_nonneg fun i ↦ apply_nonneg _ _)
      (Real.rpow_nonneg (Real.iSup_nonneg fun i ↦ house_nonneg _) _)
  obtain ⟨C, hC, hCx⟩ := exists_pos_forall_le_of_finite
    (s := {T' | T' ⊆ relevantPlaces S}) (finite_relevantPlaces S).finite_subsets hf
    (g := fun p ↦ (∏ i, placeProd S Set.univ (fun v ↦ v (p.2 i))) *
      placeProd S p.1 (fun v ↦ v (∑ i, p.2 i)))
    (A := fun T' p ↦ p.1 ∩ relevantPlaces S = T' ∧ (∀ i, IsIntegral ℤ (p.2 i)) ∧
      ∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, p.2 i ≠ 0)
    fun T' _ ↦ by
      obtain ⟨C, hC, hCx⟩ := evertseBound S ι T' ε hε
      refine ⟨C, hC, fun p ⟨hT, hint, hnv⟩ ↦ ?_⟩
      rw [← placeProd_inter_relevantPlaces S p.1, ← placeProd_inter_relevantPlaces S p.1
        (fun v ↦ v _), hT]
      exact hCx p.2 hint hnv
  refine ⟨C, hC, fun T x hint hnv ↦ ?_⟩
  rw [mul_assoc]
  exact hCx (T, x) ⟨_, Set.inter_subset_right, rfl, hint, hnv⟩

end NumberField

open NumberField in









 
def EvertseTheorem1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (c d : ℝ), 0 < c → 0 ≤ d → d < 1 →
    {X : Projectivization K (ι → K) | ∃ (x : ι → K) (hx : x ≠ 0), Projectivization.mk K x hx = X ∧
      (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
      ∏ i, NumberField.placeProd S Set.univ (fun v ↦ v (x i)) ≤ c * mulHeight x ^ d ∧
      ∑ i, x i = 0 ∧ ∀ I : Finset ι, I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0}.Finite
end
end BaysSec_272

section BaysSec_273




 











































 

 public section

open IsDedekindDomain Height Module

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

 
private theorem bp273_le_rpow_of_mul_rpow_le {H C' c d : ℝ} (hH : 0 < H) (hC' : 0 < C') (hd1 : d < 1)
    (h : C' * H ^ ((1 + d) / 2) ≤ c * H ^ d) : H ≤ (c / C') ^ (2 / (1 - d)) := by
  have hsplit : H ^ ((1 + d) / 2) = H ^ d * H ^ ((1 - d) / 2) := by
    rw [← Real.rpow_add hH]; ring_nf
  rw [hsplit, mul_comm (H ^ d), ← mul_assoc] at h
  have h' : C' * H ^ ((1 - d) / 2) ≤ c :=
    le_of_mul_le_mul_right h (Real.rpow_pos_of_pos hH d)
  have h'' : H ^ ((1 - d) / 2) ≤ c / C' := by rw [le_div_iff₀ hC']; linarith
  calc H = (H ^ ((1 - d) / 2)) ^ (2 / (1 - d)) := by
        rw [← Real.rpow_mul hH.le, show (1 - d) / 2 * (2 / (1 - d)) = 1 by
          field_simp [(sub_pos.mpr hd1).ne'], Real.rpow_one]
    _ ≤ (c / C') ^ (2 / (1 - d)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hH.le _) h'' (div_nonneg zero_le_two
          (sub_pos.mpr hd1).le)




 
set_option maxHeartbeats 800000 in
theorem exists_forall_admissible_mulHeight_le (ι : Type*) [Fintype ι] {c d : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d < 1) :
    ∃ B, ∀ x : ι → K, x ≠ 0 → (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) →
      ∏ i, placeProd S Set.univ (fun v ↦ v (x i)) ≤ c * mulHeight x ^ d →
      ∑ i, x i = 0 → (∀ I : Finset ι, I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0) →
      mulHeight x ≤ B := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
  set ι' := {i // i ≠ i₀}
  set D : ℝ := ((finrank ℚ K : ℕ) : ℝ) with hD
  have hDpos : 0 < D := Nat.cast_pos.mpr finrank_pos
  set ε : ℝ := D * ((1 - d) / 2) with hεdef
  have hε : 0 < ε := mul_pos hDpos (div_pos (sub_pos.mpr hd1) two_pos)
  obtain ⟨C₂, hC₂, h2⟩ := exists_pos_forall_placeProd_le S ι' hε
  obtain ⟨Cn, hCn, hn⟩ := exists_pos_forall_exists_unit_house_le S ι
  set μ : ℝ := (Fintype.card ι' : ℝ) + 1 with hμ
  have hμ1 : 1 ≤ μ := by rw [hμ]; linarith [(Nat.cast_nonneg (Fintype.card ι') : (0 : ℝ) ≤ _)]
  set κ : ℝ := placeProd S Set.univ (fun _ ↦ μ) with hκdef
  have hκ : 0 < κ := placeProd_pos S _ fun _ _ ↦ zero_lt_one.trans_le hμ1
  set C' : ℝ := C₂ / κ * Cn ^ (-ε) with hC'def
  have hC' : 0 < C' := mul_pos (div_pos hC₂ hκ) (Real.rpow_pos_of_pos hCn _)
  refine ⟨(c / C') ^ (2 / (1 - d)), fun x hx hxS hadm hsum hnv ↦ ?_⟩
  obtain ⟨u, huS, hint, hhouse⟩ := hn x hx hxS
  have hu0 : (u : K) ≠ 0 := Units.ne_zero u
  set y : ι → K := fun i ↦ (u : K) * x i with hy
  set h : ℝ := placeProd S Set.univ (fun v ↦ ⨆ i, v (x i)) with hh
  have hPu := placeProd_univ_eq_one_of_mem_unit S huS
  have hHh : mulHeight x ≤ h := mulHeight_le_placeProd_univ S hx hxS
  have hHpos : 0 < mulHeight x := mulHeight_pos x
  have hhpos : 0 < h := hHpos.trans_le hHh
  
  have hPy : ∏ i, placeProd S Set.univ (fun v ↦ v (y i)) =
      ∏ i, placeProd S Set.univ (fun v ↦ v (x i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [hy, map_mul]
    rw [placeProd_mul, hPu, one_mul]
  
  have hhy : placeProd S Set.univ (fun v ↦ ⨆ i, v (y i)) = h := by
    have : ∀ v : AbsoluteValue K ℝ, ⨆ i, v (y i) = v (u : K) * ⨆ i, v (x i) := fun v ↦ by
      simp only [hy, map_mul]
      exact (Real.mul_iSup_of_nonneg (apply_nonneg _ _) _).symm
    simp only [this]
    rw [placeProd_mul, hPu, one_mul]
  
  have hysum : ∑ i, y i = 0 := by simp only [hy, ← Finset.mul_sum, hsum, mul_zero]
  have hsplit := Fintype.sum_eq_add_sum_subtype_ne y i₀
  rw [hysum] at hsplit
  set z : ι' → K := fun j ↦ y j with hz
  have hzsum : ∑ j, z j = -y i₀ := by rw [hz]; linear_combination -hsplit
  obtain ⟨j₀, hj₀⟩ : ∃ j : ι', z j ≠ 0 := by
    by_contra! hall
    have hy0 : y i₀ = 0 := by rw [← neg_neg (y i₀), ← hzsum, Finset.sum_eq_zero fun j _ ↦ hall j,
      neg_zero]
    refine hx (baysFunext fun i ↦ ?_)
    by_cases hi : i = i₀
    · subst hi; exact (mul_eq_zero.mp hy0).resolve_left hu0
    · exact (mul_eq_zero.mp (hall ⟨i, hi⟩)).resolve_left hu0
  have : Nonempty ι' := ⟨j₀⟩
  have : Nonempty ι := ⟨i₀⟩
  have hzint : ∀ j, IsIntegral ℤ (z j) := fun j ↦ hint j
  have hznv : ∀ I : Finset ι', I.Nonempty → ∑ j ∈ I, z j ≠ 0 := by
    intro I hI
    have hmap : ∑ j ∈ I, z j = (u : K) * ∑ i ∈ I.map (Function.Embedding.subtype _), x i := by
      rw [Finset.sum_map, Finset.mul_sum]; rfl
    rw [hmap]
    refine mul_ne_zero hu0 (hnv _ (hI.map) fun hU ↦ ?_)
    have : i₀ ∈ I.map (Function.Embedding.subtype _) := hU ▸ Finset.mem_univ i₀
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp this
    exact j.2 hj
  have key := h2 Set.univ z hzint hznv
  
  have hRHS : (∏ j, placeProd S Set.univ (fun v ↦ v (z j))) *
      placeProd S Set.univ (fun v ↦ v (∑ j, z j)) =
      ∏ i, placeProd S Set.univ (fun v ↦ v (y i)) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne (fun i ↦ placeProd S Set.univ (fun v ↦ v (y i))) i₀,
      hzsum, mul_comm]
    simp only [AbsoluteValue.map_neg]
    rfl
  rw [hRHS, hPy] at key
  
  have hhz : ⨆ j, house (z j) ≤ Cn * h ^ D⁻¹ :=
    ciSup_le fun j ↦ hhouse j
  have hhz1 : 1 ≤ ⨆ j, house (z j) := one_le_iSup_house (hzint j₀) hj₀
  have hA2 : Cn ^ (-ε) * h ^ (-((1 - d) / 2)) ≤ (⨆ j, house (z j)) ^ (-ε) := by
    refine (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hhz1) hhz
      (neg_nonpos.mpr hε.le)).trans_eq' ?_
    rw [Real.mul_rpow hCn.le (Real.rpow_nonneg hhpos.le _), ← Real.rpow_mul hhpos.le]
    congr 2
    rw [hεdef]; field_simp
  
  have hA1 : h / κ ≤ placeProd S Set.univ (fun v ↦ ⨆ j, v (z j)) := by
    rw [div_le_iff₀' hκ, ← hhy, hκdef, ← placeProd_mul]
    refine placeProd_le_placeProd S _ (fun v _ ↦ Real.iSup_nonneg fun i ↦ apply_nonneg _ _)
      fun v _ ↦ ?_
    have hM0 : 0 ≤ ⨆ j, v (z j) := Real.iSup_nonneg fun j ↦ apply_nonneg _ _
    have hMle : ∀ j, v (z j) ≤ ⨆ j, v (z j) :=
      fun j ↦ le_ciSup (f := fun j ↦ v (z j)) (Finite.bddAbove_range _) j
    refine ciSup_le fun i ↦ ?_
    by_cases hi : i = i₀
    · subst hi
      rw [show y i = -∑ j, z j by rw [hzsum, neg_neg], AbsoluteValue.map_neg]
      refine (v.sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ ↦ hMle j).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hμ]
      nlinarith
    · exact (hMle ⟨i, hi⟩).trans (le_mul_of_one_le_left hM0 hμ1)
  have hlow : C' * h ^ ((1 + d) / 2) ≤ c * mulHeight x ^ d := by
    refine le_trans ?_ (key.trans hadm)
    have hexp : h ^ ((1 + d) / 2) = h * h ^ (-((1 - d) / 2)) := by
      rw [show (1 + d) / 2 = 1 + -((1 - d) / 2) by ring, Real.rpow_add hhpos, Real.rpow_one]
    calc C' * h ^ ((1 + d) / 2) = C₂ * (h / κ) * (Cn ^ (-ε) * h ^ (-((1 - d) / 2))) := by
          rw [hexp, hC'def]; ring
      _ ≤ C₂ * placeProd S Set.univ (fun v ↦ ⨆ j, v (z j)) * (⨆ j, house (z j)) ^ (-ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA1 hC₂.le) hA2
            (mul_nonneg (Real.rpow_nonneg hCn.le _) (Real.rpow_nonneg hhpos.le _))
            (mul_nonneg hC₂.le (placeProd_nonneg S _ fun v _ ↦
              Real.iSup_nonneg fun j ↦ apply_nonneg _ _))
  refine bp273_le_rpow_of_mul_rpow_le hHpos hC' hd1 (le_trans ?_ hlow)
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hHpos.le hHh ?_) hC'.le
  linarith




 
set_option maxHeartbeats 800000 in
theorem finite_setOf_admissible_sum_eq_zero (ι : Type*) [Fintype ι] {c d : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d < 1) :
    {X : Projectivization K (ι → K) | ∃ (x : ι → K) (hx : x ≠ 0), Projectivization.mk K x hx = X ∧
      (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
      ∏ i, placeProd S Set.univ (fun v ↦ v (x i)) ≤ c * mulHeight x ^ d ∧
      ∑ i, x i = 0 ∧ ∀ I : Finset ι, I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0}.Finite := by
  obtain ⟨B, hB⟩ := exists_forall_admissible_mulHeight_le S ι hd0 hd1
  refine (Projectivization.finite_setOfPred_mulHeight_le B).subset ?_
  rintro _ ⟨x, hx, rfl, hxS, hadm, hsum, hnv⟩
  rw [Set.mem_ofPred_eq, Projectivization.mulHeight_mk]
  exact hB x hx hxS hadm hsum hnv

end NumberField

 
set_option maxHeartbeats 800000 in
theorem evertseTheorem1 : EvertseTheorem1 :=
  fun _ _ _ ι _ S _ _ _ hd0 hd1 ↦ NumberField.finite_setOf_admissible_sum_eq_zero S ι hd0 hd1
end
end BaysSec_273

section BaysSec_274

noncomputable section
namespace Q475
open NumberField IsDedekindDomain Height
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]

 
set_option maxHeartbeats 800000 in
theorem evertse_ratio (S : Finset (HeightOneSpectrum (𝓞 K))) (ι : Type) [Fintype ι] :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (a : ι → K) (u : ι → Kˣ),
      (∀ i, a i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) →
      (∀ i, u i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) →
      (∀ i, a i ≠ 0) → (∑ i, a i * (u i : K)) = 0 →
      (∀ I : Finset ι, I.Nonempty → I ≠ Finset.univ → (∑ i ∈ I, a i * (u i : K)) ≠ 0) →
      ∀ i j, mulHeight₁ ((u i : K) / (u j : K)) ≤
        max B ((∏ k, mulHeight₁ (a k)) ^ 2) * (mulHeight₁ (a j) * mulHeight₁ (a i)) := by
  obtain ⟨B,hB⟩ := exists_forall_admissible_mulHeight_le S ι (c := 1) (d := 1/2)
    (by norm_num) (by norm_num)
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro a u ha hu hn hs hsub i j
  let x := fun k => a k * (u k : K)
  have hx : x ≠ 0 := fun e => mul_ne_zero (hn i) (u i).ne_zero (congrFun e i)
  have hp : (∏ k, placeProd S Set.univ (fun v => v (x k))) ≤ ∏ k, mulHeight₁ (a k) := by
    refine Finset.prod_le_prod₀ (fun k _ => placeProd_nonneg S _ fun v _ => apply_nonneg v _) ?_
    intro k _
    unfold x
    rw [placeProd_univ_mul_unit S _ (hu k)]
    exact placeProd_le_mulHeight₁ S _ _
  have hH : mulHeight x ≤ max (max 1 B) ((∏ k, mulHeight₁ (a k)) ^ 2) := by
    by_cases h : (∏ k, mulHeight₁ (a k)) ≤ Real.sqrt (mulHeight x)
    · refine le_max_of_le_left (le_max_of_le_right (hB x hx
        (fun k => mul_mem (ha k) (Set.mem_integer_of_mem_unit (hu k))) ?_ hs hsub))
      rw [one_mul, ← Real.sqrt_eq_rpow]
      exact hp.trans h
    · have hs' := Real.sq_sqrt (mulHeight_pos x).le
      exact le_max_of_le_right (hs' ▸ (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_not_ge h) 2))
  have he : (u i : K) / (u j : K) = x i / x j * (a j / a i) := by
    unfold x
    field_simp [hn i,hn j]
  rw [he]
  refine (mulHeight₁_mul_le _ _).trans (mul_le_mul
    ((mulHeight₁_div_le_mulHeight x i j).trans hH) ?_ (mulHeight₁_pos _).le
    ((zero_le_one.trans (le_max_left _ _)).trans (le_max_left _ _)))
  rw [div_eq_mul_inv, ← mulHeight₁_inv (a i)]
  exact mulHeight₁_mul_le _ _

end Q475

end
end BaysSec_274

section BaysSec_275

namespace Q475
open NumberField IsDedekindDomain Height Polynomial
variable {K : Type} [Field K] [NumberField K] {I : Type} [Fintype I]

set_option maxHeartbeats 800000 in
theorem number_support {r : ℕ} (α : Fin r → K) (ha : ∀ t, α t ≠ 0)
    (hi : ∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0) (p : I → K[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℤ) (x : I → Fin r → ℤ),
      (∑ a, (p a).eval (d : K) * ∏ t, α t ^ (x a t)) = 0 →
      (∀ R : Finset I, R.Nonempty → R ≠ Finset.univ →
        (∑ a ∈ R, (p a).eval (d : K) * ∏ t, α t ^ (x a t)) ≠ 0) →
      ∀ v w, ‖x v - x w‖ ≤ C * Real.log (2 + ‖d‖) := by
  classical
  let β := fun t => Units.mk0 (α t) (ha t)
  obtain ⟨S,hβ,hp⟩ := support_places β p
  obtain ⟨B,hB,hE⟩ := evertse_ratio S I
  obtain ⟨C,hC,N,hN⟩ := support_growth p
  obtain ⟨D,hD,hd⟩ := support_log_bound hB hC N (Fintype.card I * 2 + 2)
  obtain ⟨A,hA,hn⟩ := exponent_norm_height α ha hi
  refine ⟨A*D,by positivity,?_⟩
  intro d x hs hsub v w
  have ht : 2 ≤ 2 + ‖d‖ := by linarith [norm_nonneg d]
  by_cases he : v = w
  · rw [he,sub_self,norm_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  let u := fun i => ∏ t, β t ^ (x i t)
  have hu : ∀ i, u i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K :=
    fun i => prod_mem fun t _ => zpow_mem (hβ t) _
  have eu (i : I) : (u i : K) = ∏ t, α t ^ (x i t) := by
    simp [u,β,Units.val_zpow_eq_zpow_val]
  let a := fun i => (p i).eval (d : K)
  have ha0 (i : I) : a i ≠ 0 := by
    have hn' : ({i} : Finset I) ≠ Finset.univ := by
      intro e
      have h (j : I) : j = i := Finset.mem_singleton.mp (e.symm ▸ Finset.mem_univ j : j ∈ ({i} : Finset I))
      exact he ((h v).trans (h w).symm)
    intro e
    apply hsub {i} (Finset.singleton_nonempty _) hn'
    rw [Finset.sum_singleton,show (p i).eval (d : K) = 0 from e,zero_mul]
  have h := hE a u (fun i => hp i d) hu ha0 (by simpa only [eu,a] using hs)
    (by simpa only [eu,a] using hsub) v w
  let R := C * (2 + ‖d‖)^N
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith))
  have hb : 0 ≤ B := by linarith
  have hr0 : 0 ≤ R := by linarith
  have hp' : (∏ k, mulHeight₁ (a k)) ≤ R ^ Fintype.card I := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => (mulHeight₁_pos (a i)).le)
      (fun i _ => show mulHeight₁ (a i) ≤ R from hN i d)
  have hm : max B ((∏ k, mulHeight₁ (a k)) ^ 2) ≤ B * (R ^ Fintype.card I)^2 :=
    max_le (le_mul_of_one_le_right hb (one_le_pow₀ (one_le_pow₀ hr)))
      ((pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => (mulHeight₁_pos _).le) hp' 2).trans
        (le_mul_of_one_le_left (by positivity) hB))
  have hfinal : mulHeight₁ (∏ t, α t ^ ((x v - x w) t)) ≤ B * R ^ (Fintype.card I * 2 + 2) := by
    simp only [Pi.sub_apply,zpow_sub₀ (ha _),Finset.prod_div_distrib,← eu]
    rw [pow_add,pow_mul,← mul_assoc]
    refine h.trans (mul_le_mul hm ?_ (mul_nonneg (mulHeight₁_pos _).le (mulHeight₁_pos _).le) (by positivity))
    rw [sq]
    exact mul_le_mul (hN w d) (hN v d) (mulHeight₁_pos _).le hr0
  rw [mul_assoc]
  refine (hn _).trans (mul_le_mul_of_nonneg_left ?_ hA)
  exact (add_le_add_left (Real.log_le_log (mulHeight₁_pos _) hfinal) 2).trans (hd _ ht)

end Q475
end BaysSec_275

section BaysSec_276

namespace Q475
open Polynomial
private theorem bp276_project_poly {K L : Type} [Field K] [Field L] [Algebra K ℂ] [Algebra K L]
    (g : ℂ →ₗ[K] L) (p : ℂ[X]) :
    ∃ q : L[X], ∀ d : ℤ, q.eval (d : L) = g (p.eval (d : ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add _ _ h₁ h₂ =>
    obtain ⟨a,ha⟩ := h₁
    obtain ⟨b,hb⟩ := h₂
    exact ⟨a+b,fun d => by rw [eval_add,ha,hb,eval_add,map_add]⟩
  | monomial n c =>
    refine ⟨monomial n (g c),fun d => ?_⟩
    rw [eval_monomial,eval_monomial,mul_comm,mul_comm c,← Int.cast_pow,← Int.cast_pow,
      ← zsmul_eq_mul,← zsmul_eq_mul,map_zsmul]

set_option maxHeartbeats 800000 in
theorem algebraicSupport_proved : AlgebraicSupport := by
  classical
  intro r α ha halg hi I inst p
  let K := IntermediateField.adjoin ℚ (Set.range α)
  let : Finite (Set.range α) := (Set.finite_range α).to_subtype
  let : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨t,rfl⟩
    exact (halg t).isIntegral)
  let : NumberField K := NumberField.of_module_finite ℚ K
  let β : Fin r → K := fun t => ⟨α t,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self t)⟩
  let c := fun a : Σ i, Fin ((p i).natDegree+1) => (p a.1).coeff a.2
  let W := Submodule.span K (Set.range c)
  let : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range c)
  obtain ⟨L,fL,nL,aL,g,hg⟩ := algebraic_projection K W
  choose q hq using fun i => bp276_project_poly g (p i)
  let γ := fun t => algebraMap K L (β t)
  have hγ (t) : γ t ≠ 0 := by
    intro he
    have e : β t = 0 := (algebraMap K L).injective (he.trans (map_zero _).symm)
    exact ha t (congrArg Subtype.val e)
  have hi' (z : Fin r → ℤ) (he : (∏ t, γ t ^ z t) = 1) : ∀ t, z t = 0 := by
    have h : (∏ t, β t ^ z t) = 1 := by
      apply (algebraMap K L).injective
      simpa only [map_prod,map_zpow₀,map_one,γ] using he
    apply hi
    simpa only [map_prod,map_zpow₀,map_one,show ∀ t, algebraMap K ℂ (β t) = α t from fun t => rfl]
      using congrArg (algebraMap K ℂ) h
  obtain ⟨D,hD,h⟩ := number_support γ hγ hi' q
  refine ⟨D,hD,?_⟩
  intro d x hs hn
  let y := fun i => ∏ t, β t ^ (x i t)
  have hy (i) : (p i).eval (d : ℂ) * ∏ t, α t ^ (x i t) = y i • (p i).eval (d : ℂ) := by
    rw [mul_comm, Algebra.smul_def]
    simp only [y,map_prod,map_zpow₀,show ∀ t, algebraMap K ℂ (β t) = α t from fun t => rfl]
  have hm (i) : (p i).eval (d : ℂ) ∈ W := by
    rw [eval_eq_sum_range]
    refine W.sum_mem fun n hn' => ?_
    have hmem : (p i).coeff n ∈ W := Submodule.subset_span
      (Set.mem_range.mpr ⟨⟨i,⟨n,Finset.mem_range.mp hn'⟩⟩,rfl⟩ : (p i).coeff n ∈ Set.range c)
    rw [mul_comm,← Int.cast_pow,← zsmul_eq_mul]
    exact W.toAddSubgroup.zsmul_mem hmem _
  have he (R : Finset I) :
      (∑ i ∈ R, (q i).eval (d : L) * ∏ t, γ t ^ (x i t)) =
        g (∑ i ∈ R, (p i).eval (d : ℂ) * ∏ t, α t ^ (x i t)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy,map_smul,hq,Algebra.smul_def,mul_comm]
    simp only [y,map_prod,map_zpow₀,γ]
  apply h d x
  · rw [he,hs,map_zero]
  intro R hR hne e
  rw [he] at e
  apply hn R hR hne
  apply hg _ _ e
  exact W.sum_mem fun i _ => by rw [hy]; exact W.smul_mem _ (hm i)

end Q475
end BaysSec_276

section BaysSec_277

namespace Q475
set_option maxHeartbeats 800000 in
theorem dagger_unconditional
    {n : ℕ} (hn : 0 < n) (V : Set (Point n)) (hir : Irred V)
    (hfree : MultFree V) (hd : DimLE V n) (Λ : AddSubgroup (Fin n → ℂ))
    (hfg : Λ.FG) (halg : ∀ x ∈ Λ, ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) :
    ¬ DenseGraph V Λ :=
  algebraicSupport_proved.dagger hn V hir hfree hd Λ hfg halg

set_option maxHeartbeats 800000 in
theorem perfect_dagger_unconditional
    {n : ℕ} (hn : 0 < n) (V : Set (Point n)) (hV : PerfectRotund V)
    (Λ : AddSubgroup (Fin n → ℂ)) (hfg : Λ.FG)
    (halg : ∀ x ∈ Λ, ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) : ¬ DenseGraph V Λ :=
  dagger_unconditional hn V hV.irred hV.multFree hV.dim Λ hfg halg

end Q475
end BaysSec_277
