import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_032
import Conjectures.CenterManuscripts.BaysDagger.B_000
import Conjectures.CenterManuscripts.BaysDagger.B_032
import Conjectures.CenterManuscripts.BaysDagger.B_030
import Conjectures.CenterManuscripts.BaysDagger.B_032
import Conjectures.CenterManuscripts.BaysDagger.B_033
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_033
import Conjectures.CenterManuscripts.BaysDagger.B_014
import Conjectures.CenterManuscripts.BaysDagger.B_018
import Conjectures.CenterManuscripts.BaysDagger.B_025

section BaysSec_233




 

































































































 

 public section

noncomputable section

open Finset Module exteriorPower Matrix Real NumberField Height

 
def Module.Dual.vec {K ι : Type*} [Field K] [DecidableEq ι]
    (f : Dual K (ι → K)) : ι → K := fun j ↦ f (Pi.single j 1)

set_option maxHeartbeats 800000 in
theorem Module.Dual.vec_dotProduct {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (f : Dual K (ι → K)) (x : ι → K) : f.vec ⬝ᵥ x = f x := by
  rw [Module.Dual.apply_eq_sum f x, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

 
set_option maxHeartbeats 800000 in
theorem exists_smul_eq_of_forall_dotProduct_eq_zero {K ι : Type*} [Field K] [Fintype ι]
    {ζ ζ' : ι → K} (hζ' : ζ' ≠ 0)
    (h : ∀ x : ι → K, ζ' ⬝ᵥ x = 0 → ζ ⬝ᵥ x = 0) : ∃ μ : K, ζ = μ • ζ' := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hζ'
  rw [Pi.zero_apply] at hj
  refine ⟨ζ j / ζ' j, funext fun i ↦ ?_⟩
  have hx : ζ' ⬝ᵥ (ζ' j • Pi.single i 1 - ζ' i • Pi.single j (1 : K)) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single]
    ring
  have hy := h _ hx
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single] at hy
  simp only [smul_eq_mul, mul_one] at hy
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
  linear_combination hy

 
set_option maxHeartbeats 800000 in
theorem NumberField.exists_smul_apply_le_one {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Finite ι] (ζ : ι → K) :
    ∃ lam : K, lam ≠ 0 ∧ ∀ (w : FinitePlace K) (i : ι), w (lam * ζ i) ≤ 1 := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (RingOfIntegers K)) ζ
  refine ⟨algebraMap (RingOfIntegers K) K (b : RingOfIntegers K), ?_, fun w i ↦ ?_⟩
  · simp [nonZeroDivisors.coe_ne_zero b]
  · obtain ⟨a, ha⟩ := hb i
    have : algebraMap (RingOfIntegers K) K (b : RingOfIntegers K) * ζ i
        = algebraMap (RingOfIntegers K) K a := by
      rw [ha, Algebra.smul_def]
    rw [this]
    exact FinitePlace.apply_le_one w a

namespace AbsoluteValue

variable {K ι : Type*} [Field K]

 
set_option maxHeartbeats 800000 in
theorem apply_sum_le_of_le (v : AbsoluteValue K ℝ) (T : Finset ι) (f : ι → K) {b : ℝ}
    (hb : ∀ i ∈ T, v (f i) ≤ b) : v (∑ i ∈ T, f i) ≤ (#T : ℝ) * b := by
  calc v (∑ i ∈ T, f i) ≤ ∑ i ∈ T, v (f i) := v.sum_le _ _
    _ ≤ ∑ _i ∈ T, b := Finset.sum_le_sum hb
    _ = (#T : ℝ) * b := by rw [Finset.sum_const, nsmul_eq_mul]

 
set_option maxHeartbeats 800000 in
theorem apply_sum_le_of_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (T : Finset ι) (f : ι → K) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ i ∈ T, v (f i) ≤ b) :
    v (∑ i ∈ T, f i) ≤ b :=
  Finset.sum_induction f (fun t ↦ v t ≤ b) (fun p q hp hq ↦ (hv p q).trans (max_le hp hq))
    (by simpa using hb0) hb

end AbsoluteValue

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
  {S₀ : Finset (FinitePlace K)} {c : AbsoluteValue K ℝ → ι → ℝ}

omit [Fintype ι] in


 
set_option maxHeartbeats 800000 in
theorem one_le_mul_rpow_weightAt {Q : ℝ} (hQ : 1 ≤ Q) {D : K} (hD : D ≠ 0) {A : ℝ} (hA : 1 ≤ A)
    {k : AbsoluteValue K ℝ → ι}
    (hI : ∀ w : InfinitePlace K, w D ≤ A * Q ^ c w.1 (k w.1))
    (hF : ∀ w ∈ S₀, w D ≤ A * Q ^ c w.1 (k w.1))
    (hO : ∀ w : FinitePlace K, w ∉ S₀ → w D ≤ 1) :
    (1 : ℝ) ≤ A ^ (Height.totalWeight K + #S₀) * Q ^ weightAt S₀ c k := by
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hpf := NumberField.prod_abs_eq_one hD
  have h1 : (∏ w : InfinitePlace K, w D ^ w.mult)
      ≤ ∏ w : InfinitePlace K, (A * Q ^ c w.1 (k w.1)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (w.1.nonneg _) _)
      fun w _ ↦ pow_le_pow_left₀ (w.1.nonneg _) (hI w) _
  have h2 : (∏ᶠ w : FinitePlace K, w D)
      ≤ ∏ w ∈ S₀, (A * Q ^ c w.1 (k w.1)) ^ (fun _ ↦ 1 : FinitePlace K → ℕ) w := by
    simp only [pow_one]
    refine le_trans (finprod_le_prod_of_le_one_outside S₀ (fun w ↦ w.1.nonneg _) hO
      (FinitePlace.hasFiniteMulSupport hD)) ?_
    exact Finset.prod_le_prod₀ (fun w _ ↦ w.1.nonneg _) fun w hw ↦ hF w hw
  have h3 : (1 : ℝ) ≤ (∏ w : InfinitePlace K, (A * Q ^ c w.1 (k w.1)) ^ w.mult)
      * ∏ w ∈ S₀, (A * Q ^ c w.1 (k w.1)) ^ (fun _ ↦ 1 : FinitePlace K → ℕ) w := by
    rw [← hpf]
    exact mul_le_mul h1 h2 (finprod_nonneg fun w ↦ w.1.nonneg _)
      (Finset.prod_nonneg fun w _ ↦ pow_nonneg (by positivity) _)
  refine le_trans h3 (le_of_eq ?_)
  rw [prod_mul_rpow_pow hQ0 univ (fun w : InfinitePlace K ↦ c w.1 (k w.1)) (fun w ↦ w.mult),
    prod_mul_rpow_pow hQ0 S₀ (fun w : FinitePlace K ↦ c w.1 (k w.1)) (fun _ ↦ 1),
    mul_mul_mul_comm, ← pow_add, ← Real.rpow_add hQ0]
  refine congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_)
  · rw [← NumberField.totalWeight_eq_sum_mult K, Finset.sum_const, smul_eq_mul, mul_one]
  · rw [weightAt]
    simp only [Nat.cast_one, mul_one]
    exact congrArg₂ _ (Finset.sum_congr rfl fun w _ ↦ by ring) rfl

omit [Fintype ι] in

 
set_option maxHeartbeats 800000 in
theorem prod_mul_rpow_eq_mul_rpow_weightAt {Q : ℝ} (hQ : 0 < Q) (A : ℝ)
    (k : AbsoluteValue K ℝ → ι) :
    (∏ w : InfinitePlace K, (A * Q ^ c w.1 (k w.1)) ^ w.mult)
      * ∏ w ∈ S₀, (A * Q ^ c w.1 (k w.1)) ^ (fun _ ↦ 1 : FinitePlace K → ℕ) w
      = A ^ (Height.totalWeight K + #S₀) * Q ^ weightAt S₀ c k := by
  rw [prod_mul_rpow_pow hQ univ (fun w : InfinitePlace K ↦ c w.1 (k w.1)) (fun w ↦ w.mult),
    prod_mul_rpow_pow hQ S₀ (fun w : FinitePlace K ↦ c w.1 (k w.1)) (fun _ ↦ 1),
    mul_mul_mul_comm, ← pow_add, ← Real.rpow_add hQ]
  refine congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_)
  · rw [← NumberField.totalWeight_eq_sum_mult K, Finset.sum_const, smul_eq_mul, mul_one]
  · rw [weightAt]
    simp only [Nat.cast_one, mul_one]
    exact congrArg₂ _ (Finset.sum_congr rfl fun w _ ↦ by ring) rfl

omit [Fintype ι] in



 
set_option maxHeartbeats 800000 in
theorem one_le_mul_mulHeight_rpow_weightAt {κ : Type*} [Finite κ] {Q : ℝ} (hQ : 1 ≤ Q) {D : K}
    (hD : D ≠ 0) {A : ℝ} (hA : 1 ≤ A) {ζ : κ → K} (hζ : ζ ≠ 0) {k : AbsoluteValue K ℝ → ι}
    (hI : ∀ w : InfinitePlace K, w D ≤ A * (⨆ i, w (ζ i)) * Q ^ c w.1 (k w.1))
    (hF : ∀ w ∈ S₀, w D ≤ A * (⨆ i, w (ζ i)) * Q ^ c w.1 (k w.1))
    (hO : ∀ w : FinitePlace K, w ∉ S₀ → w D ≤ ⨆ i, w (ζ i)) :
    (1 : ℝ) ≤ A ^ (Height.totalWeight K + #S₀) * Height.mulHeight ζ * Q ^ weightAt S₀ c k := by
  classical
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ i, v (ζ i) :=
    fun v ↦ Real.iSup_nonneg fun i ↦ v.nonneg _
  set g : FinitePlace K → ℝ := fun w ↦ if w ∈ S₀ then A * Q ^ c w.1 (k w.1) else 1 with hg
  have hgsub : Function.mulSupport g ⊆ (S₀ : Set (FinitePlace K)) := fun w hw ↦ by
    by_contra h
    exact hw (by simp only [g, ite_eq_right_iff]; exact fun h' ↦ absurd h' h)
  have hgsupp : g.HasFiniteMulSupport := S₀.finite_toSet.subset hgsub
  have hζsupp := FinitePlace.hasFiniteMulSupport_iSup hζ
  have hfin : ∀ w : FinitePlace K, w D ≤ g w * ⨆ i, w (ζ i) := fun w ↦ by
    by_cases hw : w ∈ S₀
    · simp only [g, hw, ↓reduceIte]
      exact (hF w hw).trans_eq (mul_right_comm _ _ _)
    · simp only [g, hw, ↓reduceIte, one_mul]
      exact hO w hw
  have hpf := NumberField.prod_abs_eq_one hD
  have h1 : (∏ w : InfinitePlace K, w D ^ w.mult)
      ≤ ∏ w : InfinitePlace K, ((A * Q ^ c w.1 (k w.1)) * ⨆ i, w (ζ i)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (w.1.nonneg _) _)
      fun w _ ↦ pow_le_pow_left₀ (w.1.nonneg _) ((hI w).trans_eq (mul_right_comm _ _ _)) _
  have h2 : (∏ᶠ w : FinitePlace K, w D) ≤ (∏ᶠ w, g w) * ∏ᶠ w : FinitePlace K, ⨆ i, w (ζ i) := by
    rw [← finprod_mul_distrib hgsupp hζsupp]
    exact finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hD) (fun w ↦ w.1.nonneg _)
      ((hgsupp.union hζsupp).subset (Function.mulSupport_mul _ _)) hfin
  have hgS : ∏ᶠ w, g w
      = ∏ w ∈ S₀, (A * Q ^ c w.1 (k w.1)) ^ (fun _ ↦ 1 : FinitePlace K → ℕ) w := by
    rw [finprod_eq_prod_of_mulSupport_subset g hgsub]
    exact Finset.prod_congr rfl fun w hw ↦ by simp [g, hw]
  have hsplit : ∏ w : InfinitePlace K, ((A * Q ^ c w.1 (k w.1)) * ⨆ i, w (ζ i)) ^ w.mult
      = (∏ w : InfinitePlace K, (A * Q ^ c w.1 (k w.1)) ^ w.mult)
        * ∏ w : InfinitePlace K, (⨆ i, w (ζ i)) ^ w.mult := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ ↦ mul_pow _ _ _
  have hpos : (0 : ℝ) ≤ ∏ w : InfinitePlace K, ((A * Q ^ c w.1 (k w.1)) * ⨆ i, w (ζ i)) ^ w.mult :=
    Finset.prod_nonneg fun w _ ↦ pow_nonneg (mul_nonneg (by positivity) (hnn w.1)) _
  have h3 := mul_le_mul h1 h2 (finprod_nonneg fun w ↦ w.1.nonneg _) hpos
  rw [hpf, hsplit, hgS] at h3
  rw [NumberField.mulHeight_eq hζ, mul_right_comm,
    ← prod_mul_rpow_eq_mul_rpow_weightAt hQ0 A k]
  refine h3.trans (le_of_eq ?_)
  ring

variable {n : ℕ} [LinearOrder ι]

omit [NumberField K] in



 
set_option maxHeartbeats 800000 in
theorem mem_span_vec_of_normal {V : Submodule K (ι → K)} {y : Fin n → ι → K}
    (hyli : LinearIndependent K y) (hyspan : Submodule.span K (Set.range y) = V)
    (hlk : 1 + n = Fintype.card ι) {ζ : ι → K} (hker : ∀ x, x ∈ V ↔ ζ ⬝ᵥ x = 0)
    {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) (T : Finset ι)
    (hT : ∀ i, i ∈ T ↔
      plucker n (fun j i' ↦ l i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0) :
    ζ ∈ Submodule.span K (Set.range fun i : {i : ι // i ∈ T} ↦ (l i.1).vec) := by
  classical
  have hinj : Function.Injective (LinearMap.pi l) := by
    obtain ⟨e, he⟩ := LinearMap.exists_inverse_forms hl
    exact fun x x' hx ↦ funext fun i ↦ by
      rw [← he x i, ← he x' i]
      exact congrArg (e i) hx
  have hy'li : LinearIndependent K (fun j i' ↦ l i' (y j)) := by
    have : (fun j ↦ (fun i' ↦ l i' (y j))) = (LinearMap.pi l) ∘ y := rfl
    rw [this]
    exact hyli.map' (LinearMap.pi l) (LinearMap.ker_eq_bot.mpr hinj)
  obtain ⟨d, hd0, hdker, hdsupp⟩ := Submodule.exists_normal hy'li rfl hlk
  set ζ' : ι → K := ∑ i, d i • (l i).vec with hζ'def
  have hζ'dot : ∀ x : ι → K, ζ' ⬝ᵥ x = d ⬝ᵥ (LinearMap.pi l x) := by
    intro x
    rw [hζ'def, sum_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_dotProduct, smul_eq_mul, Module.Dual.vec_dotProduct]
      rfl
  have hmapV : Submodule.span K (Set.range (fun j i' ↦ l i' (y j) : Fin n → ι → K))
      = Submodule.map (LinearMap.pi l) V := by
    rw [← hyspan, ← Submodule.span_image, ← Set.range_comp]
    rfl
  have hker' : ∀ x : ι → K, ζ' ⬝ᵥ x = 0 ↔ x ∈ V := by
    intro x
    rw [hζ'dot, ← hdker, hmapV]
    constructor
    · rintro ⟨z, hz, hzx⟩
      rwa [hinj hzx] at hz
    · exact fun hx ↦ ⟨x, hx, rfl⟩
  have hζ'0 : ζ' ≠ 0 := by
    intro h
    have hV : V = ⊤ := by
      refine eq_top_iff.mpr fun x _ ↦ (hker' x).mp ?_
      rw [h]
      simp
    have h1 : Module.finrank K V = n := by
      rw [← hyspan]
      exact (finrank_span_eq_card hyli).trans (Fintype.card_fin n)
    rw [hV, finrank_top, finrank_fintype_fun_eq_card] at h1
    omega
  obtain ⟨μ, hμ⟩ := exists_smul_eq_of_forall_dotProduct_eq_zero hζ'0
    fun x hx ↦ (hker x).mp ((hker' x).mp hx)
  refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun i ↦ μ * d i.1, ?_⟩
  rw [hμ, hζ'def, Finset.smul_sum]
  rw [Finset.sum_coe_sort T (fun i ↦ (μ * d i) • (l i).vec)]
  refine (Finset.sum_subset (Finset.subset_univ T) fun i _ hi ↦ ?_).trans
    (Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul])
  rw [(hdsupp i).mp (not_not.mp (fun hc ↦ hi ((hT i).mpr hc))), mul_zero, zero_smul]

variable [Nonempty ι] {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}


 
def patternSpace (S₀ : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι)) :
    Submodule K (ι → K) :=
  (⨅ w : InfinitePlace K,
      Submodule.span K (Set.range fun i : {i : ι // i ∈ p.1 w} ↦ (L w.1 i.1).vec))
    ⊓ ⨅ w : {w : FinitePlace K // w ∈ S₀},
      Submodule.span K (Set.range fun i : {i : ι // i ∈ p.2 w} ↦ (L w.1.1 i.1).vec)

omit [NumberField K] [Nonempty ι] in


 
set_option maxHeartbeats 800000 in
theorem apply_dotProduct_le_of_mem_span_vec (v : AbsoluteValue K ℝ) {l : ι → Dual K (ι → K)}
    (hl : LinearIndependent K l) (T : Finset ι) {ζ : ι → K}
    (hζ : ζ ∈ Submodule.span K (Set.range fun i : {i : ι // i ∈ T} ↦ (l i.1).vec)) (x : ι → K)
    {b : ℝ} (hb : 0 ≤ b) (hx : ∀ i ∈ T, v (l i x) ≤ b) :
    v (ζ ⬝ᵥ x) ≤ Fintype.card ι * invFormBound v l * (⨆ k, v (ζ k)) * b := by
  classical
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hζ
  set β' : ι → K := fun i ↦ if h : i ∈ T then β ⟨i, h⟩ else 0 with hβ'
  refine apply_dotProduct_le_of_forall_eq_sum v hl (T := T) (β := β')
    (fun i hi ↦ by simp [β', hi]) (fun x' ↦ ?_) x hb hx
  rw [← hβ, sum_dotProduct]
  have h1 : ∑ i : {i : ι // i ∈ T}, (β i • (l i.1).vec) ⬝ᵥ x' = ∑ i ∈ T, β' i * l i x' := by
    rw [← Finset.sum_coe_sort T (fun i ↦ β' i * l i x')]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_dotProduct, smul_eq_mul, Module.Dual.vec_dotProduct]
      simp [β', i.2]
  rw [h1]
  exact Finset.sum_subset (Finset.subset_univ T) fun i _ hi ↦ by simp [β', hi]

variable (S₀ L) in
 
def patternHeight
    (p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι)) : ℝ :=
  sInf ((fun ζ ↦ Height.mulHeight ζ) '' {ζ | ζ ∈ patternSpace S₀ L p ∧ ζ ≠ 0})

variable (S₀ L) in
open scoped Classical in

 
def patternHeightBound : ℝ :=
  ∑ p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι),
    max 1 (patternHeight S₀ L p)

variable (S₀ L) in
 
def patternConst : ℝ :=
  Fintype.card ι * (1 + ∑ w : InfinitePlace K, invFormBound w.1 (L w.1)
    + ∑ w : {w : FinitePlace K // w ∈ S₀}, invFormBound w.1.1 (L w.1.1))

omit [Nonempty ι] in
open scoped Classical in

 
set_option maxHeartbeats 800000 in
theorem exists_mem_patternSpace_mulHeight_le
    (p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι))
    (h : ∃ ξ ∈ patternSpace S₀ L p, ξ ≠ 0) :
    ∃ ζ ∈ patternSpace S₀ L p, ζ ≠ 0 ∧ Height.mulHeight ζ ≤ 2 * patternHeightBound S₀ L := by
  classical
  set U : Set ℝ := (fun ζ ↦ Height.mulHeight ζ) '' {ζ | ζ ∈ patternSpace S₀ L p ∧ ζ ≠ 0}
  have hUne : U.Nonempty := by
    obtain ⟨ξ, hξ, hξ0⟩ := h
    exact ⟨_, ξ, ⟨hξ, hξ0⟩, rfl⟩
  have hinf1 : 1 ≤ patternHeight S₀ L p :=
    le_csInf hUne (by rintro _ ⟨ζ, -, rfl⟩; exact Height.one_le_mulHeight _)
  obtain ⟨_, ⟨ζ, ⟨hζ, hζ0⟩, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hUne (lt_two_mul_self (by linarith) : patternHeight S₀ L p < _)
  refine ⟨ζ, hζ, hζ0, hlt.le.trans ?_⟩
  have hle : max 1 (patternHeight S₀ L p) ≤ patternHeightBound S₀ L :=
    Finset.single_le_sum (f := fun p ↦ max 1 (patternHeight S₀ L p))
      (fun p _ ↦ zero_le_one.trans (le_max_left _ _)) (Finset.mem_univ p)
  linarith [le_max_right 1 (patternHeight S₀ L p)]




 
set_option maxHeartbeats 800000 in
theorem exists_finite_forall_mem_of_weightAt_lt {n : ℕ} (hlk : 1 + n = Fintype.card ι)
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (𝒲 : Set (Submodule K (ι → K))) (C₄ : ℝ), 𝒲.Finite ∧
      𝒲.ncard ≤ 1 ∧
      C₄ = 4 * ((Height.totalWeight K + #S₀ : ℕ) * Real.log (patternConst S₀ L)
        + Real.log (2 * patternHeightBound S₀ L)) + 1 ∧
      ∀ Q : ℝ, 1 ≤ Q → C₄ / ε ≤ Real.log Q →
      ∀ y : Fin n → ι → K, LinearIndependent K y →
        (∀ j, y j ∈ approxDomain S₀ L c Q) →
        ∀ k : AbsoluteValue K ℝ → ι,
          (∀ (w : InfinitePlace K) (i : ι),
             plucker n (fun j i' ↦ L w.1 i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0 →
             c w.1 i ≤ c w.1 (k w.1)) →
          (∀ w ∈ S₀, ∀ i : ι,
             plucker n (fun j i' ↦ L w.1 i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0 →
             c w.1 i ≤ c w.1 (k w.1)) →
          weightAt S₀ c k < -ε / 4 →
          Submodule.span K (Set.range y) ∈ 𝒲 := by
  classical
  have hchoice : ∀ p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι),
      ∃ ζ : ι → K, (∃ ξ ∈ patternSpace S₀ L p, ξ ≠ 0) →
        ζ ∈ patternSpace S₀ L p ∧ ζ ≠ 0 ∧ Height.mulHeight ζ ≤ 2 * patternHeightBound S₀ L := by
    intro p
    by_cases h : ∃ ξ ∈ patternSpace S₀ L p, ξ ≠ 0
    · obtain ⟨ζ, hζ, hζ0, hH⟩ := exists_mem_patternSpace_mulHeight_le p h
      exact ⟨ζ, fun _ ↦ ⟨hζ, hζ0, hH⟩⟩
    · exact ⟨0, fun hc ↦ absurd hc h⟩
  choose ζ hdata using hchoice
  set m : ℕ := Height.totalWeight K + #S₀ with hm
  set A := patternConst S₀ L with hAdef
  set HB := patternHeightBound S₀ L with hHB
  have hIFB : ∀ v : AbsoluteValue K ℝ, LinearIndependent K (L v) → 0 ≤ invFormBound v (L v) :=
    fun v _ ↦ by rw [invFormBound]; positivity
  have hsumI : 0 ≤ ∑ w : InfinitePlace K, invFormBound w.1 (L w.1) :=
    Finset.sum_nonneg fun w _ ↦ hIFB _ (hLinf w)
  have hsumF : 0 ≤ ∑ w : {w : FinitePlace K // w ∈ S₀}, invFormBound w.1.1 (L w.1.1) :=
    Finset.sum_nonneg fun w _ ↦ hIFB _ (hLfin w.1 w.2)
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
  have hA1 : 1 ≤ A := by
    rw [hAdef, patternConst]
    nlinarith
  have hAI : ∀ w : InfinitePlace K, Fintype.card ι * invFormBound w.1 (L w.1) ≤ A := by
    intro w
    rw [hAdef, patternConst]
    have := Finset.single_le_sum (f := fun w : InfinitePlace K ↦ invFormBound w.1 (L w.1))
      (fun w _ ↦ hIFB _ (hLinf w)) (Finset.mem_univ w)
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hAF : ∀ w : {w : FinitePlace K // w ∈ S₀},
      Fintype.card ι * invFormBound w.1.1 (L w.1.1) ≤ A := by
    intro w
    rw [hAdef, patternConst]
    have := Finset.single_le_sum
      (f := fun w : {w : FinitePlace K // w ∈ S₀} ↦ invFormBound w.1.1 (L w.1.1))
      (fun w _ ↦ hIFB _ (hLfin w.1 w.2)) (Finset.mem_univ w)
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  
  set pat : (InfinitePlace K → ι) × ({w : FinitePlace K // w ∈ S₀} → ι) →
      (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι) :=
    fun k ↦ (fun w ↦ univ.filter fun i ↦ c w.1 i ≤ c w.1 (k.1 w),
      fun w ↦ univ.filter fun i ↦ c w.1.1 i ≤ c w.1.1 (k.2 w)) with hpat
  set pat' : (AbsoluteValue K ℝ → ι) →
      (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι) :=
    fun k ↦ pat (fun w ↦ k w.1, fun w ↦ k w.1.1) with hpat'
  
  
  set B : Set (AbsoluteValue K ℝ → ι) :=
    {k | weightAt S₀ c k < -ε / 4 ∧ ∃ ξ ∈ patternSpace S₀ L (pat' k), ξ ≠ 0} with hBdef
  refine ⟨if hB : B.Nonempty then {LinearMap.ker (Module.piEquiv ι K K (ζ (pat' hB.some)))}
      else ∅, 4 * ((m : ℝ) * Real.log A + Real.log (2 * HB)) + 1, ?_, ?_, rfl, ?_⟩
  · split_ifs
    · exact Set.finite_singleton _
    · exact Set.finite_empty
  · split_ifs
    · rw [Set.ncard_singleton]
    · rw [Set.ncard_empty]; exact zero_le_one
  intro Q hQ hQlarge y hyli hy k hkI hkF hbad
  have hQ0 : (0 : ℝ) < Q := by linarith
  set T : AbsoluteValue K ℝ → Finset ι := fun v ↦
    univ.filter fun i ↦ plucker n (fun j i' ↦ L v i' (y j))
      (Set.powersetCard.omitOne hlk i) ≠ 0 with hT
  set p₀ := pat' k with hp₀
  obtain ⟨ζQ, hζQ0, hζQker, -⟩ := Submodule.exists_normal hyli rfl hlk
  have hmemT : ∀ (v : AbsoluteValue K ℝ) (i : ι), i ∈ T v ↔
      plucker n (fun j i' ↦ L v i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0 := by
    intro v i
    rw [hT]
    simp
  
  have hspan : ∀ (v : AbsoluteValue K ℝ), (∀ i, i ∈ T v → c v i ≤ c v (k v)) →
      LinearIndependent K (L v) →
      ζQ ∈ Submodule.span K (Set.range
        fun i : {i : ι // i ∈ univ.filter fun i ↦ c v i ≤ c v (k v)} ↦ (L v i.1).vec) := by
    intro v hkv hv
    refine Submodule.span_mono ?_ (mem_span_vec_of_normal hyli rfl hlk hζQker hv (T v) (hmemT v))
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hkv i.1 i.2⟩⟩, rfl⟩
  have hζQU : ζQ ∈ patternSpace S₀ L p₀ := by
    refine ⟨Submodule.mem_iInf _ |>.mpr fun w ↦ ?_, Submodule.mem_iInf _ |>.mpr fun w ↦ ?_⟩
    · exact hspan w.1 (fun i hi ↦ hkI w i ((hmemT w.1 i).mp hi)) (hLinf w)
    · exact hspan w.1.1 (fun i hi ↦ hkF w.1 w.2 i ((hmemT w.1.1 i).mp hi)) (hLfin w.1 w.2)
  
  have hB : B.Nonempty := ⟨k, hbad, ζQ, hζQU, hζQ0⟩
  set k₀ := hB.some with hk₀def
  have hk₀ : k₀ ∈ B := hB.some_mem
  set p₁ := pat' k₀ with hp₁
  obtain ⟨hζU, hζ0, hζH⟩ := hdata p₁ hk₀.2
  have hvanish : ∀ j, ζ p₁ ⬝ᵥ y j = 0 := by
    intro j
    by_contra hne
    have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ i, v (ζ p₁ i) :=
      fun v ↦ Real.iSup_nonneg fun i ↦ v.nonneg _
    have hI : ∀ w : InfinitePlace K,
        w (ζ p₁ ⬝ᵥ y j) ≤ A * (⨆ i, w (ζ p₁ i)) * Q ^ c w.1 (k₀ w.1) := by
      intro w
      refine (apply_dotProduct_le_of_mem_span_vec w.1 (hLinf w) _
        (Submodule.mem_iInf _ |>.mp hζU.1 w) (y j) (b := Q ^ c w.1 (k₀ w.1))
        (Real.rpow_nonneg hQ0.le _)
        fun i hi ↦ ?_).trans ?_
      · exact le_trans ((hy j).1 w i)
          (Real.rpow_le_rpow_of_exponent_le hQ (Finset.mem_filter.1 hi).2)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hAI w) (hnn w.1))
          (Real.rpow_nonneg hQ0.le _)
    have hF : ∀ w ∈ S₀, w (ζ p₁ ⬝ᵥ y j) ≤ A * (⨆ i, w (ζ p₁ i)) * Q ^ c w.1 (k₀ w.1) := by
      intro w hw
      refine (apply_dotProduct_le_of_mem_span_vec w.1 (hLfin w hw) _
        (Submodule.mem_iInf _ |>.mp hζU.2 ⟨w, hw⟩) (y j) (b := Q ^ c w.1 (k₀ w.1))
        (Real.rpow_nonneg hQ0.le _)
        fun i hi ↦ ?_).trans ?_
      · exact le_trans ((hy j).2.1 w hw i)
          (Real.rpow_le_rpow_of_exponent_le hQ (Finset.mem_filter.1 hi).2)
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hAF ⟨w, hw⟩) (hnn w.1)) (Real.rpow_nonneg hQ0.le _)
    have hO : ∀ w : FinitePlace K, w ∉ S₀ → w (ζ p₁ ⬝ᵥ y j) ≤ ⨆ i, w (ζ p₁ i) := by
      intro w hw
      rw [dotProduct]
      refine AbsoluteValue.apply_sum_le_of_le_of_isNonarchimedean (fun a b ↦ w.add_le a b)
        univ _ (hnn w.1) fun i _ ↦ ?_
      rw [map_mul]
      have h1 : w (ζ p₁ i) ≤ ⨆ i, w (ζ p₁ i) := Finite.le_ciSup_of_le i le_rfl
      have hmul := mul_le_mul h1 ((hy j).2.2 w hw i) (w.1.nonneg _) (hnn w.1)
      rwa [mul_one] at hmul
    have hone := one_le_mul_mulHeight_rpow_weightAt (c := c) hQ hne hA1 hζ0 hI hF hO
    have hstep : Q ^ weightAt S₀ c k₀ ≤ Q ^ (-ε / 4) :=
      Real.rpow_le_rpow_of_exponent_le hQ hk₀.1.le
    have hApos : (0 : ℝ) < A ^ m := pow_pos (by linarith) _
    have hH1 : (1 : ℝ) ≤ Height.mulHeight (ζ p₁) := Height.one_le_mulHeight _
    have hHB : (0 : ℝ) < 2 * HB := by linarith
    have h2 : (1 : ℝ) ≤ A ^ m * (2 * HB) * Q ^ (-ε / 4) :=
      le_trans hone (mul_le_mul (mul_le_mul_of_nonneg_left hζH hApos.le) hstep
        (Real.rpow_nonneg hQ0.le _) (mul_nonneg hApos.le hHB.le))
    have h3 : Q ^ (ε / 4) ≤ A ^ m * (2 * HB) := by
      rw [show (-ε / 4 : ℝ) = -(ε / 4) by ring, Real.rpow_neg hQ0.le] at h2
      have hp : (0 : ℝ) < Q ^ (ε / 4) := Real.rpow_pos_of_pos hQ0 _
      have hmul := mul_le_mul_of_nonneg_right h2 hp.le
      rwa [one_mul, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one] at hmul
    have h4 : (ε / 4) * Real.log Q ≤ (m : ℝ) * Real.log A + Real.log (2 * HB) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hQ0 (ε / 4)) h3
      rwa [Real.log_rpow hQ0, Real.log_mul hApos.ne' hHB.ne', Real.log_pow] at this
    have h5 : (4 * ((m : ℝ) * Real.log A + Real.log (2 * HB)) + 1) / ε ≤ Real.log Q := hQlarge
    rw [div_le_iff₀ hε] at h5
    nlinarith
  have hVrank : Module.finrank K (Submodule.span K (Set.range y)) = n :=
    (finrank_span_eq_card hyli).trans (Fintype.card_fin n)
  have hle : Submodule.span K (Set.range y) ≤ LinearMap.ker (Module.piEquiv ι K K (ζ p₁)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul]
    have := hvanish j
    rw [dotProduct_comm] at this
    simpa [dotProduct] using this
  have hlt : Module.finrank K (LinearMap.ker (Module.piEquiv ι K K (ζ p₁))) < Fintype.card ι := by
    have hne : Module.piEquiv ι K K (ζ p₁) ≠ 0 := by
      simpa using (Module.piEquiv ι K K).map_eq_zero_iff.not.mpr hζ0
    have := Submodule.finrank_lt (K := K) (V := ι → K)
      (s := LinearMap.ker (Module.piEquiv ι K K (ζ p₁))) (by rwa [Ne, LinearMap.ker_eq_top])
    rwa [finrank_fintype_fun_eq_card] at this
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [hVrank]; omega)
  simp only [hB, ↓reduceDIte, Set.mem_singleton_iff]
  exact heq

end NumberField
end
end
section BaysRootTmp_233_617
open NumberField
open Finset Module exteriorPower Matrix Real NumberField Height
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
  {S₀ : Finset (FinitePlace K)} {c : AbsoluteValue K ℝ → ι → ℝ}
variable {n : ℕ} [LinearOrder ι]
variable [Nonempty ι] {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
set_option maxHeartbeats 800000 in
omit [NumberField K] [Nonempty ι] in
theorem Set.powersetCard.omitOne_surjective {n : ℕ} (hlk : 1 + n = Fintype.card ι) :
    Function.Surjective (Set.powersetCard.omitOne (ι := ι) hlk) := fun s ↦
  ⟨Set.powersetCard.ofSingleton.symm (Set.powersetCard.compl hlk s), by
    rw [Set.powersetCard.omitOne, Equiv.apply_symm_apply, Equiv.symm_apply_apply]⟩





 
end BaysRootTmp_233_617
section
section
open Finset Module exteriorPower Matrix Real NumberField Height
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
  {S₀ : Finset (FinitePlace K)} {c : AbsoluteValue K ℝ → ι → ℝ}
variable {n : ℕ} [LinearOrder ι]
variable [Nonempty ι] {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}

set_option maxHeartbeats 800000 in
theorem exists_finite_forall_logHeight_approxSpan {n : ℕ} (hlk : 1 + n = Fintype.card ι)
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight S₀ c ≤ -ε / 2) :
    ∃ (𝒲 : Set (Submodule K (ι → K))) (C₄ C₅ C₆ : ℝ), 𝒲.Finite ∧
      𝒲.ncard ≤ 1 ∧
      C₄ = 4 * ((Height.totalWeight K + #S₀ : ℕ) * Real.log (patternConst S₀ L)
        + Real.log (2 * patternHeightBound S₀ L)) + 1 ∧
      C₅ = |((Fintype.card (InfinitePlace K) + #S₀ : ℕ) : ℝ) * Real.log (normalKappa n S₀ L)⁻¹
        + (Height.totalWeight K : ℝ) * Real.log n.factorial| ∧
      ∀ Q : ℝ, 1 ≤ Q → C₄ / ε ≤ Real.log Q →
        Module.finrank K (approxSpan S₀ L c Q) = n →
          approxSpan S₀ L c Q ∈ 𝒲 ∨
            (ε * Real.log Q / (4 * (Fintype.card (InfinitePlace K) + #S₀ : ℕ))
                  - C₅ ≤ (approxSpan S₀ L c Q).logHeight ∧
              (approxSpan S₀ L c Q).logHeight
                ≤ (n : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * cMax c w.1
                    + ∑ w ∈ S₀, cMax c w.1) * Real.log Q + C₆) := by
  classical
  obtain ⟨𝒲, C₄, h𝒲fin, h𝒲card, hC₄eq, hexc⟩ :=
    exists_finite_forall_mem_of_weightAt_lt (c := c) hlk hLinf hLfin hε
  obtain ⟨C₆, hC₆1, hC₆⟩ := exists_one_le_forall_mulHeight_plucker_le (c := c) hLinf hLfin
  obtain ⟨κ, hκ0, hκeq, hκ⟩ := exists_pos_forall_prod_le (c := c) hlk hLinf hLfin
  set NS : ℕ := Fintype.card (InfinitePlace K) + #S₀ with hNS
  have hNS1 : 1 ≤ NS := by
    have : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
    omega
  refine ⟨𝒲, C₄, |(NS : ℝ) * Real.log κ⁻¹
      + (Height.totalWeight K : ℝ) * Real.log n.factorial|, Real.log C₆, h𝒲fin, h𝒲card, hC₄eq,
      by rw [hκeq], ?_⟩
  intro Q hQ hQlarge hrank
  have hQ0 : (0 : ℝ) < Q := by linarith
  obtain ⟨y, hymem, hyli, hyspan⟩ :=
    Submodule.exists_linearIndependent_fin (s := approxDomain S₀ L c Q) (n := n) hrank
  have hVeq : Submodule.span K (Set.range y) = approxSpan S₀ L c Q := hyspan
  have hHeq : (approxSpan S₀ L c Q).logHeight = Real.log (Height.mulHeight (plucker n y)) := by
    rw [← hVeq, Submodule.logHeight_eq_log_mulHeight, Submodule.mulHeight_span_range hyli]
  set H := Height.mulHeight (plucker n y) with hHdef
  have hH1 : 1 ≤ H := Height.one_le_mulHeight _
  have hH0 : (0 : ℝ) < H := by linarith
  
  have hupper : (approxSpan S₀ L c Q).logHeight
      ≤ (n : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * cMax c w.1
          + ∑ w ∈ S₀, cMax c w.1) * Real.log Q + Real.log C₆ := by
    rw [hHeq]
    refine le_trans (Real.log_le_log hH0 (hC₆ Q hQ y hyli hymem)) (le_of_eq ?_)
    rw [Real.log_mul (by linarith) (by positivity), Real.log_rpow hQ0]
    ring
  
  set T : AbsoluteValue K ℝ → Finset ι := fun v ↦
    univ.filter fun i ↦ plucker n (fun j i' ↦ L v i' (y j))
      (Set.powersetCard.omitOne hlk i) ≠ 0 with hT
  have hmemT : ∀ (v : AbsoluteValue K ℝ) (i : ι), i ∈ T v ↔
      plucker n (fun j i' ↦ L v i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0 := by
    intro v i
    rw [hT]
    simp
  have hTne : ∀ v : AbsoluteValue K ℝ, LinearIndependent K (L v) → (T v).Nonempty := by
    intro v hv
    obtain ⟨e, he⟩ := LinearMap.exists_inverse_forms hv
    have hinj : Function.Injective (LinearMap.pi (L v)) := fun x x' hx ↦
      funext fun i ↦ by rw [← he x i, ← he x' i]; exact congrArg (e i) hx
    have hy'li : LinearIndependent K (fun j i' ↦ L v i' (y j)) := by
      have hcomp : (fun j ↦ (fun i' ↦ L v i' (y j))) = (LinearMap.pi (L v)) ∘ y := rfl
      rw [hcomp]
      exact hyli.map' (LinearMap.pi (L v)) (LinearMap.ker_eq_bot.mpr hinj)
    obtain ⟨s, hs⟩ := Function.ne_iff.mp (plucker_ne_zero hy'li)
    obtain ⟨i, rfl⟩ := Set.powersetCard.omitOne_surjective hlk s
    exact ⟨i, (hmemT v i).mpr (by simpa using hs)⟩
  have hex : ∀ v : AbsoluteValue K ℝ, ∃ i : ι,
      ((T v).Nonempty → i ∈ T v) ∧ ∀ i' ∈ T v, c v i' ≤ c v i := by
    intro v
    by_cases h : (T v).Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (T v) (c v) h
      exact ⟨i, fun _ ↦ hi, hmax⟩
    · exact ⟨Classical.ofNonempty, fun hc ↦ absurd hc h, fun i' hi' ↦ absurd ⟨i', hi'⟩ h⟩
  choose k hkmem hkmax using hex
  rcases lt_or_ge (weightAt S₀ c k) (-ε / 4) with hbad | hgood
  · exact Or.inl (hVeq ▸ hexc Q hQ hQlarge y hyli hymem k
      (fun w i hi ↦ hkmax w.1 i ((hmemT w.1 i).mpr hi))
      (fun w _ i hi ↦ hkmax w.1 i ((hmemT w.1 i).mpr hi)) hbad)
  · refine Or.inr ⟨?_, hupper⟩
    have hsI : ∀ w : InfinitePlace K,
        plucker n (fun j i ↦ L w.1 i (y j)) (Set.powersetCard.omitOne hlk (k w.1)) ≠ 0 :=
      fun w ↦ (hmemT w.1 (k w.1)).mp (hkmem w.1 (hTne w.1 (hLinf w)))
    have hsF : ∀ w ∈ S₀,
        plucker n (fun j i ↦ L w.1 i (y j)) (Set.powersetCard.omitOne hlk (k w.1)) ≠ 0 :=
      fun w hw ↦ (hmemT w.1 (k w.1)).mp (hkmem w.1 (hTne w.1 (hLfin w hw)))
    have hlow := hκ y hyli hymem (fun v ↦ Set.powersetCard.omitOne hlk (k v)) hsI hsF
    have hup := prod_apply_plucker_pi_le (c := c) hlk hQ hymem k
    have hchain : κ ^ NS * H
        ≤ H ^ NS * ((n.factorial : ℝ) ^ Height.totalWeight K * Q ^ (-ε / 4)) := by
      refine le_trans hlow (mul_le_mul_of_nonneg_left (le_trans hup ?_) (pow_nonneg hH0.le _))
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ ?_) (by positivity)
      linarith
    have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    have hlog := Real.log_le_log (by positivity) hchain
    rw [Real.log_mul (by positivity) (by linarith), Real.log_pow,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_rpow hQ0] at hlog
    have hLH : (0 : ℝ) ≤ Real.log H := Real.log_nonneg hH1
    have hLn : (0 : ℝ) ≤ Real.log (n.factorial : ℝ) := Real.log_nonneg hfac
    have hNSr : (1 : ℝ) ≤ (NS : ℝ) := by exact_mod_cast hNS1
    set C₅ := |(NS : ℝ) * Real.log κ⁻¹
      + (Height.totalWeight K : ℝ) * Real.log n.factorial| with hC₅def
    have hC₅ : (NS : ℝ) * (-Real.log κ)
        + (Height.totalWeight K : ℝ) * Real.log n.factorial ≤ C₅ := by
      rw [hC₅def, ← Real.log_inv κ]
      exact le_abs_self _
    have hC₅0 : (0 : ℝ) ≤ C₅ := abs_nonneg _
    have hkey : (0 : ℝ) ≤ C₅ * ((NS : ℝ) - 1) := mul_nonneg hC₅0 (by linarith)
    rw [hHeq, div_sub' (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [hlog, hLH, hLn, hNSr, hC₅, hC₅0, hkey]

end NumberField
end
end
end BaysSec_233

section BaysSec_234




 



































































 

 public section

open Finset Module Set

namespace Finset

variable {κ : Type*}




 
set_option maxHeartbeats 800000 in
theorem exists_powersetCard_forall_le (B : Finset κ) (n : ℕ) (hn : n ≤ B.card) (t : κ → ℝ) :
    ∃ T ∈ B.powersetCard n, ∀ k ∈ B, k ∉ T → ∀ i ∈ T, t i ≤ t k := by
  classical
  obtain ⟨T, hT, hmin⟩ := (B.powersetCard n).exists_min_image (fun T ↦ ∑ k ∈ T, t k)
    (Finset.powersetCard_nonempty.2 hn)
  refine ⟨T, hT, fun k hkB hkT i hiT ↦ ?_⟩
  obtain ⟨hTB, hTc⟩ := Finset.mem_powersetCard.1 hT
  have hkerase : k ∉ T.erase i := fun h ↦ hkT (Finset.mem_of_mem_erase h)
  have hn1 : 1 ≤ n := by
    rw [← hTc]
    exact Finset.card_pos.2 ⟨i, hiT⟩
  have hT' : insert k (T.erase i) ∈ B.powersetCard n := by
    refine Finset.mem_powersetCard.2 ⟨Finset.insert_subset hkB
      ((Finset.erase_subset _ _).trans hTB), ?_⟩
    rw [Finset.card_insert_of_notMem hkerase, Finset.card_erase_of_mem hiT, hTc]
    omega
  have hsum := hmin _ hT'
  rw [Finset.sum_insert hkerase, Finset.sum_erase_eq_sub hiT] at hsum
  linarith

end Finset

namespace Module.Dual

variable {F : Type*} [Field F] {ι κ : Type*}



 
def IsGeneralPosition (F : Type*) [Field F] {ι κ : Type*} (B : Finset κ)
    (M : κ → Dual F (ι → F)) : Prop :=
  ∀ s ⊆ B, s.card ≤ Nat.card ι → LinearIndependent F fun k : s ↦ M k



 
set_option maxHeartbeats 800000 in
theorem IsGeneralPosition.of_linearIndependent (B : Finset κ) {M : κ → Dual F (ι → F)}
    (hM : LinearIndependent F M) : IsGeneralPosition F B M :=
  fun _ _ _ ↦ hM.comp _ Subtype.val_injective



 
def extendProj (M : κ → Dual F (ι → F)) : κ ⊕ ι → Dual F (ι → F) :=
  Sum.elim M fun j ↦ LinearMap.proj j

 
@[simp] theorem extendProj_inl (M : κ → Dual F (ι → F)) (k : κ) :
    extendProj M (Sum.inl k) = M k := rfl

 
@[simp] theorem extendProj_inr (M : κ → Dual F (ι → F)) (j : ι) :
    extendProj M (Sum.inr j) = LinearMap.proj j := rfl


 
set_option maxHeartbeats 800000 in
theorem span_range_proj_eq_top [Finite ι] :
    Submodule.span F (Set.range fun j : ι ↦ (LinearMap.proj j : Dual F (ι → F))) = ⊤ := by
  have _i : Fintype ι := Fintype.ofFinite ι
  classical
  refine top_unique fun f _ ↦ ?_
  have hf : f = ∑ k, f (Pi.single k 1) • (LinearMap.proj k : Dual F (ι → F)) := by
    refine LinearMap.ext fun x ↦ ?_
    rw [Module.Dual.apply_eq_sum f x]
    simp [mul_comm]
  rw [hf]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)



 
set_option maxHeartbeats 800000 in
theorem exists_index_extendProj [Finite ι] (B : Finset κ)
    (M : κ → Dual F (ι → F)) (hind : LinearIndependent F fun k : B ↦ M k) :
    ∃ f : ι → κ ⊕ ι, (∀ k ∈ B, ∃ i, f i = Sum.inl k) ∧ (∀ i k, f i = Sum.inl k → k ∈ B) ∧
      LinearIndependent F fun i ↦ extendProj M (f i) := by
  have _i : Fintype ι := Fintype.ofFinite ι
  classical
  set s : Set (Dual F (ι → F)) := Set.range fun k : B ↦ M k with hs_def
  set r : Set (Dual F (ι → F)) := Set.range fun j : ι ↦ (LinearMap.proj j : Dual F (ι → F))
    with hr_def
  have hs : LinearIndepOn F id s := hind.linearIndepOn_id
  have hst : s ⊆ s ∪ r := Set.subset_union_left
  have ht : ⊤ ≤ Submodule.span F (s ∪ r) := by
    rw [← span_range_proj_eq_top (F := F) (ι := ι)]
    exact Submodule.span_mono Set.subset_union_right
  set bs : Set (Dual F (ι → F)) := hs.extend hst with hbs_def
  have hsub : s ⊆ bs := hs.subset_extend hst
  have hsupset : bs ⊆ s ∪ r := hs.extend_subset hst
  set b : Module.Basis bs F (Dual F (ι → F)) := Module.Basis.extendLe hs hst ht with hb_def
  have hbcoe : ⇑b = ((↑) : bs → Dual F (ι → F)) := Module.Basis.coe_extendLe hs hst ht
  have e : (bs : Type _) ≃ ι := b.indexEquiv (Pi.basisFun F ι).dualBasis
  have hpick : ∀ z : bs, ∃ p : κ ⊕ ι, extendProj M p = (z : Dual F (ι → F)) ∧
      (∀ k, p = Sum.inl k → k ∈ B) ∧ ((z : Dual F (ι → F)) ∈ s → ∃ k, p = Sum.inl k) := by
    intro z
    by_cases hzs : (z : Dual F (ι → F)) ∈ s
    · obtain ⟨k, hk⟩ := hzs
      exact ⟨Sum.inl k.1, hk, fun k' hk' ↦ by
        rw [Sum.inl.injEq] at hk'; exact hk' ▸ k.2, fun _ ↦ ⟨k.1, rfl⟩⟩
    · rcases hsupset z.2 with h | h
      · exact absurd h hzs
      · obtain ⟨j, hj⟩ := h
        exact ⟨Sum.inr j, hj, fun k' hk' ↦ by simp at hk', fun h' ↦ absurd h' hzs⟩
  choose φ hφ1 hφ2 hφ3 using hpick
  refine ⟨fun i ↦ φ (e.symm i), ?_, fun i k hik ↦ hφ2 _ k hik, ?_⟩
  · intro k hk
    have hks : M k ∈ s := ⟨⟨k, hk⟩, rfl⟩
    set z : bs := ⟨M k, hsub hks⟩ with hz_def
    obtain ⟨k', hk'⟩ := hφ3 z (by rw [hz_def]; exact hks)
    have hMk : M k' = M k := by
      have := hφ1 z
      rw [hk'] at this
      simpa [hz_def] using this
    have hk'B : k' ∈ B := hφ2 z k' hk'
    have : (⟨k', hk'B⟩ : B) = ⟨k, hk⟩ := hind.injective hMk
    refine ⟨e z, ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [hk']
    exact congrArg Sum.inl (congrArg Subtype.val this)
  · have hval : (fun i ↦ extendProj M (φ (e.symm i)))
        = (fun z : bs ↦ (z : Dual F (ι → F))) ∘ e.symm := by
      funext i
      exact hφ1 _
    rw [hval]
    exact (hbcoe ▸ b.linearIndependent).comp _ e.symm.injective



 
set_option maxHeartbeats 800000 in
theorem prod_comp_le_prod_inl [Fintype ι] (B : Finset κ) {f : ι → κ ⊕ ι}
    (hinj : Function.Injective f) (h1 : ∀ k ∈ B, ∃ i, f i = Sum.inl k)
    (h2 : ∀ i k, f i = Sum.inl k → k ∈ B) (t : κ ⊕ ι → ℝ) (hnn : ∀ p, 0 ≤ t p)
    (hle : ∀ j, t (Sum.inr j) ≤ 1) :
    ∏ i, t (f i) ≤ ∏ k ∈ B, t (Sum.inl k) := by
  classical
  have hEq : ∏ i, t (f i) = ∏ p ∈ (Finset.univ : Finset ι).image f, t p :=
    (Finset.prod_image fun a _ b _ h ↦ hinj h).symm
  have hsub : B.image Sum.inl ⊆ (Finset.univ : Finset ι).image f := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨i, hi⟩ := h1 k hk
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩
  have hrest : ∏ p ∈ ((Finset.univ : Finset ι).image f) \ (B.image Sum.inl), t p ≤ 1 := by
    refine Finset.prod_le_one₀ (fun p _ ↦ hnn p) fun p hp ↦ ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.1 hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp1
    rcases hd : f i with k | j
    · exact absurd (Finset.mem_image.2 ⟨k, h2 i k hd, rfl⟩) (hd ▸ hp2)
    · exact hle j
  have hfin : ∏ k ∈ B, t (Sum.inl k) = ∏ p ∈ B.image Sum.inl, t p :=
    (Finset.prod_image fun a _ b _ h ↦ Sum.inl_injective h).symm
  have h0 : 0 ≤ ∏ p ∈ B.image Sum.inl, t p := Finset.prod_nonneg fun p _ ↦ hnn p
  rw [hEq, hfin, ← Finset.prod_sdiff hsub]
  have := mul_le_mul_of_nonneg_right hrest h0
  rwa [one_mul] at this








 
set_option maxHeartbeats 800000 in
theorem exists_one_le_forall_exists_index_prod_le [Fintype ι] [Nonempty ι]
    (W : AbsoluteValue F ℝ) (B : Finset κ) (M : κ → Dual F (ι → F))
    (hgp : IsGeneralPosition F B M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y : ι → F, y ≠ 0 → ∃ f : ι → κ ⊕ ι,
      LinearIndependent F (fun i ↦ extendProj M (f i)) ∧
      (∏ i, W (extendProj M (f i) y) / ⨆ j, W (y j))
        ≤ C * ∏ k ∈ B, W (M k y) / ⨆ j, W (y j) := by
  classical
  by_cases hcard : Fintype.card ι ≤ B.card
  · have hex : ∀ T : Finset κ, ∃ c : ℝ, 1 ≤ c ∧ (T ⊆ B → T.card = Fintype.card ι →
        ∀ (z : ι → F) (a : ℝ), 0 ≤ a → (∀ k ∈ T, W (M k z) ≤ a) → ∀ j, W (z j) ≤ c * a) := by
      intro T
      by_cases hT : T ⊆ B ∧ T.card = Fintype.card ι
      · obtain ⟨hTB, hTc⟩ := hT
        have hcardT : Fintype.card ι = Fintype.card T := by rw [Fintype.card_coe, hTc]
        set eT := Fintype.equivOfCardEq hcardT with heT
        have hli : LinearIndependent F fun i : ι ↦ M (eT i : κ) :=
          (hgp T hTB (by rw [Nat.card_eq_fintype_card]; exact hTc.le)).comp _ eT.injective
        obtain ⟨c, hc1, -, hc⟩ := NumberField.exists_one_le_forall_apply_le W hli
        exact ⟨c, hc1, fun _ _ z a ha hle j ↦ hc z a ha (fun i ↦ hle _ (eT i).2) j⟩
      · exact ⟨1, le_refl 1, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hT⟩
    choose BT hBT1 hBT using hex
    obtain ⟨C, hC1, hC⟩ := Finset.exists_one_le_forall_le (B.powersetCard (Fintype.card ι))
      fun T ↦ BT T ^ B.card
    refine ⟨C, hC1, fun y hy ↦ ?_⟩
    set d : ℝ := ⨆ j, W (y j) with hd_def
    have hdpos : 0 < d := by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy
      exact lt_of_lt_of_le (W.pos hj₀) (Finite.le_ciSup_of_le j₀ le_rfl)
    obtain ⟨T, hTmem, hTmin⟩ := Finset.exists_powersetCard_forall_le B (Fintype.card ι) hcard
      fun k ↦ W (M k y) / d
    obtain ⟨hTB, hTc⟩ := Finset.mem_powersetCard.1 hTmem
    have hcardT : Fintype.card ι = Fintype.card T := by rw [Fintype.card_coe, hTc]
    set eT := Fintype.equivOfCardEq hcardT with heT
    refine ⟨fun i ↦ Sum.inl (eT i : κ),
      (hgp T hTB (by rw [Nat.card_eq_fintype_card]; exact hTc.le)).comp _ eT.injective, ?_⟩
    have hTne : T.Nonempty := Finset.card_pos.1 (by rw [hTc]; exact Fintype.card_pos)
    obtain ⟨k₀, hk₀T, hk₀⟩ := T.exists_max_image (fun k ↦ W (M k y)) hTne
    have hBTpos : (0 : ℝ) < BT T := lt_of_lt_of_le zero_lt_one (hBT1 T)
    have hdle : d ≤ BT T * W (M k₀ y) :=
      Real.iSup_le (hBT T hTB hTc y (W (M k₀ y)) (W.nonneg _) fun k hk ↦ hk₀ k hk)
        (by positivity)
    have hk₀lb : 1 / BT T ≤ W (M k₀ y) / d := by
      rw [div_le_div_iff₀ hBTpos hdpos, one_mul, mul_comm]
      exact hdle
    have hlow : ∀ k ∈ B \ T, 1 / BT T ≤ W (M k y) / d := by
      intro k hk
      obtain ⟨hkB, hkT⟩ := Finset.mem_sdiff.1 hk
      exact le_trans hk₀lb (hTmin k hkB hkT k₀ hk₀T)
    have hinv1 : 1 / BT T ≤ 1 := by
      rw [div_le_one hBTpos]; exact hBT1 T
    have hprodBT : (1 / BT T) ^ B.card ≤ ∏ k ∈ B \ T, W (M k y) / d := by
      calc (1 / BT T) ^ B.card ≤ (1 / BT T) ^ (B \ T).card :=
            pow_le_pow_of_le_one (by positivity) hinv1 (Finset.card_le_card Finset.sdiff_subset)
        _ = ∏ _k ∈ B \ T, (1 / BT T) := (Finset.prod_const _).symm
        _ ≤ ∏ k ∈ B \ T, W (M k y) / d := Finset.prod_le_prod₀ (fun k _ ↦ by positivity) hlow
    have hlhs : ∏ i, W (extendProj M (Sum.inl (eT i : κ)) y) / d = ∏ k ∈ T, W (M k y) / d := by
      rw [← Finset.prod_coe_sort T fun k ↦ W (M k y) / d]
      exact Fintype.prod_equiv eT _ _ fun i ↦ rfl
    have hTnn : 0 ≤ ∏ k ∈ T, W (M k y) / d := Finset.prod_nonneg fun k _ ↦ by positivity
    have hone : 1 ≤ C * ∏ k ∈ B \ T, W (M k y) / d := by
      have h2 : BT T ^ B.card * (1 / BT T) ^ B.card = 1 := by
        rw [← mul_pow, mul_one_div, div_self hBTpos.ne', one_pow]
      calc (1 : ℝ) = BT T ^ B.card * (1 / BT T) ^ B.card := h2.symm
        _ ≤ C * ∏ k ∈ B \ T, W (M k y) / d :=
            mul_le_mul (hC T hTmem) hprodBT (by positivity) (by linarith)
    rw [hlhs, ← Finset.prod_sdiff hTB]
    calc ∏ k ∈ T, W (M k y) / d = 1 * ∏ k ∈ T, W (M k y) / d := (one_mul _).symm
      _ ≤ (C * ∏ k ∈ B \ T, W (M k y) / d) * ∏ k ∈ T, W (M k y) / d :=
          mul_le_mul_of_nonneg_right hone hTnn
      _ = C * ((∏ k ∈ B \ T, W (M k y) / d) * ∏ k ∈ T, W (M k y) / d) := by ring
  · have hcard' : B.card < Fintype.card ι := Nat.lt_of_not_le hcard
    obtain ⟨f, hf1, hf2, hf3⟩ := exists_index_extendProj B M
      (hgp B (Finset.Subset.refl B) (by rw [Nat.card_eq_fintype_card]; exact hcard'.le))
    refine ⟨1, le_refl 1, fun y hy ↦ ⟨f, hf3, ?_⟩⟩
    rw [one_mul]
    have hinj : Function.Injective f := fun i i' h ↦ hf3.injective (congrArg (extendProj M) h)
    refine prod_comp_le_prod_inl B hinj hf1 hf2 (fun p ↦ W (extendProj M p y) / ⨆ j, W (y j))
      (fun p ↦ div_nonneg (W.nonneg _) (Real.iSup_nonneg fun j ↦ W.nonneg _)) fun j ↦ ?_
    rw [extendProj_inr, LinearMap.proj_apply]
    exact div_le_one_of_le₀ (Finite.le_ciSup_of_le j le_rfl)
      (Real.iSup_nonneg fun j ↦ W.nonneg _)

end Module.Dual
end
end BaysSec_234

section BaysSec_235




 






















































 

 public section

open Finset Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace

open scoped Pointwise

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Nonempty ι]
  {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}

variable (Sfin L) in

 
noncomputable def pointHeightConst [Fintype ι] : ℝ :=
  ((1 + ∑ w : InfinitePlace K, invFormBound w.1 (L w.1)) *
    (1 + ∑ v : {v : FinitePlace K // v ∈ Sfin}, invFormBound v.1.1 (L v.1.1))) ^
      (finrank ℚ K + #Sfin)



 
set_option maxHeartbeats 800000 in
theorem exists_pos_forall_one_le_mul_pow_rpow [Fintype ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) :
    ∃ A : ℝ, 0 < A ∧ A = pointHeightConst Sfin L ∧
      ∀ Q t : ℝ, 1 ≤ Q → 0 < t → ∀ x : ι → K, x ≠ 0 →
      (∀ (w : InfinitePlace K) (i : ι), w (L w.1 i x) ≤ t * Q ^ c w.1 i) →
      (∀ v ∈ Sfin, ∀ i : ι, v (L v.1 i x) ≤ Q ^ c v.1 i) →
      (∀ v : FinitePlace K, v ∉ Sfin → ∀ j : ι, v (x j) ≤ 1) →
      1 ≤ A * t ^ finrank ℚ K *
        Q ^ (∑ w : InfinitePlace K, (w.mult : ℝ) * (⨆ i, c w.1 i)
          + ∑ v ∈ Sfin, (⨆ i, c v.1 i)) := by
  classical
  choose AI hAI1 hAIeq hAI using fun w : InfinitePlace K ↦
    NumberField.exists_one_le_forall_apply_le w.1 (hLInf w)
  choose AF hAF1 hAFeq hAF using fun v : {v : FinitePlace K // v ∈ Sfin} ↦
    NumberField.exists_one_le_forall_apply_le v.1.1 (hLFin v.1 v.2)
  set A₁ : ℝ := 1 + ∑ w, AI w with hA₁def
  set A₂ : ℝ := 1 + ∑ v, AF v with hA₂def
  have hA₁ : 1 ≤ A₁ := by
    have : 0 ≤ ∑ w, AI w := Finset.sum_nonneg fun w _ ↦ zero_le_one.trans (hAI1 w)
    linarith
  have hA₂ : 1 ≤ A₂ := by
    have : 0 ≤ ∑ v, AF v := Finset.sum_nonneg fun v _ ↦ zero_le_one.trans (hAF1 v)
    linarith
  have hA₁le : ∀ w ∈ (univ : Finset (InfinitePlace K)), AI w ≤ A₁ := fun w hw ↦ by
    have := Finset.single_le_sum (fun w _ ↦ zero_le_one.trans (hAI1 w)) hw
    linarith
  have hA₂le : ∀ v ∈ (univ : Finset {v : FinitePlace K // v ∈ Sfin}), AF v ≤ A₂ := fun v hv ↦ by
    have := Finset.single_le_sum (fun v _ ↦ zero_le_one.trans (hAF1 v)) hv
    linarith
  set A' : ℝ := A₁ * A₂ with hA'
  have hA'1 : 1 ≤ A' := by nlinarith
  refine ⟨A' ^ (finrank ℚ K + #Sfin), by positivity, ?_, ?_⟩
  · rw [pointHeightConst, hA', hA₁def, hA₂def]
    congr 3
    · exact Finset.sum_congr rfl fun w _ ↦ hAIeq w _
    · exact Finset.sum_congr rfl fun v _ ↦ hAFeq v _
  intro Q t hQ ht x hx hinf hfin hout
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le one_pos hQ
  have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ i, v (x i) :=
    fun v ↦ Real.iSup_nonneg fun i ↦ v.nonneg _
  have hcle : ∀ (v : AbsoluteValue K ℝ) (i : ι), Q ^ c v i ≤ Q ^ (⨆ i, c v i) := fun v i ↦
    Real.rpow_le_rpow_of_exponent_le hQ (Finite.le_ciSup_of_le i le_rfl)
  have hI : ∀ w : InfinitePlace K, (⨆ i, w (x i)) ≤ A' * (t * Q ^ (⨆ i, c w.1 i)) := by
    intro w
    have hb : ∀ k, w.1 (L w.1 k x) ≤ t * Q ^ (⨆ i, c w.1 i) := fun k ↦
      (hinf w k).trans (by nlinarith [hcle w.1 k, Real.rpow_nonneg hQ0.le (c w.1 k)])
    have hb0 : (0 : ℝ) ≤ t * Q ^ (⨆ i, c w.1 i) := by positivity
    refine Real.iSup_le (fun i ↦ le_trans (hAI w x _ hb0 hb i) ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (le_trans (hA₁le w (mem_univ w)) (le_mul_of_one_le_right (by linarith) hA₂)) hb0
  have hF : ∀ v ∈ Sfin, (⨆ i, v (x i)) ≤ A' * Q ^ (⨆ i, c v.1 i) := by
    intro v hv
    have hb : ∀ k, v.1 (L v.1 k x) ≤ Q ^ (⨆ i, c v.1 i) := fun k ↦ (hfin v hv k).trans (hcle v.1 k)
    have hb0 : (0 : ℝ) ≤ Q ^ (⨆ i, c v.1 i) := Real.rpow_nonneg hQ0.le _
    refine Real.iSup_le (fun i ↦ le_trans (hAF ⟨v, hv⟩ x _ hb0 hb i) ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (le_trans (hA₂le ⟨v, hv⟩ (mem_univ _)) (le_mul_of_one_le_left (by linarith) hA₁)) hb0
  have hO : ∀ v : FinitePlace K, v ∉ Sfin → (⨆ i, v (x i)) ≤ 1 := fun v hv ↦
    Real.iSup_le (fun i ↦ hout v hv i) zero_le_one
  have hkey : Height.mulHeight x ≤ A' ^ (finrank ℚ K + #Sfin) * t ^ finrank ℚ K *
      Q ^ (∑ w : InfinitePlace K, (w.mult : ℝ) * (⨆ i, c w.1 i) + ∑ v ∈ Sfin, (⨆ i, c v.1 i)) := by
    rw [NumberField.mulHeight_eq hx]
    have h1 : (∏ w : InfinitePlace K, (⨆ i, w (x i)) ^ w.mult)
        ≤ ∏ w : InfinitePlace K, (A' * t * Q ^ (⨆ i, c w.1 i)) ^ w.mult :=
      Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (hnn w.1) _)
        fun w _ ↦ pow_le_pow_left₀ (hnn w.1) (by rw [mul_assoc]; exact hI w) _
    have h2 : (∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) ≤ ∏ v ∈ Sfin, A' * Q ^ (⨆ i, c v.1 i) := by
      refine le_trans (finprod_le_prod_of_le_one_outside Sfin (fun v ↦ hnn v.1) hO
        (FinitePlace.hasFiniteMulSupport_iSup hx)) ?_
      exact Finset.prod_le_prod₀ (fun v _ ↦ hnn v.1) fun v hv ↦ hF v hv
    have h3 : (0 : ℝ) ≤ ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) := finprod_nonneg fun v ↦ hnn v.1
    have h4 : (0 : ℝ) ≤ ∏ w : InfinitePlace K, (A' * t * Q ^ (⨆ i, c w.1 i)) ^ w.mult :=
      Finset.prod_nonneg fun w _ ↦ pow_nonneg (by positivity) _
    refine le_trans (mul_le_mul h1 h2 h3 h4) ?_
    rw [prod_mul_rpow_pow hQ0 univ (fun w : InfinitePlace K ↦ ⨆ i, c w.1 i) (fun w ↦ w.mult),
      show (∏ v ∈ Sfin, A' * Q ^ (⨆ i, c v.1 i))
          = ∏ v ∈ Sfin, (A' * Q ^ (⨆ i, c v.1 i)) ^ (fun _ : FinitePlace K ↦ 1) v from by simp,
      prod_mul_rpow_pow hQ0 Sfin (fun v : FinitePlace K ↦ ⨆ i, c v.1 i) (fun _ ↦ 1)]
    rw [mul_mul_mul_comm, ← Real.rpow_add hQ0]
    have hmult : ∑ w : InfinitePlace K, w.mult = finrank ℚ K := by
      rw [← NumberField.totalWeight_eq_sum_mult K, NumberField.totalWeight_eq_finrank]
    have hcard : ∑ _v ∈ Sfin, 1 = #Sfin := by simp
    have he1 : (∑ a : InfinitePlace K, (⨆ i, c a.1 i) * (a.mult : ℝ))
        = ∑ w : InfinitePlace K, (w.mult : ℝ) * ⨆ i, c w.1 i :=
      Finset.sum_congr rfl fun w _ ↦ mul_comm _ _
    have he2 : (∑ a ∈ Sfin, (⨆ i, c a.1 i) * (((1 : ℕ) : ℝ))) = ∑ v ∈ Sfin, ⨆ i, c v.1 i :=
      Finset.sum_congr rfl fun v _ ↦ by push_cast; ring
    rw [hmult, hcard, he1, he2, mul_pow, pow_add]
    exact le_of_eq (by ring)
  linarith [Height.one_le_mulHeight x, hkey]

variable [Fintype ι]

open scoped Classical in


 
set_option maxHeartbeats 800000 in
theorem exists_pos_forall_rpow_le_successiveMinimum
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) :
    ∃ B : ℝ, 0 < B ∧
      B ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, |c w.1 i| + ∑ v ∈ Sfin, ∑ i, |c v.1 i| + 1)
        / finrank ℚ K ∧
      ∃ Q₁ : ℝ, 1 ≤ Q₁ ∧ Q₁ = max 1 (pointHeightConst Sfin L) ∧ ∀ Q : ℝ, Q₁ ≤ Q →
        Q ^ (-B) ≤ successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) 0 := by
  obtain ⟨A, hA, hAeq, hW⟩ := exists_pos_forall_one_le_mul_pow_rpow hLInf hLFin c
  set W : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) * (⨆ i, c w.1 i) + ∑ v ∈ Sfin, (⨆ i, c v.1 i)
    with hWdef
  have hd : 0 < finrank ℚ K := finrank_pos
  have hd0 : ((finrank ℚ K : ℝ)) ≠ 0 := by positivity
  have hsup : ∀ v : AbsoluteValue K ℝ, (⨆ i, c v i) ≤ ∑ i, |c v i| := fun v ↦
    ciSup_le fun i ↦ (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i ↦ |c v i|) (fun i _ ↦ abs_nonneg _) (mem_univ i))
  have hWabs : max W 0
      ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, |c w.1 i| + ∑ v ∈ Sfin, ∑ i, |c v.1 i| := by
    refine max_le (add_le_add (Finset.sum_le_sum fun w _ ↦ ?_)
      (Finset.sum_le_sum fun v _ ↦ hsup v.1)) (add_nonneg (Finset.sum_nonneg fun w _ ↦ ?_)
      (Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _))
    · exact mul_le_mul_of_nonneg_left (hsup w.1) (Nat.cast_nonneg _)
    · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  refine ⟨(max W 0 + 1) / finrank ℚ K, by positivity,
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _), max 1 A, le_max_left _ _,
    by rw [hAeq], fun Q hQ ↦ ?_⟩
  set B : ℝ := (max W 0 + 1) / finrank ℚ K with hB
  have hQ1 : (1 : ℝ) ≤ Q := le_trans (le_max_left _ _) hQ
  have hQA : A ≤ Q := le_trans (le_max_right _ _) hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le one_pos hQ1
  have hBd : B * finrank ℚ K = max W 0 + 1 := div_mul_cancel₀ _ hd0
  have hprod : A * Q ^ (W - B * finrank ℚ K) ≤ 1 := by
    have h1 : Q ^ (W - B * finrank ℚ K) ≤ Q ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by rw [hBd]; linarith [le_max_left W 0])
    rw [Real.rpow_neg hQ0.le, Real.rpow_one] at h1
    have h2 : A * Q⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hQ0, one_mul]
      exact hQA
    nlinarith [Real.rpow_nonneg hQ0.le (W - B * finrank ℚ K)]
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  refine le_successiveMinimum _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
    (isBounded_approxBody hLInf c Q) Fintype.card_pos ?_
  intro t ht x hx hind
  by_contra hcon
  push Not at hcon
  have hne : x 0 ≠ 0 := hind.ne_zero 0
  have hinf : ∀ (w : InfinitePlace K) (i : ι), w (L w.1 i (x 0)) ≤ t * Q ^ c w.1 i := by
    intro w i
    have h := (mem_smul_approxBody_iff ht).1 (hx 0).2 w i
    rwa [normAtPlace_sum_mixedEmbedding] at h
  have hfin : ∀ v ∈ Sfin, ∀ i : ι, v (L v.1 i (x 0)) ≤ Q ^ c v.1 i := by
    intro v hv i
    have h := (hx 0).1.1 v hv i
    rwa [abs_of_pos hQ0] at h
  have hkey := hW Q t hQ1 ht (x 0) hne hinf hfin (hx 0).1.2
  have hpow : t ^ finrank ℚ K < Q ^ (-(B * finrank ℚ K)) := by
    have h1 : t ^ finrank ℚ K < (Q ^ (-B)) ^ finrank ℚ K :=
      pow_lt_pow_left₀ hcon ht.le hd.ne'
    rwa [← Real.rpow_natCast (Q ^ (-B)) (finrank ℚ K), ← Real.rpow_mul hQ0.le,
      show -B * (finrank ℚ K : ℝ) = -(B * finrank ℚ K) by ring] at h1
  have hQW : (0 : ℝ) < Q ^ W := Real.rpow_pos_of_pos hQ0 _
  have hchain : A * t ^ finrank ℚ K * Q ^ W < A * Q ^ (W - B * finrank ℚ K) := by
    have heq : A * Q ^ (-(B * (finrank ℚ K : ℝ))) * Q ^ W = A * Q ^ (W - B * finrank ℚ K) := by
      rw [mul_assoc, ← Real.rpow_add hQ0]
      ring_nf
    have h1 : A * t ^ finrank ℚ K < A * Q ^ (-(B * (finrank ℚ K : ℝ))) :=
      mul_lt_mul_of_pos_left hpow hA
    have h2 := mul_lt_mul_of_pos_right h1 hQW
    rwa [heq] at h2
  linarith

end NumberField
end
section BaysRootTmp_235_260
open NumberField
open Finset Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped Pointwise
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Nonempty ι]
  {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
variable [Fintype ι]
set_option maxHeartbeats 800000 in
theorem Real.rpow_le_of_pow_le_rpow {x Q a b : ℝ} {d : ℕ} (hQ : 1 ≤ Q) (hx : 0 ≤ x)
    (hd : d ≠ 0) (h : x ^ d ≤ Q ^ a) (hab : a ≤ b * d) : x ≤ Q ^ b := by
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le one_pos hQ
  have h1 : Q ^ a ≤ (Q ^ b) ^ d := by
    rw [← Real.rpow_natCast (Q ^ b) d, ← Real.rpow_mul hQ0.le]
    exact Real.rpow_le_rpow_of_exponent_le hQ hab
  exact (pow_le_pow_iff_left₀ hx (Real.rpow_nonneg hQ0.le b) hd).1 (h.trans h1)

end BaysRootTmp_235_260
section
open Finset Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped Pointwise
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Nonempty ι]
  {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
variable [Fintype ι]

variable (Sfin L) in
open scoped Classical in

 
noncomputable def minimaThreshold : ℝ :=
  max (max 1 (pointHeightConst Sfin L))
    (max (2 ^ (finrank ℚ K * Fintype.card ι) *
      (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
        approxConst Sfin L) 1)

open scoped Classical in


 
set_option maxHeartbeats 800000 in
theorem exists_pos_forall_rpow_le_successiveMinimum_le
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) :
    ∃ B : ℝ, 0 < B ∧
      B ≤ Fintype.card ι * (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, |c w.1 i|
        + ∑ v ∈ Sfin, ∑ i, |c v.1 i| + 1) / finrank ℚ K ∧
      ∃ Q₁ : ℝ, 1 ≤ Q₁ ∧ Q₁ = minimaThreshold Sfin L ∧ ∀ Q : ℝ, Q₁ ≤ Q → ∀ j < Fintype.card ι,
        Q ^ (-B) ≤ successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j ∧
          successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j ≤ Q ^ B := by
  obtain ⟨B₀, hB₀, hB₀le, Q₁, hQ₁, hQ₁eq, hlow⟩ :=
    exists_pos_forall_rpow_le_successiveMinimum hLInf hLFin c
  set N := Fintype.card ι with hN
  set d := finrank ℚ K with hd
  have hd0 : 0 < d := finrank_pos
  have hN0 : 0 < N := Fintype.card_pos
  set Wa : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, |c w.1 i|
    + ∑ v ∈ Sfin, ∑ i, |c v.1 i| with hWa
  have hWa0 : 0 ≤ Wa := add_nonneg
    (Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg _))
    (Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  have hWle : |approxWeight Sfin c| ≤ Wa := by
    rw [approxWeight]
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun w _ ↦ ?_)) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun v _ ↦ Finset.abs_sum_le_sum_abs _ _)))
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  set A₂ : ℝ := 2 ^ (d * N) *
    (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ N) / approxConst Sfin L with hA₂
  set m : ℕ := N - 1 with hm
  have hmN : m + 1 = N := by omega
  set W : ℝ := approxWeight Sfin c with hW
  set B : ℝ := max B₀ ((|W| + B₀ * m * d + 1) / d) with hBdef
  have hB : 0 < B := lt_of_lt_of_le hB₀ (le_max_left _ _)
  have hBle : B ≤ N * (Wa + 1) / d := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
    have hmR : (m : ℝ) + 1 = N := by exact_mod_cast hmN
    have hB₀d : B₀ * d ≤ Wa + 1 := by rwa [le_div_iff₀ hd'] at hB₀le
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    refine max_le ?_ ?_
    · rw [le_div_iff₀ hd']
      nlinarith
    · rw [div_le_div_iff_of_pos_right hd']
      nlinarith [mul_le_mul_of_nonneg_left hB₀d hm0]
  refine ⟨B, hB, hBle, max Q₁ (max A₂ 1), le_trans hQ₁ (le_max_left _ _),
    by rw [hQ₁eq, minimaThreshold], fun Q hQ j hj ↦ ?_⟩
  have hQ1 : (1 : ℝ) ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hQ
  have hQA₂ : A₂ ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQ
  have hQQ₁ : Q₁ ≤ Q := le_trans (le_max_left _ _) hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le one_pos hQ1
  have hDt : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hDt
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  set μ : ℕ → ℝ := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hμ
  have hmono : ∀ i j : ℕ, i ≤ j → j < N → μ i ≤ μ j := fun i j hij hjN ↦
    successiveMinimum_le_of_le _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz)
      ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
      (isBounded_approxBody hLInf c Q) hij hjN
  have hlow0 : Q ^ (-B₀) ≤ μ 0 := hlow Q hQQ₁
  have hlowj : ∀ i, i < N → Q ^ (-B₀) ≤ μ i := fun i hi ↦ le_trans hlow0 (hmono 0 i (by omega) hi)
  have hnneg : ∀ i, 0 ≤ μ i := fun i ↦ successiveMinimum_nonneg _ _ _
  have hupper : μ m ≤ Q ^ B := by
    have hprod := prod_successiveMinimum_approx_le hLInf hLFin c hQ0
    have hsplit : ∏ i ∈ Finset.range N, μ i = (∏ i ∈ Finset.range m, μ i) * μ m := by
      conv_lhs => rw [← hmN]
      rw [Finset.prod_range_succ]
    have hge : (Q ^ (-B₀)) ^ m ≤ ∏ i ∈ Finset.range m, μ i := by
      have := Finset.prod_le_prod₀ (s := Finset.range m) (f := fun _ ↦ Q ^ (-B₀)) (g := μ)
        (fun i _ ↦ Real.rpow_nonneg hQ0.le _)
        (fun i hi ↦ hlowj i (by rw [Finset.mem_range] at hi; omega))
      rwa [Finset.prod_const, Finset.card_range] at this
    have hmid : (Q ^ (-B₀)) ^ m * μ m ≤ ∏ i ∈ Finset.range N, μ i := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hge (hnneg _)
    have hpowle : ((Q ^ (-B₀)) ^ m * μ m) ^ d ≤ A₂ * Q ^ (-W) :=
      le_trans (pow_le_pow_left₀
        (mul_nonneg (pow_nonneg (Real.rpow_nonneg hQ0.le _) _) (hnneg _)) hmid d) hprod
    have hQpow : ((Q ^ (-B₀)) ^ m) ^ d = Q ^ (-(B₀ * m * d)) := by
      rw [← Real.rpow_natCast (Q ^ (-B₀)) m, ← Real.rpow_mul hQ0.le,
        ← Real.rpow_natCast (Q ^ (-B₀ * (m : ℝ))) d, ← Real.rpow_mul hQ0.le]
      ring_nf
    have h1 : Q ^ (-(B₀ * (m : ℝ) * d)) * μ m ^ d ≤ A₂ * Q ^ (-W) := by
      rw [← hQpow, ← mul_pow]
      exact hpowle
    have h2 : A₂ * Q ^ (-W) ≤ Q ^ (1 + |W|) := by
      have hle : Q ^ (-W) ≤ Q ^ |W| := Real.rpow_le_rpow_of_exponent_le hQ1 (neg_le_abs _)
      have h := mul_le_mul hQA₂ hle (Real.rpow_nonneg hQ0.le _) hQ0.le
      rwa [show Q * Q ^ |W| = Q ^ (1 + |W|) by rw [Real.rpow_add hQ0, Real.rpow_one]] at h
    have hkey : μ m ^ d ≤ Q ^ (|W| + B₀ * m * d + 1) := by
      have h4 : μ m ^ d = Q ^ (B₀ * (m : ℝ) * d) * (Q ^ (-(B₀ * (m : ℝ) * d)) * μ m ^ d) := by
        rw [← mul_assoc, ← Real.rpow_add hQ0, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [h4]
      have h5 : Q ^ (B₀ * (m : ℝ) * d) * (Q ^ (-(B₀ * (m : ℝ) * d)) * μ m ^ d)
          ≤ Q ^ (B₀ * (m : ℝ) * d) * Q ^ (1 + |W|) :=
        mul_le_mul_of_nonneg_left (le_trans h1 h2) (Real.rpow_nonneg hQ0.le _)
      refine le_trans h5 (le_of_eq ?_)
      rw [← Real.rpow_add hQ0]
      ring_nf
    refine Real.rpow_le_of_pow_le_rpow hQ1 (hnneg _) hd0.ne' hkey ?_
    have hle : (|W| + B₀ * m * d + 1) / d ≤ B := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at hle
    linarith
  refine ⟨le_trans (Real.rpow_le_rpow_of_exponent_le hQ1 ?_) (hlowj j hj),
    le_trans (hmono j m (by omega) (by omega)) hupper⟩
  have : B₀ ≤ B := le_max_left _ _
  linarith

end NumberField
end
end BaysSec_235

section BaysSec_236

open Filter
namespace Q475
variable {n : ℕ}

set_option maxHeartbeats 800000 in
theorem coset_contradiction (HL : LaurentLog) (HC : LaurentConstant)
    (hn : 0 < n) (V : Set (Point n)) (hir : Irred V)
    (hfree : MultFree V) (hd : DimLE V n)
    (Λ : AddSubgroup (Fin n → ℂ)) (U : Ultrafilter (Hits V Λ))
    (hU : ∀ f : V → ℂ, f ∈ coord V → f ≠ 0 →
      ∀ᶠ a in (U : Filter (Hits V Λ)), f (hit V Λ a) ≠ 0)
    (Γ : AddSubgroup (Fin n → ℂ)) (hfg : Γ.FG)
    (hx : ∀ᶠ a in (U : Filter (Hits V Λ)), a.val ∈ Γ)
    (b : Fin n → ℂ) (hb : b ∈ Γ)
    (h : ∀ᶠ a in (U : Filter (Hits V Λ)), ∀ i,
      IsAlgebraic ℚ (Complex.exp (a.val i) / Complex.exp (b i))) : False := by
  apply dagger HL HC hn (translateV V b) (translateV_irred V b hir)
    (translateV_free V b hfree) (translateV_dim V b hd)
    (algebraicPart Γ) (algebraicPart_fg Γ hfg) (fun _ hm => hm.2)
  intro f hf hnz
  have hne : translatePull V b f ≠ 0 :=
    fun e => hnz (translatePull_injective V b (e.trans (map_zero (translatePull V b)).symm))
  obtain ⟨a,ha,hm,hal⟩ := ((hU _ (translatePull_mem V b f hf) hne).and (hx.and h)).exists
  have he : graph (a.val - b) = (translatePoint V b (hit V Λ a)).val := by
    refine Prod.ext rfl ?_
    funext i
    exact Complex.exp_sub _ _
  refine ⟨a.val - b, ⟨Γ.sub_mem hm hb, fun i => ?_⟩,
    he.symm ▸ (translatePoint V b (hit V Λ a)).property, ?_⟩
  · rw [Pi.sub_apply, Complex.exp_sub]
    exact hal i
  · convert ha using 1
    exact congrArg f (Subtype.ext he)

end Q475
end BaysSec_236

section BaysSec_237




 
























































 

 public section

open Height MeasureTheory MvPolynomial Module

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]




 
set_option maxHeartbeats 800000 in
theorem exists_auxiliary_deriv {A : Type*} [Fintype A] {m : ℕ} (tgt : A → Fin (m + 1) → F)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hfeas : (finrank K F : ℝ) * (Fintype.card A : ℝ)
      * Real.exp (-(6 * ((m : ℝ) + 1) * ε ^ 2)) < 1 / 2)
    {C₁ : Fin (m + 1) → ℝ} (hC₁0 : ∀ j, 0 ≤ C₁ j)
    (hC₁ : ∀ a j, absLogHeight₁ (tgt a j) + Real.log 2 + 1 ≤ C₁ j) :
    ∃ D₀ : ℕ, ∀ d : Fin (m + 1) → ℕ, (∀ j, D₀ ≤ d j) → ∀ β : Fin (m + 1) → K,
      (∀ j : Fin m, (d j.succ : ℝ) ≤ ε ^ (2 ^ m) * (d j.castSucc : ℝ)) →
      (∀ j, (totalWeight K : ℝ) * ∑ i, C₁ i * (d i : ℝ)
            + 4 * ((m : ℝ) + 1) * (d 0 : ℝ) * (totalWeight K : ℝ)
          ≤ ε ^ (2 ^ m) * ((d j : ℝ) * logHeight₁ (β j))) →
      ∃ Q : MvPolynomial (Fin (m + 1)) K, eval β Q ≠ 0 ∧ (∀ j, Q.degreeOf j ≤ d j) ∧
        (∀ a, ENNReal.ofReal ((1 / 2 - 4 * ε) * ((m : ℝ) + 1))
          ≤ index (fun j ↦ (d j : ℝ)) (tgt a) (Q.map (algebraMap K F))) ∧
        Real.log Q.mulHeight ≤ (totalWeight K : ℝ) * ∑ i, (C₁ i + Real.log 2) * (d i : ℝ) := by
  classical
  have hr0 : (0 : ℝ) ≤ (finrank K F : ℝ) := Nat.cast_nonneg _
  set e := (Fintype.equivFin A).symm with hedef
  set V : ℝ := cubeSimplexVolume (m + 1) ((1 / 2 - ε) * ((m + 1 : ℕ) : ℝ)) with hVdef
  have hV0 : (0 : ℝ) ≤ V := cubeSimplexVolume_nonneg _ _
  have hVexp : V ≤ Real.exp (-(6 * ((m : ℝ) + 1) * ε ^ 2)) := by
    have h := cubeSimplexVolume_le_exp_neg (m + 1) hε0.le
    rw [hVdef]
    push_cast at h ⊢
    exact h
  have hsumV : (∑ _k : Fin (Fintype.card A), V) = (Fintype.card A : ℝ) * V := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hfeas2 : (finrank K F : ℝ) * (∑ _k : Fin (Fintype.card A), V) < 1 / 2 := by
    rw [hsumV]
    calc (finrank K F : ℝ) * ((Fintype.card A : ℝ) * V)
        ≤ (finrank K F : ℝ) * ((Fintype.card A : ℝ)
            * Real.exp (-(6 * ((m : ℝ) + 1) * ε ^ 2))) := by gcongr
      _ = (finrank K F : ℝ) * (Fintype.card A : ℝ)
            * Real.exp (-(6 * ((m : ℝ) + 1) * ε ^ 2)) := by ring
      _ < 1 / 2 := hfeas
  obtain ⟨D₀, hD₀⟩ := MvPolynomial.exists_ne_zero_le_index_logHeight_le (K := K) (F := F)
    (α := fun k : Fin (Fintype.card A) ↦ tgt (e k))
    (t := fun _ : Fin (Fintype.card A) ↦ (1 / 2 - ε) * ((m + 1 : ℕ) : ℝ))
    (fun _ ↦ by positivity) (by rw [← hVdef]; linarith) (δ := 1) one_pos
  refine ⟨max D₀ 1, fun d hd β hratio hheight ↦ ?_⟩
  have hd1 : ∀ j, 1 ≤ d j := fun j ↦ le_trans (le_max_right D₀ 1) (hd j)
  obtain ⟨P, hP0, hPdeg, hPindex, hPheight⟩ := hD₀ d fun j ↦ le_trans (le_max_left D₀ 1) (hd j)
  rw [← hVdef] at hPheight
  
  have hCd0 : (0 : ℝ) ≤ ∑ i, C₁ i * (d i : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC₁0 i) (Nat.cast_nonneg _)
  have hPh : Real.log P.mulHeight ≤ (totalWeight K : ℝ) * ∑ i, C₁ i * (d i : ℝ) := by
    have hstep1 : (∑ k : Fin (Fintype.card A), ∑ j : Fin (m + 1),
          V * (absLogHeight₁ (tgt (e k) j) + Real.log 2 + 1) * (d j : ℝ))
        ≤ ((Fintype.card A : ℝ) * V) * ∑ i, C₁ i * (d i : ℝ) := by
      calc (∑ k : Fin (Fintype.card A), ∑ j : Fin (m + 1),
            V * (absLogHeight₁ (tgt (e k) j) + Real.log 2 + 1) * (d j : ℝ))
          ≤ ∑ _k : Fin (Fintype.card A), ∑ j : Fin (m + 1), V * (C₁ j * (d j : ℝ)) := by
            refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hC₁ (e k) j) hV0) (Nat.cast_nonneg _)
        _ = ∑ _k : Fin (Fintype.card A), V * ∑ j : Fin (m + 1), C₁ j * (d j : ℝ) :=
            Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ((Fintype.card A : ℝ) * V) * ∑ i, C₁ i * (d i : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
            ring
    have hcoef : (finrank K F : ℝ)
        / (1 - (finrank K F : ℝ) * ∑ _k : Fin (Fintype.card A), V)
        ≤ 2 * (finrank K F : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hstep2 : (finrank K F : ℝ)
        / (1 - (finrank K F : ℝ) * ∑ _k : Fin (Fintype.card A), V)
        * (∑ k : Fin (Fintype.card A), ∑ j : Fin (m + 1),
            V * (absLogHeight₁ (tgt (e k) j) + Real.log 2 + 1) * (d j : ℝ))
        ≤ ∑ i, C₁ i * (d i : ℝ) := by
      calc (finrank K F : ℝ) / (1 - (finrank K F : ℝ) * ∑ _k : Fin (Fintype.card A), V)
            * (∑ k : Fin (Fintype.card A), ∑ j : Fin (m + 1),
              V * (absLogHeight₁ (tgt (e k) j) + Real.log 2 + 1) * (d j : ℝ))
          ≤ (2 * (finrank K F : ℝ)) * (((Fintype.card A : ℝ) * V) * ∑ i, C₁ i * (d i : ℝ)) := by
            refine mul_le_mul hcoef hstep1 ?_ (by positivity)
            refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
            have h3 : (0 : ℝ) ≤ absLogHeight₁ (tgt (e k) j) := absLogHeight₁_nonneg _
            have h4 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
            exact mul_nonneg (mul_nonneg hV0 (by linarith)) (Nat.cast_nonneg _)
        _ = (2 * ((finrank K F : ℝ) * ((Fintype.card A : ℝ) * V))) * ∑ i, C₁ i * (d i : ℝ) := by
            ring
        _ ≤ 1 * ∑ i, C₁ i * (d i : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hCd0
            rw [← hsumV]
            linarith
        _ = ∑ i, C₁ i * (d i : ℝ) := one_mul _
    have hfr : (0 : ℝ) < (finrank ℚ K : ℝ) := by
      exact_mod_cast Module.finrank_pos
    rw [div_le_iff₀ hfr] at hPheight
    calc Real.log P.mulHeight ≤ _ * (finrank ℚ K : ℝ) := hPheight
      _ ≤ (∑ i, C₁ i * (d i : ℝ)) * (finrank ℚ K : ℝ) :=
          mul_le_mul_of_nonneg_right hstep2 hfr.le
      _ = (totalWeight K : ℝ) * ∑ i, C₁ i * (d i : ℝ) := by
          rw [totalWeight_eq_finrank]
          ring
  
  have hσ0 : (0 : ℝ) < ε ^ 2 ^ m := pow_pos hε0 _
  have hσ1 : ε ^ 2 ^ m ≤ 1 / 2 := by
    calc ε ^ 2 ^ m ≤ ε ^ 1 :=
          pow_le_pow_of_le_one hε0.le (by linarith) Nat.one_le_two_pow
      _ = ε := pow_one _
      _ ≤ 1 / 2 := hε1.le
  have hPidx := MvPolynomial.index_le_of_degree_ratio hd1 hσ0 hσ1 hratio hP0 hPdeg β
    (fun j ↦ by
      rw [MvPolynomial.logHeight_eq_log_mulHeight]
      have := hheight j
      linarith)
  have hexpid : (ε ^ 2 ^ m : ℝ) ^ ((1 / 2 : ℝ) ^ m) = ε := by
    have h2 : (((2 ^ m : ℕ) : ℝ)) * ((1 / 2 : ℝ) ^ m) = 1 := by
      push_cast
      rw [← mul_pow]
      norm_num
    rw [← Real.rpow_natCast ε (2 ^ m), ← Real.rpow_mul hε0.le, h2, Real.rpow_one]
  rw [hexpid] at hPidx
  
  have hexμ : ∃ μ : Fin (m + 1) →₀ ℕ, eval β (hasseDeriv μ P) ≠ 0 ∧
      (μ.sum fun j k ↦ (k : ℝ) / d j) < 3 * ((m : ℝ) + 1) * ε := by
    by_contra hcon
    push Not at hcon
    have hge := MvPolynomial.le_index (fun j ↦ (d j : ℝ)) (α := β) (P := P)
      (c := ENNReal.ofReal (3 * ((m : ℝ) + 1) * ε))
      fun μ hμ ↦ ENNReal.ofReal_le_ofReal (hcon μ hμ)
    have h2 := le_trans hge hPidx
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    nlinarith
  obtain ⟨μ, hμne, hμw⟩ := hexμ
  have hμw0 : (0 : ℝ) ≤ μ.sum fun j k ↦ (k : ℝ) / d j :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨hasseDeriv μ P, hμne, fun j ↦ ?_, fun a ↦ ?_, ?_⟩
  · exact le_trans (le_trans (degreeOf_hasseDeriv_le μ P j) (Nat.sub_le _ _)) (hPdeg j)
  · 
    have hmap : (hasseDeriv μ P).map (algebraMap K F) = hasseDeriv μ (P.map (algebraMap K F)) :=
      map_hasseDeriv _ μ P
    have hPa : ENNReal.ofReal ((1 / 2 - ε) * ((m + 1 : ℕ) : ℝ))
        ≤ index (fun j ↦ (d j : ℝ)) (tgt a) (P.map (algebraMap K F)) := by
      have h := hPindex (e.symm a)
      rwa [Equiv.apply_symm_apply] at h
    have hdrop := MvPolynomial.index_le_hasseDeriv_add (fun j ↦ (d j : ℝ))
      (fun j ↦ Nat.cast_nonneg _) (tgt a) (P.map (algebraMap K F)) μ
    rw [hmap]
    have hchain : ENNReal.ofReal ((1 / 2 - ε) * ((m + 1 : ℕ) : ℝ))
        ≤ index (fun j ↦ (d j : ℝ)) (tgt a) (hasseDeriv μ (P.map (algebraMap K F)))
          + ENNReal.ofReal (μ.sum fun j k ↦ (k : ℝ) / d j) := le_trans hPa hdrop
    rw [← tsub_le_iff_right, ← ENNReal.ofReal_sub _ hμw0] at hchain
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hchain
    push_cast
    nlinarith
  · 
    have hCle : (1 : ℝ) ≤ 2 ^ ∑ i, d i := one_le_pow₀ (by norm_num)
    have hQle : (hasseDeriv μ P).mulHeight
        ≤ (2 ^ ∑ i, d i : ℝ) ^ totalWeight K * P.mulHeight ^ 1 := by
      refine MvPolynomial.mulHeight_le_pow_of_forall_iSup_le hP0 hCle (fun v _ ↦ ?_) fun v hv ↦ ?_
      · rw [pow_one]
        refine le_trans (iSup_coeff_hasseDeriv_le v μ P) ?_
        refine mul_le_mul_of_nonneg_right ?_ (Real.iSup_nonneg fun _ ↦ v.nonneg _)
        exact pow_le_pow_right₀ one_le_two (totalDegree_le_sum hPdeg)
      · rw [pow_one]
        exact iSup_coeff_hasseDeriv_le_of_isNonarchimedean
          (AdmissibleAbsValues.isNonarchimedean v hv) μ P
    rw [pow_one] at hQle
    have hlog := Real.log_le_log (MvPolynomial.mulHeight_pos _) hQle
    rw [Real.log_mul (by positivity) (MvPolynomial.mulHeight_pos P).ne', ← Real.rpow_natCast
      ((2 : ℝ) ^ ∑ i, d i) (totalWeight K), Real.log_rpow (by positivity), Real.log_pow] at hlog
    have hcast : ((∑ i, d i : ℕ) : ℝ) = ∑ i, (d i : ℝ) := by push_cast; ring
    rw [hcast] at hlog
    have hsplit : ∑ i, (C₁ i + Real.log 2) * (d i : ℝ)
        = ∑ i, C₁ i * (d i : ℝ) + Real.log 2 * ∑ i, (d i : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit]
    rw [totalWeight_eq_finrank] at hPh hlog ⊢
    nlinarith [hlog, hPh]

end NumberField

end
end BaysSec_237
