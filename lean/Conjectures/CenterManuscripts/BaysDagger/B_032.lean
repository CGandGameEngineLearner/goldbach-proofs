import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_024
import Conjectures.CenterManuscripts.BaysDagger.B_003
import Conjectures.CenterManuscripts.BaysDagger.B_030
import Conjectures.CenterManuscripts.BaysDagger.B_030
import Conjectures.CenterManuscripts.BaysDagger.B_023
import Conjectures.CenterManuscripts.BaysDagger.B_019

section BaysSec_227




 






































































 

 public section

noncomputable section

open Finset Module exteriorPower Matrix Real NumberField Height

namespace Finset

 
theorem exists_pos_forall_le {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 < f a) :
    ∃ κ : ℝ, 0 < κ ∧ κ = ∏ a ∈ s, min 1 (f a) ∧ ∀ a ∈ s, κ ≤ f a := by
  classical
  refine ⟨∏ a ∈ s, min 1 (f a), Finset.prod_pos fun a ha ↦ lt_min zero_lt_one (hf a ha), rfl,
    fun a ha ↦ ?_⟩
  have h1 : ∏ b ∈ s.erase a, min 1 (f b) ≤ 1 :=
    Finset.prod_le_one₀ (fun b hb ↦ le_min zero_le_one (hf b (Finset.mem_of_mem_erase hb)).le)
      fun b _ ↦ min_le_left _ _
  have h2 : (0 : ℝ) < min 1 (f a) := lt_min zero_lt_one (hf a ha)
  calc ∏ b ∈ s, min 1 (f b) = (∏ b ∈ s.erase a, min 1 (f b)) * min 1 (f a) :=
        (Finset.prod_erase_mul s _ ha).symm
    _ ≤ 1 * min 1 (f a) := mul_le_mul_of_nonneg_right h1 h2.le
    _ ≤ f a := by rw [one_mul]; exact min_le_right _ _

 
theorem exists_one_le_forall_le {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a ∈ s, f a ≤ C := by
  classical
  have hnn : (0 : ℝ) ≤ ∑ a ∈ s, |f a| := Finset.sum_nonneg fun a _ ↦ abs_nonneg _
  refine ⟨1 + ∑ a ∈ s, |f a|, by linarith, fun a ha ↦ ?_⟩
  have h1 : |f a| ≤ ∑ b ∈ s, |f b| :=
    Finset.single_le_sum (f := fun b ↦ |f b|) (fun b _ ↦ abs_nonneg _) ha
  have := le_abs_self (f a)
  linarith

end Finset

namespace LinearMap

variable {K : Type*} [Field K] {ι : Type*} [Finite ι]


 
theorem exists_inverse_forms {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) :
    ∃ e : ι → Dual K (ι → K), ∀ (x : ι → K) (i : ι), e i (fun k ↦ l k x) = x i := by
  obtain ⟨u, hu⟩ : IsUnit (LinearMap.pi l : Module.End K (ι → K)) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (LinearMap.det_pi_ne_zero hl))
  refine ⟨fun i ↦ (Pi.basisFun K ι).coord i ∘ₗ (↑u⁻¹ : Module.End K (ι → K)), fun x i ↦ ?_⟩
  have hx : (fun k ↦ l k x) = (u : Module.End K (ι → K)) x := by rw [hu]; rfl
  have h1 : (↑u⁻¹ : Module.End K (ι → K)) ((u : Module.End K (ι → K)) x) = x := by
    calc (↑u⁻¹ : Module.End K (ι → K)) ((u : Module.End K (ι → K)) x)
        = ((↑u⁻¹ * ↑u : Module.End K (ι → K))) x := rfl
      _ = x := by rw [u.inv_mul]; rfl
  simp [hx, h1]

end LinearMap

namespace AbsoluteValue

variable {K : Type*} [Field K] {ρ : Type*} [Fintype ρ] [Nonempty ρ]

omit [Nonempty ρ] in

 
theorem apply_sum_mul_le (v : AbsoluteValue K ℝ) (a z : ρ → K) :
    v (∑ s, a s * z s) ≤ (Fintype.card ρ : ℝ) * ((⨆ s, v (a s)) * ⨆ s, v (z s)) := by
  have hb : ∀ s, v (a s) * v (z s) ≤ (⨆ t, v (a t)) * ⨆ t, v (z t) := fun s ↦
    mul_le_mul (Finite.le_ciSup_of_le s le_rfl) (Finite.le_ciSup_of_le s le_rfl) (v.nonneg _)
      (le_trans (v.nonneg (a s)) (Finite.le_ciSup_of_le s le_rfl))
  calc v (∑ s, a s * z s) ≤ ∑ s, v (a s * z s) := v.sum_le _ _
    _ = ∑ s, v (a s) * v (z s) := by simp [map_mul]
    _ ≤ ∑ _s : ρ, (⨆ t, v (a t)) * ⨆ t, v (z t) := Finset.sum_le_sum fun s _ ↦ hb s
    _ = (Fintype.card ρ : ℝ) * ((⨆ s, v (a s)) * ⨆ s, v (z s)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

 
theorem apply_sum_mul_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (a z : ρ → K) : v (∑ s, a s * z s) ≤ (⨆ s, v (a s)) * ⨆ s, v (z s) := by
  have hb : ∀ s, v (a s) * v (z s) ≤ (⨆ t, v (a t)) * ⨆ t, v (z t) := fun s ↦
    mul_le_mul (Finite.le_ciSup_of_le s le_rfl) (Finite.le_ciSup_of_le s le_rfl) (v.nonneg _)
      (le_trans (v.nonneg (a s)) (Finite.le_ciSup_of_le s le_rfl))
  refine Finset.sum_induction _ (fun t ↦ v t ≤ (⨆ s, v (a s)) * ⨆ s, v (z s))
    (fun p q hp hq ↦ (hv p q).trans (max_le hp hq)) ?_ fun s _ ↦ by
      rw [map_mul]; exact hb s
  have h0 : (0 : ℝ) ≤ (⨆ s, v (a s)) * ⨆ s, v (z s) :=
    le_trans (mul_nonneg (v.nonneg (a Classical.ofNonempty)) (v.nonneg (z Classical.ofNonempty)))
      (hb Classical.ofNonempty)
  simpa using h0

end AbsoluteValue

 
theorem Module.Dual.apply_eq_sum {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Dual K (ι → K)) (x : ι → K) : f x = ∑ k, x k * f (Pi.single k 1) := by
  conv_lhs => rw [← (Pi.basisFun K ι).sum_repr x]
  simp [map_sum]

open scoped Classical in

 
noncomputable def NumberField.invFormBound {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (v : AbsoluteValue K ℝ) (l : ι → Dual K (ι → K)) : ℝ :=
  Fintype.card ι * (1 + ∑ p : ι × ι, v ((LinearMap.toMatrix' (LinearMap.pi l))⁻¹ p.1 p.2))

open scoped Classical in
 
theorem NumberField.sum_inv_toMatrix'_pi_mul {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) (x : ι → K) (i : ι) :
    ∑ k, (LinearMap.toMatrix' (LinearMap.pi l))⁻¹ i k * l k x = x i := by
  set M := LinearMap.toMatrix' (LinearMap.pi l)
  have hdet : IsUnit M.det := by
    rw [LinearMap.det_toMatrix']
    exact isUnit_iff_ne_zero.mpr (LinearMap.det_pi_ne_zero hl)
  have hM : M *ᵥ x = fun k ↦ l k x := by
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have h := congrFun (congrArg (fun y ↦ M⁻¹ *ᵥ y) hM) i
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec] at h
  rw [h]
  rfl

open scoped Classical in



 
theorem NumberField.apply_dotProduct_le_of_forall_eq_sum {K : Type*} [Field K] {ι : Type*}
    [Fintype ι] (v : AbsoluteValue K ℝ) {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l)
    {T : Finset ι} {ζ : ι → K} {β : ι → K} (hβT : ∀ i ∉ T, β i = 0)
    (hβ : ∀ x : ι → K, ζ ⬝ᵥ x = ∑ i, β i * l i x) (x : ι → K) {b : ℝ} (hb : 0 ≤ b)
    (hx : ∀ i ∈ T, v (l i x) ≤ b) :
    v (ζ ⬝ᵥ x) ≤ Fintype.card ι * invFormBound v l * (⨆ k, v (ζ k)) * b := by
  set M := LinearMap.toMatrix' (LinearMap.pi l) with hMdef
  have hdet : IsUnit M.det := by
    rw [hMdef, LinearMap.det_toMatrix']
    exact isUnit_iff_ne_zero.mpr (LinearMap.det_pi_ne_zero hl)
  set a : ℝ := ⨆ k, v (ζ k) with ha
  have hak : ∀ k, v (ζ k) ≤ a := fun k ↦ Finite.le_ciSup_of_le k le_rfl
  have ha0 : ∀ k, 0 ≤ a := fun k ↦ (v.nonneg _).trans (hak k)
  have hsum0 : (0 : ℝ) ≤ ∑ p : ι × ι, v (M⁻¹ p.1 p.2) := Finset.sum_nonneg fun p _ ↦ v.nonneg _
  have hIFB : invFormBound v l = Fintype.card ι * (1 + ∑ p : ι × ι, v (M⁻¹ p.1 p.2)) := rfl
  
  have hIFB0 : 0 ≤ invFormBound v l := by rw [hIFB]; positivity
  have hβj : ∀ j, v (β j) ≤ invFormBound v l * a := by
    intro j
    set y : ι → K := M⁻¹ *ᵥ Pi.single j 1 with hy
    have hly : ∀ i, l i y = (Pi.single j (1 : K) : ι → K) i := by
      intro i
      have h1 : M *ᵥ y = Pi.single j 1 := by
        rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
      have h2 : M *ᵥ y = fun k ↦ l k y := by
        rw [hMdef, LinearMap.toMatrix'_mulVec]
        rfl
      rw [← h1, h2]
    have hβy : β j = ζ ⬝ᵥ y := by
      rw [hβ y]
      simp only [hly, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hyk : ∀ k, y k = M⁻¹ k j := fun k ↦ by
      rw [hy, Matrix.mulVec_single_one]
      rfl
    have hcol : ∑ k, v (M⁻¹ k j) ≤ ∑ p : ι × ι, v (M⁻¹ p.1 p.2) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun k _ ↦
        Finset.single_le_sum (f := fun j' ↦ v (M⁻¹ k j')) (fun _ _ ↦ v.nonneg _)
          (Finset.mem_univ j)
    have : Nonempty ι := ⟨j⟩
    have hN : (1 : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := ι))
    rw [hβy, dotProduct]
    calc v (∑ k, ζ k * y k) ≤ ∑ k, v (ζ k * y k) := v.sum_le _ _
      _ ≤ ∑ k, a * v (M⁻¹ k j) := Finset.sum_le_sum fun k _ ↦ by
          rw [map_mul, hyk]
          exact mul_le_mul_of_nonneg_right (hak k) (v.nonneg _)
      _ = a * ∑ k, v (M⁻¹ k j) := (Finset.mul_sum _ _ _).symm
      _ ≤ a * (Fintype.card ι * (1 + ∑ p : ι × ι, v (M⁻¹ p.1 p.2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (ha0 j)
          nlinarith
      _ = invFormBound v l * a := by rw [hIFB, mul_comm]
  rw [hβ x]
  calc v (∑ i, β i * l i x) ≤ ∑ i, v (β i * l i x) := v.sum_le _ _
    _ ≤ ∑ _i : ι, invFormBound v l * a * b := Finset.sum_le_sum fun i _ ↦ by
        rw [map_mul]
        by_cases hi : i ∈ T
        · exact mul_le_mul (hβj i) (hx i hi) (v.nonneg _) (mul_nonneg hIFB0 (ha0 i))
        · rw [hβT i hi, map_zero, zero_mul]
          exact mul_nonneg (mul_nonneg hIFB0 (ha0 i)) hb
    _ = Fintype.card ι * invFormBound v l * (⨆ k, v (ζ k)) * b := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ha]
        ring


 
theorem NumberField.exists_one_le_forall_apply_le {K : Type*} [Field K] {ι : Type*} [Finite ι]
    [Nonempty ι] (v : AbsoluteValue K ℝ) {l : ι → Dual K (ι → K)}
    (hl : LinearIndependent K l) :
    ∃ B : ℝ, 1 ≤ B ∧ (∀ _ : Fintype ι, B = invFormBound v l) ∧
      ∀ (x : ι → K) (b : ℝ), 0 ≤ b → (∀ k, v (l k x) ≤ b) → ∀ i, v (x i) ≤ B * b := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set M := LinearMap.toMatrix' (LinearMap.pi l) with hMdef
  set B₀ : ℝ := 1 + ∑ p : ι × ι, v (M⁻¹ p.1 p.2) with hB₀def
  have hB₀ : 1 ≤ B₀ := by
    have : (0 : ℝ) ≤ ∑ p : ι × ι, v (M⁻¹ p.1 p.2) := Finset.sum_nonneg fun p _ ↦ v.nonneg _
    linarith
  have hB : ∀ i k, v (M⁻¹ i k) ≤ B₀ := fun i k ↦ by
    have := Finset.single_le_sum (f := fun p : ι × ι ↦ v (M⁻¹ p.1 p.2))
      (fun p _ ↦ v.nonneg _) (mem_univ (i, k))
    simp only at this
    linarith
  refine ⟨(Fintype.card ι : ℝ) * B₀, ?_, fun inst ↦ ?_, fun x b hb hx i ↦ ?_⟩
  · have : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
    nlinarith
  · rw [Subsingleton.elim inst this]
    rfl
  · have hxi : x i = ∑ k, (l k x) * M⁻¹ i k := by
      rw [← sum_inv_toMatrix'_pi_mul hl x i]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hxi]
    refine (AbsoluteValue.apply_sum_mul_le v (fun k ↦ l k x) (fun k ↦ M⁻¹ i k)).trans ?_
    have h1 : (⨆ k, v (l k x)) ≤ b := Real.iSup_le hx hb
    have h2 : (⨆ k, v (M⁻¹ i k)) ≤ B₀ :=
      Real.iSup_le (fun k ↦ hB i k) (le_trans zero_le_one hB₀)
    have h3 : (0 : ℝ) ≤ ⨆ k, v (l k x) :=
      le_trans (v.nonneg (l (Classical.ofNonempty) x)) (Finite.le_ciSup_of_le _ le_rfl)
    have h5 : (0 : ℝ) ≤ ⨆ k, v (M⁻¹ i k) :=
      le_trans (v.nonneg (M⁻¹ i Classical.ofNonempty)) (Finite.le_ciSup_of_le _ le_rfl)
    have hkey : (⨆ s, v (l s x)) * (⨆ s, v (M⁻¹ i s)) ≤ b * B₀ :=
      mul_le_mul h1 h2 h5 hb
    have h4 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    calc (Fintype.card ι : ℝ) * ((⨆ s, v (l s x)) * ⨆ s, v (M⁻¹ i s))
        ≤ (Fintype.card ι : ℝ) * (b * B₀) := by nlinarith
      _ = (Fintype.card ι : ℝ) * B₀ * b := by ring


namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]
  [Nonempty ι] {n : ℕ} {S₀ : Finset (FinitePlace K)}
  {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {c : AbsoluteValue K ℝ → ι → ℝ}

omit [NumberField K] in

 
theorem exists_one_le_forall_apply_plucker_le (v : AbsoluteValue K ℝ) {l : ι → Dual K (ι → K)}
    (hl : LinearIndependent K l) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (y : Fin n → ι → K) (b : ℝ), 0 ≤ b → (∀ j k, v (l k (y j)) ≤ b) →
      ∀ t : Set.powersetCard ι n, v (plucker n y t) ≤ A * b ^ n := by
  obtain ⟨B, hB1, -, hB⟩ := exists_one_le_forall_apply_le v hl
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  have h2 : (1 : ℝ) ≤ B ^ n := one_le_pow₀ hB1
  refine ⟨n.factorial * B ^ n, by nlinarith, fun y b hb hy t ↦ ?_⟩
  have hcoord : ∀ j i, v (y j i) ≤ B * b := fun j i ↦ hB (y j) b hb (fun k ↦ hy j k) i
  have key := apply_plucker_le v y (b := fun _ ↦ B * b) (fun i j ↦ hcoord j i) t
  rw [Finset.prod_const, Set.powersetCard.card_eq] at key
  calc v (plucker n y t) ≤ n.factorial * (B * b) ^ n := key
    _ = n.factorial * B ^ n * b ^ n := by rw [mul_pow]; ring

 
def cMax (c : AbsoluteValue K ℝ → ι → ℝ) (v : AbsoluteValue K ℝ) : ℝ := ⨆ i, c v i


 
theorem exists_one_le_forall_iSup_apply_plucker_le
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (Q : ℝ), 1 ≤ Q → ∀ y : Fin n → ι → K,
      (∀ j, y j ∈ approxDomain S₀ L c Q) →
        (∀ (w : InfinitePlace K) (t : Set.powersetCard ι n),
            w (plucker n y t) ≤ A * Q ^ ((n : ℝ) * cMax c w.1)) ∧
        (∀ w ∈ S₀, ∀ t : Set.powersetCard ι n,
            w (plucker n y t) ≤ A * Q ^ ((n : ℝ) * cMax c w.1)) ∧
        ∀ w : FinitePlace K, w ∉ S₀ → ∀ t : Set.powersetCard ι n, w (plucker n y t) ≤ 1 := by
  classical
  choose AI hAI1 hAI using fun w : InfinitePlace K ↦
    exists_one_le_forall_apply_plucker_le (n := n) w.1 (hLinf w)
  choose AF hAF1 hAF using fun w : {w : FinitePlace K // w ∈ S₀} ↦
    exists_one_le_forall_apply_plucker_le (n := n) w.1.1 (hLfin w.1 w.2)
  obtain ⟨A₁, hA₁, hA₁le⟩ := Finset.exists_one_le_forall_le (univ : Finset (InfinitePlace K)) AI
  obtain ⟨A₂, hA₂, hA₂le⟩ :=
    Finset.exists_one_le_forall_le (univ : Finset {w : FinitePlace K // w ∈ S₀}) AF
  have hA : (1 : ℝ) ≤ A₁ * A₂ := by
    simpa using mul_le_mul hA₁ hA₂ zero_le_one (by linarith : (0 : ℝ) ≤ A₁)
  refine ⟨A₁ * A₂, hA, fun Q hQ y hy ↦ ⟨?_, ?_, ?_⟩⟩
  · intro w t
    have hb : ∀ j k, w (L w.1 k (y j)) ≤ Q ^ cMax c w.1 := fun j k ↦
      le_trans ((hy j).1 w k)
        (Real.rpow_le_rpow_of_exponent_le hQ (Finite.le_ciSup_of_le k le_rfl))
    have := hAI w y (Q ^ cMax c w.1) (Real.rpow_nonneg (by linarith) _) hb t
    rw [← Real.rpow_natCast (Q ^ cMax c w.1) n, ← Real.rpow_mul (by linarith),
      mul_comm (cMax c w.1)] at this
    refine this.trans ?_
    have h0 : (0 : ℝ) ≤ Q ^ ((n : ℝ) * cMax c w.1) := Real.rpow_nonneg (by linarith) _
    have hle : AI w ≤ A₁ * A₂ :=
      le_trans (hA₁le w (mem_univ w)) (le_mul_of_one_le_right (by linarith) hA₂)
    exact mul_le_mul_of_nonneg_right hle h0
  · intro w hw t
    have hb : ∀ j k, w (L w.1 k (y j)) ≤ Q ^ cMax c w.1 := fun j k ↦
      le_trans ((hy j).2.1 w hw k)
        (Real.rpow_le_rpow_of_exponent_le hQ (Finite.le_ciSup_of_le k le_rfl))
    have := hAF ⟨w, hw⟩ y (Q ^ cMax c w.1) (Real.rpow_nonneg (by linarith) _) hb t
    rw [← Real.rpow_natCast (Q ^ cMax c w.1) n, ← Real.rpow_mul (by linarith),
      mul_comm (cMax c w.1)] at this
    refine this.trans ?_
    have h0 : (0 : ℝ) ≤ Q ^ ((n : ℝ) * cMax c w.1) := Real.rpow_nonneg (by linarith) _
    have hle : AF ⟨w, hw⟩ ≤ A₁ * A₂ :=
      le_trans (hA₂le ⟨w, hw⟩ (mem_univ _)) (le_mul_of_one_le_left (by linarith) hA₁)
    exact mul_le_mul_of_nonneg_right hle h0
  · intro w hw t
    exact apply_plucker_le_one (fun a b ↦ w.add_le a b) (fun b i ↦ (hy b).2.2 w hw i) t

 
theorem prod_mul_rpow_pow {A Q : ℝ} (hQ : 0 < Q) {α : Type*} (s : Finset α) (f : α → ℝ)
    (m : α → ℕ) :
    ∏ a ∈ s, (A * Q ^ f a) ^ m a = A ^ (∑ a ∈ s, m a) * Q ^ (∑ a ∈ s, f a * m a) := by
  rw [Real.rpow_sum_of_pos hQ, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [mul_pow, ← Real.rpow_natCast (Q ^ f a) (m a), ← Real.rpow_mul hQ.le]


 
theorem exists_one_le_forall_mulHeight_plucker_le
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : ℝ), 1 ≤ Q → ∀ y : Fin n → ι → K, LinearIndependent K y →
      (∀ j, y j ∈ approxDomain S₀ L c Q) →
        Height.mulHeight (plucker n y)
          ≤ C * Q ^ ((n : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * cMax c w.1
              + ∑ w ∈ S₀, cMax c w.1)) := by
  obtain ⟨A, hA1, hA⟩ := exists_one_le_forall_iSup_apply_plucker_le (c := c) hLinf hLfin
  have hA0 : (0 : ℝ) ≤ A := by linarith
  refine ⟨A ^ (Height.totalWeight K + #S₀), one_le_pow₀ hA1, fun Q hQ y hyli hy ↦ ?_⟩
  have hQ0 : (0 : ℝ) < Q := by linarith
  obtain ⟨hinf, hfin, hout⟩ := hA Q hQ y hy
  have hz : plucker n y ≠ 0 := plucker_ne_zero hyli
  have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ t, v (plucker n y t) :=
    fun v ↦ Real.iSup_nonneg fun t ↦ v.nonneg _
  have hIsup : ∀ w : InfinitePlace K,
      (⨆ t, w (plucker n y t)) ≤ A * Q ^ ((n : ℝ) * cMax c w.1) := fun w ↦
    Real.iSup_le (hinf w) (by positivity)
  have hFsup : ∀ w ∈ S₀, (⨆ t, w (plucker n y t)) ≤ A * Q ^ ((n : ℝ) * cMax c w.1) :=
    fun w hw ↦ Real.iSup_le (hfin w hw) (by positivity)
  have hOsup : ∀ w : FinitePlace K, w ∉ S₀ → (⨆ t, w (plucker n y t)) ≤ 1 :=
    fun w hw ↦ Real.iSup_le (hout w hw) zero_le_one
  rw [NumberField.mulHeight_eq hz]
  have h1 : (∏ w : InfinitePlace K, (⨆ t, w (plucker n y t)) ^ w.mult)
      ≤ ∏ w : InfinitePlace K, (A * Q ^ ((n : ℝ) * cMax c w.1)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (hnn w.1) _)
      fun w _ ↦ pow_le_pow_left₀ (hnn w.1) (hIsup w) _
  have h2 : (∏ᶠ w : FinitePlace K, ⨆ t, w (plucker n y t))
      ≤ ∏ w ∈ S₀, A * Q ^ ((n : ℝ) * cMax c w.1) := by
    refine le_trans (finprod_le_prod_of_le_one_outside S₀ (fun w ↦ hnn w.1) hOsup
      (FinitePlace.hasFiniteMulSupport_iSup hz)) ?_
    exact Finset.prod_le_prod₀ (fun w _ ↦ hnn w.1) fun w hw ↦ hFsup w hw
  have h3 : (0 : ℝ) ≤ ∏ᶠ w : FinitePlace K, ⨆ t, w (plucker n y t) :=
    finprod_nonneg fun w ↦ hnn w.1
  have h4 : (0 : ℝ) ≤ ∏ w : InfinitePlace K, (A * Q ^ ((n : ℝ) * cMax c w.1)) ^ w.mult :=
    Finset.prod_nonneg fun w _ ↦ pow_nonneg (by positivity) _
  refine le_trans (mul_le_mul h1 h2 h3 h4) ?_
  rw [prod_mul_rpow_pow hQ0 univ (fun w : InfinitePlace K ↦ (n : ℝ) * cMax c w.1)
      (fun w ↦ w.mult),
    show (∏ w ∈ S₀, A * Q ^ ((n : ℝ) * cMax c w.1))
        = ∏ w ∈ S₀, (A * Q ^ ((n : ℝ) * cMax c w.1)) ^ (fun _ : FinitePlace K ↦ 1) w from
      by simp,
    prod_mul_rpow_pow hQ0 S₀ (fun w : FinitePlace K ↦ (n : ℝ) * cMax c w.1) (fun _ ↦ 1)]
  rw [mul_mul_mul_comm, ← pow_add, ← Real.rpow_add hQ0]
  refine le_of_eq (congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_))
  · rw [← NumberField.totalWeight_eq_sum_mult K, Finset.sum_const, smul_eq_mul, mul_one]
  · rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    exact congrArg₂ _ (Finset.sum_congr rfl fun w _ ↦ by ring)
      (Finset.sum_congr rfl fun w _ ↦ by push_cast; ring)

omit [NumberField K] in
 
private theorem bp227_iSup_pos {ρ : Type*} [Finite ρ] {v : AbsoluteValue K ℝ} {a : ρ → K}
    (ha : a ≠ 0) : 0 < ⨆ t, v (a t) := by
  obtain ⟨t, ht⟩ := Function.ne_iff.mp ha
  exact lt_of_lt_of_le (v.pos ht) (Finite.le_ciSup_of_le t le_rfl)

variable (S₀ L n) in
open scoped Classical in




 
noncomputable def normalKappa : ℝ :=
  min (∏ p : InfinitePlace K × Set.powersetCard ι n,
      min 1 ((⨆ t, p.1 (wedgeFormCoeff (L p.1.1) n p.2 t)) ^ p.1.mult
        / ((Fintype.card (Set.powersetCard ι n) : ℝ) ^ Height.totalWeight K
          * Height.mulHeight (wedgeFormCoeff (L p.1.1) n p.2))))
    (∏ p ∈ S₀ ×ˢ (univ : Finset (Set.powersetCard ι n)),
      min 1 ((⨆ t, p.1 (wedgeFormCoeff (L p.1.1) n p.2 t))
        / ((Fintype.card (Set.powersetCard ι n) : ℝ) ^ Height.totalWeight K
          * Height.mulHeight (wedgeFormCoeff (L p.1.1) n p.2))))



 
theorem exists_pos_forall_mul_iSup_le (hlk : 1 + n = Fintype.card ι)
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1)) :
    ∃ κ : ℝ, 0 < κ ∧ κ = normalKappa n S₀ L ∧ ∀ y : Fin n → ι → K,
      (∀ (w : InfinitePlace K) (s : Set.powersetCard ι n),
          plucker n (fun j i ↦ L w.1 i (y j)) s ≠ 0 →
          κ * (⨆ t, w (plucker n y t)) ^ w.mult
            ≤ Height.mulHeight (plucker n y)
                * w (plucker n (fun j i ↦ L w.1 i (y j)) s) ^ w.mult) ∧
      ∀ w ∈ S₀, ∀ s : Set.powersetCard ι n,
          plucker n (fun j i ↦ L w.1 i (y j)) s ≠ 0 →
          κ * (⨆ t, w (plucker n y t))
            ≤ Height.mulHeight (plucker n y)
                * w (plucker n (fun j i ↦ L w.1 i (y j)) s) := by
  classical
  have hne : Nonempty (Set.powersetCard ι n) :=
    ⟨Set.powersetCard.omitOne hlk Classical.ofNonempty⟩
  set N : ℝ := (Fintype.card (Set.powersetCard ι n) : ℝ) ^ Height.totalWeight K with hNdef
  have hN0 : 0 < N := pow_pos (by exact_mod_cast Fintype.card_pos) _
  set κI : InfinitePlace K × Set.powersetCard ι n → ℝ := fun p ↦
    (⨆ t, p.1 (wedgeFormCoeff (L p.1.1) n p.2 t)) ^ p.1.mult
      / (N * Height.mulHeight (wedgeFormCoeff (L p.1.1) n p.2)) with hκIdef
  set κF : FinitePlace K × Set.powersetCard ι n → ℝ := fun p ↦
    (⨆ t, p.1 (wedgeFormCoeff (L p.1.1) n p.2 t))
      / (N * Height.mulHeight (wedgeFormCoeff (L p.1.1) n p.2)) with hκFdef
  have hposI : ∀ p : InfinitePlace K × Set.powersetCard ι n, 0 < κI p := fun p ↦
    div_pos (pow_pos (bp227_iSup_pos (wedgeCoeff_ne_zero (hLinf p.1) p.2)) _)
      (mul_pos hN0 (Height.mulHeight_pos _))
  have hposF : ∀ p ∈ S₀ ×ˢ (univ : Finset (Set.powersetCard ι n)), 0 < κF p := by
    intro p hp
    rw [Finset.mem_product] at hp
    exact div_pos (bp227_iSup_pos (wedgeCoeff_ne_zero (hLfin p.1 hp.1) p.2))
      (mul_pos hN0 (Height.mulHeight_pos _))
  obtain ⟨κ₁, hκ₁, hκ₁eq, hκ₁le⟩ := Finset.exists_pos_forall_le univ κI fun p _ ↦ hposI p
  obtain ⟨κ₂, hκ₂, hκ₂eq, hκ₂le⟩ := Finset.exists_pos_forall_le (S₀ ×ˢ univ) κF hposF
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, by rw [hκ₁eq, hκ₂eq, normalKappa],
    fun y ↦ ⟨fun w s hD ↦ ?_, fun w hw s hD ↦ ?_⟩⟩
  · set a := wedgeFormCoeff (L w.1) n s with hadef
    have hDz : (∑ t, a t * plucker n y t) = plucker n (fun j i ↦ L w.1 i (y j)) s := by
      rw [plucker_pi_apply, wedgeForms_eq_sum]
    have key := InfinitePlace.iSup_mul_iSup_pow_mult_le w a (plucker n y) (by rw [hDz]; exact hD)
    rw [mul_pow, hDz] at key
    have hHa : 0 < Height.mulHeight a := Height.mulHeight_pos _
    have hzn : (0 : ℝ) ≤ (⨆ t, w (plucker n y t)) ^ w.mult :=
      pow_nonneg (Real.iSup_nonneg fun t ↦ w.1.nonneg _) _
    calc min κ₁ κ₂ * (⨆ t, w (plucker n y t)) ^ w.mult
        ≤ ((⨆ t, w (a t)) ^ w.mult / (N * Height.mulHeight a))
            * (⨆ t, w (plucker n y t)) ^ w.mult :=
          mul_le_mul_of_nonneg_right
            (le_trans (min_le_left _ _) (hκ₁le (w, s) (mem_univ _))) hzn
      _ ≤ Height.mulHeight (plucker n y)
            * w (plucker n (fun j i ↦ L w.1 i (y j)) s) ^ w.mult := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hN0 hHa)]
          exact le_trans key (le_of_eq (by ring))
  · set a := wedgeFormCoeff (L w.1) n s with hadef
    have hDz : (∑ t, a t * plucker n y t) = plucker n (fun j i ↦ L w.1 i (y j)) s := by
      rw [plucker_pi_apply, wedgeForms_eq_sum]
    have key := FinitePlace.iSup_mul_iSup_le w a (plucker n y) (by rw [hDz]; exact hD)
    rw [hDz] at key
    have hHa : 0 < Height.mulHeight a := Height.mulHeight_pos _
    have hzn : (0 : ℝ) ≤ ⨆ t, w (plucker n y t) := Real.iSup_nonneg fun t ↦ w.1.nonneg _
    calc min κ₁ κ₂ * (⨆ t, w (plucker n y t))
        ≤ ((⨆ t, w (a t)) / (N * Height.mulHeight a)) * (⨆ t, w (plucker n y t)) :=
          mul_le_mul_of_nonneg_right
            (le_trans (min_le_right _ _)
              (hκ₂le (w, s) (Finset.mem_product.mpr ⟨hw, mem_univ _⟩))) hzn
      _ ≤ Height.mulHeight (plucker n y)
            * w (plucker n (fun j i ↦ L w.1 i (y j)) s) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hN0 hHa)]
          exact le_trans key (le_of_eq (by ring))

 
def weightAt (S₀ : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (k : AbsoluteValue K ℝ → ι) : ℝ :=
  ∑ v : InfinitePlace K, (v.mult : ℝ) * c v.1 (k v.1) + ∑ v ∈ S₀, c v.1 (k v.1)

omit [Nonempty ι] in


 
theorem prod_apply_plucker_pi_le (hlk : 1 + n = Fintype.card ι) {Q : ℝ} (hQ : 1 ≤ Q)
    {y : Fin n → ι → K} (hy : ∀ j, y j ∈ approxDomain S₀ L c Q)
    (k : AbsoluteValue K ℝ → ι) :
    (∏ w : InfinitePlace K, w (plucker n (fun j i ↦ L w.1 i (y j))
          (Set.powersetCard.omitOne hlk (k w.1))) ^ w.mult)
        * ∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j))
          (Set.powersetCard.omitOne hlk (k w.1)))
      ≤ ((n.factorial : ℝ) ^ Height.totalWeight K)
          * Q ^ (approxWeight S₀ c - weightAt S₀ c k) := by
  classical
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hsum : ∀ (v : AbsoluteValue K ℝ) (i₀ : ι),
      ∑ i ∈ ((Set.powersetCard.omitOne hlk i₀ : Set.powersetCard ι n) : Finset ι), c v i
        = (∑ i, c v i) - c v i₀ := by
    intro v i₀
    rw [Set.powersetCard.coe_omitOne]
    have := Finset.sum_compl_add_sum ({i₀} : Finset ι) (fun i ↦ c v i)
    simp only [Finset.sum_singleton] at this
    linarith
  have hI : ∀ w : InfinitePlace K,
      w (plucker n (fun j i ↦ L w.1 i (y j)) (Set.powersetCard.omitOne hlk (k w.1)))
        ≤ (n.factorial : ℝ) * Q ^ ((∑ i, c w.1 i) - c w.1 (k w.1)) := by
    intro w
    rw [← hsum w.1 (k w.1), Real.rpow_sum_of_pos hQ0]
    exact apply_plucker_pi_le w.1 (L w.1) y (fun i j ↦ (hy j).1 w i) _
  have hF : ∀ w ∈ S₀,
      w (plucker n (fun j i ↦ L w.1 i (y j)) (Set.powersetCard.omitOne hlk (k w.1)))
        ≤ (1 : ℝ) * Q ^ ((∑ i, c w.1 i) - c w.1 (k w.1)) := by
    intro w hw
    rw [← hsum w.1 (k w.1), Real.rpow_sum_of_pos hQ0, one_mul]
    exact apply_plucker_pi_le_of_isNonarchimedean (fun a b ↦ w.add_le a b) (L w.1) y
      (fun i ↦ Real.rpow_nonneg hQ0.le _) (fun i j ↦ (hy j).2.1 w hw i) _
  have h1 : (∏ w : InfinitePlace K, w (plucker n (fun j i ↦ L w.1 i (y j))
          (Set.powersetCard.omitOne hlk (k w.1))) ^ w.mult)
      ≤ ∏ w : InfinitePlace K,
          ((n.factorial : ℝ) * Q ^ ((∑ i, c w.1 i) - c w.1 (k w.1))) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (w.1.nonneg _) _)
      fun w _ ↦ pow_le_pow_left₀ (w.1.nonneg _) (hI w) _
  have h2 : (∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j))
          (Set.powersetCard.omitOne hlk (k w.1))))
      ≤ ∏ w ∈ S₀,
          ((1 : ℝ) * Q ^ ((∑ i, c w.1 i) - c w.1 (k w.1))) ^ (fun _ ↦ 1 : FinitePlace K → ℕ) w := by
    simp only [pow_one]
    exact Finset.prod_le_prod₀ (fun w _ ↦ w.1.nonneg _) fun w hw ↦ hF w hw
  refine le_trans (mul_le_mul h1 h2 (Finset.prod_nonneg fun w _ ↦ w.1.nonneg _)
    (Finset.prod_nonneg fun w _ ↦ pow_nonneg (by positivity) _)) (le_of_eq ?_)
  rw [prod_mul_rpow_pow hQ0 univ (fun w : InfinitePlace K ↦ (∑ i, c w.1 i) - c w.1 (k w.1))
      (fun w ↦ w.mult),
    prod_mul_rpow_pow hQ0 S₀ (fun w : FinitePlace K ↦ (∑ i, c w.1 i) - c w.1 (k w.1))
      (fun _ ↦ 1),
    one_pow, one_mul, mul_assoc, ← Real.rpow_add hQ0]
  refine congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_)
  · rw [← NumberField.totalWeight_eq_sum_mult K]
  · rw [approxWeight, weightAt]
    simp only [Nat.cast_one, mul_one]
    rw [show (∑ w : InfinitePlace K, ((∑ i, c w.1 i) - c w.1 (k w.1)) * (w.mult : ℝ))
          = (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, c w.1 i)
            - ∑ w : InfinitePlace K, (w.mult : ℝ) * c w.1 (k w.1) from by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ ↦ by ring,
      show (∑ w ∈ S₀, ((∑ i, c w.1 i) - c w.1 (k w.1)))
          = (∑ w ∈ S₀, ∑ i, c w.1 i) - ∑ w ∈ S₀, c w.1 (k w.1) from
        Finset.sum_sub_distrib (fun w : FinitePlace K ↦ ∑ i, c w.1 i)
          (fun w : FinitePlace K ↦ c w.1 (k w.1))]
    ring

omit [Nonempty ι] in

 
theorem mulHeight_plucker_le_prod {Q : ℝ} {y : Fin n → ι → K} (hyli : LinearIndependent K y)
    (hy : ∀ j, y j ∈ approxDomain S₀ L c Q) :
    Height.mulHeight (plucker n y)
      ≤ (∏ w : InfinitePlace K, (⨆ t, w (plucker n y t)) ^ w.mult)
          * ∏ w ∈ S₀, ⨆ t, w (plucker n y t) := by
  have hz : plucker n y ≠ 0 := plucker_ne_zero hyli
  have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ t, v (plucker n y t) :=
    fun v ↦ Real.iSup_nonneg fun t ↦ v.nonneg _
  rw [NumberField.mulHeight_eq hz]
  refine mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun w _ ↦ pow_nonneg (hnn w.1) _)
  refine finprod_le_prod_of_le_one_outside S₀ (fun w ↦ hnn w.1) (fun w hw ↦ ?_)
    (FinitePlace.hasFiniteMulSupport_iSup hz)
  exact Real.iSup_le
    (fun t ↦ apply_plucker_le_one (fun a b ↦ w.add_le a b) (fun b i ↦ (hy b).2.2 w hw i) t)
    zero_le_one



 
theorem exists_pos_forall_prod_le (hlk : 1 + n = Fintype.card ι)
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1)) :
    ∃ κ : ℝ, 0 < κ ∧ κ = normalKappa n S₀ L ∧
      ∀ {Q : ℝ} (y : Fin n → ι → K), LinearIndependent K y →
      (∀ j, y j ∈ approxDomain S₀ L c Q) →
      ∀ s : AbsoluteValue K ℝ → Set.powersetCard ι n,
        (∀ w : InfinitePlace K, plucker n (fun j i ↦ L w.1 i (y j)) (s w.1) ≠ 0) →
        (∀ w ∈ S₀, plucker n (fun j i ↦ L w.1 i (y j)) (s w.1) ≠ 0) →
        κ ^ (Fintype.card (InfinitePlace K) + #S₀) * Height.mulHeight (plucker n y)
          ≤ Height.mulHeight (plucker n y) ^ (Fintype.card (InfinitePlace K) + #S₀)
            * ((∏ w : InfinitePlace K,
                  w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) ^ w.mult)
                * ∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1))) := by
  obtain ⟨κ, hκ0, hκeq, hκ⟩ := exists_pos_forall_mul_iSup_le hlk hLinf hLfin
  refine ⟨κ, hκ0, hκeq, fun {Q} y hyli hy s hsI hsF ↦ ?_⟩
  obtain ⟨hI, hF⟩ := hκ y
  set H := Height.mulHeight (plucker n y) with hHdef
  have hH0 : 0 < H := Height.mulHeight_pos _
  have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ t, v (plucker n y t) :=
    fun v ↦ Real.iSup_nonneg fun t ↦ v.nonneg _
  have h1 : (∏ w : InfinitePlace K, κ * (⨆ t, w (plucker n y t)) ^ w.mult)
      ≤ ∏ w : InfinitePlace K,
          H * w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ ↦ mul_nonneg hκ0.le (pow_nonneg (hnn w.1) _))
      fun w _ ↦ hI w (s w.1) (hsI w)
  have h2 : (∏ w ∈ S₀, κ * ⨆ t, w (plucker n y t))
      ≤ ∏ w ∈ S₀, H * w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) :=
    Finset.prod_le_prod₀ (fun w _ ↦ mul_nonneg hκ0.le (hnn w.1))
      fun w hw ↦ hF w hw (s w.1) (hsF w hw)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ] at h1
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_const] at h2
  have hmul := mul_le_mul h1 h2
    (mul_nonneg (pow_nonneg hκ0.le _) (Finset.prod_nonneg fun w _ ↦ hnn w.1))
    (mul_nonneg (pow_nonneg hH0.le _)
      (Finset.prod_nonneg fun w _ ↦ pow_nonneg (w.1.nonneg _) _))
  have hHle := mulHeight_plucker_le_prod (c := c) hyli hy
  calc κ ^ (Fintype.card (InfinitePlace K) + #S₀) * H
      ≤ κ ^ (Fintype.card (InfinitePlace K) + #S₀)
          * ((∏ w : InfinitePlace K, (⨆ t, w (plucker n y t)) ^ w.mult)
              * ∏ w ∈ S₀, ⨆ t, w (plucker n y t)) :=
        mul_le_mul_of_nonneg_left hHle (pow_nonneg hκ0.le _)
    _ = (κ ^ Fintype.card (InfinitePlace K)
            * ∏ w : InfinitePlace K, (⨆ t, w (plucker n y t)) ^ w.mult)
          * (κ ^ #S₀ * ∏ w ∈ S₀, ⨆ t, w (plucker n y t)) := by rw [pow_add]; ring
    _ ≤ (H ^ Fintype.card (InfinitePlace K)
            * ∏ w : InfinitePlace K,
                w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) ^ w.mult)
          * (H ^ #S₀ * ∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1))) := hmul
    _ = H ^ (Fintype.card (InfinitePlace K) + #S₀)
          * ((∏ w : InfinitePlace K,
                w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) ^ w.mult)
              * ∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1))) := by
        rw [pow_add]; ring

end NumberField
end
end
end BaysSec_227

section BaysSec_228




 


























































































 

 public section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace exteriorPower

open scoped Pointwise

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [NumberField K] in
 
theorem InfinitePlace.not_isNonarchimedean (w : InfinitePlace K) : ¬ IsNonarchimedean w.1 := by
  intro h
  have h2 := h 1 1
  have : w.1 (1 + 1) = 2 := by
    have := w.map_natCast 2
    rw [Nat.cast_ofNat, Nat.cast_ofNat] at this
    rw [one_add_one_eq_two]
    exact this
  rw [this, map_one, max_self] at h2
  norm_num at h2

omit [NumberField K] [LinearOrder ι] in
 
theorem linearIndependent_add_sum_smul {x : Fin (Fintype.card ι) → ι → K}
    (hx : LinearIndependent K x) (ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K) :
    LinearIndependent K fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l := by
  set y := fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l
  have hmem : ∀ n, ∀ j : Fin (Fintype.card ι), (j : ℕ) < n →
      x j ∈ Submodule.span K (Set.range y) := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      have hxj : x j = y j - ∑ l ∈ Finset.Iio j, ξ j l • x l := by simp [y]
      rw [hxj]
      refine Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
        (Submodule.sum_mem _ fun l hl ↦ ?_)
      exact Submodule.smul_mem _ _ (ih l (by rw [Finset.mem_Iio] at hl; omega))
  have hsp : Submodule.span K (Set.range x) = ⊤ :=
    hx.span_eq_top_of_card_eq_finrank' (by simp)
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
  rw [← hsp, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact hmem _ j (Nat.lt_succ_self _)


open scoped Classical in
 
noncomputable def wedgeExponent (c : AbsoluteValue K ℝ → ι → ℝ)
    (π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι) (μ : ℕ → ℝ) (C Q : ℝ) (k p : ℕ)
    (v : AbsoluteValue K ℝ) (T : Set.powersetCard ι p) : ℝ :=
  ∑ t ∈ (T : Finset ι), c v t + if IsNonarchimedean v then 0 else Real.logb Q
    (C * (∏ t ∈ (T : Finset ι), μ ((π v).symm t)) *
      if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ) then μ (k - 1) / μ k else 1)

section Exponent

variable {c : AbsoluteValue K ℝ → ι → ℝ} {π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι}
  {μ : ℕ → ℝ} {C Q : ℝ} {k p : ℕ}

omit [NumberField K] in
private theorem bp228_rpow_wedgeExponent_of_isNonarchimedean (hQ : 0 < Q) {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (T : Set.powersetCard ι p) :
    Q ^ wedgeExponent c π μ C Q k p v T = ∏ t ∈ (T : Finset ι), Q ^ c v t := by
  simp only [wedgeExponent, hv, ↓reduceIte, add_zero]
  exact Real.rpow_sum_of_pos hQ _ _

omit [NumberField K] in
private theorem bp228_rpow_wedgeExponent_of_not_isNonarchimedean (hQ : 0 < Q) (hQ1 : Q ≠ 1)
    {v : AbsoluteValue K ℝ} (hv : ¬ IsNonarchimedean v) (T : Set.powersetCard ι p)
    (hpos : 0 < C * (∏ t ∈ (T : Finset ι), μ ((π v).symm t)) *
      if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ) then μ (k - 1) / μ k else 1) :
    Q ^ wedgeExponent c π μ C Q k p v T = (∏ t ∈ (T : Finset ι), Q ^ c v t) *
      (C * (∏ t ∈ (T : Finset ι), μ ((π v).symm t)) *
        if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ) then μ (k - 1) / μ k else 1) := by
  classical
  simp only [wedgeExponent, hv, ↓reduceIte]
  rw [Real.rpow_add hQ, Real.rpow_sum_of_pos hQ, Real.rpow_logb hQ hQ1 hpos]

end Exponent




 
private theorem bp228_prod_min_le {N k p : ℕ} {μ : ℕ → ℝ} (hμm : MonotoneOn μ (Set.Iio N))
    (hμp : ∀ j < N, 0 < μ j) {i j : Fin p → ℕ} (hi : ∀ b, i b < N) (hj : ∀ b, j b < N)
    (hk : ∃ b, j b < k) (P : Prop) [Decidable P] (hP : P → ∀ b, k ≤ i b) :
    ∏ b, min (μ (i b)) (μ (j b)) ≤ (if P then μ (k - 1) / μ k else 1) * ∏ b, μ (i b) := by
  have hm0 : ∀ b, 0 ≤ min (μ (i b)) (μ (j b)) := fun b ↦
    le_min (hμp _ (hi b)).le (hμp _ (hj b)).le
  split_ifs with hPt
  · have htop := hP hPt
    obtain ⟨b₀, hb₀⟩ := hk
    have hkN : k < N := (htop b₀).trans_lt (hi b₀)
    have hk0 : 0 < μ k := hμp k hkN
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b₀),
      ← Finset.mul_prod_erase _ (fun b ↦ μ (i b)) (Finset.mem_univ b₀), ← mul_assoc]
    refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun b _ ↦ hm0 b) fun b _ ↦ min_le_left _ _)
      (Finset.prod_nonneg fun b _ ↦ hm0 b) ?_
    · calc min (μ (i b₀)) (μ (j b₀)) ≤ μ (j b₀) := min_le_right _ _
        _ ≤ μ (k - 1) := hμm (hj b₀) (by simp only [Set.mem_Iio]; omega) (by omega)
        _ = μ (k - 1) / μ k * μ k := by field_simp
        _ ≤ μ (k - 1) / μ k * μ (i b₀) := by
          refine mul_le_mul_of_nonneg_left (hμm hkN (hi b₀) (htop b₀)) ?_
          exact div_nonneg (hμp _ (by omega)).le hk0.le
    · exact mul_nonneg (div_nonneg (hμp _ (by omega)).le hk0.le) (hμp _ (hi b₀)).le
  · rw [one_mul]
    exact Finset.prod_le_prod₀ (fun b _ ↦ hm0 b) fun b _ ↦ min_le_left _ _

omit [NumberField K] in
open scoped Classical in




 
theorem apply_wedgeForms_plucker_le (v : AbsoluteValue K ℝ) (l : ι → Dual K (ι → K))
    (σ : Fin (Fintype.card ι) ≃ ι) {μ : ℕ → ℝ} (hμm : MonotoneOn μ (Set.Iio (Fintype.card ι)))
    (hμp : ∀ j < Fintype.card ι, 0 < μ j) {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i) {CE : ℝ} (hCE : 0 < CE)
    {y : Fin (Fintype.card ι) → ι → K}
    (hy : ∀ i j, v (l (σ i) (y j)) ≤ CE * ν (σ i) * min (μ i) (μ j)) {k p : ℕ}
    (J : Set.powersetCard (Fin (Fintype.card ι)) p) (hJ : ∃ j ∈ J, (j : ℕ) < k)
    (T : Set.powersetCard ι p) :
    v (wedgeForms l p T (plucker p (y ∘ Set.powersetCard.ofFinEmbEquiv.symm J))) ≤
      (Fintype.card ι).factorial * max 1 CE ^ Fintype.card ι * ((∏ t ∈ (T : Finset ι), ν t) *
        ((if ∀ t ∈ (T : Finset ι), k ≤ (σ.symm t : ℕ) then μ (k - 1) / μ k else 1) *
          ∏ t ∈ (T : Finset ι), μ (σ.symm t))) := by
  set eJ := Set.powersetCard.ofFinEmbEquiv.symm J with heJ
  set eT := Set.powersetCard.ofFinEmbEquiv.symm T with heT
  obtain ⟨j₀, hj₀J, hj₀k⟩ := hJ
  obtain ⟨b₀, hb₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J j₀).2 hj₀J
  have hbJ : ∃ b, ((eJ b : Fin (Fintype.card ι)) : ℕ) < k := ⟨b₀, by rw [heJ, hb₀]; exact hj₀k⟩
  have hpN : p ≤ Fintype.card ι := by
    have := Finset.card_le_univ (J : Finset (Fin (Fintype.card ι)))
    rwa [Set.powersetCard.card_eq, Fintype.card_fin] at this
  
  have hperm : ∀ (τ : Equiv.Perm (Fin p)) (g : ι → ℝ),
      ∏ b, g (eT (τ b)) = ∏ t ∈ (T : Finset ι), g t :=
    fun τ g ↦ (Equiv.prod_comp τ fun a ↦ g (eT a)).trans
      (Set.powersetCard.prod_comp_ofFinEmbEquiv_symm T g)
  set P : Prop := ∀ t ∈ (T : Finset ι), k ≤ (σ.symm t : ℕ) with hPdef
  have hρ : 0 ≤ if P then μ (k - 1) / μ k else 1 := by
    split_ifs with hP
    · obtain ⟨a, -⟩ : ∃ a : Fin p, True := ⟨⟨0, by have := b₀.2; omega⟩, trivial⟩
      have hk := hP (eT a) ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).1
        ⟨a, rfl⟩)
      have hkN := (σ.symm (eT a)).2
      exact (div_pos (hμp _ (by omega)) (hμp _ (by omega))).le
    · exact zero_le_one
  have hμT : 0 ≤ ∏ t ∈ (T : Finset ι), μ (σ.symm t) :=
    Finset.prod_nonneg fun t _ ↦ (hμp _ (σ.symm t).2).le
  have hνT : 0 ≤ ∏ t ∈ (T : Finset ι), ν t := Finset.prod_nonneg fun t _ ↦ hν t
  rw [wedgeForms_plucker]
  have hterm : ∀ τ : Equiv.Perm (Fin p),
      ∏ b, v ((Matrix.of fun a b ↦ l (eT a) ((y ∘ eJ) b)) (τ b) b) ≤
        max 1 CE ^ p * ((∏ t ∈ (T : Finset ι), ν t) *
          ((if P then μ (k - 1) / μ k else 1) * ∏ t ∈ (T : Finset ι), μ (σ.symm t))) := by
    intro τ
    have hb : ∀ b, v ((Matrix.of fun a b ↦ l (eT a) ((y ∘ eJ) b)) (τ b) b) ≤
        CE * ν (eT (τ b)) * min (μ (σ.symm (eT (τ b)))) (μ (eJ b)) := by
      intro b
      have h := hy (σ.symm (eT (τ b))) (eJ b)
      rw [Equiv.apply_symm_apply] at h
      exact h
    refine (Finset.prod_le_prod₀ (fun b _ ↦ v.nonneg _) fun b _ ↦ hb b).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hperm τ ν, ← hperm τ fun t ↦ μ (σ.symm t)]
    have hmin := bp228_prod_min_le (N := Fintype.card ι) hμm hμp
      (i := fun b ↦ ((σ.symm (eT (τ b)) : Fin (Fintype.card ι)) : ℕ))
      (j := fun b ↦ ((eJ b : Fin (Fintype.card ι)) : ℕ)) (fun b ↦ Fin.is_lt _)
      (fun b ↦ Fin.is_lt _) hbJ P fun hP b ↦
        hP _ ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).1 ⟨τ b, rfl⟩)
    calc CE ^ p * (∏ t ∈ (T : Finset ι), ν t) * ∏ b, min (μ (σ.symm (eT (τ b)))) (μ (eJ b))
        ≤ CE ^ p * (∏ t ∈ (T : Finset ι), ν t) * ((if P then μ (k - 1) / μ k else 1) *
            ∏ b, μ (σ.symm (eT (τ b)))) :=
          mul_le_mul_of_nonneg_left hmin (mul_nonneg (by positivity) hνT)
      _ ≤ max 1 CE ^ p * ((∏ t ∈ (T : Finset ι), ν t) *
            ((if P then μ (k - 1) / μ k else 1) * ∏ b, μ (σ.symm (eT (τ b))))) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hCE.le (le_max_right _ _) _) ?_
          rw [hperm τ fun t ↦ μ (σ.symm t)]
          positivity
  refine (v.apply_det_le _ hterm).trans ?_
  have hfac : ((p.factorial : ℕ) : ℝ) * max 1 CE ^ p ≤
      (Fintype.card ι).factorial * max 1 CE ^ Fintype.card ι := by
    gcongr
    · exact le_max_left _ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hfac (by positivity)


variable (K) in

 
noncomputable def pluckerConst (N : ℕ) : ℝ :=
  N.factorial * max 1 (evertseConst (finrank ℚ K * reducedBasisBound K) N) ^ N

variable (K ι) in

 
theorem exists_plucker_mem_approxDomain_wedgeForms : ∃ C : ℝ, 0 < C ∧
    C = pluckerConst K (Fintype.card ι) ∧
    ∀ (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)),
    (∀ w : InfinitePlace K, LinearIndependent K (L w.1)) →
    (∀ v ∈ Sfin, LinearIndependent K (L v.1)) →
    ∀ (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ), 1 < Q →
    ∀ (x : Fin (Fintype.card ι) → ι → K), LinearIndependent K x →
    ∀ μ : ℕ → ℝ, MonotoneOn μ (Set.Iio (Fintype.card ι)) →
    (∀ j < Fintype.card ι, 0 < μ j) →
    (∀ j, x j ∈ approxModule Sfin L c Q ∧
      (fun i ↦ mixedEmbedding K (x j i)) ∈ μ j • approxBody L c Q) →
    ∃ ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K,
      (∀ i j, ∀ v : FinitePlace K, v ∉ Sfin → v (ξ i j) ≤ 1) ∧
      ∃ π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι, ∀ k p : ℕ,
        ∀ J : Set.powersetCard (Fin (Fintype.card ι)) p, (∃ j ∈ J, (j : ℕ) < k) →
          plucker p ((fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l) ∘
              Set.powersetCard.ofFinEmbEquiv.symm J) ∈
            approxDomain Sfin (fun v ↦ wedgeForms (L v) p) (wedgeExponent c π μ C Q k p) Q := by
  obtain ⟨CE, hCE, hCEeq, hev⟩ := exists_evertse K ι
  refine ⟨(Fintype.card ι).factorial * max 1 CE ^ Fintype.card ι, by positivity,
    by rw [hCEeq, pluckerConst], ?_⟩
  intro Sfin L hLInf hLFin c Q hQ x hx μ hμm hμp hxm
  classical
  have hQ0 : 0 < Q := by linarith
  have hna : ∀ v : FinitePlace K, IsNonarchimedean v.1 := fun v a b ↦ v.add_le a b
  set μ' : AbsoluteValue K ℝ → Fin (Fintype.card ι) → ℝ :=
    fun v j ↦ if IsNonarchimedean v then 1 else μ j with hμ'
  set ν : AbsoluteValue K ℝ → ι → ℝ := fun v i ↦ Q ^ c v i with hν
  have hmono : ∀ v, Monotone (μ' v) := fun v i j hij ↦ by
    by_cases hv : IsNonarchimedean v
    · simp [hμ', hv]
    · simp only [hμ', hv, ↓reduceIte]
      exact hμm i.2 j.2 hij
  have hinf : ∀ (w : InfinitePlace K) i j, w (L w.1 i (x j)) ≤ ν w.1 i * μ' w.1 j := by
    intro w i j
    have h := ((mem_smul_approxBody_iff (hμp j j.2)).1 (hxm j).2) w i
    rw [normAtPlace_sum_mixedEmbedding] at h
    simp only [hμ', hν, InfinitePlace.not_isNonarchimedean w, ↓reduceIte]
    linarith
  have hfin : ∀ v ∈ Sfin, ∀ i j, v (L v.1 i (x j)) ≤ ν v.1 i * μ' v.1 j := by
    intro v hv i j
    have h := (hxm j).1.1 v hv i
    simp only [hμ', hν, hna v, ↓reduceIte, mul_one]
    rwa [abs_of_pos hQ0] at h
  obtain ⟨ξ, hξ, π, hπinf, hπfin⟩ := hev Sfin L hLInf hLFin x hx μ' ν hmono
    (fun v i ↦ Real.rpow_pos_of_pos hQ0 _) hinf hfin
  refine ⟨ξ, hξ, π, fun k p J hJ ↦ ?_⟩
  set y := fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l with hy
  set eJ := Set.powersetCard.ofFinEmbEquiv.symm J with heJ
  obtain ⟨j₀, hj₀J, hj₀k⟩ := hJ
  obtain ⟨b₀, -⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J j₀).2 hj₀J
  
  have hperm : ∀ (T : Set.powersetCard ι p) (σ : Equiv.Perm (Fin p)) (g : ι → ℝ),
      ∏ b, g (Set.powersetCard.ofFinEmbEquiv.symm T (σ b)) = ∏ t ∈ (T : Finset ι), g t :=
    fun T σ g ↦ (Equiv.prod_comp σ fun a ↦ g (Set.powersetCard.ofFinEmbEquiv.symm T a)).trans
      (Set.powersetCard.prod_comp_ofFinEmbEquiv_symm T g)
  refine ⟨fun w T ↦ ?_, fun v hv T ↦ ?_, fun v hv s ↦ ?_⟩
  · 
    have hμT : 0 < ∏ t ∈ (T : Finset ι), μ ((π w.1).symm t) :=
      Finset.prod_pos fun t _ ↦ hμp _ ((π w.1).symm t).2
    have hρ : 0 < if ∀ t ∈ (T : Finset ι), k ≤ ((π w.1).symm t : ℕ) then μ (k - 1) / μ k
        else 1 := by
      split_ifs with hP
      · obtain ⟨a, -⟩ : ∃ a : Fin p, True := ⟨⟨0, by have := b₀.2; omega⟩, trivial⟩
        have hk := hP (Set.powersetCard.ofFinEmbEquiv.symm T a)
          ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).1 ⟨a, rfl⟩)
        have hkN := ((π w.1).symm (Set.powersetCard.ofFinEmbEquiv.symm T a)).2
        exact div_pos (hμp _ (by omega)) (hμp _ (by omega))
      · exact one_pos
    rw [bp228_rpow_wedgeExponent_of_not_isNonarchimedean hQ0 hQ.ne'
      (InfinitePlace.not_isNonarchimedean w) T (by positivity)]
    have hy : ∀ i j, w.1 (L w.1 (π w.1 i) (y j)) ≤
        CE * Q ^ c w.1 (π w.1 i) * min (μ i) (μ j) := by
      intro i j
      have h := hπinf w i j
      simp only [hμ', hν, InfinitePlace.not_isNonarchimedean w, ↓reduceIte] at h
      exact h
    refine (apply_wedgeForms_plucker_le w.1 (L w.1) (π w.1) hμm hμp
      (fun i ↦ (Real.rpow_pos_of_pos hQ0 _).le) hCE hy J ⟨j₀, hj₀J, hj₀k⟩ T).trans
      (le_of_eq ?_)
    ring
  · 
    rw [wedgeForms_plucker, bp228_rpow_wedgeExponent_of_isNonarchimedean hQ0 (hna v) T]
    refine AbsoluteValue.apply_det_le_of_isNonarchimedean (hna v) _
      (Finset.prod_nonneg fun t _ ↦ (Real.rpow_pos_of_pos hQ0 _).le) fun σ ↦ ?_
    rw [← hperm T σ fun t ↦ Q ^ c v.1 t]
    refine Finset.prod_le_prod₀ (fun b _ ↦ v.1.nonneg _) fun b _ ↦ ?_
    have h := hπfin v hv ((π v.1).symm (Set.powersetCard.ofFinEmbEquiv.symm T (σ b))) (eJ b)
    simp only [Equiv.apply_symm_apply, hμ', hν, hna v, ↓reduceIte, min_self, mul_one] at h
    exact h
  · 
    have hyint : ∀ j i, v (y j i) ≤ 1 := fun j i ↦ by
      simp only [hy, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine (hna v _ _).trans (max_le ((hxm j).1.2 v hv i) ?_)
      refine Finset.sum_induction _ (fun z ↦ v z ≤ 1)
        (fun a b ha hb ↦ (hna v a b).trans (max_le ha hb)) (by simp) fun l _ ↦ ?_
      rw [map_mul]
      calc v (ξ j l) * v (x l i) ≤ 1 * 1 :=
            mul_le_mul (hξ j l v hv) ((hxm l).1.2 v hv i) (v.1.nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact apply_plucker_le_one (hna v) (fun b i ↦ hyint _ i) s


open scoped Classical in
 
theorem prod_ite_topBlock (σ : Fin (Fintype.card ι) ≃ ι) {k p : ℕ}
    (h : k + p = Fintype.card ι) (r : ℝ) :
    ∏ T : Set.powersetCard ι p,
      (if ∀ t ∈ (T : Finset ι), k ≤ (σ.symm t : ℕ) then r else 1) = r := by
  set T₀ := Set.powersetCard.map p σ.toEmbedding (topBlock h) with hT₀
  have hT : ∀ T : Set.powersetCard ι p, (∀ t ∈ (T : Finset ι), k ≤ (σ.symm t : ℕ)) ↔ T = T₀ := by
    intro T
    constructor
    · intro hT
      refine Set.powersetCard.eq_iff_subset.2 fun t ht ↦ ?_
      exact (Set.powersetCard.mem_map_iff_mem_range p σ.toEmbedding (topBlock h) t).2
        ⟨σ.symm t, (mem_topBlock h).2 (hT t ht), by simp⟩
    · rintro rfl t ht
      obtain ⟨j, hj, rfl⟩ := (Set.powersetCard.mem_map_iff_mem_range p σ.toEmbedding _ t).1 ht
      simpa using (mem_topBlock h).1 hj
  simp [hT]

omit [LinearOrder ι] in

 
theorem prod_symm_eq_prod_range (σ : Fin (Fintype.card ι) ≃ ι) (μ : ℕ → ℝ) :
    ∏ t, μ (σ.symm t) = ∏ j ∈ Finset.range (Fintype.card ι), μ j := by
  rw [Equiv.prod_comp σ.symm (fun j ↦ μ j), Fin.prod_univ_eq_prod_range]



 
theorem rpow_approxWeight_wedgeExponent (Sfin : Finset (FinitePlace K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι)
    {μ : ℕ → ℝ} {C Q : ℝ} {k p : ℕ} (hQ : 1 < Q) (hC : 0 < C)
    (hμ : ∀ j < Fintype.card ι, 0 < μ j) (h : k + p = Fintype.card ι) (hp : 0 < p) :
    Q ^ approxWeight Sfin (wedgeExponent c π μ C Q k p) =
      Q ^ ((Fintype.card ι - 1).choose (p - 1) * approxWeight Sfin c) *
        (C ^ Fintype.card (Set.powersetCard ι p) *
          (∏ j ∈ Finset.range (Fintype.card ι), μ j) ^ (Fintype.card ι - 1).choose (p - 1) *
            (μ (k - 1) / μ k)) ^ finrank ℚ K := by
  classical
  have hQ0 : 0 < Q := by linarith
  set e := (Fintype.card ι - 1).choose (p - 1) with he
  set r := μ (k - 1) / μ k with hr
  have hr0 : 0 < r := div_pos (hμ _ (by omega)) (hμ _ (by omega))
  set X : ℝ := C ^ Fintype.card (Set.powersetCard ι p) *
    (∏ j ∈ Finset.range (Fintype.card ι), μ j) ^ e * r with hX
  have hprod : 0 < ∏ j ∈ Finset.range (Fintype.card ι), μ j :=
    Finset.prod_pos fun j hj ↦ hμ j (Finset.mem_range.1 hj)
  have hX0 : 0 < X := by positivity
  have hB : ∀ (v : AbsoluteValue K ℝ) (T : Set.powersetCard ι p),
      0 < C * (∏ t ∈ (T : Finset ι), μ ((π v).symm t)) *
        (if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ) then r else 1) := fun v T ↦ by
    have : 0 < ∏ t ∈ (T : Finset ι), μ ((π v).symm t) :=
      Finset.prod_pos fun t _ ↦ hμ _ ((π v).symm t).2
    split_ifs <;> positivity
  have hprodB : ∀ v : AbsoluteValue K ℝ, ∏ T : Set.powersetCard ι p,
      (C * (∏ t ∈ (T : Finset ι), μ ((π v).symm t)) *
        (if ∀ t ∈ (T : Finset ι), k ≤ ((π v).symm t : ℕ) then r else 1)) = X := fun v ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Set.powersetCard.prod_prod_mem _ hp, prod_symm_eq_prod_range, prod_ite_topBlock _ h]
  have hfin : ∀ v : FinitePlace K, ∑ T : Set.powersetCard ι p,
      wedgeExponent c π μ C Q k p v.1 T = e * ∑ i, c v.1 i := fun v ↦ by
    have hna : IsNonarchimedean v.1 := fun a b ↦ v.add_le a b
    simp only [wedgeExponent, hna, ↓reduceIte, add_zero]
    rw [Set.powersetCard.sum_sum_mem _ hp, nsmul_eq_mul]
  have hinf : ∀ w : InfinitePlace K, ∑ T : Set.powersetCard ι p,
      wedgeExponent c π μ C Q k p w.1 T = e * ∑ i, c w.1 i + Real.logb Q X := fun w ↦ by
    simp only [wedgeExponent, InfinitePlace.not_isNonarchimedean w, ↓reduceIte]
    rw [Finset.sum_add_distrib, Set.powersetCard.sum_sum_mem _ hp, nsmul_eq_mul, ← hprodB w.1,
      Real.logb_prod _ _ fun T _ ↦ (hB w.1 T).ne']
  have hw : approxWeight Sfin (wedgeExponent c π μ C Q k p) =
      e * approxWeight Sfin c + Real.logb Q X * finrank ℚ K := by
    have h1 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (e * ∑ i, c w.1 i + Real.logb Q X) =
        e * (w.mult * ∑ i, c w.1 i) + Real.logb Q X * w.mult := fun w ↦ by ring
    simp only [approxWeight, hinf, hfin, h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum]
    ring
  rw [hw, Real.rpow_add hQ0, Real.rpow_mul_natCast hQ0.le, Real.rpow_logb hQ0 hQ.ne' hX0]


omit [LinearOrder ι] in
open scoped Classical in




 
theorem rpow_approxWeight_le_of_eq {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ)
    {C Q : ℝ} {k p : ℕ} (hQ : 1 < Q) (hC : 0 < C) (h : k + p = Fintype.card ι) (hp : 0 < p)
    {c' : AbsoluteValue K ℝ → Set.powersetCard ι p → ℝ}
    (hwt : Q ^ approxWeight Sfin c' =
      Q ^ ((Fintype.card ι - 1).choose (p - 1) * approxWeight Sfin c) *
        (C ^ Fintype.card (Set.powersetCard ι p) *
          (∏ j ∈ Finset.range (Fintype.card ι),
            successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j) ^
              (Fintype.card ι - 1).choose (p - 1) *
            (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
              successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k)) ^
          finrank ℚ K) :
    Q ^ approxWeight Sfin c' ≤
      C ^ (Fintype.card (Set.powersetCard ι p) * finrank ℚ K) *
        (2 ^ (finrank ℚ K * Fintype.card ι) *
          (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
            approxConst Sfin L) ^ (Fintype.card ι - 1).choose (p - 1) *
        (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
          successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k) ^ finrank ℚ K := by
  have hQ0 : 0 < Q := by linarith
  set M := Fintype.card (Set.powersetCard ι p) with hM
  set e := (Fintype.card ι - 1).choose (p - 1) with he
  set d := finrank ℚ K with hd
  set a₂ : ℝ := 2 ^ (d * Fintype.card ι) *
    (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
      approxConst Sfin L with ha₂
  set lam := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hlam
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hB₂ : (interior (approxBody L c Q)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
  have hlampos : ∀ j < Fintype.card ι, 0 < lam j := fun j hj ↦
    successiveMinimum_pos _ (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx) hB₂
      (isBounded_approxBody hLInf c Q) hj
  have hup := prod_successiveMinimum_approx_le hLInf hLFin c hQ0
  set Pr := ∏ j ∈ Finset.range (Fintype.card ι), lam j with hPr
  set r := lam (k - 1) / lam k with hr
  have hr0 : 0 < r := div_pos (hlampos _ (by omega)) (hlampos _ (by omega))
  have hPr0 : 0 < Pr := Finset.prod_pos fun j hj ↦ hlampos j (Finset.mem_range.1 hj)
  have hQw : Q ^ ((e : ℝ) * approxWeight Sfin c) * (Q ^ (-approxWeight Sfin c)) ^ e = 1 := by
    rw [← Real.rpow_mul_natCast hQ0.le, ← Real.rpow_add hQ0]
    ring_nf
    exact Real.rpow_zero Q
  have hPre : (Pr ^ d) ^ e ≤ (a₂ * Q ^ (-approxWeight Sfin c)) ^ e :=
    pow_le_pow_left₀ (by positivity) hup e
  rw [hwt, mul_pow, mul_pow, pow_right_comm Pr e d, pow_mul C M d]
  calc Q ^ ((e : ℝ) * approxWeight Sfin c) * ((C ^ M) ^ d * (Pr ^ d) ^ e * r ^ d)
      ≤ Q ^ ((e : ℝ) * approxWeight Sfin c) * ((C ^ M) ^ d *
          (a₂ * Q ^ (-approxWeight Sfin c)) ^ e * r ^ d) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPre (by positivity)) (by positivity)) (by positivity)
    _ = (C ^ M) ^ d * a₂ ^ e * r ^ d *
          (Q ^ ((e : ℝ) * approxWeight Sfin c) * (Q ^ (-approxWeight Sfin c)) ^ e) := by ring
    _ = (C ^ M) ^ d * a₂ ^ e * r ^ d := by rw [hQw, mul_one]

open scoped Classical in


 
theorem rpow_approxWeight_wedgeExponent_le {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι) {C Q : ℝ} {k p : ℕ} (hQ : 1 < Q)
    (hC : 0 < C) (h : k + p = Fintype.card ι) (hp : 0 < p) :
    Q ^ approxWeight Sfin (wedgeExponent c π
        (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k p) ≤
      C ^ (Fintype.card (Set.powersetCard ι p) * finrank ℚ K) *
        (2 ^ (finrank ℚ K * Fintype.card ι) *
          (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
            approxConst Sfin L) ^ (Fintype.card ι - 1).choose (p - 1) *
        (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
          successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k) ^ finrank ℚ K := by
  have hQ0 : 0 < Q := by linarith
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hB₂ : (interior (approxBody L c Q)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
  exact rpow_approxWeight_le_of_eq hLInf hLFin c hQ hC h hp
    (rpow_approxWeight_wedgeExponent Sfin c π hQ hC (fun j hj ↦ successiveMinimum_pos _
      (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx) hB₂
      (isBounded_approxBody hLInf c Q) hj) h hp)

variable (K ι) in
open scoped Classical in


 
theorem exists_successiveMinimum_wedge : ∃ C : ℝ, 0 < C ∧
    ∀ (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)),
    (∀ w : InfinitePlace K, LinearIndependent K (L w.1)) →
    (∀ v ∈ Sfin, LinearIndependent K (L v.1)) →
    ∀ {k p : ℕ}, k + p = Fintype.card ι → 0 < p →
    ∃ A : ℝ, 0 < A ∧ ∀ (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ), 1 < Q →
    ∀ x : Fin (Fintype.card ι) → ι → K, LinearIndependent K x →
    (∀ j, x j ∈ approxModule Sfin L c Q ∧ (fun i ↦ mixedEmbedding K (x j i)) ∈
      successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j • approxBody L c Q) →
    ∃ ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K,
      (∀ i j, ∀ v : FinitePlace K, v ∉ Sfin → v (ξ i j) ≤ 1) ∧
      ∃ π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι,
        (∀ J : Set.powersetCard (Fin (Fintype.card ι)) p, (∃ j ∈ J, (j : ℕ) < k) →
          plucker p ((fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l) ∘
              Set.powersetCard.ofFinEmbEquiv.symm J) ∈
            approxDomain Sfin (fun v ↦ wedgeForms (L v) p) (wedgeExponent c π
              (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k p) Q) ∧
        (∀ m < Fintype.card (Set.powersetCard ι p) - 1,
          successiveMinimum (approxModule Sfin (fun v ↦ wedgeForms (L v) p) (wedgeExponent c π
              (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k p) Q)
            (approxBody (fun v ↦ wedgeForms (L v) p) (wedgeExponent c π
              (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k p) Q) m ≤ 1) ∧
        A ≤ (successiveMinimum (approxModule Sfin (fun v ↦ wedgeForms (L v) p) (wedgeExponent c π
              (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k p) Q)
            (approxBody (fun v ↦ wedgeForms (L v) p) (wedgeExponent c π
              (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k p) Q)
            (Fintype.card (Set.powersetCard ι p) - 1) *
          (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
            successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k)) ^ finrank ℚ K := by
  obtain ⟨C, hC, -, hmem⟩ := exists_plucker_mem_approxDomain_wedgeForms K ι
  refine ⟨C, hC, fun Sfin L hLInf hLFin k p hkp hp ↦ ?_⟩
  set M := Fintype.card (Set.powersetCard ι p) with hM
  set N := Fintype.card ι with hN
  set e := (N - 1).choose (p - 1) with he
  set d := finrank ℚ K with hd
  have hLInf' : ∀ w : InfinitePlace K, LinearIndependent K (wedgeForms (L w.1) p) := fun w ↦
    linearIndependent_wedgeForms (hLInf w) p
  have hLFin' : ∀ v ∈ Sfin, LinearIndependent K (wedgeForms (L v.1) p) := fun v hv ↦
    linearIndependent_wedgeForms (hLFin v hv) p
  set a₁ : ℝ := 2 ^ (d * M) / ((d * M).factorial * integralBasisHouse K ^ (d * M) *
    approxConst Sfin fun v ↦ wedgeForms (L v) p) with ha₁
  set a₂ : ℝ := 2 ^ (d * N) * (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ N) /
    approxConst Sfin L with ha₂
  have ha₁0 : 0 < a₁ := by
    have := approxConst_pos (L := fun v ↦ wedgeForms (L v) p) hLInf' hLFin'
    have := one_le_integralBasisHouse (K := K)
    positivity
  have ha₂0 : 0 < a₂ := by
    have := approxConst_pos hLInf hLFin
    have : ∀ v ∈ Sfin, (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ N := fun v _ ↦
      pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h ↦ by
        simp [Ideal.absNorm_eq_zero_iff, v.maximalIdeal.ne_bot] at h)) _
    have := Finset.prod_pos this
    positivity
  refine ⟨a₁ / (C ^ (M * d) * a₂ ^ e), by positivity, fun c Q hQ x hx hxm ↦ ?_⟩
  have hQ0 : 0 < Q := by linarith
  set lam := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hlam
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hB₂ : (interior (approxBody L c Q)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
  have hlampos : ∀ j < N, 0 < lam j := fun j hj ↦
    successiveMinimum_pos _ (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx) hB₂
      (isBounded_approxBody hLInf c Q) hj
  have hlammono : MonotoneOn lam (Set.Iio N) := fun i _ j hj hij ↦
    successiveMinimum_le_of_le _ (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx) hB₂
      (isBounded_approxBody hLInf c Q) hij hj
  obtain ⟨ξ, hξ, π, hπ⟩ := hmem Sfin L hLInf hLFin c Q hQ x hx lam hlammono hlampos hxm
  refine ⟨ξ, hξ, π, fun J hJ ↦ hπ k p J hJ, ?_⟩
  set c' := wedgeExponent c π lam C Q k p with hc'
  set lamW := successiveMinimum (approxModule Sfin (fun v ↦ wedgeForms (L v) p) c' Q)
    (approxBody (fun v ↦ wedgeForms (L v) p) c' Q) with hlamW
  have hyind := linearIndependent_add_sum_smul hx ξ
  
  have hspan : wedgeSpan k p (fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l) ≤
      approxSpan Sfin (fun v ↦ wedgeForms (L v) p) c' Q := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨J, hJ, rfl⟩
    exact Submodule.subset_span (hπ k p J hJ)
  have hcodim := finrank_wedgeSpan_add_one hyind hkp
  have hrank := Submodule.finrank_mono hspan
  have hle1 : ∀ m < M - 1, lamW m ≤ 1 := fun m hm ↦
    (successiveMinimum_approx_le_one_iff (L := fun v ↦ wedgeForms (L v) p) hLInf' hLFin' c' hQ0
      (by omega)).2 (by omega)
  refine ⟨hle1, ?_⟩
  
  have hlow := le_prod_successiveMinimum_approx (L := fun v ↦ wedgeForms (L v) p) hLInf' hLFin'
    c' hQ0
  have hWle := rpow_approxWeight_wedgeExponent_le hLInf hLFin c π hQ hC hkp hp
  set r := lam (k - 1) / lam k with hr
  have hr0 : 0 < r := div_pos (hlampos _ (by omega)) (hlampos _ (by omega))
  have hW0 : 0 < Q ^ approxWeight Sfin c' := Real.rpow_pos_of_pos hQ0 _
  have hlamW0 : ∀ m, 0 ≤ lamW m := fun m ↦ successiveMinimum_nonneg _ _ m
  
  have hM1 : 1 ≤ M := by omega
  have hPle : ∏ m ∈ Finset.range M, lamW m ≤ lamW (M - 1) := by
    rw [show M = M - 1 + 1 by omega, Finset.prod_range_succ, Nat.add_sub_cancel]
    exact mul_le_of_le_one_left (hlamW0 _) (Finset.prod_le_one₀ (fun m _ ↦ hlamW0 m)
      fun m hm ↦ hle1 m (Finset.mem_range.1 hm))
  have hP0 : 0 ≤ ∏ m ∈ Finset.range M, lamW m := Finset.prod_nonneg fun m _ ↦ hlamW0 m
  rw [Real.rpow_neg hQ0.le] at hlow
  have h1 : a₁ ≤ (∏ m ∈ Finset.range M, lamW m) ^ d * (C ^ (M * d) * a₂ ^ e * r ^ d) :=
    ((mul_inv_le_iff₀ hW0).1 hlow).trans (mul_le_mul_of_nonneg_left hWle (pow_nonneg hP0 d))
  have hCa : 0 < C ^ (M * d) * a₂ ^ e := mul_pos (pow_pos hC _) (pow_pos ha₂0 _)
  rw [div_le_iff₀ hCa]
  calc a₁ ≤ (∏ m ∈ Finset.range M, lamW m) ^ d * (C ^ (M * d) * a₂ ^ e * r ^ d) := h1
    _ = ((∏ m ∈ Finset.range M, lamW m) * r) ^ d * (C ^ (M * d) * a₂ ^ e) := by
      rw [mul_pow]; ring
    _ ≤ (lamW (M - 1) * r) ^ d * (C ^ (M * d) * a₂ ^ e) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hP0 hr0.le)
        (mul_le_mul_of_nonneg_right hPle hr0.le) d) hCa.le


omit [NumberField K] [Fintype ι] [LinearOrder ι] in
 
private theorem bp228_prod_Ico_div {μ : ℕ → ℝ} {R N : ℕ} (hR : 0 < R) (hμ : ∀ j < N, 0 < μ j) :
    ∀ n, R + n ≤ N → ∏ k ∈ Finset.Ico R (R + n), μ (k - 1) / μ k = μ (R - 1) / μ (R + n - 1) := by
  intro n
  induction n with
  | zero =>
    intro h
    rw [add_zero, Finset.Ico_self, Finset.prod_empty, div_self (hμ _ (by omega)).ne']
  | succ n ih =>
    intro h
    rw [← add_assoc, Finset.prod_Ico_succ_top (by omega), ih (by omega),
      show R + n + 1 - 1 = R + n by omega]
    have h1 := hμ (R + n - 1) (by omega)
    have h2 := hμ (R + n) (by omega)
    field_simp

omit [NumberField K] [Fintype ι] [LinearOrder ι] in


 
theorem exists_div_pow_le_inv {μ : ℕ → ℝ} {R N : ℕ} (hR : 0 < R) (hRN : R < N)
    (hμ : ∀ j < N, 0 < μ j) (hR1 : μ (R - 1) ≤ 1) :
    ∃ k, R ≤ k ∧ k < N ∧ (μ (k - 1) / μ k) ^ (N - R) ≤ (μ (N - 1))⁻¹ := by
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.Ico R N) (fun k ↦ μ (k - 1) / μ k)
    ⟨R, Finset.mem_Ico.2 ⟨le_rfl, hRN⟩⟩
  obtain ⟨hRk, hkN⟩ := Finset.mem_Ico.1 hk
  refine ⟨k, hRk, hkN, ?_⟩
  have hpos : ∀ j ∈ Finset.Ico R N, 0 < μ (j - 1) / μ j := fun j hj ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
    exact div_pos (hμ _ (by omega)) (hμ _ h2)
  calc (μ (k - 1) / μ k) ^ (N - R) = ∏ _j ∈ Finset.Ico R N, μ (k - 1) / μ k := by
        rw [Finset.prod_const, Nat.card_Ico]
    _ ≤ ∏ j ∈ Finset.Ico R N, μ (j - 1) / μ j :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (hpos k hk).le) fun j hj ↦ hmin j hj
    _ = μ (R - 1) / μ (N - 1) := by
        have := bp228_prod_Ico_div hR hμ (N - R) (by omega)
        rwa [show R + (N - R) = N by omega] at this
    _ ≤ (μ (N - 1))⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_pos.2 (hμ _ (by omega))).le hR1


omit [NumberField K] [LinearOrder ι] in
 
private theorem bp228_prod_min_one_le {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) {n j : ℕ} (hj : j < n) :
    ∏ i ∈ Finset.range n, min 1 (a i) ≤ a j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hj)]
  exact (mul_le_of_le_one_right (lt_min one_pos (ha j)).le (Finset.prod_le_one₀
    (fun i _ ↦ (lt_min one_pos (ha i)).le) fun i _ ↦ min_le_left _ _)).trans (min_le_right _ _)

variable (K ι) in
open scoped Classical in



 
theorem exists_successiveMinimum_wedge_pow : ∃ C : ℝ, 0 < C ∧
    ∀ (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)),
    (∀ w : InfinitePlace K, LinearIndependent K (L w.1)) →
    (∀ v ∈ Sfin, LinearIndependent K (L v.1)) →
    ∃ A : ℝ, 0 < A ∧ ∀ (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ), 1 < Q →
    0 < finrank K (approxSpan Sfin L c Q) → finrank K (approxSpan Sfin L c Q) < Fintype.card ι →
    ∀ x : Fin (Fintype.card ι) → ι → K, LinearIndependent K x →
    (∀ j, x j ∈ approxModule Sfin L c Q ∧ (fun i ↦ mixedEmbedding K (x j i)) ∈
      successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j • approxBody L c Q) →
    ∃ k, finrank K (approxSpan Sfin L c Q) ≤ k ∧ k < Fintype.card ι ∧
    ∃ ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K,
      (∀ i j, ∀ v : FinitePlace K, v ∉ Sfin → v (ξ i j) ≤ 1) ∧
      ∃ π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι,
        (∀ J : Set.powersetCard (Fin (Fintype.card ι)) (Fintype.card ι - k),
          (∃ j ∈ J, (j : ℕ) < k) →
          plucker (Fintype.card ι - k) ((fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l) ∘
              Set.powersetCard.ofFinEmbEquiv.symm J) ∈
            approxDomain Sfin (fun v ↦ wedgeForms (L v) (Fintype.card ι - k)) (wedgeExponent c π
              (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k
                (Fintype.card ι - k)) Q) ∧
        (∀ m < Fintype.card (Set.powersetCard ι (Fintype.card ι - k)) - 1,
          successiveMinimum (approxModule Sfin (fun v ↦ wedgeForms (L v) (Fintype.card ι - k))
              (wedgeExponent c π (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q))
                C Q k (Fintype.card ι - k)) Q)
            (approxBody (fun v ↦ wedgeForms (L v) (Fintype.card ι - k)) (wedgeExponent c π
              (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k
                (Fintype.card ι - k)) Q) m ≤ 1) ∧
        A * Q ^ (-approxWeight Sfin c) ≤
          successiveMinimum (approxModule Sfin (fun v ↦ wedgeForms (L v) (Fintype.card ι - k))
              (wedgeExponent c π (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q))
                C Q k (Fintype.card ι - k)) Q)
            (approxBody (fun v ↦ wedgeForms (L v) (Fintype.card ι - k)) (wedgeExponent c π
              (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k
                (Fintype.card ι - k)) Q)
            (Fintype.card (Set.powersetCard ι (Fintype.card ι - k)) - 1) ^
              (finrank ℚ K * Fintype.card ι *
                (Fintype.card ι - finrank K (approxSpan Sfin L c Q))) := by
  obtain ⟨C, hC, hwedge⟩ := exists_successiveMinimum_wedge K ι
  refine ⟨C, hC, fun Sfin L hLInf hLFin ↦ ?_⟩
  set N := Fintype.card ι with hN
  set d := finrank ℚ K with hd
  have hA : ∀ k, ∃ A : ℝ, 0 < A ∧ (k < N → ∀ (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ), 1 < Q →
      ∀ x : Fin N → ι → K, LinearIndependent K x →
      (∀ j, x j ∈ approxModule Sfin L c Q ∧ (fun i ↦ mixedEmbedding K (x j i)) ∈
        successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j • approxBody L c Q) →
      ∃ ξ : Fin N → Fin N → K, (∀ i j, ∀ v : FinitePlace K, v ∉ Sfin → v (ξ i j) ≤ 1) ∧
        ∃ π : AbsoluteValue K ℝ → Fin N ≃ ι,
          (∀ J : Set.powersetCard (Fin N) (N - k), (∃ j ∈ J, (j : ℕ) < k) →
            plucker (N - k) ((fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l) ∘
                Set.powersetCard.ofFinEmbEquiv.symm J) ∈
              approxDomain Sfin (fun v ↦ wedgeForms (L v) (N - k)) (wedgeExponent c π
                (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k
                  (N - k)) Q) ∧
          (∀ m < Fintype.card (Set.powersetCard ι (N - k)) - 1,
            successiveMinimum (approxModule Sfin (fun v ↦ wedgeForms (L v) (N - k))
                (wedgeExponent c π (successiveMinimum (approxModule Sfin L c Q)
                  (approxBody L c Q)) C Q k (N - k)) Q)
              (approxBody (fun v ↦ wedgeForms (L v) (N - k)) (wedgeExponent c π
                (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k
                  (N - k)) Q) m ≤ 1) ∧
          A ≤ (successiveMinimum (approxModule Sfin (fun v ↦ wedgeForms (L v) (N - k))
                (wedgeExponent c π (successiveMinimum (approxModule Sfin L c Q)
                  (approxBody L c Q)) C Q k (N - k)) Q)
              (approxBody (fun v ↦ wedgeForms (L v) (N - k)) (wedgeExponent c π
                (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)) C Q k
                  (N - k)) Q)
              (Fintype.card (Set.powersetCard ι (N - k)) - 1) *
            (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
              successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k)) ^ d) := by
    intro k
    by_cases hk : k < N
    · obtain ⟨A, hA0, hAP⟩ := hwedge Sfin L hLInf hLFin (k := k) (p := N - k) (by omega)
        (by omega)
      exact ⟨A, hA0, fun _ ↦ hAP⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hk⟩
  choose A hA0 hAP using hA
  set B := ∏ i ∈ Finset.range N, min 1 (A i) with hB
  have hB0 : 0 < B := Finset.prod_pos fun i _ ↦ lt_min one_pos (hA0 i)
  have hB1 : B ≤ 1 := Finset.prod_le_one₀ (fun i _ ↦ (lt_min one_pos (hA0 i)).le)
    fun i _ ↦ min_le_left _ _
  set a₁ : ℝ := 2 ^ (d * N) / ((d * N).factorial * integralBasisHouse K ^ (d * N) *
    approxConst Sfin L) with ha₁
  have ha₁0 : 0 < a₁ := by
    have := approxConst_pos hLInf hLFin
    have := one_le_integralBasisHouse (K := K)
    positivity
  refine ⟨B ^ (N * N) * a₁, by positivity, fun c Q hQ hR hRN x hx hxm ↦ ?_⟩
  have hQ0 : 0 < Q := by linarith
  set R := finrank K (approxSpan Sfin L c Q) with hRdef
  set lam := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hlam
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hB₂ : (interior (approxBody L c Q)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
  have hlampos : ∀ j < N, 0 < lam j := fun j hj ↦
    successiveMinimum_pos _ (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx) hB₂
      (isBounded_approxBody hLInf c Q) hj
  have hlamR : lam (R - 1) ≤ 1 :=
    (successiveMinimum_approx_le_one_iff hLInf hLFin c hQ0 (by omega)).2 (by omega)
  obtain ⟨k, hRk, hkN, hr⟩ := exists_div_pow_le_inv hR hRN hlampos hlamR
  obtain ⟨ξ, hξ, π, hmemJ, hle1, hlast⟩ := hAP k hkN c Q hQ x hx hxm
  refine ⟨k, hRk, hkN, ξ, hξ, π, hmemJ, hle1, ?_⟩
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hlastN := le_successiveMinimum_approx_pow hLInf hLFin c hQ0
  set t := successiveMinimum (approxModule Sfin (fun v ↦ wedgeForms (L v) (N - k))
    (wedgeExponent c π lam C Q k (N - k)) Q) (approxBody (fun v ↦ wedgeForms (L v) (N - k))
      (wedgeExponent c π lam C Q k (N - k)) Q)
    (Fintype.card (Set.powersetCard ι (N - k)) - 1) with ht
  set r := lam (k - 1) / lam k with hrdef
  set sN := lam (N - 1) with hsN
  have ht0 : 0 ≤ t := successiveMinimum_nonneg _ _ _
  have hr0 : 0 < r := div_pos (hlampos _ (by omega)) (hlampos _ hkN)
  have hs0 : 0 < sN := hlampos _ (by omega)
  have hBA : B ^ (N * N) ≤ A k ^ (N * (N - R)) :=
    (pow_le_pow_of_le_one hB0.le hB1 (Nat.mul_le_mul_left N (Nat.sub_le N R))).trans
      (pow_le_pow_left₀ hB0.le (bp228_prod_min_one_le hA0 hkN) _)
  have h1 : A k ^ (N * (N - R)) ≤ t ^ (d * N * (N - R)) * (r ^ (N - R)) ^ (d * N) := by
    calc A k ^ (N * (N - R)) ≤ ((t * r) ^ d) ^ (N * (N - R)) :=
          pow_le_pow_left₀ (hA0 k).le hlast _
      _ = t ^ (d * N * (N - R)) * (r ^ (N - R)) ^ (d * N) := by
          rw [← pow_mul, mul_pow, ← pow_mul, mul_assoc d N (N - R),
            show (N - R) * (d * N) = d * (N * (N - R)) by ring]
  have h2 : (r ^ (N - R)) ^ (d * N) ≤ sN⁻¹ ^ (d * N) := pow_le_pow_left₀ (by positivity) hr _
  calc B ^ (N * N) * a₁ * Q ^ (-approxWeight Sfin c)
      = B ^ (N * N) * (a₁ * Q ^ (-approxWeight Sfin c)) := mul_assoc _ _ _
    _ ≤ A k ^ (N * (N - R)) * sN ^ (d * N) :=
        mul_le_mul hBA hlastN (mul_pos ha₁0 (Real.rpow_pos_of_pos hQ0 _)).le
          (pow_pos (hA0 k) _).le
    _ ≤ t ^ (d * N * (N - R)) * (r ^ (N - R)) ^ (d * N) * sN ^ (d * N) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ t ^ (d * N * (N - R)) * sN⁻¹ ^ (d * N) * sN ^ (d * N) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    _ = t ^ (d * N * (N - R)) := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0.ne', one_pow, mul_one]

end NumberField

section Tests

 
private noncomputable def bp228_minima4 (j : ℕ) : ℝ := if j = 0 then 1 / 2 else if j = 3 then 8 else 2



 
example : ¬ (bp228_minima4 1 / bp228_minima4 2) ^ (4 - 1) ≤ (bp228_minima4 3)⁻¹ ∧
    (bp228_minima4 0 / bp228_minima4 1) ^ (4 - 1) ≤ (bp228_minima4 3)⁻¹ := by
  norm_num [bp228_minima4]

 
private noncomputable def bp228_minima2 (j : ℕ) : ℝ := if j = 0 then 4 else 8


 
example : ¬ ∃ k, 1 ≤ k ∧ k < 2 ∧ (bp228_minima2 (k - 1) / bp228_minima2 k) ^ (2 - 1) ≤ (bp228_minima2 (2 - 1))⁻¹ := by
  rintro ⟨k, h1, h2, h⟩
  obtain rfl : k = 1 := by omega
  norm_num [bp228_minima2] at h

end Tests
end
end BaysSec_228
