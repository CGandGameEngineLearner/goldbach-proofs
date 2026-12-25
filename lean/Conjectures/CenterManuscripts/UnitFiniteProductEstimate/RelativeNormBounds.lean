import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.FractionalInterpolation

-- RadicalAdjoin

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
namespace Kummer
open IntermediateField Classical
variable {K E ι : Type} [Field K] [Field E] [Algebra K E] {ℓ : ℕ}

set_option synthInstance.maxHeartbeats 400000 in
theorem adjoin_list (A : IntermediateField K E) [FiniteDimensional K A]
    (hl : 0 < ℓ) (x : ι → E) (S : Finset ι) (hx : ∀ i, x i ^ ℓ ∈ A) :
    ∃ B : IntermediateField K E, A ≤ B ∧ FiniteDimensional K B ∧
      Module.finrank K B ≤ Module.finrank K A * ℓ^S.card ∧ ∀ i ∈ S, x i ∈ B := by
  induction S using Finset.induction_on with
  | empty => exact ⟨A,le_rfl,inferInstance,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨B,hAB,hB,hdeg,hS⟩ := ih
    let a : B := ⟨_,hAB (hx i)⟩
    have ha : algebraMap B E a = x i ^ ℓ := rfl
    have hint : IsIntegral B (x i) := IsIntegral.of_pow hl (ha ▸ isIntegral_algebraMap)
    let T := B⟮x i⟯
    have ht : Module.finrank B T ≤ ℓ := by
      rw [adjoin.finrank hint]
      exact (natDegree_le_natDegree (minpoly.min B (x i) (monic_X_pow_sub_C a hl.ne')
        (by simp [ha]))).trans_eq (natDegree_X_pow_sub_C _)
    let : FiniteDimensional B T := adjoin.finiteDimensional hint
    let R := T.restrictScalars K
    have hBR : B ≤ R := fun z hz ↦ T.algebraMap_mem ⟨z,hz⟩
    refine ⟨R,hAB.trans hBR,?_,?_,?_⟩
    · exact Module.Finite.trans (R := K) (A := B) (M := T)
    · change Module.finrank K T ≤ _
      rw [← Module.finrank_mul_finrank K B T,card_insert_of_notMem hi,pow_succ,← mul_assoc]
      exact Nat.mul_le_mul hdeg ht
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact mem_adjoin_simple_self _ _
      · exact hBR (hS _ hj)

end Kummer
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalLattice

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
namespace Kummer
open IntermediateField Classical
variable {K E ι : Type} [Field K] [Field E] [Algebra K E] {ℓ : ℕ}

variable [Fintype ι] (x : (ι → ℤ) → E)
    (h0 : x 0 = 1) (ha : ∀ a b, x (a+b) = x a * x b)
include h0 ha

lemma xneg (a : ι → ℤ) : x (-a) = (x a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← ha,neg_add_cancel,h0]

lemma xsmul (a : ι → ℤ) (z : ℤ) : x (z • a) = x a ^ z := by
  have he (n : ℕ) : x (n • a) = x a ^ n := by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [succ_nsmul,ha,ih,pow_succ]
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg z
  · rw [natCast_zsmul,zpow_natCast,he]
  · rw [neg_smul,xneg x h0 ha,natCast_zsmul,zpow_neg,zpow_natCast,he]

theorem over_lattice (A : IntermediateField K E) [FiniteDimensional K A] (hl : 0 < ℓ) :
    ∃ B : IntermediateField K E, A ≤ B ∧ FiniteDimensional K B ∧
      Module.finrank K B ≤ Module.finrank K A * ℓ^Fintype.card ι ∧
      ∀ a, x a ^ ℓ ∈ A → x a ∈ B := by
  let T : Submodule ℤ (ι → ℤ) :=
    { toAddSubmonoid := ⟨⟨{a | x a ^ ℓ ∈ A}, fun {a b} hx hy ↦ by
        change x (a+b) ^ ℓ ∈ A
        rw [ha,mul_pow]; exact mul_mem hx hy⟩,
   by simp [h0]⟩
      smul_mem' := fun z a hx ↦ by
        change x (z • a) ^ ℓ ∈ A
        rw [xsmul x h0 ha,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]
        exact A.pow_mem hx _ }
  let b := Module.finBasis ℤ T
  obtain ⟨B,hAB,hB,hdeg,hb⟩ := adjoin_list A hl (fun i ↦ x (b i)) univ (fun i ↦ (b i).property)
  rw [card_univ,Fintype.card_fin] at hdeg
  have hT := T.finrank_le
  rw [Module.finrank_pi] at hT
  refine ⟨B,hAB,hB,hdeg.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl hT)),?_⟩
  intro a ha'
  let y : T := ⟨a,ha'⟩
  have hx (S : Finset (Fin (Module.finrank ℤ T))) :
      x (↑(∑ i ∈ S, b.repr y i • b i) : ι → ℤ) ∈ B := by
    induction S using Finset.induction_on with
    | empty => simp [h0]
    | @insert i S hi ih =>
      rw [sum_insert hi,Submodule.coe_add,ha,Submodule.coe_smul_of_tower,xsmul x h0 ha]
      exact mul_mem (B.pow_mem (hb _ (mem_univ _)) _) ih
  specialize hx univ
  rw [b.sum_repr] at hx
  exact hx
end Kummer
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalDegree

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)

open Interpolation
variable {S : Finset (Fin J)} {f : Fin J → ℤ[X]} {l n : ℕ}


def degree (p s l a : ℕ) := (radix p - 1) * (if a = l then 1 else radix p^(s-1))

theorem extension (h : UnitInput v s u t B δ p r) (l a : ℕ) (ha : a = l ∨ a = l+1)
    (b : Fin J) :
    ∃ E : IntermediateField K (Kv v), FiniteDimensional K E ∧
      Module.finrank K E ≤ degree p s l a ∧
      ∀ i ∈ Q.R.keep Q.field l b, Q.R.ratio a b i ∈ E := by
  letI := Q.finite
  rcases ha with rfl|rfl
  · exact ⟨Q.field,Q.finite,by simp [degree]; have := Q.deg; omega,
      fun i hi ↦ (Q.R.mem _ _ _ _).mp hi⟩
  let y := rescale (normQ v - 1) (logs (s := s) v p r u)
  let z := fun a ↦ frequency a y / (radix p:Kv v)^(l+1)
  let f := fun a ↦ expKv (z a)
  have hz (a) : ‖z a‖ ≤ rad v p :=
    (divided_norm h.config _ _).trans_le (frequency_le (exp_pos _).le h.rad _)
  have h0 : f 0 = 1 := by
    have he := h.config.exp_nat (hz 0) 0
    simp only [Nat.cast_zero,zero_mul,pow_zero] at he
    simp [f,z,frequency,he]
  have hadd (a b) : f (a+b) = f a * f b := by
    have he : z (a+b) = z a + z b := by simp [z,frequency,add_mul,sum_add_distrib,add_div]
    rw [show f (a+b) = _ from congrArg expKv he,h.config.exp_add (hz a) (hz b)]
  obtain ⟨E,_,hE,hd,hf⟩ := over_lattice f h0 hadd Q.field (prime p).pos
  rw [Fintype.card_fin] at hd
  refine ⟨E,hE,?_,?_⟩
  · simp only [degree,Nat.succ_ne_self,if_false]
    exact hd.trans (Nat.mul_le_mul_right _ (by have := Q.deg; omega))
  intro i hi
  have he : Q.R.ratio (l+1) b i = f (diff Q.a Q.o i - diff Q.a Q.o b) := by
    rw [sub_eq_add_neg,hadd,xneg f h0 hadd,← div_eq_mul_inv,Tower.ratio,Q.formula,Q.formula]
    rfl
  rw [he]
  apply hf
  rw [← he,Q.R.ratio_step]
  exact (Q.R.mem _ _ _ _).mp hi

lemma power (h : UnitInput v s u t B δ p r) (l : ℕ) (b i : Fin J) :
    Q.R.ratio l b i ^ (radix p ^ l) = algebraMap K (Kv v)
      ((∏ k, u k ^ ((Q.a i k:ℤ) - Q.a b k)) ^ (p^r)) := by
  rw [Q.R.ratio_power,Tower.ratio,Q.base,Q.base,← map_div₀,← div_pow,← prod_div_distrib]
  congr 2
  exact prod_congr rfl fun k _ ↦ by
    rw [← zpow_sub₀ (h.nonzero k)]
    simp [diff]
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalHeight

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Matveev/PolynomialHeight.lean in lean-matveev-theorem v0.2.0
by Javier Cobos del Álamo and the lean-matveev-theorem contributors.
https://github.com/jcobosmeta/lean-matveev-theorem
Here we use arbitrary values satisfying local box inequalities.
-/

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Kummer
open Height Real Finset AdmissibleAbsValues NumberField
variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
variable (y : K) (x : ι → K) (L : ι → ℕ) (R : ℝ) (hL : 1 ≤ R)
    (ha : ∀ w : InfinitePlace K, w y ≤ R * ∏ i, max (w (x i)) 1 ^ L i)
    (hf : ∀ w : FinitePlace K, w y ≤ ∏ i, max (w (x i)) 1 ^ L i)
include hL ha hf

theorem mul_bound :
    mulHeight₁ y ≤ R ^ Module.finrank ℚ K * ∏ i, mulHeight₁ (x i) ^ L i := by
  set M : AbsoluteValue K ℝ → ℝ := fun v ↦ ∏ i, max (v (x i)) 1 ^ L i with hM_def
  have hM : ∀ v, 1 ≤ M v := fun v ↦ one_le_prod_max_pow v x _
  -- Unfold all heights into archimedean and nonarchimedean parts.
  simp only [Height.mulHeight₁_eq, NumberField.prod_archAbsVal_eq, mul_pow,
    Finset.prod_mul_distrib]
  rw [← mul_assoc]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ by positivity)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hL) _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
  · -- archimedean part
    have hloc : ∀ w : InfinitePlace K, max (w.val y) 1 ≤ R * M w.val := fun w ↦
      max_le (ha w)
        (one_le_mul_of_one_le_of_one_le hL (hM _))
    calc ∏ w : InfinitePlace K, max (w.val y) 1 ^ w.mult
        ≤ ∏ w : InfinitePlace K, (R * M w.val) ^ w.mult :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
            fun w _ ↦ pow_le_pow_left₀ (by positivity) (hloc w) _
      _ = R ^ Module.finrank ℚ K *
            ∏ i, (∏ w : InfinitePlace K, max (w.val (x i)) 1 ^ w.mult) ^ L i := by
          simp only [mul_pow, Finset.prod_mul_distrib]
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
          congr 1
          simp only [hM_def, ← Finset.prod_pow]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun w _ ↦ ?_
          rw [← pow_mul, ← pow_mul, mul_comm]
  · -- nonarchimedean part
    have hfin : ∀ i, (fun v : nonarchAbsVal (K := K) ↦
        max (v.val (x i)) 1 ^ L i).HasFiniteMulSupport := fun i ↦
      (hasFiniteMulSupport_max_one (x i)).fun_pow _
    calc ∏ᶠ v : nonarchAbsVal (K := K), max (v.val y) 1
        ≤ ∏ᶠ v : nonarchAbsVal (K := K), M v.val := by
          refine finprod_le_finprod₀ (hasFiniteMulSupport_max_one y) (fun _ ↦ by positivity) ?_
            fun v ↦ ?_
          · simp only [hM_def]
            exact .prod hfin _
          · exact max_le (hf ⟨v.val,v.prop⟩)
              (hM _)
      _ = ∏ i, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (x i)) 1) ^ L i := by
          simp only [hM_def]
          rw [finprod_prod_comm _ _ fun i _ ↦ hfin i]
          exact Finset.prod_congr rfl fun i _ ↦
            (finprod_pow (hasFiniteMulSupport_max_one (x i)) _).symm


theorem log_bound :
    logHeight₁ y ≤ Module.finrank ℚ K * log R + ∑ i, L i * logHeight₁ (x i) := by
  have hr : 0 < R := zero_lt_one.trans_le hL
  have h := log_le_log (by positivity) (mul_bound y x L R hL ha hf)
  rw [log_mul (by positivity) (by positivity), log_pow, log_prod (fun i _ ↦ by positivity)] at h
  simpa only [logHeight₁_eq_log_mulHeight₁, log_pow] using h

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Kummer

-- RadicalNorm

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
namespace Kummer
open Classical
variable {K E ι κ : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [Fintype ι] {S : Finset κ}
    {a : κ → ι → ℕ} {u : ι → K} {L : ι → ℕ} {z : K} {x : κ → E}
    {c : κ → ℤ} {R : ℝ} {T : ℕ}

def shiftedNorm (K : Type) [Field K] {E : Type} [Field E] [Algebra K E]
    (y : E) (T : ℕ) (z : K) := Algebra.norm K (y^T * algebraMap K E z)

def evalSum (S : Finset κ) (c : κ → ℤ) (x : κ → E) : E :=
  ∑ i ∈ S, (c i:E) * x i

variable {F : Type} [NormedField F] [Algebra K F] [IsAlgClosed F]
    (v : AbsoluteValue K ℝ) (hv : ∀ t, ‖algebraMap K F t‖ = v t)
include hv

lemma norm_product (y : E) :
    v (Algebra.norm K y) = ∏ σ : E →ₐ[K] F, ‖σ y‖ := by
  rw [← hv,Algebra.norm_eq_prod_embeddings K F,norm_prod]

lemma norm_box (ha : ∀ i ∈ S, ∀ j, a i j ≤ L j)
    (hx : ∀ i ∈ S, x i ^ T * algebraMap K E z = algebraMap K E (∏ j, u j ^ a i j))
    (hR : 0 ≤ R)
    (hs : ∀ σ : E →ₐ[K] F, ∃ i ∈ S, ‖σ (evalSum S c x)‖ ≤ R * ‖σ (x i)‖) :
    v (shiftedNorm K (evalSum S c x) T z) ≤
      (R^T)^Module.finrank K E * ∏ j, max (v (u j)) 1 ^ (L j * Module.finrank K E) := by
  rw [shiftedNorm,norm_product v hv]
  simp only [pow_mul, Finset.prod_pow,← mul_pow]
  rw [← AlgHom.card K E F,← card_univ,← prod_const]
  refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun σ _ ↦ ?_
  obtain ⟨i,hi,he⟩ := hs σ
  rw [map_mul,map_pow,norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) he T) (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc,← norm_pow,← norm_mul,← map_pow,← map_mul,hx i hi,σ.commutes,hv]
  exact mul_le_mul_of_nonneg_left (abv_term_le a u L v (ha i hi)) (by positivity)

lemma norm_single (y : E) (σ : E →ₐ[K] F)
    (hs : ∀ τ : E →ₐ[K] F, ‖τ y‖ ≤ 1) :
    v (Algebra.norm K y) ≤ ‖σ y‖ := by
  rw [norm_product v hv,← prod_erase_mul _ _ (mem_univ σ)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hs i))

end Kummer
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalArch

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
namespace Kummer
open Classical
variable {K E ι κ : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [Fintype ι] {S : Finset κ}
    {a : κ → ι → ℕ} {u : ι → K} {L : ι → ℕ} {z : K} {x : κ → E}
    {c : κ → ℤ} {R : ℝ} {T : ℕ}

lemma arch (w : InfinitePlace K) (hne : S.Nonempty)
    (ha : ∀ i ∈ S, ∀ j, a i j ≤ L j)
    (hx : ∀ i ∈ S, x i ^ T * algebraMap K E z = algebraMap K E (∏ j, u j ^ a i j))
    (hr : ∑ i ∈ S, |(c i:ℝ)| ≤ R) :
    w (shiftedNorm K (evalSum S c x) T z) ≤
      (R^T)^Module.finrank K E * ∏ j, max (w (u j)) 1 ^ (L j * Module.finrank K E) := by
  letI : Algebra K ℂ := w.embedding.toAlgebra
  have hv : ∀ y, ‖algebraMap K ℂ y‖ = w.val y := w.norm_embedding_eq
  refine norm_box w.val hv ha hx ((sum_nonneg fun i _ ↦ abs_nonneg _).trans hr) fun σ ↦ ?_
  obtain ⟨i,hi,hm⟩ := exists_max_image S (fun i ↦ ‖σ (x i)‖) hne
  refine ⟨i,hi,?_⟩
  rw [evalSum,map_sum]
  refine (norm_sum_le _ _).trans ((le_trans ?_ (mul_le_mul_of_nonneg_right hr (norm_nonneg _))))
  rw [sum_mul]
  refine sum_le_sum fun j hj ↦ ?_
  rw [map_mul,map_intCast,norm_mul,Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (hm j hj) (abs_nonneg _)
end Kummer
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalIntegral

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
namespace Kummer
open Classical
variable {K E F : Type} [Field K] [NumberField K] [Field E] [Algebra K E] [FiniteDimensional K E]
    [NormedField F] [IsUltrametricDist F] [Algebra K F]

def ball (F : Type) [NormedField F] [IsUltrametricDist F] : ValuationSubring F where
  toAddSubmonoid := ⟨⟨{x | ‖x‖ ≤ 1}, fun {x y} hx hy ↦ (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)⟩,
    by simp⟩
  one_mem' := by simp
  neg_mem' := fun {x} hx ↦ by simpa using (show ‖x‖ ≤ 1 from hx)
  mul_mem' := fun {x y} hx hy ↦ by
    change ‖x*y‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  mem_or_inv_mem' x := by
    change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    rw [norm_inv]
    exact (le_total ‖x‖ 1).imp_right inv_le_one_of_one_le₀

lemma integral_iff {x : F} :
    IsIntegral (ball F) (algebraMap F (AlgebraicClosure F) x) ↔ ‖x‖ ≤ 1 := by
  rw [isIntegral_algebraMap_iff]
  constructor
  · intro h
    obtain ⟨y,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
    exact y.property
  · intro h
    exact isIntegral_algebraMap (R := ball F) (x := ⟨x,h⟩)

lemma norm_integral {y : E}
    (h : ∀ σ : E →ₐ[K] AlgebraicClosure F, IsIntegral (ball F) (σ y)) :
    ‖algebraMap K F (Algebra.norm K y)‖ ≤ 1 := by
  rw [← integral_iff,← IsScalarTower.algebraMap_apply,Algebra.norm_eq_prod_embeddings K _]
  exact IsIntegral.prod _ (fun σ _ ↦ h σ)

lemma norm_div_integral {y : E} (i : E →ₐ[K] F) (hy : y ≠ 0)
    (h : ∀ σ : E →ₐ[K] AlgebraicClosure F, IsIntegral (ball F) (σ y)) :
    ‖algebraMap K F (Algebra.norm K y)‖ ≤ ‖i y‖ := by
  let j := (IsScalarTower.toAlgHom K F (AlgebraicClosure F)).comp i
  have hj : j y = algebraMap F (AlgebraicClosure F) (i y) := rfl
  rw [← div_le_one (norm_pos_iff.mpr ((map_ne_zero i).mpr hy)),← norm_div,← integral_iff,map_div₀,
    ← IsScalarTower.algebraMap_apply,Algebra.norm_eq_prod_embeddings K _,← hj,
    ← prod_erase_mul _ _ (mem_univ j),mul_div_cancel_right₀ _ ((map_ne_zero _).mpr hy)]
  exact IsIntegral.prod _ (fun σ _ ↦ h σ)
end Kummer
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalFinite

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
namespace Kummer
open Classical
variable {K E ι κ : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [Fintype ι] {S : Finset κ}
    {a : κ → ι → ℕ} {u : ι → K} {L : ι → ℕ} {z : K} {x : κ → E}
    {c : κ → ℤ} {R : ℝ} {T : ℕ}

lemma integral_sum {F : Type} [NormedField F] [IsUltrametricDist F] [Algebra K F]
    (hT : 0 < T) (hx : ∀ i ∈ S, ∃ a : K, x i ^ T = algebraMap K E a ∧
      ‖algebraMap K F a‖ ≤ 1) (c : κ → ℤ) (σ : E →ₐ[K] AlgebraicClosure F) :
    IsIntegral (ball F) (σ (evalSum S c x)) := by
  rw [evalSum,map_sum]
  refine IsIntegral.sum _ fun i hi ↦ ?_
  rw [map_mul,map_intCast]
  have hc : IsIntegral (ball F) (c i:AlgebraicClosure F) := by
    rw [← map_intCast (algebraMap (ball F) (AlgebraicClosure F))]
    exact isIntegral_algebraMap
  refine hc.mul (IsIntegral.of_pow hT ?_)
  obtain ⟨b,hb,hb'⟩ := hx i hi
  rw [← map_pow,hb,σ.commutes,IsScalarTower.algebraMap_apply K F,integral_iff]
  exact hb'

lemma finite (v : FinitePlace K) (hne : S.Nonempty)
    (hu : ∀ i, u i ≠ 0) (hT : 0 < T)
    (ha : ∀ i ∈ S, ∀ j, a i j ≤ L j)
    (hx : ∀ i ∈ S, x i ^ T * algebraMap K E z = algebraMap K E (∏ j, u j ^ a i j))
    (c : κ → ℤ) :
    v (shiftedNorm K (evalSum S c x) T z) ≤
      ∏ j, max (v (u j)) 1 ^ (L j * Module.finrank K E) := by
  let b := fun i ↦ ∏ j, u j ^ a i j
  obtain ⟨i,hi,hm⟩ := exists_max_image S (fun i ↦ v (b i)) hne
  have hb : b i ≠ 0 := prod_ne_zero_iff.mpr (fun j _ ↦ pow_ne_zero _ (hu j))
  have he : x i ^ T * algebraMap K E z ≠ 0 := by rw [hx i hi]; exact (map_ne_zero _).mpr hb
  have hxi : x i ≠ 0 := fun h ↦ he (by rw [h,zero_pow hT.ne',zero_mul])
  let y := fun j ↦ x j / x i
  have hh (j) (hj : j ∈ S) :
      ∃ a : K, y j ^ T = algebraMap K E a ∧ ‖algebraMap K (Kv v) a‖ ≤ 1 := by
    refine ⟨b j/b i,?_,?_⟩
    · unfold y
      rw [div_pow,map_div₀,← show _ = algebraMap K E (b j) from hx j hj,
        ← show _ = algebraMap K E (b i) from hx i hi,
        mul_div_mul_right _ _ (right_ne_zero_of_mul he)]
    · change ‖FinitePlace.embedding v.maximalIdeal _‖ ≤ 1
      rw [FinitePlace.norm_embedding_eq,map_div₀]
      exact (div_le_one (FinitePlace.pos_iff.mpr hb)).mpr (hm _ hj)
  have hn : v (Algebra.norm K (evalSum S c y)) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact norm_integral (F := Kv v) (integral_sum hT hh c)
  have hsum : evalSum S c x = evalSum S c y * x i := by
    simp [evalSum,y,sum_mul,mul_assoc,div_mul_cancel₀ _ hxi]
  rw [shiftedNorm,hsum,mul_pow,mul_assoc,hx i hi,map_mul,map_pow,Algebra.norm_algebraMap,
    map_mul,map_pow,map_pow]
  refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (apply_nonneg v _) hn)).trans ?_
  simp only [pow_mul,Finset.prod_pow]
  exact pow_le_pow_left₀ (apply_nonneg v _) (abv_term_le a u L v.val (ha i hi)) _
end Kummer
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalLocal

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
namespace Kummer
open Classical
variable {K E ι κ : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [Fintype ι] {S : Finset κ}
    {a : κ → ι → ℕ} {u : ι → K} {L : ι → ℕ} {z : K} {x : κ → E}
    {c : κ → ℤ} {R : ℝ} {T : ℕ}

lemma local_norm (v : FinitePlace K) (i : E →ₐ[K] Kv v)
    (hu : ∀ j, v (u j) = 1) (hT : 0 < T) (hz : v z = 1)
    (hx : ∀ i ∈ S, x i ^ T * algebraMap K E z = algebraMap K E (∏ j, u j ^ a i j))
    (c : κ → ℤ) (hy : evalSum S c x ≠ 0) :
    v (shiftedNorm K (evalSum S c x) T z) ≤ ‖i (evalSum S c x)‖ ^ T := by
  have he (j) (hj : j ∈ S) :
      ∃ b : K, x j ^ T = algebraMap K E b ∧ ‖algebraMap K (Kv v) b‖ ≤ 1 := by
    refine ⟨(∏ k, u k ^ a j k)/z,?_,?_⟩
    · rw [map_div₀,← hx j hj,mul_div_cancel_right₀ _ ((map_ne_zero _).mpr
        (FinitePlace.pos_iff.mp (hz.symm ▸ zero_lt_one)))]
    · change ‖FinitePlace.embedding v.maximalIdeal _‖ ≤ 1
      rw [FinitePlace.norm_embedding_eq,map_div₀,hz,div_one,map_prod]
      simp [map_pow,hu]
  rw [shiftedNorm,map_mul,map_pow,Algebra.norm_algebraMap,map_mul,map_pow,map_pow,hz,
    one_pow,mul_one]
  refine pow_le_pow_left₀ (apply_nonneg v _) ?_ T
  rw [← FinitePlace.norm_embedding_eq]
  exact norm_div_integral i hy (integral_sum hT he c)

theorem liouville_sum (v : FinitePlace K) (i : E →ₐ[K] Kv v)
    (hu : ∀ j, v (u j) = 1) (hT : 0 < T) (hz : v z = 1)
    (ha : ∀ i ∈ S, ∀ j, a i j ≤ L j)
    (hx : ∀ i ∈ S, x i ^ T * algebraMap K E z = algebraMap K E (∏ j, u j ^ a i j))
    (hne : S.Nonempty) (hr : 1 ≤ R) (hc : ∑ i ∈ S, |(c i:ℝ)| ≤ R)
    (hy : evalSum S c x ≠ 0) :
    -log ‖i (evalSum S c x)‖ ≤ Module.finrank K E *
      (Module.finrank ℚ K * log R + boxCost u L 0 / T) := by
  have hpos : 0 < v z := by rw [hz]; exact zero_lt_one
  have hu' (j) : u j ≠ 0 := FinitePlace.pos_iff.mp (by rw [hu]; exact zero_lt_one)
  have hn : shiftedNorm K (evalSum S c x) T z ≠ 0 := Algebra.norm_ne_zero_iff.mpr
    (mul_ne_zero (pow_ne_zero _ hy) ((map_ne_zero _).mpr (FinitePlace.pos_iff.mp hpos)))
  have hl := log_le_log (FinitePlace.pos_iff.mpr hn) (local_norm v i hu hT hz hx c hy)
  rw [log_pow] at hl
  have hh := log_bound _ _ _ _ (one_le_pow₀ (one_le_pow₀ hr)) (fun w ↦ arch w hne ha hx hc)
    (fun w ↦ finite w hne hu' hT ha hx c)
  rw [log_pow,log_pow] at hh
  have hp := (liouville v hn).trans hh
  have he : (∑ j, ((L j * Module.finrank K E : ℕ) : ℝ) * logHeight₁ (u j)) =
      (Module.finrank K E:ℝ) * boxCost u L 0 := by
    simp only [boxCost,mul_sum,Pi.zero_apply,Nat.cast_zero,add_zero,Nat.cast_mul]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [he] at hp
  have ht : (0:ℝ) < T := by positivity
  apply le_of_mul_le_mul_right _ ht
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ ht.ne']
  linarith only [hp,hl]
end Kummer
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalLower

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)

open Interpolation
variable {S : Finset (Fin J)} {f : Fin J → ℤ[X]} {l n : ℕ}


def radSum (S : Finset (Fin J)) (c : Fin J → ℤ) (a n : ℕ) :=
  ∑ i ∈ S, (c i:Kv v) * Q.R.X a i ^ n

def cost (s : ℕ) (u : Fin (s-1) → K) (L : Fin (s-1) → ℕ) (p r l a n : ℕ) (W : ℝ) :=
  (degree p s l a:ℝ) * (Module.finrank ℚ K * W +
    ((p^r*n:ℕ):ℝ) * boxCost u L 0 / ((radix p ^ a:ℕ):ℝ))

theorem lower (h : UnitInput v s u t B δ p r) (b : Fin J) (a n : ℕ) (ha : a = l ∨ a = l+1)
    {c : Fin J → ℤ} {R : ℝ} (hr : 1 ≤ R) (hc : ∑ i ∈ Q.R.keep Q.field l b, |(c i:ℝ)| ≤ R)
    (hy : Q.radSum (Q.R.keep Q.field l b) c a n ≠ 0) :
    -log ‖Q.radSum (Q.R.keep Q.field l b) c a n‖ ≤ cost s u L p r l a n (log R) := by
  obtain ⟨E,hE,hd,he⟩ := Q.extension h l a ha b
  let S := Q.R.keep Q.field l b
  let x (i : Fin J) : E := if hi : i ∈ S then ⟨_,he i hi⟩^n else 0
  have hxi (i) (hi : i ∈ S) : E.val (x i) = Q.R.ratio a b i ^ n := by
    rw [show x i = _ from dif_pos hi,map_pow]; rfl
  have hh : E.val (evalSum S c x) = Q.radSum S c a n / Q.R.X a b ^ n := by
    rw [evalSum,radSum,map_sum,sum_div]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [map_mul,map_intCast,hxi i hi,Tower.ratio,div_pow,mul_div_assoc]
  have hn : evalSum S c x ≠ 0 := by
    intro hzero
    rw [hzero,map_zero] at hh
    exact div_ne_zero hy (pow_ne_zero _ (Q.R.ne _ _)) hh.symm
  let P := p^r*n
  let z := ∏ j, u j ^ (Q.a b j * P)
  have hz : v z = 1 := by simp [z,map_prod,map_pow,h.unit]
  have hx (i) (hi : i ∈ S) :
      x i ^ (radix p ^ a) * algebraMap K E z = algebraMap K E (∏ j, u j ^ (Q.a i j * P)) := by
    refine (show Function.Injective E.val from E.val.injective) ?_
    rw [map_mul,map_pow,E.val.commutes,E.val.commutes,hxi i hi,← pow_mul,
      mul_comm n,pow_mul,Q.power h,← map_pow,← map_mul]
    congr 1
    rw [← pow_mul,← Finset.prod_pow,show z = ∏ j, u j ^ (Q.a b j * P) from rfl,← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [zpow_sub₀ (h.nonzero j),zpow_natCast,zpow_natCast,div_pow,← pow_mul,← pow_mul]
    exact div_mul_cancel₀ _ (pow_ne_zero _ (h.nonzero j))
  have hb : S.Nonempty := ⟨b,Q.R.anchor _ _ _⟩
  have he := liouville_sum v E.val h.unit (pow_pos (prime p).pos a) hz
    (L := fun j ↦ L j * P) (fun i _ j ↦ Nat.mul_le_mul_right _ (Q.box i j)) hx hb hr hc hn
  have hcost : boxCost u (fun j ↦ L j * P) 0 = P * boxCost u L 0 := by
    simp only [boxCost,mul_sum,Pi.zero_apply,Nat.cast_zero,add_zero,Nat.cast_mul]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hh,norm_div,norm_pow,Q.root_norm h,one_pow,div_one,hcost] at he
  exact he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd)
    (add_nonneg (mul_nonneg (by positivity) (log_nonneg hr))
      (div_nonneg (mul_nonneg (by positivity) (boxCost_nonneg ..)) (by positivity))))
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
