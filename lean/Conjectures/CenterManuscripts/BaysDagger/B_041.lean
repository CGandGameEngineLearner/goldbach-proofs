import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_040
import Conjectures.CenterManuscripts.BaysDagger.B_015
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_018
import Conjectures.CenterManuscripts.BaysDagger.B_021
import Conjectures.CenterManuscripts.BaysDagger.B_040
import Conjectures.CenterManuscripts.BaysDagger.B_040
import Conjectures.CenterManuscripts.BaysDagger.B_039
import Conjectures.CenterManuscripts.BaysDagger.B_015
import Conjectures.CenterManuscripts.BaysDagger.B_038
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_040
import Conjectures.CenterManuscripts.BaysDagger.B_023

section BaysSec_262




 




















































 

 public section

open Finset IsDedekindDomain Module

namespace Module.Dual

variable {K V κ : Type*} [Field K] [AddCommGroup V] [Module K V]


 
def TriangleAdj (l : κ → Dual K V) (j j' : κ) : Prop :=
  ∃ k, ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ l k = a • l j + b • l j'

set_option maxHeartbeats 800000 in
theorem TriangleAdj.symm {l : κ → Dual K V} {j j' : κ} (h : TriangleAdj l j j') :
    TriangleAdj l j' j := by
  obtain ⟨k, a, b, ha, hb, h⟩ := h
  exact ⟨k, b, a, hb, ha, by rw [h, add_comm]⟩

 
def IsTriangularlyConnected (l : κ → Dual K V) : Prop :=
  ∀ j j', Relation.ReflTransGen (TriangleAdj l) j j'

end Module.Dual

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {V κ : Type*} [AddCommGroup V] [Module K V]


 
set_option maxHeartbeats 800000 in
theorem finite_setOf_div_of_triangleAdj (S : Finset (HeightOneSpectrum (𝓞 K)))
    {l : κ → Dual K V} {j j' : κ} (h : Dual.TriangleAdj l j j') :
    {r : K | ∃ x : V, (∀ j, ∃ u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K, (u : K) = l j x) ∧
      r = l j' x / l j x}.Finite := by
  obtain ⟨k, a, b, ha, hb, hk⟩ := h
  refine ((finite_setOf_unit_add_unit_eq_one S (Units.mk0 a ha) (Units.mk0 b hb)).image
    fun p ↦ (p.2 : K) / p.1).subset ?_
  rintro r ⟨x, hx, rfl⟩
  obtain ⟨u, hu, hux⟩ := hx j
  obtain ⟨u', hu', hux'⟩ := hx j'
  obtain ⟨w, hw, hwx⟩ := hx k
  have hw0 : l k x ≠ 0 := hwx ▸ w.ne_zero
  have hu0 : l j x ≠ 0 := hux ▸ u.ne_zero
  refine ⟨(u / w, u' / w), ⟨div_mem hu hw, div_mem hu' hw, ?_⟩, ?_⟩
  · have hkx : l k x = a * l j x + b * l j' x := by simp [hk]
    simp only [Units.val_mk0, Units.val_div_eq_div_val, hux, hux', hwx]
    field_simp
    rw [hkx]
  · simp only [Units.val_div_eq_div_val, hux, hux', hwx]
    field_simp

 
set_option maxHeartbeats 800000 in
theorem finite_setOf_div_of_reflTransGen (S : Finset (HeightOneSpectrum (𝓞 K)))
    {l : κ → Dual K V} {j j' : κ} (h : Relation.ReflTransGen (Dual.TriangleAdj l) j j') :
    {r : K | ∃ x : V, (∀ j, ∃ u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K, (u : K) = l j x) ∧
      r = l j' x / l j x}.Finite := by
  induction h with
  | refl =>
    refine (Set.finite_singleton 1).subset ?_
    rintro r ⟨x, hx, rfl⟩
    obtain ⟨u, -, hu⟩ := hx j
    simp [← hu]
  | @tail b c _ hadj ih =>
    refine (ih.image2 (· * ·) (finite_setOf_div_of_triangleAdj S hadj)).subset ?_
    rintro r ⟨x, hx, rfl⟩
    refine ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, ?_⟩
    obtain ⟨u, -, hu⟩ := hx b
    have : l b x ≠ 0 := hu ▸ u.ne_zero
    simp only
    field_simp



 
set_option maxHeartbeats 800000 in
theorem exists_finite_forall_eq_smul (S : Finset (HeightOneSpectrum (𝓞 K))) [Finite κ]
    {l : κ → Dual K V} (hl : ⨅ j, LinearMap.ker (l j) = ⊥)
    (hc : Dual.IsTriangularlyConnected l) :
    ∃ F : Set V, F.Finite ∧ ∀ x : V,
      (∀ j, ∃ u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K, (u : K) = l j x) →
      ∃ u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K, ∃ y ∈ F, x = (u : K) • y := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j₀⟩⟩
  · have h0 : ∀ x : V, x = 0 := fun x ↦ by
      have : x ∈ ⨅ j, LinearMap.ker (l j) := Submodule.mem_iInf _ |>.mpr fun j ↦ isEmptyElim j
      rwa [hl, Submodule.mem_bot] at this
    exact ⟨{0}, Set.finite_singleton 0, fun x _ ↦ ⟨1, one_mem _, 0, rfl, by simp [h0 x]⟩⟩
  have hinj : Function.Injective (LinearMap.pi l) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_pi, hl]
  refine ⟨LinearMap.pi l ⁻¹' Set.pi Set.univ fun j ↦ {r : K | ∃ x : V,
      (∀ j, ∃ u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K, (u : K) = l j x) ∧
      r = l j x / l j₀ x},
    (Set.Finite.pi fun j ↦ finite_setOf_div_of_reflTransGen S (hc j₀ j)).preimage hinj.injOn,
    fun x hx ↦ ?_⟩
  obtain ⟨u, hu, hux⟩ := hx j₀
  refine ⟨u, hu, (u : K)⁻¹ • x, fun j _ ↦ ⟨x, hx, ?_⟩, ?_⟩
  · simp [LinearMap.pi_apply, hux, div_eq_inv_mul]
  · rw [smul_smul, mul_inv_cancel₀ u.ne_zero, one_smul]

 
set_option maxHeartbeats 800000 in
theorem mem_integer_of_subset {S S' : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ S') {x : K}
    (hx : x ∈ S.integer K) : x ∈ S'.integer K :=
  fun v hv ↦ hx v fun hvS ↦ hv (h hvS)


 
set_option maxHeartbeats 800000 in
theorem exists_finset_forall_mem_integer {α : Type*} [Finite α]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (z : α → K) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)), S ⊆ T ∧
      ∀ a, z a ∈ (T : Set (HeightOneSpectrum (𝓞 K))).integer K := by
  classical
  have := Fintype.ofFinite α
  have h : ∀ a, ∃ T : Finset (HeightOneSpectrum (𝓞 K)),
      z a ∈ (T : Set (HeightOneSpectrum (𝓞 K))).integer K := fun a ↦ by
    rcases eq_or_ne (z a) 0 with h0 | h0
    · exact ⟨∅, h0 ▸ Subalgebra.zero_mem _⟩
    · obtain ⟨T, hT⟩ := exists_finset_mem_unit (Units.mk0 _ h0)
      exact ⟨T, Set.mem_integer_of_mem_unit hT⟩
  choose T hT using h
  refine ⟨S ∪ univ.biUnion T, subset_union_left, fun a ↦ mem_integer_of_subset ?_ (hT a)⟩
  intro v hv
  simp only [coe_union, coe_biUnion, coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_union,
    Set.mem_iUnion, SetLike.mem_coe]
  exact Or.inr ⟨a, hv⟩

 
set_option maxHeartbeats 800000 in
theorem apply_mem_integer {ι : Type*} [Finite ι] [DecidableEq ι]
    {S : Set (HeightOneSpectrum (𝓞 K))} {l : Dual K (ι → K)}
    (hl : ∀ i, l (fun i' ↦ if i = i' then 1 else 0) ∈ S.integer K) {x : ι → K}
    (hx : ∀ i, x i ∈ S.integer K) : l x ∈ S.integer K := by
  have := Fintype.ofFinite ι
  rw [LinearMap.pi_apply_eq_sum_univ]
  exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.mul_mem _ (hx i) (hl i)

omit [NumberField K] in
 
set_option maxHeartbeats 800000 in
theorem mul_prod_apply_smul [Fintype κ] (c : K) (l : κ → Dual K V) (e : κ → ℕ) (u : K) (y : V) :
    c * ∏ j, l j (u • y) ^ e j = u ^ (∑ j, e j) * (c * ∏ j, l j y ^ e j) := by
  simp only [map_smul, smul_eq_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  ring

end NumberField
end
section BaysRootTmp_262_206
open NumberField
open Finset IsDedekindDomain Module
variable {K : Type*} [Field K] [NumberField K] {V κ : Type*} [AddCommGroup V] [Module K V]
set_option maxHeartbeats 800000 in
omit [NumberField K] in
theorem Real.eq_one_of_prod_pow_eq_one [Fintype κ] {a : κ → ℝ} (h0 : ∀ j, 0 ≤ a j)
    (h1 : ∀ j, a j ≤ 1) {e : κ → ℕ} (he : ∀ j, e j ≠ 0) (h : ∏ j, a j ^ e j = 1) (j : κ) :
    a j = 1 := by
  classical
  by_contra hne
  have hlt : a j ^ e j < 1 := pow_lt_one₀ (h0 j) (lt_of_le_of_ne (h1 j) hne) (he j)
  have hle : ∏ i ∈ univ.erase j, a i ^ e i ≤ 1 :=
    prod_le_one₀ (fun i _ ↦ pow_nonneg (h0 i) _) fun i _ ↦ pow_le_one₀ (h0 i) (h1 i)
  rw [← mul_prod_erase univ _ (mem_univ j)] at h
  nlinarith [pow_nonneg (h0 j) (e j)]


 
end BaysRootTmp_262_206
section
open Finset IsDedekindDomain Module
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {V κ : Type*} [AddCommGroup V] [Module K V]

set_option maxHeartbeats 800000 in
theorem exists_mem_unit_of_mul_prod [Fintype κ] {S : Set (HeightOneSpectrum (𝓞 K))}
    {z : κ → K} (hz : ∀ j, z j ∈ S.integer K) {e : κ → ℕ} (he : ∀ j, e j ≠ 0) {c w : Kˣ}
    (hc : c ∈ S.unit K) (hw : w ∈ S.unit K) (h : (c : K) * ∏ j, z j ^ e j = w) (j : κ) :
    ∃ u ∈ S.unit K, (u : K) = z j := by
  have hz0 : z j ≠ 0 := by
    intro h0
    rw [prod_eq_zero (mem_univ j) (by simp [h0, he j]), mul_zero] at h
    exact w.ne_zero h.symm
  refine ⟨Units.mk0 _ hz0, (Set.mk0_mem_unit_iff_finitePlace _ hz0).mpr fun v hv ↦ ?_, rfl⟩
  refine Real.eq_one_of_prod_pow_eq_one (a := fun j ↦ FinitePlace.mk v (z j))
    (fun _ ↦ apply_nonneg _ _) (fun j ↦ (Set.mem_integer_iff_finitePlace _ _).mp (hz j) v hv) he
    ?_ j
  have := congrArg (FinitePlace.mk v) h
  simp only [map_mul, map_prod, map_pow, (Set.mem_unit_iff_finitePlace _ c).mp hc v hv,
    (Set.mem_unit_iff_finitePlace _ w).mp hw v hv, one_mul] at this
  exact this

omit [NumberField K] in
 
set_option maxHeartbeats 800000 in
theorem finite_setOf_pow_mul_eq {E : ℕ} (hE : E ≠ 0) (g : K) {m : K} (hm : m ≠ 0) :
    {r : K | r ^ E * g = m}.Finite := by
  classical
  rcases eq_or_ne g 0 with rfl | hg
  · convert Set.finite_empty

    simp [hm.symm]
  refine (Polynomial.nthRoots E (m / g)).toFinset.finite_toSet.subset fun r hr ↦ ?_
  simp only [Multiset.coe_toFinset,
    Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hE)]
  exact eq_div_of_mul_eq hg hr

 
set_option maxHeartbeats 800000 in
theorem exists_finset_integer_coeff {ι : Type*} [Finite ι] [DecidableEq ι] [Finite κ]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (l : κ → Dual K (ι → K)) (c : Kˣ) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)), S ⊆ T ∧
      c ∈ (T : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
      ∀ j i, l j (fun i' ↦ if i = i' then 1 else 0) ∈
        (T : Set (HeightOneSpectrum (𝓞 K))).integer K := by
  classical
  obtain ⟨Tc, hTc⟩ := exists_finset_mem_unit c
  obtain ⟨T, hST, hT⟩ := exists_finset_forall_mem_integer (S ∪ Tc)
    fun p : κ × ι ↦ l p.1 fun i' ↦ if p.2 = i' then 1 else 0
  exact ⟨T, subset_union_left.trans hST,
    mem_unit_of_subset (coe_subset.mpr (subset_union_right.trans hST)) hTc, fun j i ↦ hT (j, i)⟩

variable {ι : Type*} [Finite ι] [Fintype κ]



 
set_option maxHeartbeats 800000 in
theorem finite_setOf_mul_prod_eq (S : Finset (HeightOneSpectrum (𝓞 K)))
    {l : κ → Dual K (ι → K)} (hl : ⨅ j, LinearMap.ker (l j) = ⊥)
    (hc : Dual.IsTriangularlyConnected l) {e : κ → ℕ} (he : ∀ j, e j ≠ 0) (c : K) {m : K}
    (hm : m ≠ 0) :
    {x : ι → K | (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
      c * ∏ j, l j x ^ e j = m}.Finite := by
  classical
  rcases eq_or_ne c 0 with rfl | hc0
  · convert Set.finite_empty

    simp [hm.symm]
  obtain ⟨T₁, hST₁, hcT, hlT⟩ := exists_finset_integer_coeff S l (Units.mk0 c hc0)
  obtain ⟨Tm, hTm⟩ := exists_finset_mem_unit (Units.mk0 m hm)
  set T := T₁ ∪ Tm
  have hT₁ : (T₁ : Set (HeightOneSpectrum (𝓞 K))) ⊆ T := coe_subset.mpr subset_union_left
  obtain ⟨F, hF, hFx⟩ := exists_finite_forall_eq_smul T hl hc
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have h0 : ∀ x : ι → K, x = 0 := fun x ↦ by
      have : x ∈ ⨅ j, LinearMap.ker (l j) := Submodule.mem_iInf _ |>.mpr fun j ↦ isEmptyElim j
      rwa [hl, Submodule.mem_bot] at this
    exact (Set.finite_singleton 0).subset fun x _ ↦ h0 x
  have hE : ∑ j, e j ≠ 0 := by
    obtain ⟨j⟩ := hκ
    exact fun h ↦ he j (sum_eq_zero_iff.mp h j (mem_univ j))
  refine (hF.biUnion fun y _ ↦ (finite_setOf_pow_mul_eq hE (c * ∏ j, l j y ^ e j) hm).image
    fun r ↦ r • y).subset ?_
  rintro x ⟨hx, hxm⟩
  have hadm := exists_mem_unit_of_mul_prod
    (fun j ↦ apply_mem_integer (fun i ↦ mem_integer_of_subset hT₁ (hlT j i))
      fun i ↦ mem_integer_of_subset ((coe_subset.mpr hST₁).trans hT₁) (hx i))
    he (mem_unit_of_subset hT₁ hcT)
    (mem_unit_of_subset (coe_subset.mpr subset_union_right) hTm) (w := Units.mk0 m hm) hxm
  obtain ⟨u, -, y, hy, rfl⟩ := hFx x hadm
  exact Set.mem_biUnion hy ⟨u, by rwa [mul_prod_apply_smul] at hxm, rfl⟩




 
set_option maxHeartbeats 800000 in
theorem exists_finite_forall_mul_prod_mem_unit (S : Finset (HeightOneSpectrum (𝓞 K)))
    {l : κ → Dual K (ι → K)} (hl : ⨅ j, LinearMap.ker (l j) = ⊥)
    (hc : Dual.IsTriangularlyConnected l) {e : κ → ℕ} (he : ∀ j, e j ≠ 0) (c : K) :
    ∃ F : Set (ι → K), F.Finite ∧
      F ⊆ {x | (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
        ∃ w ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K, (w : K) = c * ∏ j, l j x ^ e j} ∧
      ∀ x : ι → K, (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) →
        (∃ w ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K, (w : K) = c * ∏ j, l j x ^ e j) →
        ∃ u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K, ∃ y ∈ F, x = (u : K) • y := by
  classical
  set X := {x : ι → K | (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
    ∃ w ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K, (w : K) = c * ∏ j, l j x ^ e j} with hX
  rcases eq_or_ne c 0 with rfl | hc0
  · refine ⟨∅, Set.finite_empty, Set.empty_subset _, fun x _ ⟨w, _, hw⟩ ↦ ?_⟩
    simp at hw
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have h0 : ∀ x : ι → K, x = 0 := fun x ↦ by
      have : x ∈ ⨅ j, LinearMap.ker (l j) := Submodule.mem_iInf _ |>.mpr fun j ↦ isEmptyElim j
      rwa [hl, Submodule.mem_bot] at this
    exact ⟨X, (Set.finite_singleton 0).subset fun x _ ↦ h0 x, subset_rfl,
      fun x hx hw ↦ ⟨1, one_mem _, x, ⟨hx, hw⟩, by simp⟩⟩
  have hE : ∑ j, e j ≠ 0 := by
    obtain ⟨j⟩ := hκ
    exact fun h ↦ he j (sum_eq_zero_iff.mp h j (mem_univ j))
  obtain ⟨T, hST, hcT, hlT⟩ := exists_finset_integer_coeff S l (Units.mk0 c hc0)
  have hST' : (S : Set (HeightOneSpectrum (𝓞 K))) ⊆ T := coe_subset.mpr hST
  obtain ⟨F, hF, hFx⟩ := exists_finite_forall_eq_smul T hl hc
  set P : (ι → K) → Prop := fun y ↦ ∃ x ∈ X, ∃ r : Kˣ, x = (r : K) • y
  let g : (ι → K) → (ι → K) := fun y ↦ if h : P y then h.choose else y
  have hg : ∀ y, P y → g y ∈ X ∧ ∃ r : Kˣ, g y = (r : K) • y := fun y h ↦ by
    simp only [g, h, ↓reduceDIte]
    exact h.choose_spec
  refine ⟨g '' {y ∈ F | P y}, (hF.subset fun y (hy : y ∈ {y ∈ F | P y}) ↦ hy.1).image g, ?_, fun x hx hxw ↦ ?_⟩
  · rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
    exact (hg y hy).1
  obtain ⟨w, hwS, hw⟩ := hxw
  have hadm := exists_mem_unit_of_mul_prod
    (fun j ↦ apply_mem_integer (hlT j) fun i ↦ mem_integer_of_subset hST' (hx i))
    he hcT (mem_unit_of_subset hST' hwS) (w := w) (by simpa using hw.symm)
  obtain ⟨u', -, y, hy, rfl⟩ := hFx x hadm
  have hPy : P y := ⟨_, ⟨hx, w, hwS, hw⟩, u', rfl⟩
  obtain ⟨⟨-, w', hw'S, hw'⟩, r, hr⟩ := hg y hPy
  refine ⟨u' / r, (Set.mem_unit_iff_finitePlace _ _).mpr fun v hv ↦ ?_, g y,
    ⟨y, ⟨hy, hPy⟩, rfl⟩, ?_⟩
  · rw [hr, mul_prod_apply_smul] at hw'
    rw [mul_prod_apply_smul] at hw
    have hrel : ((u' / r : Kˣ) : K) ^ (∑ j, e j) * w' = w := by
      rw [hw, hw', Units.val_div_eq_div_val, div_pow]
      field_simp
    have := congrArg (FinitePlace.mk v) hrel
    rw [map_mul, map_pow, (Set.mem_unit_iff_finitePlace _ w').mp hw'S v hv,
      (Set.mem_unit_iff_finitePlace _ w).mp hwS v hv, mul_one] at this
    exact (pow_eq_one_iff_of_nonneg (apply_nonneg _ _) hE).mp this
  · rw [hr, smul_smul, Units.val_div_eq_div_val, div_mul_cancel₀ _ r.ne_zero]

end NumberField

 

open NumberField

 
private def bp262_pr (i : Fin 2) : Dual ℚ (Fin 2 → ℚ) := LinearMap.proj i

 
private def bp262_L3 : Fin 3 → Dual ℚ (Fin 2 → ℚ) := ![bp262_pr 0, bp262_pr 1, bp262_pr 0 + bp262_pr 1]

private theorem bp262_ker_L3 : ⨅ j, LinearMap.ker (bp262_L3 j) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  have h := Submodule.mem_iInf _ |>.mp hx
  have h0 : x 0 = 0 := by simpa [bp262_L3, bp262_pr] using h 0
  have h1 : x 1 = 0 := by simpa [bp262_L3, bp262_pr] using h 1
  rw [Submodule.mem_bot]
  ext i
  fin_cases i <;> simp [h0, h1]

private theorem bp262_isTriangularlyConnected_L3 : Dual.IsTriangularlyConnected bp262_L3 := by
  have h01 : Dual.TriangleAdj bp262_L3 0 1 :=
    ⟨2, 1, 1, one_ne_zero, one_ne_zero, LinearMap.ext fun v ↦ by simp [bp262_L3, bp262_pr]⟩
  have h02 : Dual.TriangleAdj bp262_L3 0 2 :=
    ⟨1, -1, 1, by norm_num, one_ne_zero, LinearMap.ext fun v ↦ by simp [bp262_L3, bp262_pr]⟩
  have h12 : Dual.TriangleAdj bp262_L3 1 2 :=
    ⟨0, -1, 1, by norm_num, one_ne_zero, LinearMap.ext fun v ↦ by simp [bp262_L3, bp262_pr]⟩
  intro j j'
  fin_cases j <;> fin_cases j'
  exacts [.refl, .single h01, .single h02, .single h01.symm, .refl, .single h12,
    .single h02.symm, .single h12.symm, .refl]


 
example : ![(1 : ℚ), 1] ∈ {x : Fin 2 → ℚ |
    (∀ i, x i ∈
      ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) ∧
    1 * ∏ j, bp262_L3 j x ^ 1 = 2} := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> exact Subalgebra.one_mem _
  · simp [bp262_L3, bp262_pr, Fin.prod_univ_three]
    norm_num


 
example : {x : Fin 2 → ℚ |
    (∀ i, x i ∈
      ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) ∧
    1 * ∏ j, bp262_L3 j x ^ 1 = 2}.Finite :=
  NumberField.finite_setOf_mul_prod_eq ∅ bp262_ker_L3 bp262_isTriangularlyConnected_L3 (fun _ ↦ one_ne_zero)
    1 two_ne_zero

open scoped Classical in
 
private noncomputable def bp262_S2 : Finset (HeightOneSpectrum (𝓞 ℚ)) :=
  {(Rat.finitePlace ⟨2, Nat.prime_two⟩).maximalIdeal}

 
example : ∃ F : Set (Fin 2 → ℚ), F.Finite ∧
    F ⊆ {x | (∀ i, x i ∈ (bp262_S2 : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) ∧
      ∃ w ∈ (bp262_S2 : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ, (w : ℚ) = 1 * ∏ j, bp262_L3 j x ^ 1} ∧
    ∀ x : Fin 2 → ℚ, (∀ i, x i ∈ (bp262_S2 : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) →
      (∃ w ∈ (bp262_S2 : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ, (w : ℚ) = 1 * ∏ j, bp262_L3 j x ^ 1) →
      ∃ u ∈ (bp262_S2 : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ, ∃ y ∈ F, x = (u : ℚ) • y :=
  NumberField.exists_finite_forall_mul_prod_mem_unit bp262_S2 bp262_ker_L3 bp262_isTriangularlyConnected_L3
    (fun _ ↦ one_ne_zero) 1

 
private def bp262_L2 : Fin 2 → Dual ℚ (Fin 2 → ℚ) := ![bp262_pr 0, bp262_pr 1]


 
example : ¬ Dual.IsTriangularlyConnected bp262_L2 := by
  have hadj : ∀ j j', Dual.TriangleAdj bp262_L2 j j' → j = j' := by
    rintro j j' ⟨k, a, b, ha, hb, hk⟩
    by_contra hne
    have h0 : bp262_L2 k ![1, 0] = a * bp262_L2 j ![1, 0] + b * bp262_L2 j' ![1, 0] := by
      simpa using LinearMap.congr_fun hk ![1, 0]
    have h1 : bp262_L2 k ![0, 1] = a * bp262_L2 j ![0, 1] + b * bp262_L2 j' ![0, 1] := by
      simpa using LinearMap.congr_fun hk ![0, 1]
    clear hk
    have hkey : bp262_L2 k ![1, 0] = 0 ∨ bp262_L2 k ![0, 1] = 0 := by
      fin_cases k <;> simp [bp262_L2, bp262_pr]
    rcases hkey with h | h <;> [rw [h] at h0; rw [h] at h1] <;>
      fin_cases j <;> fin_cases j' <;> simp [bp262_L2, bp262_pr] at hne h0 h1 <;> simp_all
  intro h
  have key : ∀ {a b : Fin 2}, Relation.ReflTransGen (Dual.TriangleAdj bp262_L2) a b → a = b := by
    intro a b hab
    induction hab with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (hadj _ _ hbc)
  exact absurd (key (h 0 1)) (by decide)

 
private theorem bp262_two_pow_mem_S2_unit (k : ℕ) :
    Units.mk0 ((2 : ℚ) ^ k) (by positivity) ∈ (bp262_S2 : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ := by
  have h2 : Units.mk0 (2 : ℚ) two_ne_zero ∈ (bp262_S2 : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ := by
    refine (Set.mk0_mem_unit_iff_finitePlace _ two_ne_zero).mpr fun v hv ↦ ?_
    obtain ⟨p, hp, hvp⟩ := Rat.exists_prime_padic_eq (FinitePlace.mk v)
    have hmem : ∀ q : Nat.Primes, (q : ℕ) = p →
        v = (Rat.finitePlace q).maximalIdeal := fun q hq ↦ by
      subst hq
      rw [← FinitePlace.maximalIdeal_mk v]
      congr 1
      exact Subtype.ext (by rw [hvp, Rat.finitePlace_val])
    have hp2 : p ≠ 2 := fun h ↦ hv (by rw [hmem ⟨2, Nat.prime_two⟩ h.symm]; simp [bp262_S2])
    have hnorm : padicNorm p ((2 : ℕ) : ℚ) = 1 := (padicNorm.nat_eq_one_iff 2).mpr fun hpd ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hpd)
    change (FinitePlace.mk v).1 ((2 : ℕ) : ℚ) = 1
    rw [hvp]
    change ((padicNorm p ((2 : ℕ) : ℚ) : ℚ) : ℝ) = 1
    exact_mod_cast hnorm
  convert Subgroup.pow_mem _ h2 k
  ext
  simp


 
example : {x : Fin 2 → ℚ | (∀ i, x i ∈ (bp262_S2 : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) ∧
    1 * ∏ j, bp262_L2 j x ^ 1 = 1}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ ![(2 : ℚ) ^ k, ((2 : ℚ) ^ k)⁻¹]) (fun k l h ↦ ?_) fun k ↦ ⟨fun i ↦ ?_, ?_⟩
  · have := congrFun h 0
    simp only [Matrix.cons_val_zero] at this
    exact Nat.pow_right_injective le_rfl (by exact_mod_cast this)
  · fin_cases i
    · exact Set.mem_integer_of_mem_unit (bp262_two_pow_mem_S2_unit k)
    · exact Set.mem_integer_of_mem_unit (Subgroup.inv_mem _ (bp262_two_pow_mem_S2_unit k))
  · simp [bp262_L2, bp262_pr]
end
end BaysSec_262

section BaysSec_263




 









































 

public section

open IsDedekindDomain NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

 
set_option maxHeartbeats 800000 in
theorem mem_integer_of_subset_baysSI {S S' : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ S') {x : K}
    (hx : x ∈ S.integer K) : x ∈ S'.integer K :=
  (Set.mem_integer_iff_finitePlace _ x).mpr fun v hv ↦
    (Set.mem_integer_iff_finitePlace _ x).mp hx v fun hvS ↦ hv (h hvS)



 
set_option maxHeartbeats 800000 in
theorem exists_finite_superset_forall_mem_unit {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) (s : Finset K) :
    ∃ S' : Set (HeightOneSpectrum (𝓞 K)), S ⊆ S' ∧ S'.Finite ∧
      IsPrincipalIdealRing ↥(S'.integer K) ∧
      ∀ x ∈ s, ∀ hx : x ≠ 0, Units.mk0 x hx ∈ S'.unit K := by
  classical
  have : Finite {x // x ∈ s ∧ x ≠ 0} := Finite.of_injective (fun x ↦ (⟨x.1, x.2.1⟩ : s))
    fun a b h ↦ Subtype.ext (by simpa using h)
  choose T hT using fun x : {x // x ∈ s ∧ x ≠ 0} ↦ exists_finset_mem_unit (Units.mk0 _ x.2.2)
  set S₀ := S ∪ ⋃ x, (T x : Set (HeightOneSpectrum (𝓞 K))) with hS₀
  have hS₀fin : S₀.Finite := hS.union (Set.finite_iUnion fun x ↦ (T x).finite_toSet)
  obtain ⟨S', hS₀S', hS'fin, hPID⟩ := exists_finite_superset_isPrincipalIdealRing S₀ hS₀fin
  refine ⟨S', Set.subset_union_left.trans hS₀S', hS'fin, hPID, fun x hx hx0 ↦ ?_⟩
  refine mem_unit_of_subset (fun v hv ↦ hS₀S' ?_) (hT ⟨x, hx, hx0⟩)
  exact Set.mem_union_right _ (Set.mem_iUnion_of_mem _ hv)


 
set_option maxHeartbeats 800000 in
theorem exists_finset_forall_eq_mul_sq {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    ∃ E : Finset K, ∀ v ∈ S.unit K, ∃ e ∈ E, ∃ h : K, (v : K) = e * h ^ 2 := by
  classical
  have := S.unit_fg hS
  set H := (powMonoidHom (α := ↥(S.unit K)) 2).range
  have : H.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg _ two_ne_zero
  have hfin := Set.finite_range fun q : ↥(S.unit K) ⧸ H ↦ (((q.out : ↥(S.unit K)) : Kˣ) : K)
  refine ⟨hfin.toFinset, fun v hv ↦ ?_⟩
  obtain ⟨⟨h, hh⟩, hgh⟩ := QuotientGroup.mk_out_eq_mul H ⟨v, hv⟩
  obtain ⟨w, rfl⟩ := hh
  refine ⟨_, hfin.mem_toFinset.mpr ⟨QuotientGroup.mk ⟨v, hv⟩, rfl⟩,
    (((w⁻¹ : ↥(S.unit K)) : Kˣ) : K), ?_⟩
  beta_reduce
  rw [hgh]
  simp only [powMonoidHom_apply, Subgroup.coe_mul, Units.val_mul, Subgroup.coe_pow,
    Units.val_pow_eq_pow_val, InvMemClass.coe_inv, Units.val_inv_eq_inv_val, inv_pow]
  rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Units.ne_zero _)), mul_one]

 
private theorem bp263_exists_mul_add_mul_prod_eq_one {S : Set (HeightOneSpectrum (𝓞 K))} {z : K}
    {s : Multiset K}
    (hs : ∀ w ∈ s, w ∈ S.integer K ∧ ∃ v ∈ S.unit K, (v : K) = w - z) :
    ∃ p ∈ S.integer K, ∃ q ∈ S.integer K, p * z + q * s.prod = 1 := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, zero_mem _, 1, one_mem _, by simp⟩
  | cons w s ih =>
    obtain ⟨p, hp, q, hq, hpq⟩ := ih fun w' hw' ↦ hs w' (Multiset.mem_cons_of_mem hw')
    obtain ⟨hw, v, hv, hvw⟩ := hs w (Multiset.mem_cons_self _ _)
    have hvi : ((v⁻¹ : Kˣ) : K) ∈ S.integer K := Set.mem_integer_of_mem_unit (inv_mem hv)
    have hv0 : (v : K) ≠ 0 := v.ne_zero
    have hsp : s.prod ∈ S.integer K :=
      Subalgebra.multiset_prod_mem _ fun w' hw' ↦ (hs w' (Multiset.mem_cons_of_mem hw')).1
    refine ⟨p - q * s.prod * ((v⁻¹ : Kˣ) : K), sub_mem hp (mul_mem (mul_mem hq hsp) hvi),
      q * ((v⁻¹ : Kˣ) : K), mul_mem hq hvi, ?_⟩
    rw [Multiset.prod_cons, Units.val_inv_eq_inv_val]
    field_simp
    linear_combination (v : K) * hpq - q * s.prod * hvw



 
set_option maxHeartbeats 800000 in
theorem exists_eq_mul_sq_of_pow_mul_prod_eq {S : Set (HeightOneSpectrum (𝓞 K))}
    [IsPrincipalIdealRing ↥(S.integer K)] {z c : K} {s : Multiset K} {m : ℕ} (hm : Odd m)
    (hz : z ∈ S.integer K) (hs : ∀ w ∈ s, w ∈ S.integer K ∧ ∃ v ∈ S.unit K, (v : K) = w - z)
    (hc : c ∈ S.integer K) {u : Kˣ} (hu : u ∈ S.unit K) (h : z ^ m * s.prod = u * c ^ 2) :
    ∃ v ∈ S.unit K, ∃ γ : K, z = v * γ ^ 2 := by
  obtain ⟨p, hp, q, hq, hpq⟩ := bp263_exists_mul_add_mul_prod_eq_one hs
  have hsp : s.prod ∈ S.integer K := Subalgebra.multiset_prod_mem _ fun w hw ↦ (hs w hw).1
  let U : (↥(S.integer K))ˣ := S.unitEquivUnitsInteger K ⟨u⁻¹, inv_mem hu⟩
  have hU : ((U : ↥(S.integer K)) : K) = (u : K)⁻¹ := by
    rw [← Units.val_inv_eq_inv_val]
    rfl
  have hcop : IsCoprime ((U : ↥(S.integer K)) * (⟨z, hz⟩ : ↥(S.integer K)) ^ m)
      ⟨s.prod, hsp⟩ := by
    have h1 : IsCoprime (⟨z, hz⟩ : ↥(S.integer K)) ⟨s.prod, hsp⟩ :=
      ⟨⟨p, hp⟩, ⟨q, hq⟩, Subtype.ext (by simpa using hpq)⟩
    exact (isCoprime_mul_unit_left_left U.isUnit _ _).mpr h1.pow_left
  have hprod : (U : ↥(S.integer K)) * (⟨z, hz⟩ : ↥(S.integer K)) ^ m * ⟨s.prod, hsp⟩ =
      ⟨c, hc⟩ ^ 2 := by
    refine Subtype.ext ?_
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hU]
    rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel₀ u.ne_zero, one_mul]
  obtain ⟨d, W, hW⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  have hWK := congrArg (fun r : ↥(S.integer K) ↦ (r : K)) hW
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hU] at hWK
  obtain ⟨k, rfl⟩ := hm
  by_cases hz0 : z = 0
  · exact ⟨1, one_mem _, 0, by simp [hz0]⟩
  refine ⟨u * (S.unitEquivUnitsInteger K).symm W, mul_mem hu ((S.unitEquivUnitsInteger K).symm W).2,
    d / z ^ k, ?_⟩
  have key : (u : K) * ((W : ↥(S.integer K)) : K) * (d : K) ^ 2 = z ^ (2 * k + 1) := by
    rw [mul_assoc, mul_comm _ ((d : K) ^ 2), hWK, ← mul_assoc, mul_inv_cancel₀ u.ne_zero,
      one_mul]
  simp only [Units.val_mul, Set.unitEquivUnitsInteger_symm_apply_coe, Units.val_mk0]
  rw [div_pow, ← pow_mul, mul_div_assoc', key, eq_div_iff (pow_ne_zero _ hz0)]
  ring

 
set_option maxHeartbeats 800000 in
theorem mem_integer_of_sq_mem {S : Set (HeightOneSpectrum (𝓞 K))} {x : K}
    (hx : x ^ 2 ∈ S.integer K) : x ∈ S.integer K :=
  (Set.mem_integer_iff_finitePlace _ x).mpr fun v hv ↦ by
    have := (Set.mem_integer_iff_finitePlace _ _).mp hx v hv
    rwa [map_pow, pow_le_one_iff_of_nonneg (apply_nonneg _ _) two_ne_zero] at this

 
set_option maxHeartbeats 800000 in
theorem exists_mem_unit_of_mul_eq {S : Set (HeightOneSpectrum (𝓞 K))} {a b : K}
    (ha : a ∈ S.integer K) (hb : b ∈ S.integer K) {w : Kˣ} (hw : w ∈ S.unit K)
    (h : a * b = w) : ∃ u ∈ S.unit K, (u : K) = a := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact w.ne_zero (by rw [← h, zero_mul])
  refine ⟨Units.mk0 a ha0, (Set.mk0_mem_unit_iff_finitePlace _ ha0).mpr fun v hv ↦ ?_, rfl⟩
  have ha' := (Set.mem_integer_iff_finitePlace _ _).mp ha v hv
  have hb' := (Set.mem_integer_iff_finitePlace _ _).mp hb v hv
  have hw' := (Set.mem_unit_iff_finitePlace _ _).mp hw v hv
  rw [← h, map_mul] at hw'
  nlinarith [apply_nonneg (FinitePlace.mk v) a, apply_nonneg (FinitePlace.mk v) b]

end NumberField
end
end BaysSec_263

section BaysSec_264




 
















































 

 public section

open Finset Height IsDedekindDomain Module Module.Dual

namespace NumberField

universe u

variable {K : Type*} [Field K] {ι : Type u} [Fintype ι]


 
noncomputable def sumEquationForms : Option ι → Dual K (ι → K) :=
  fun o ↦ o.elim (sumForm fun _ ↦ 1) LinearMap.proj

 
@[simp] theorem sumEquationForms_none (y : ι → K) : sumEquationForms none y = ∑ i, y i := by
  simp [sumEquationForms]

 
@[simp] theorem sumEquationForms_some (i : ι) (y : ι → K) :
    sumEquationForms (some i) y = y i :=
  rfl

 
set_option maxHeartbeats 800000 in
theorem isGeneralPosition_sumEquationForms :
    IsGeneralPosition K (univ : Finset (Option ι)) (sumEquationForms (K := K)) := by
  classical
  intro s _ hs
  rw [Nat.card_eq_fintype_card] at hs
  by_cases hn : none ∈ s
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀, some i₀ ∉ s := by
      by_contra! h
      have hsub : (univ : Finset (Option ι)) ⊆ s := fun o _ ↦ by
        cases o with
        | none => exact hn
        | some i => exact h i
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_option] at this
      omega
    let g : s → ι := fun k ↦ (k : Option ι).getD i₀
    have hg : Function.Injective g := by
      rintro ⟨_ | i, hi⟩ ⟨_ | j, hj⟩ h
      · rfl
      · change i₀ = j at h
        subst h
        exact absurd hj hi₀
      · change i = i₀ at h
        subst h
        exact absurd hi hi₀
      · change i = j at h
        subst h
        rfl
    have hM : (fun k : s ↦ sumEquationForms (K := K) k) =
        projWithSum (fun _ ↦ (1 : K)) i₀ ∘ g := by
      funext ⟨o, ho⟩
      cases o with
      | none => exact (projWithSum_self _ _).symm
      | some i =>
        have hi : i ≠ i₀ := fun h ↦ hi₀ (h ▸ ho)
        exact (projWithSum_of_ne hi).symm
    rw [hM]
    exact (linearIndependent_projWithSum (a := fun _ ↦ (1 : K)) (j := i₀) one_ne_zero).comp g hg
  · have hsome : ∀ k : s, (k : Option ι).isSome := fun k ↦
      Option.isSome_iff_ne_none.mpr fun h ↦ hn (h ▸ k.2)
    let g : s → ι := fun k ↦ (k : Option ι).get (hsome k)
    have hg : Function.Injective g := by
      rintro ⟨_ | i, hi⟩ ⟨_ | j, hj⟩ h
      · exact absurd hi hn
      · exact absurd hi hn
      · exact absurd hj hn
      · change i = j at h
        subst h
        rfl
    have hM : (fun k : s ↦ sumEquationForms (K := K) k) =
        (fun i ↦ (LinearMap.proj i : Dual K (ι → K))) ∘ g := by
      funext ⟨o, ho⟩
      cases o with
      | none => exact absurd ho hn
      | some i => rfl
    rw [hM]
    exact Rat.linearIndependent_proj.comp g hg

omit [Fintype ι] in

 
set_option maxHeartbeats 800000 in
theorem exists_subset_sum_eq_forall_ne_zero (a : ι → K) (s : Finset ι) :
    ∃ J ⊆ s, ∑ i ∈ J, a i = ∑ i ∈ s, a i ∧ ∀ I ⊆ J, I.Nonempty → ∑ i ∈ I, a i ≠ 0 := by
  classical
  obtain ⟨J, hJ, hmin⟩ := (s.powerset.filter fun J ↦ ∑ i ∈ J, a i = ∑ i ∈ s, a i).exists_min_image
    Finset.card ⟨s, by simp⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hJ
  refine ⟨J, hJ.1, hJ.2, fun I hIJ hI h0 ↦ ?_⟩
  have hlt : (J \ I).card < J.card := Finset.card_lt_card (Finset.sdiff_ssubset hIJ hI)
  have hsum : ∑ i ∈ J \ I, a i = ∑ i ∈ s, a i := by
    rw [← hJ.2, ← Finset.sum_sdiff hIJ, h0, add_zero]
  exact hlt.not_ge (hmin _ (by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.sdiff_subset.trans hJ.1, hsum⟩))

omit [Fintype ι] in

 
set_option maxHeartbeats 800000 in
theorem exists_subset_nonempty_sum_eq_zero_forall_ne_zero (a : ι → K) {s : Finset ι}
    (hs : s.Nonempty) (h0 : ∑ i ∈ s, a i = 0) :
    ∃ J ⊆ s, J.Nonempty ∧ ∑ i ∈ J, a i = 0 ∧
      ∀ I ⊆ J, I.Nonempty → I ≠ J → ∑ i ∈ I, a i ≠ 0 := by
  classical
  obtain ⟨J, hJ, hmin⟩ :=
    (s.powerset.filter fun J ↦ J.Nonempty ∧ ∑ i ∈ J, a i = 0).exists_min_image
      Finset.card ⟨s, by simp [hs, h0]⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hJ
  refine ⟨J, hJ.1, hJ.2.1, hJ.2.2, fun I hIJ hI hne hI0 ↦ ?_⟩
  have hlt : I.card < J.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hIJ, hne⟩)
  exact hlt.not_ge (hmin _ (by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hIJ.trans hJ.1, hI, hI0⟩))

omit [Fintype ι] in

 
set_option maxHeartbeats 800000 in
theorem exists_subset_sum_eq_one_forall_ne_zero {b z : ι → K} {J : Finset ι}
    (h : ∑ i ∈ J, b i * z i = 1) :
    ∃ J' ⊆ J, ∑ i ∈ J', b i * z i = 1 ∧
      ∀ I ⊆ J', I.Nonempty → ∑ i ∈ I, b i * z i ≠ 0 := by
  obtain ⟨J', hJ', hsum, hne⟩ := exists_subset_sum_eq_forall_ne_zero (fun i ↦ b i * z i) J
  exact ⟨J', hJ', hsum.trans h, hne⟩


 
set_option maxHeartbeats 800000 in
theorem exists_sum_mul_eq_one_of_ne_top {W : Submodule K (ι → K)} (hW : W ≠ ⊤) :
    ∃ b : ι → K, ∃ j, b j = 0 ∧ ∀ y ∈ W, ∑ i, y i = 1 → ∑ i, b i * y i = 1 := by
  classical
  obtain ⟨f, hf0, hWf⟩ := W.exists_le_ker_of_lt_top hW.lt_top
  set c : ι → K := fun i ↦ f fun j ↦ if i = j then 1 else 0 with hc
  have hfc : ∀ y, f y = ∑ i, c i * y i := fun y ↦ by
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm]
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra! h
    exact hf0 (LinearMap.ext fun y ↦ by simp [hfc, h])
  refine ⟨fun i ↦ 1 - c i / c j, j, by simp [div_self hj], fun y hy hsum ↦ ?_⟩
  have hfy : f y = 0 := LinearMap.mem_ker.mp (hWf hy)
  calc ∑ i, (1 - c i / c j) * y i = ∑ i, y i - (∑ i, c i * y i) / c j := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 1 := by rw [← hfc, hfy, hsum, zero_div, sub_zero]


 
set_option maxHeartbeats 800000 in
theorem exists_ne_zero_forall_sum_mul_eq_zero_of_ne_top {W : Submodule K (ι → K)} (hW : W ≠ ⊤) :
    ∃ b : ι → K, b ≠ 0 ∧ ∀ y ∈ W, ∑ i, b i * y i = 0 := by
  classical
  obtain ⟨f, hf0, hWf⟩ := W.exists_le_ker_of_lt_top hW.lt_top
  set c : ι → K := fun i ↦ f fun j ↦ if i = j then 1 else 0 with hc
  have hfc : ∀ y, f y = ∑ i, c i * y i := fun y ↦ by
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm]
  refine ⟨c, fun h ↦ hf0 (LinearMap.ext fun y ↦ by simp [hfc, h]), fun y hy ↦ ?_⟩
  rw [← hfc]
  exact LinearMap.mem_ker.mp (hWf hy)

variable [NumberField K]


 
def unitSolutions (S : Finset (HeightOneSpectrum (𝓞 K))) (a : ι → K) : Set (ι → Kˣ) :=
  {x | (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) ∧ ∑ i, a i * x i = 1 ∧
    ∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0}

 
set_option maxHeartbeats 800000 in
theorem mem_unitSolutions {S : Finset (HeightOneSpectrum (𝓞 K))} {a : ι → K} {x : ι → Kˣ} :
    x ∈ unitSolutions S a ↔ (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) ∧
      ∑ i, a i * x i = 1 ∧ ∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0 :=
  Iff.rfl

open scoped Classical in


 
set_option maxHeartbeats 800000 in
theorem generalProd_sumEquationForms_eq (S : Finset (HeightOneSpectrum (𝓞 K))) {x : ι → Kˣ}
    (hx : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) (hsum : ∑ i, (x i : K) = 1) :
    generalProd univ (S.image FinitePlace.mk) (fun v ↦ v) (fun _ ↦ univ)
        (fun _ ↦ sumEquationForms) (fun i ↦ (x i : K)) =
      (mulHeight (fun i ↦ (x i : K)) ^ (Fintype.card ι + 1))⁻¹ := by
  have hsum' := hsum
  set z : ι → K := fun i ↦ (x i : K) with hz
  set n := Fintype.card ι with hn
  have hloc : ∀ (v : AbsoluteValue K ℝ) (d : ℝ),
      (∏ k ∈ (univ : Finset (Option ι)),
          v (sumEquationForms k fun j ↦ algebraMap K K (z j)) / d)
        = (∏ i, v (x i : K)) * (d ^ (n + 1))⁻¹ := by
    intro v d
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Fintype.prod_option,
      sumEquationForms_none, sumEquationForms_some, hz, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_option]
    rw [hsum', map_one]
    ring
  have himg : ∀ f : FinitePlace K → ℝ,
      ∏ v ∈ S.image FinitePlace.mk, f v = ∏ v ∈ S, f (FinitePlace.mk v) :=
    fun f ↦ Finset.prod_image fun a _ b _ h ↦ FinitePlace.mk_injective h
  have hprim : (S : Set (HeightOneSpectrum (𝓞 K))).IsPrimitive z :=
    (Set.isPrimitive_iff _ z).mpr ⟨fun i ↦ Set.mem_integer_of_mem_unit (hx i), fun _ ↦ 1,
      fun _ ↦ one_mem _, by simpa [hz] using hsum⟩
  have hH := mulHeight_eq_prod_of_isPrimitive S hprim
  have hnum : (∏ v : InfinitePlace K, (∏ i, v.1 (x i : K)) ^ v.mult) *
      ∏ v ∈ S, ∏ i, (FinitePlace.mk v).1 (x i : K) = 1 := by
    simp_rw [← Finset.prod_pow]
    rw [Finset.prod_comm, Finset.prod_comm (s := S), ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ prod_apply_eq_one_of_mem_unit S (hx i)
  rw [generalProd, himg]
  simp only [hloc]
  have e1 : ∏ v : InfinitePlace K, ((⨆ j, v (z j)) ^ (n + 1))⁻¹ ^ v.mult =
      ((∏ v : InfinitePlace K, (⨆ j, v (z j)) ^ v.mult) ^ (n + 1))⁻¹ := by
    rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [inv_pow, pow_right_comm]
  have e2 : ∏ v ∈ S, ((⨆ j, FinitePlace.mk v (z j)) ^ (n + 1))⁻¹ =
      ((∏ v ∈ S, ⨆ j, FinitePlace.mk v (z j)) ^ (n + 1))⁻¹ := by
    rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
  simp only [mul_pow, Finset.prod_mul_distrib]
  rw [e1, e2, hH]
  set P := ∏ v : InfinitePlace K, (⨆ j, v (z j)) ^ v.mult
  set Q := ∏ v ∈ S, ⨆ j, FinitePlace.mk v (z j)
  linear_combination ((P * Q) ^ (n + 1))⁻¹ * hnum

open scoped Classical in

 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_of_sum_eq_one [Nontrivial ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → Kˣ, (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) →
        ∑ i, (x i : K) = 1 → ∃ W ∈ T, (fun i ↦ (x i : K)) ∈ W := by
  obtain ⟨T, hT, hmem⟩ := exists_finset_submodule_of_generalProd_le (F := K) (ι := ι)
    (κ := Option ι) univ (S.image FinitePlace.mk) (fun v ↦ v)
    (fun _ _ ↦ ⟨AbsoluteValue.ext fun _ ↦ rfl⟩) (fun _ _ ↦ ⟨AbsoluteValue.ext fun _ ↦ rfl⟩)
    (fun _ ↦ univ) (fun _ ↦ sumEquationForms)
    (fun _ _ ↦ isGeneralPosition_sumEquationForms)
    (fun _ _ ↦ isGeneralPosition_sumEquationForms) one_pos
  refine ⟨T, hT, fun x hx hsum ↦ hmem _ ?_ ?_⟩
  · obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact fun h ↦ Units.ne_zero (x i) (congrFun h i)
  · have hH0 : (0 : ℝ) < mulHeight (fun i ↦ (x i : K)) :=
      lt_of_lt_of_le zero_lt_one (one_le_mulHeight _)
    rw [generalProd_sumEquationForms_eq S hx hsum,
      show -(Fintype.card ι : ℝ) - 1 = -((Fintype.card ι + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hH0.le, Real.rpow_natCast]

omit [Fintype ι] in



 
set_option maxHeartbeats 800000 in
theorem exists_finite_forall_exists_apply_eq (S : Finset (HeightOneSpectrum (𝓞 K))) (b : ι → K)
    (J : Finset ι) (h : ∀ J' ⊆ J, (unitSolutions S fun i : J' ↦ b i).Finite) :
    ∃ G : Set (ι × Kˣ), G.Finite ∧ ∀ y : ι → Kˣ,
      (∀ i, y i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) →
      ∑ i ∈ J, b i * y i = 1 → ∃ p ∈ G, p.1 ∈ J ∧ y p.1 = p.2 := by
  classical
  refine ⟨⋃ J' ∈ J.powerset, (fun q : (J' → Kˣ) × J' ↦ ((q.2 : ι), q.1 q.2)) ''
    (unitSolutions S (fun i : J' ↦ b i) ×ˢ Set.univ), ?_, fun y hy hsum ↦ ?_⟩
  · exact J.powerset.finite_toSet.biUnion fun J' hJ' ↦
      ((h J' (Finset.mem_powerset.mp hJ')).prod Set.finite_univ).image _
  obtain ⟨J', hJ'J, hJ'1, hJ'0⟩ := exists_subset_sum_eq_one_forall_ne_zero hsum
  obtain ⟨k, hk⟩ : J'.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
    simp [h] at hJ'1
  have hsol : (fun i : J' ↦ y i) ∈ unitSolutions S (fun i : J' ↦ b i) := by
    refine mem_unitSolutions.mpr ⟨fun i ↦ hy i, ?_, fun I hI ↦ ?_⟩
    · rw [Finset.sum_coe_sort J' (fun i ↦ b i * y i)]
      exact hJ'1
    · have := hJ'0 (I.map (Function.Embedding.subtype _)) (fun i hi ↦ by
        obtain ⟨⟨j, hj⟩, -, rfl⟩ := Finset.mem_map.mp hi
        exact hj) (hI.map)
      rwa [Finset.sum_map] at this
  exact ⟨(k, y k), Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_powerset.mpr hJ'J))
    ⟨((fun i : J' ↦ y i), ⟨k, hk⟩), ⟨hsol, Set.mem_univ _⟩, rfl⟩, hJ'J hk, rfl⟩


 
set_option maxHeartbeats 800000 in
theorem finite_unitSolutions_of_forall_one
    (h : ∀ S, (unitSolutions S fun _ : ι ↦ (1 : K)).Finite)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (a : ι → K) (ha : ∀ i, a i ≠ 0) :
    (unitSolutions S a).Finite := by
  classical
  choose T hT using fun i ↦ exists_finset_mem_unit (Units.mk0 (a i) (ha i))
  set S' := S ∪ univ.biUnion T
  refine Set.Finite.of_finite_image (f := fun x i ↦ Units.mk0 (a i) (ha i) * x i)
    ((h S').subset ?_) fun x _ y _ hxy ↦ funext fun i ↦ mul_left_cancel (congrFun hxy i)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hxu, hsum, hnv⟩ := mem_unitSolutions.mp hx
  refine mem_unitSolutions.mpr ⟨fun i ↦ Subgroup.mul_mem _ (mem_unit_of_subset
    (Finset.coe_subset.mpr ((Finset.subset_biUnion_of_mem T (mem_univ i)).trans
      Finset.subset_union_right)) (hT i))
    (mem_unit_of_subset (Finset.coe_subset.mpr Finset.subset_union_left) (hxu i)),
    by simpa using hsum, fun I hI ↦ by simpa using hnv I hI⟩



 
set_option maxHeartbeats 800000 in
theorem finite_setOf_apply_eq [Nontrivial ι]
    (IH : ∀ (κ : Type u) [Fintype κ], Fintype.card κ < Fintype.card ι →
      ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (a : κ → K), (∀ i, a i ≠ 0) →
        (unitSolutions S a).Finite)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (k : ι) (u : Kˣ) :
    {y ∈ unitSolutions S fun _ ↦ (1 : K) | y k = u}.Finite := by
  classical
  by_cases hu : (u : K) = 1
  · refine Set.Finite.subset Set.finite_empty fun y ⟨hy, hyk⟩ ↦ ?_
    obtain ⟨-, hsum, hnv⟩ := mem_unitSolutions.mp hy
    obtain ⟨i, hi⟩ := exists_ne k
    refine hnv (univ.erase k) ⟨i, Finset.mem_erase.mpr ⟨hi, mem_univ i⟩⟩ ?_
    rw [← Finset.add_sum_erase _ _ (mem_univ k), hyk, hu, one_mul] at hsum
    linear_combination hsum
  have hu' : (1 : K) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hfin := IH {i // i ≠ k} (Fintype.card_subtype_lt (p := (· ≠ k)) (not_not.mpr rfl)) S
    (fun _ ↦ (1 - (u : K))⁻¹) fun _ ↦ inv_ne_zero hu'
  refine Set.Finite.of_finite_image (f := fun (y : ι → Kˣ) (i : {i // i ≠ k}) ↦ y i)
    (hfin.subset ?_) ?_
  · rintro _ ⟨y, ⟨hy, hyk⟩, rfl⟩
    obtain ⟨hyu, hsum, hnv⟩ := mem_unitSolutions.mp hy
    have hs : ∑ i : {i // i ≠ k}, (y i : K) = 1 - u := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ k, hyk] at hsum
      simp only [one_mul] at hsum
      linear_combination hsum
    refine mem_unitSolutions.mpr ⟨fun i ↦ hyu i, ?_, fun I hI ↦ ?_⟩
    · rw [← Finset.mul_sum, hs, inv_mul_cancel₀ hu']
    · rw [← Finset.mul_sum]
      refine mul_ne_zero (inv_ne_zero hu') ?_
      have := hnv (I.map (Function.Embedding.subtype _)) hI.map
      simpa [Finset.sum_map] using this
  · rintro y ⟨-, hyk⟩ y' ⟨-, hy'k⟩ h
    funext i
    by_cases hi : i = k
    · rw [hi, hyk, hy'k]
    · exact congrFun h ⟨i, hi⟩


 
set_option maxHeartbeats 800000 in
theorem finite_unitSolutions_one_of_forall_lt [Nontrivial ι]
    (IH : ∀ (κ : Type u) [Fintype κ], Fintype.card κ < Fintype.card ι →
      ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (a : κ → K), (∀ i, a i ≠ 0) →
        (unitSolutions S a).Finite)
    (S : Finset (HeightOneSpectrum (𝓞 K))) : (unitSolutions S fun _ : ι ↦ (1 : K)).Finite := by
  classical
  obtain ⟨T, hT, hmem⟩ := exists_finset_submodule_of_sum_eq_one (ι := ι) S
  have hex : ∀ W : Submodule K (ι → K), ∃ b : ι → K, ∃ j, W ≠ ⊤ →
      b j = 0 ∧ ∀ y ∈ W, ∑ i, y i = 1 → ∑ i, b i * y i = 1 := fun W ↦ by
    by_cases hW : W = ⊤
    · exact ⟨0, Classical.arbitrary ι, fun h ↦ absurd hW h⟩
    · obtain ⟨b, j, h⟩ := exists_sum_mul_eq_one_of_ne_top hW
      exact ⟨b, j, fun _ ↦ h⟩
  choose b j hb using hex
  have hG : ∀ W ∈ T, ∃ G : Set (ι × Kˣ), G.Finite ∧ ∀ y : ι → Kˣ,
      (∀ i, y i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) →
      ∑ i ∈ univ.filter (b W · ≠ 0), b W i * y i = 1 →
        ∃ p ∈ G, p.1 ∈ univ.filter (b W · ≠ 0) ∧ y p.1 = p.2 := fun W hW ↦
    exists_finite_forall_exists_apply_eq S (b W) _ fun J' hJ' ↦
      IH J' (Fintype.card_subtype_lt (p := (· ∈ J')) (x := j W) fun h ↦
        (Finset.mem_filter.mp (hJ' h)).2 (hb W (hT W hW)).1) S _
        fun i ↦ (Finset.mem_filter.mp (hJ' i.2)).2
  choose! G hGfin hGmem using hG
  refine ((T.finite_toSet.biUnion fun W hW ↦ hGfin W hW).biUnion fun p _ ↦
    finite_setOf_apply_eq IH S p.1 p.2).subset fun y hy ↦ ?_
  obtain ⟨hyu, hsum, -⟩ := mem_unitSolutions.mp hy
  have hsum' : ∑ i, (y i : K) = 1 := by simpa using hsum
  obtain ⟨W, hWT, hyW⟩ := hmem y hyu hsum'
  have hbW := (hb W (hT W hWT)).2 _ hyW hsum'
  obtain ⟨p, hpG, -, hp⟩ := hGmem W hWT y hyu (by
    rw [Finset.sum_filter_of_ne fun i _ h ↦ left_ne_zero_of_mul h]
    exact hbW)
  exact Set.mem_biUnion (Set.mem_biUnion hWT hpG) ⟨hy, hp⟩

 
set_option maxHeartbeats 800000 in
theorem finite_unitSolutions_of_forall_lt
    (IH : ∀ (κ : Type u) [Fintype κ], Fintype.card κ < Fintype.card ι →
      ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (a : κ → K), (∀ i, a i ≠ 0) →
        (unitSolutions S a).Finite)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (a : ι → K) (ha : ∀ i, a i ≠ 0) :
    (unitSolutions S a).Finite := by
  rcases subsingleton_or_nontrivial ι with hι | hι
  · refine Set.Subsingleton.finite fun x hx y hy ↦ funext fun i ↦ Units.ext ?_
    obtain ⟨-, hx1, -⟩ := mem_unitSolutions.mp hx
    obtain ⟨-, hy1, -⟩ := mem_unitSolutions.mp hy
    rw [Fintype.sum_subsingleton _ i] at hx1 hy1
    exact mul_left_cancel₀ (ha i) (hx1.trans hy1.symm)
  · exact finite_unitSolutions_of_forall_one
      (fun S ↦ finite_unitSolutions_one_of_forall_lt IH S) S a ha


 
set_option maxHeartbeats 800000 in
theorem finite_unitSolutions (S : Finset (HeightOneSpectrum (𝓞 K))) (a : ι → K)
    (ha : ∀ i, a i ≠ 0) : (unitSolutions S a).Finite := by
  suffices H : ∀ (n : ℕ) (κ : Type u) [Fintype κ], Fintype.card κ = n →
      ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (a : κ → K), (∀ i, a i ≠ 0) →
        (unitSolutions S a).Finite from H _ ι rfl S a ha
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro κ _ hκ S a ha
    exact finite_unitSolutions_of_forall_lt (fun κ' _ h S a ha ↦ ih _ (hκ ▸ h) κ' rfl S a ha)
      S a ha



 
set_option maxHeartbeats 800000 in
theorem finite_setOf_sum_unit_eq_one (S : Finset (HeightOneSpectrum (𝓞 K))) (a : ι → Kˣ) :
    {x : ι → Kˣ | (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) ∧
      ∑ i, (a i : K) * x i = 1 ∧
      ∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, (a i : K) * x i ≠ 0}.Finite :=
  finite_unitSolutions S (fun i ↦ (a i : K)) fun i ↦ (a i).ne_zero

 
set_option maxHeartbeats 800000 in
theorem exists_finset_le_unit {Γ : Subgroup Kˣ} (hΓ : Γ.FG) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), Γ ≤ (S : Set (HeightOneSpectrum (𝓞 K))).unit K := by
  classical
  obtain ⟨s, rfl, hs⟩ := (Subgroup.fg_iff Γ).mp hΓ
  choose T hT using exists_finset_mem_unit (K := K)
  exact ⟨hs.toFinset.biUnion T, (Subgroup.closure_le _).mpr fun g hg ↦ mem_unit_of_subset
    (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem T (hs.mem_toFinset.mpr hg))) (hT g)⟩



 
set_option maxHeartbeats 800000 in
theorem finite_setOf_sum_mem_eq_one (Γ : Subgroup Kˣ) (hΓ : Γ.FG) (a : ι → Kˣ) :
    {x : ι → Kˣ | (∀ i, x i ∈ Γ) ∧ ∑ i, (a i : K) * x i = 1 ∧
      ∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, (a i : K) * x i ≠ 0}.Finite := by
  obtain ⟨S, hS⟩ := exists_finset_le_unit hΓ
  exact (finite_setOf_sum_unit_eq_one S a).subset fun x ⟨hx, h1, h2⟩ ↦
    ⟨fun i ↦ hS (hx i), h1, h2⟩


 
set_option maxHeartbeats 800000 in
theorem exists_finite_forall_exists_mul_mem (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ι → Kˣ) :
    ∃ Φ : Set K, Φ.Finite ∧ ∀ x : ι → Kˣ,
      (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) →
      ∑ i, (a i : K) * x i = 1 → ∃ i, (a i : K) * x i ∈ Φ := by
  obtain ⟨G, hG, hmem⟩ := exists_finite_forall_exists_apply_eq S (fun i ↦ (a i : K)) univ
    fun J' _ ↦ finite_unitSolutions S _ fun i ↦ (a i).ne_zero
  refine ⟨(fun p : ι × Kˣ ↦ (a p.1 : K) * p.2) '' G, hG.image _, fun x hx hsum ↦ ?_⟩
  obtain ⟨p, hpG, -, hp⟩ := hmem x hx hsum
  exact ⟨p.1, p, hpG, by rw [hp]⟩

end NumberField

 

open NumberField

open scoped Classical in
 
private noncomputable def bp264_S23 : Finset (HeightOneSpectrum (𝓞 ℚ)) :=
  {(Rat.finitePlace ⟨2, Nat.prime_two⟩).maximalIdeal,
    (Rat.finitePlace ⟨3, Nat.prime_three⟩).maximalIdeal}

 
private theorem bp264_mk0_mem_S23_unit {n : ℕ} (hn : n ∣ 72) (σ : ℚ)
    (hσ : σ = 1 ∨ σ = -1) (hσn : σ * n ≠ 0) :
    Units.mk0 (σ * n) hσn ∈ (bp264_S23 : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ := by
  refine (Set.mk0_mem_unit_iff_finitePlace _ hσn).mpr fun v hv ↦ ?_
  obtain ⟨p, hp, hvp⟩ := Rat.exists_prime_padic_eq (FinitePlace.mk v)
  have hmem : ∀ q : Nat.Primes, (q : ℕ) = p →
      v = (Rat.finitePlace q).maximalIdeal := fun q hq ↦ by
    subst hq
    rw [← FinitePlace.maximalIdeal_mk v]
    congr 1
    exact Subtype.ext (by rw [hvp, Rat.finitePlace_val])
  have hp2 : p ≠ 2 := fun h ↦ hv (by rw [hmem ⟨2, Nat.prime_two⟩ h.symm]; simp [bp264_S23])
  have hp3 : p ≠ 3 := fun h ↦ hv (by rw [hmem ⟨3, Nat.prime_three⟩ h.symm]; simp [bp264_S23])
  have hndvd : ¬ p ∣ n := fun hpn ↦ by
    have h72 : p ∣ 2 ^ 3 * 3 ^ 2 := hpn.trans hn
    rcases (Nat.Prime.dvd_mul hp.out).mp h72 with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
        (hp.out.dvd_of_dvd_pow h))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp
        (hp.out.dvd_of_dvd_pow h))
  have hnorm : padicNorm p (σ * n) = 1 := by
    rcases hσ with rfl | rfl
    · rw [one_mul]; exact (padicNorm.nat_eq_one_iff n).mpr hndvd
    · rw [neg_one_mul, padicNorm.neg]; exact (padicNorm.nat_eq_one_iff n).mpr hndvd
  change (FinitePlace.mk v).1 (σ * n) = 1
  rw [hvp]
  change ((padicNorm p (σ * n) : ℚ) : ℝ) = 1
  exact_mod_cast hnorm

 
private noncomputable def bp264_u23 (n : ℕ) (hn : n ∣ 72) : ℚˣ :=
  Units.mk0 (1 * n) (by
    have : n ≠ 0 := fun h ↦ by simp [h] at hn
    positivity)

private theorem bp264_u23_mem {n : ℕ} (hn : n ∣ 72) :
    bp264_u23 n hn ∈ (bp264_S23 : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ :=
  bp264_mk0_mem_S23_unit hn 1 (Or.inl rfl) _


 
example : (fun i ↦ ![(bp264_u23 2 (by norm_num))⁻¹, (bp264_u23 3 (by norm_num))⁻¹, (bp264_u23 6 (by norm_num))⁻¹] i)
    ∈ {x : Fin 3 → ℚˣ | (∀ i, x i ∈ (bp264_S23 : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) ∧
      ∑ i, ((1 : Fin 3 → ℚˣ) i : ℚ) * x i = 1 ∧
      ∀ I : Finset (Fin 3), I.Nonempty → ∑ i ∈ I, ((1 : Fin 3 → ℚˣ) i : ℚ) * x i ≠ 0} := by
  have hval : ∀ i, (0 : ℚ) < ((1 : Fin 3 → ℚˣ) i : ℚ) *
      (![(bp264_u23 2 (by norm_num))⁻¹, (bp264_u23 3 (by norm_num))⁻¹, (bp264_u23 6 (by norm_num))⁻¹] i : ℚˣ) := by
    intro i
    fin_cases i <;> simp [bp264_u23]
  refine ⟨fun i ↦ ?_, ?_, fun I hI ↦ (Finset.sum_pos (fun i _ ↦ hval i) hI).ne'⟩
  · fin_cases i
    · exact Subgroup.inv_mem _ (bp264_u23_mem _)
    · exact Subgroup.inv_mem _ (bp264_u23_mem _)
    · exact Subgroup.inv_mem _ (bp264_u23_mem _)
  · simp [Fin.sum_univ_three, bp264_u23]
    norm_num


 
example : {x : Fin 3 → ℚˣ | (∀ i, x i ∈ (bp264_S23 : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) ∧
    ∑ i, ((1 : Fin 3 → ℚˣ) i : ℚ) * x i = 1 ∧
    ∀ I : Finset (Fin 3), I.Nonempty → ∑ i ∈ I, ((1 : Fin 3 → ℚˣ) i : ℚ) * x i ≠ 0}.Finite :=
  NumberField.finite_setOf_sum_unit_eq_one bp264_S23 1


 
example : {x : Fin 3 → ℚˣ | (∀ i, x i ∈ (bp264_S23 : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) ∧
    ∑ i, (x i : ℚ) = 1}.Infinite := by
  have hm : (-1 : ℚ) * (1 : ℕ) ≠ 0 := by norm_num
  set m := Units.mk0 _ hm
  have hmS : m ∈ (bp264_S23 : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ :=
    bp264_mk0_mem_S23_unit (one_dvd 72) (-1) (Or.inr rfl) hm
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ ![bp264_u23 2 (by norm_num) ^ k, m * bp264_u23 2 (by norm_num) ^ k, 1])
    (fun k l h ↦ ?_) fun k ↦ ⟨fun i ↦ ?_, ?_⟩
  · have := congrArg (fun x : Fin 3 → ℚˣ ↦ (x 0 : ℚ)) h
    simp only [Matrix.cons_val_zero, Units.val_pow_eq_pow_val, bp264_u23, Units.val_mk0] at this
    exact Nat.pow_right_injective le_rfl (by exact_mod_cast this)
  · fin_cases i
    · exact Subgroup.pow_mem _ (bp264_u23_mem _) k
    · exact Subgroup.mul_mem _ hmS (Subgroup.pow_mem _ (bp264_u23_mem _) k)
    · exact Subgroup.one_mem _
  · simp [Fin.sum_univ_three, m, bp264_u23]

 
example : {x : Fin 3 → ℚˣ | (∀ i, x i ∈ Subgroup.closure
      ({bp264_u23 2 (by norm_num), bp264_u23 3 (by norm_num)} : Set ℚˣ)) ∧
    ∑ i, ((1 : Fin 3 → ℚˣ) i : ℚ) * x i = 1 ∧
    ∀ I : Finset (Fin 3), I.Nonempty → ∑ i ∈ I, ((1 : Fin 3 → ℚˣ) i : ℚ) * x i ≠ 0}.Finite :=
  NumberField.finite_setOf_sum_mem_eq_one _ ((Subgroup.fg_iff _).mpr
    ⟨_, rfl, Set.toFinite _⟩) 1
end
end BaysSec_264
