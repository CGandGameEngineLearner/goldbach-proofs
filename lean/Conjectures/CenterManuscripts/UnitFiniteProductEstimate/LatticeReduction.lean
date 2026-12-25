import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.SuccMinima
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Integral.Average
import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LinearSchedules

-- Packing

/-
SPDX-License-Identifier: Apache-2.0
The integration argument is adapted from Matveev/BlichfeldtProof.lean
in lean-matveev-theorem v0.2.0 by Javier Cobos del Álamo and contributors.
https://github.com/jcobosmeta/lean-matveev-theorem
Only the upper bound for a packing is needed here.
-/



namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open MeasureTheory Module Submodule ZSpan Matveev.SuccMinima
open scoped Pointwise
variable {ν : ℕ}

lemma packing_le (b : Basis (Fin ν) ℝ (Fin ν → ℝ)) {S : Set (Fin ν → ℝ)}
    (hS : MeasurableSet S) (hp : Packing (span ℤ (Set.range b)).toAddSubgroup S) :
    volume S ≤ ENNReal.ofReal |(Matrix.of b).det| := by
  classical
  let L := span ℤ (Set.range b)
  let F := fundamentalDomain b
  have hF := ZSpan.isAddFundamentalDomain b (volume : Measure (Fin ν → ℝ))
  have : MeasurableVAdd L (Fin ν → ℝ) := (inferInstance : MeasurableVAdd L.toAddSubgroup (Fin ν → ℝ))
  have : VAddInvariantMeasure L (Fin ν → ℝ) volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup (Fin ν → ℝ) volume)
  let c : (Fin ν → ℝ) → ENNReal := fun x ↦ ∑' g : L, S.indicator 1 ((-g) +ᵥ x)
  have hmeas : ∀ g : L, Measurable fun x : Fin ν → ℝ ↦ S.indicator
      (1 : (Fin ν → ℝ) → ENNReal) ((-g) +ᵥ x) :=
    fun g ↦ (measurable_one.indicator hS).comp (measurable_const_add _)
  have hint : ∫⁻ x in F, c x = volume S := by
    rw [← lintegral_indicator_one hS, hF.lintegral_eq_tsum', lintegral_tsum
      fun g ↦ (hmeas g).aemeasurable]
  have hle (x : Fin ν → ℝ) : c x ≤ 1 := by
    by_cases he : ∃ g : L, (-g) +ᵥ x ∈ S
    · obtain ⟨g,hg⟩ := he
      unfold c
      rw [tsum_eq_single g, Set.indicator_of_mem hg]
      · exact le_rfl
      intro g' hn
      apply Set.indicator_of_notMem
      intro hg'
      have he := hp _ hg' _ hg (by
        change -(g' : Fin ν → ℝ) + x - (-(g : Fin ν → ℝ) + x) ∈ L
        rw [add_sub_add_right_eq_sub]
        exact L.sub_mem (L.neg_mem g'.property) (L.neg_mem g.property))
      exact hn (Subtype.ext (neg_injective (add_right_cancel he)))
    · push Not at he
      simp [c,Set.indicator_of_notMem (he _)]
  rw [← hint,← volume_fundamentalDomain]
  simpa [F] using (lintegral_mono (μ := volume.restrict F) (f := c) (g := fun _ ↦ 1) hle)

theorem short_vectors (b : Basis (Fin ν) ℝ (Fin ν → ℝ)) :
    ∃ m : Fin ν → Fin ν → ℝ, LinearIndependent ℝ m ∧
      (∀ i, m i ∈ span ℤ (Set.range b)) ∧ ∏ i, ‖m i‖ ≤ |(Matrix.of b).det| := by
  let B := Set.univ.pi fun _ : Fin ν ↦ Set.Ioo (0:ℝ) 1
  let L := span ℤ (Set.range b)
  have hv : volume B = 1 := by
    unfold B
    rw [volume_pi_pi]
    simp
  have ho : IsOpen B := isOpen_set_pi Set.finite_univ (fun _ _ ↦ isOpen_Ioo)
  have hc : Convex ℝ B := convex_pi (fun _ _ ↦ convex_Ioo _ _)
  have hg (t : ℝ) (ht : 0 < t) : ∀ x ∈ t • B, ∀ y ∈ t • B, x-y ∈ L.toAddSubgroup → ‖x-y‖ < t := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _
    refine (pi_norm_lt_iff ht).mpr fun j ↦ ?_
    obtain ⟨h1,h2⟩ := hx j (Set.mem_univ _)
    obtain ⟨h3,h4⟩ := hy j (Set.mem_univ _)
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_lt]
    constructor <;> nlinarith
  have hf (R : ℝ) : {γ | γ ∈ L.toAddSubgroup ∧ ‖γ‖ ≤ R}.Finite := by
    refine (ZSpan.setFinite_inter b (s := Metric.closedBall (0 : Fin ν → ℝ) R) Metric.isBounded_closedBall).subset ?_
    exact fun x hx ↦ ⟨by simpa using hx.2,hx.1⟩
  have hr : finrank ℝ (span ℝ (L.toAddSubgroup : Set (Fin ν → ℝ))) = ν := by
    change finrank ℝ (span ℝ (L : Set (Fin ν → ℝ))) = ν
    unfold L
    rw [ZSpan.span_top b]
    simp
  obtain ⟨m,hm,hl,t,ht⟩ := exists_minima volume ho hc L.toAddSubgroup (‖·‖) hg
    (fun _ _ h ↦ norm_pos_iff.mpr h) hf hr
  obtain ⟨S,hs,_,hp,he⟩ := ht t le_rfl
  have h := he.trans (packing_le b hs hp)
  simp [hv] at h
  exact ⟨m,hm,hl,h⟩
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- WeightedProjection

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open Finset
noncomputable section
variable {ι : Type} {ν : ℕ} {l : Fin ν → ι → ℤ} {H : ι → ℝ} {f : Fin ν → ι}

def proj (H : ι → ℝ) (f : Fin ν → ι) (x : ι → ℤ) : Fin ν → ℝ :=
  fun j ↦ (x (f j) : ℝ) * H (f j)

def mat (l : Fin ν → ι → ℤ) (H : ι → ℝ) (f : Fin ν → ι) : Matrix (Fin ν) (Fin ν) ℝ :=
  Matrix.of fun i ↦ proj H f (l i)

lemma det_mat (l : Fin ν → ι → ℤ) (H : ι → ℝ) (f : Fin ν → ι) :
    (mat l H f).det = ((Matrix.of fun i k ↦ l i (f k)).det : ℝ) * ∏ k, H (f k) := by
  rw [Int.cast_det, ← Matrix.det_transpose, mul_comm, ← Matrix.det_transpose
    ((Matrix.of _).map _), ← Matrix.det_mul_column]
  congr 1
  ext i k
  exact mul_comm _ _

structure Maximal (l : Fin ν → ι → ℤ) (H : ι → ℝ) (f : Fin ν → ι) : Prop where
  pos : 0 < |(mat l H f).det|
  major : ∀ g : Fin ν → ι, |(mat l H g).det| ≤ |(mat l H f).det|

theorem exists_maximal [Fintype ι] (hl : LinearIndependent ℤ l) (hH : ∀ i, 0 < H i) :
    ∃ f : Fin ν ↪ ι, Maximal l H f := by
  classical
  obtain ⟨g,hg⟩ := Matveev.Zero.exists_minor l hl
  obtain ⟨f,_,hf⟩ := exists_max_image univ (fun j ↦ |(mat l H j).det|)
    ⟨⇑g,mem_univ _⟩
  have hp : 0 < |(mat l H f).det| := by
    refine lt_of_lt_of_le ?_ (hf g (mem_univ _))
    rw [det_mat,abs_pos]
    exact mul_ne_zero (by exact_mod_cast hg) (prod_pos (fun i _ ↦ hH _)).ne'
  refine ⟨⟨f,?_⟩,hp,fun j ↦ hf j (mem_univ _)⟩
  intro i j he
  by_contra hn
  exact (abs_pos.mp hp) (Matrix.det_zero_of_column_eq hn fun k ↦ by simp [mat,proj,he])

lemma Maximal.cramer (h : Maximal l H f) (j : ι) (k : Fin ν) :
    |(mat l H f).cramer (fun i ↦ (l i j:ℝ)*H j) k| ≤ |(mat l H f).det| := by
  rw [Matrix.cramer_apply]
  have he : (mat l H f).updateCol k (fun i ↦ (l i j:ℝ)*H j) =
      mat l H (Function.update f k j) := by
    ext i a
    by_cases ha : a = k <;> simp [mat,proj,Matrix.updateCol_apply,ha]
  rw [he]
  exact h.major _

lemma proj_sum (H : ι → ℝ) (f : Fin ν → ι) (z : Fin ν → ℤ) (l : Fin ν → ι → ℤ) :
    proj H f (∑ i, z i • l i) = ∑ i, (z i:ℝ) • proj H f (l i) := by
  ext k
  simp [proj, Finset.sum_apply, sum_mul, mul_assoc]

theorem Maximal.control (h : Maximal l H f) {x : ι → ℤ}
    (hx : x ∈ Submodule.span ℤ (Set.range l)) (j : ι) :
    |(x j:ℝ)| * H j ≤ ν * ‖proj H f x‖ := by
  let b := mat l H f
  let c := fun i ↦ (l i j:ℝ)*H j
  have he : (x j:ℝ) * H j * b.det = ∑ k, proj H f x k * b.cramer c k := by
    obtain ⟨z,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
    rw [proj_sum]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [mul_assoc,← mul_sum]
    have hbc : ∑ k, proj H f (l i) k * b.cramer c k = b.det * c i :=
      congrFun (Matrix.mulVec_cramer b c) i
    rw [hbc]
    unfold c
    ring
  apply le_of_mul_le_mul_right _ h.pos
  change _ * |b.det| ≤ _ * |b.det|
  calc
    _ ≤ |(x j:ℝ) * H j * b.det| := by
      rw [abs_mul,abs_mul]
      gcongr
      exact le_abs_self _
    _ ≤ _ := by
      rw [he]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using
        (sum_le_sum (s := univ) fun k _ ↦ show |proj H f x k * b.cramer c k| ≤
            ‖proj H f x‖ * |b.det| by
          rw [abs_mul]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (proj H f x) k)
            (h.cramer j k) (abs_nonneg _) (norm_nonneg _))
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- ShortRows

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open Finset
noncomputable section
variable {ι : Type} {ν : ℕ} {l : Fin ν → ι → ℤ} {H : ι → ℝ} {f : Fin ν → ι}

theorem Maximal.short [NeZero ν] (h : Maximal l H f) :
    ∃ a : Fin ν → ι → ℤ, (∀ i, a i ∈ Submodule.span ℤ (Set.range l)) ∧
      LinearIndependent ℝ (fun i ↦ proj H f (a i)) ∧
      ∏ i, ‖proj H f (a i)‖ ≤ |(mat l H f).det| := by
  have hli : LinearIndependent ℝ (fun i ↦ proj H f (l i)) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (abs_pos.mp h.pos)
  have hc : Fintype.card (Fin ν) = Module.finrank ℝ (Fin ν → ℝ) := by simp
  obtain ⟨m,hm,hs,hp⟩ := short_vectors (basisOfLinearIndependentOfCardEqFinrank hli hc)
  rw [coe_basisOfLinearIndependentOfCardEqFinrank] at hs hp
  choose z hz using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hs i)
  let a := fun i ↦ ∑ j, z i j • l j
  have he : (fun i ↦ proj H f (a i)) = m := by
    ext i k
    unfold a
    rw [proj_sum,← hz i]
    simp
  refine ⟨a,fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨z i,rfl⟩,he.symm ▸ hm,?_⟩
  change (∏ i, ‖(fun i ↦ proj H f (a i)) i‖) ≤ _
  simpa only [← he,mat] using hp

variable {a : Fin ν → ι → ℤ}

theorem independent (ha : LinearIndependent ℝ (fun i ↦ proj H f (a i))) :
    LinearIndependent ℤ a := by
  refine Fintype.linearIndependent_iff.mpr fun z hz i ↦ ?_
  have he := proj_sum H f z a
  rw [hz] at he
  have hh := Fintype.linearIndependent_iff.mp ha (fun j ↦ (z j:ℝ))
    (he.symm.trans (by ext; simp [proj])) i
  exact_mod_cast hh

def square (a : Fin ν → ι → ℤ) (f : Fin ν → ι) : Matrix (Fin ν) (Fin ν) ℤ :=
  Matrix.of fun k i ↦ a i (f k)

theorem nonsingular (ha : LinearIndependent ℝ (fun i ↦ proj H f (a i))) :
    (square a f).det ≠ 0 := by
  intro he
  obtain ⟨z,hz,hz'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  apply hz
  have he' : ∑ i, (z i:ℝ) • proj H f (a i) = 0 := by
    rw [← proj_sum]
    ext k
    have h1 : ∑ i, a i (f k) * z i = 0 := congrFun hz' k
    simp [proj, Finset.sum_apply, mul_comm, h1]
  ext i
  exact_mod_cast Fintype.linearIndependent_iff.mp ha _ he' i

theorem Maximal.lift (h : Maximal l H f) (hH : ∀ j, 0 < H j)
    {t : ι → ℤ} (ht : t ∈ Submodule.span ℤ (Set.range l))
    (hs : ∀ i, a i ∈ Submodule.span ℤ (Set.range l)) :
    let N := square a f
    ∑ i, (N.cramer (t ∘ f) i) • a i = N.det • t := by
  intro N
  let z := N.cramer (t ∘ f)
  let x := (∑ i, z i • a i) - N.det • t
  have hx : x ∈ Submodule.span ℤ (Set.range l) :=
    Submodule.sub_mem _ (Submodule.sum_mem _ (fun i _ ↦ Submodule.smul_mem _ _ (hs i)))
      (Submodule.smul_mem _ _ ht)
  have he : proj H f x = 0 := by
    ext k
    have h1 : ∑ i, a i (f k) * z i = N.det * t (f k) :=
      congrFun (Matrix.mulVec_cramer N (t ∘ f)) k
    simp [proj,x,Finset.sum_apply,mul_comm (z _),h1]
  apply sub_eq_zero.mp
  change x = 0
  ext i
  have hh := h.control hx i
  rw [he,norm_zero,mul_zero] at hh
  by_contra hn
  exact (mul_pos (abs_pos.mpr (by exact_mod_cast hn : (x i:ℝ) ≠ 0)) (hH i)).not_ge hh
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- WeightedCramer

/-
SPDX-License-Identifier: Apache-2.0
The determinant argument is adapted from Matveev/Cramer.lean
in lean-matveev-theorem v0.2.0 by Javier Cobos del Álamo and contributors.
https://github.com/jcobosmeta/lean-matveev-theorem
Adapted the weighted Leibniz bound.
-/

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open Finset
/-- A weighted Leibniz bound: if `|N i j| u_i ≤ v_j`, then `|det N| ∏ u ≤ (card m)! ∏ v`. -/
lemma abs_det_mul_prod_le {m : Type*} [Fintype m] [DecidableEq m] (N : Matrix m m ℝ)
    (u v : m → ℝ) (hu : ∀ i, 0 ≤ u i) (h : ∀ i j, |N i j| * u i ≤ v j) :
    |N.det| * ∏ i, u i ≤ (Fintype.card m).factorial * ∏ j, v j := by
  have hσ : ∀ σ : Equiv.Perm m,
      |(Equiv.Perm.sign σ • ∏ i, N (σ i) i : ℝ)| * ∏ i, u i ≤ ∏ j, v j := by
    intro σ
    have hs : |(Equiv.Perm.sign σ • ∏ i, N (σ i) i : ℝ)| = |∏ i, N (σ i) i| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    rw [hs, ← Equiv.prod_comp σ u, abs_prod, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun i _ ↦ mul_nonneg (abs_nonneg _) (hu _)) fun i _ ↦ h (σ i) i
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm m, Equiv.Perm.sign σ • ∏ i, N (σ i) i| * ∏ i, u i
      ≤ (∑ σ : Equiv.Perm m, |(Equiv.Perm.sign σ • ∏ i, N (σ i) i : ℝ)|) * ∏ i, u i :=
        mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (prod_nonneg fun i _ ↦ hu i)
    _ = ∑ σ : Equiv.Perm m, |(Equiv.Perm.sign σ • ∏ i, N (σ i) i : ℝ)| * ∏ i, u i := sum_mul ..
    _ ≤ ∑ _σ : Equiv.Perm m, ∏ j, v j := sum_le_sum fun σ _ ↦ hσ σ
    _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

noncomputable section
variable {ι : Type} {ν : ℕ} {l a : Fin ν → ι → ℤ} {H : ι → ℝ} {f : Fin ν → ι}

lemma coeff_bound (hH : ∀ i, 0 < H i) {X : ℝ} {t : ι → ℤ} (ht : ∀ j, |(t j:ℝ)| * H j ≤ X)
    (hp : ∏ i, ‖proj H f (a i)‖ ≤ |(mat l H f).det|) (i : Fin ν) :
    |((square a f).cramer (t ∘ f) i:ℝ)| * ‖proj H f (a i)‖ ≤
      ν.factorial * X * |((square l f).det:ℝ)| := by
  classical
  let N := (square a f).updateCol i (t ∘ f)
  let v := fun k ↦ ‖proj H f (a k)‖
  let w := Function.update v i X
  have hw : ∀ j k, |(N j k:ℝ)| * H (f j) ≤ w k := by
    intro j k
    by_cases he : k = i
    · simpa [N,w,he] using ht (f j)
    simpa [N,w,he,v,square,proj,Real.norm_eq_abs,abs_mul,abs_of_pos (hH _)] using
      norm_le_pi_norm (proj H f (a k)) j
  have h := abs_det_mul_prod_le (N.map (fun z : ℤ ↦ (z:ℝ))) (H ∘ f) w
    (fun j ↦ (hH _).le) hw
  rw [← Int.cast_det,Fintype.card_fin] at h
  have he : (∏ k, w k) * v i = X * (∏ k, v k) := by
    rw [← mul_prod_erase univ w (mem_univ i),← mul_prod_erase univ v (mem_univ i)]
    have h' : ∏ k ∈ univ.erase i, w k = ∏ k ∈ univ.erase i, v k :=
      prod_congr rfl fun k hk ↦ Function.update_of_ne (mem_erase.mp hk).1 _ _
    rw [h',show w i = X from Function.update_self ..]
    ring
  have hp' : (∏ k, v k) ≤ |((square l f).det:ℝ)| * ∏ k, H (f k) := by
    rw [det_mat,abs_mul,abs_of_pos (prod_pos (fun _ _ ↦ hH _))] at hp
    unfold square
    rw [show (Matrix.of fun k i ↦ l i (f k)) = (Matrix.of fun i k ↦ l i (f k)).transpose from rfl,
      Matrix.det_transpose]
    exact hp
  rw [Matrix.cramer_apply]
  have hX := (mul_nonneg (abs_nonneg _) (hH _).le).trans (ht (f i))
  apply le_of_mul_le_mul_right _ (prod_pos (s := univ) (f := H ∘ f) fun _ _ ↦ hH _)
  change |(N.det:ℝ)| * v i * _ ≤ _
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ?_
  rw [mul_assoc,he,← mul_assoc, mul_assoc _ |((square l f).det:ℝ)|]
  exact mul_le_mul_of_nonneg_left hp' (by positivity)
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- ShortMonomials

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open Finset NumberField Height Real
noncomputable section
variable {ι : Type} [Fintype ι] {ν : ℕ} {l a : Fin ν → ι → ℤ} {f : Fin ν → ι}
  {K : Type} [Field K] {u : ι → K} {t : ι → ℤ}

def powers (u : ι → K) (a : Fin ν → ι → ℤ) : Fin ν → K :=
  fun i ↦ ∏ j, u j ^ a i j

lemma composite (hu : ∀ i, u i ≠ 0) (a : Fin ν → ι → ℤ) (b : Fin ν → ℤ) :
    ∏ i, powers u a i ^ b i = ∏ j, u j ^ ((∑ i, b i • a i) j) := by
  simp only [powers,← Finset.prod_zpow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [prod_comm]
  refine prod_congr rfl fun j _ ↦ ?_
  suffices ∀ S : Finset (Fin ν), ∏ i ∈ S, (u j ^ a i j) ^ b i = u j ^ (∑ i ∈ S, b i * a i j)
    from this univ
  intro S
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ (hu j), mul_comm (b i), zpow_mul]

lemma independent_powers (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (ha : LinearIndependent ℤ a) : Independent (powers u a) := by
  intro b hb
  rw [composite hu] at hb
  exact funext (Fintype.linearIndependent_iff.mp ha b (hi _ hb))

lemma lift_powers (hu : ∀ i, u i ≠ 0) {b : Fin ν → ℤ} {Δ : ℤ}
    (hb : ∑ i, b i • a i = Δ • t) :
    ∏ i, powers u a i ^ b i = (∏ j, u j ^ t j) ^ Δ := by
  rw [composite hu,hb]
  exact prod_factor _ (fun i ↦ mul_comm _ _)

variable [NumberField K]
def ht (u : ι → K) : ι → ℝ := fun j ↦ logHeight₁ (u j)

lemma ht_pos (hu : ∀ i, u i ≠ 0) (hi : Independent u) (j : ι) : 0 < ht u j := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  exact lt_of_lt_of_le (by positivity) (height_floor _ (hu j) (hi.not_root j))

lemma Maximal.height (h : Maximal l (ht u) f)
    (hs : ∀ i, a i ∈ Submodule.span ℤ (Set.range l)) (i : Fin ν) :
    logHeight₁ (powers u a i) ≤ (Fintype.card ι:ℝ) * ν * ‖proj (ht u) f (a i)‖ := by
  refine (logHeight₁_prod_le _ _).trans ?_
  rw [mul_assoc,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun j _ ↦ ?_
  rw [logHeight₁_zpow]
  simpa [ht] using h.control (hs i) j

lemma proj_floor (hu : ∀ i, u i ≠ 0) (hi : Independent u) {x : ι → ℤ}
    (hx : proj (ht u) f x ≠ 0) :
    1 / (36 * Module.finrank ℚ K : ℝ) ≤ ‖proj (ht u) f x‖ := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
  have hn : x (f k) ≠ 0 := fun he ↦ hk (by simp [proj,he])
  refine le_trans ?_ (norm_le_pi_norm _ k)
  rw [Real.norm_eq_abs,proj,abs_mul,abs_of_pos (ht_pos hu hi _)]
  exact (height_floor _ (hu _) (hi.not_root _)).trans
    (le_mul_of_one_le_left (ht_pos hu hi _).le (by exact_mod_cast Int.one_le_abs hn))
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- ShortReduction

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open Finset NumberField Height Real
noncomputable section
variable {ι : Type} [Fintype ι] {ν : ℕ} {l a : Fin ν → ι → ℤ} {f : Fin ν → ι}
  {K : Type} [Field K] {u : ι → K} {t : ι → ℤ}

variable [NumberField K]

def minor (l : Fin ν → ι → ℤ) (f : Fin ν → ι) := |((square l f).det:ℝ)|

lemma minor_eq (l : Fin ν → ι → ℤ) (f : Fin ν → ι) :
    minor l f = (((Matrix.of fun i k ↦ l i (f k)).det).natAbs:ℝ) := by
  rw [minor,square, show (Matrix.of fun k i ↦ l i (f k)) =
    (Matrix.of fun i k ↦ l i (f k)).transpose from rfl, Matrix.det_transpose]
  simp

/-- A lower dimensional representation of a power of the input monomial. -/
structure Reduced (u : ι → K) (t : ι → ℤ) (ν : ℕ) (V B : ℝ)
    (w : Fin ν → K) (b : Fin ν → ℤ) (Δ : ℤ) : Prop where
  ne : Δ ≠ 0
  nonzero : ∀ i, w i ≠ 0
  indep : Independent w
  identity : ∏ i, w i ^ b i = (∏ i, u i ^ t i) ^ Δ
  height : ∏ i, logHeight₁ (w i) ≤ V
  coeff : ∀ i, |(b i:ℝ)| ≤ B

theorem reduce [NeZero ν] (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (hl : LinearIndependent ℤ l) (htl : t ∈ Submodule.span ℤ (Set.range l))
    {X : ℝ} (htX : ∀ j, |(t j:ℝ)| * ht u j ≤ X) :
    ∃ (f : Fin ν ↪ ι) (a : Fin ν → ι → ℤ) (b : Fin ν → ℤ) (Δ : ℤ),
      (∀ i, a i ∈ Submodule.span ℤ (Set.range l)) ∧
      Reduced u t ν (((Fintype.card ι:ℝ)*ν)^ν * (minor l f * ∏ k, ht u (f k)))
        (ν.factorial * X * minor l f * (36 * Module.finrank ℚ K)) (powers u a) b Δ := by
  obtain ⟨f,hf⟩ := exists_maximal hl (ht_pos hu hi)
  obtain ⟨a,hs,ha,hp⟩ := hf.short
  refine ⟨f,a,_,_,hs,nonsingular ha,fun i ↦ prod_ne_zero_iff.mpr (fun j _ ↦ zpow_ne_zero _ (hu j)),
    independent_powers hu hi (independent ha),lift_powers hu (hf.lift (ht_pos hu hi) htl hs),?_,?_⟩
  · have hp' : ∏ i, ‖proj (ht u) f (a i)‖ ≤ minor l f * ∏ k, ht u (f k) := by
      rw [minor_eq]
      rw [det_mat,abs_mul,abs_of_pos (prod_pos (fun i _ ↦ ht_pos hu hi _))] at hp
      simpa using hp
    refine le_trans (prod_le_prod₀ (fun i _ ↦ zero_le_logHeight₁ _) (fun i _ ↦ hf.height hs i)) ?_
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left hp' (by positivity)
  · intro i
    have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
    have hh := coeff_bound (ht_pos hu hi) htX hp i
    have hl := proj_floor hu hi (ha.ne_zero i)
    have h := (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans hh
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at h
    exact h
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- KernelBasis

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open Finset Module Submodule
noncomputable section
variable {ι : Type} [Fintype ι] {ν : ℕ} {c : ι → ℤ}

def pairing (c : ι → ℤ) : (ι → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ i, x i * c i
  map_add' x y := by simp [add_mul,sum_add_distrib]
  map_smul' r x := by simp [mul_assoc,mul_sum]

lemma basis_kernel (hc : ∃ j, c j ≠ 0) (hn : Fintype.card ι = ν+1) :
    ∃ (l : Fin ν → ι → ℤ) (z : ι → ℤ), LinearIndependent ℤ l ∧
      span ℤ (Set.range l) = LinearMap.ker (pairing c) ∧ pairing c z ≠ 0 ∧
      ∀ x, ∃ b : Fin (ν+1) → ℤ, ∑ i, b i • ((Fin.cons z l : Fin (ν+1) → ι → ℤ) i) = x := by
  classical
  obtain ⟨j,hj⟩ := hc
  let T := pairing c
  have hj' : c j ∈ LinearMap.range T := by
    refine ⟨fun k ↦ if k = j then 1 else 0,?_⟩
    simp [T,pairing]
  have : Nontrivial (LinearMap.range T) := ⟨⟨⟨c j,hj'⟩,0,fun h ↦ hj (congrArg Subtype.val h)⟩⟩
  have hr : finrank ℤ (LinearMap.range T) = 1 := le_antisymm
    ((LinearMap.range T).finrank_le.trans_eq (finrank_self ℤ)) finrank_pos
  have hk := T.finrank_range_add_finrank_ker
  rw [hr,finrank_pi,hn] at hk
  let E := Module.finBasisOfFinrankEq ℤ (LinearMap.ker T)
    (show finrank ℤ (LinearMap.ker T) = ν by omega)
  let l := fun i ↦ (E i : ι → ℤ)
  have he : span ℤ (Set.range l) = LinearMap.ker T := by
    change span ℤ (Set.range ((LinearMap.ker T).subtype ∘ E)) = _
    rw [Set.range_comp,span_image,E.span_eq,Submodule.map_top,range_subtype]
  obtain ⟨z,hz⟩ := IsPrincipal.generator_mem (LinearMap.range T)
  refine ⟨l,z,E.linearIndependent.map' (LinearMap.ker T).subtype (ker_subtype _),he,?_,?_⟩
  · change T z ≠ 0
    obtain ⟨b,hb⟩ := (IsPrincipal.mem_iff_eq_smul_generator _).mp hj'
    rw [hz]
    exact fun h ↦ hj (by simpa [h] using hb)
  intro x
  obtain ⟨b,hb⟩ := (IsPrincipal.mem_iff_eq_smul_generator (LinearMap.range T)).mp
    (show T x ∈ LinearMap.range T from ⟨x,rfl⟩)
  have hx : x - b • z ∈ span ℤ (Set.range l) := by
    rw [he,LinearMap.mem_ker,map_sub,map_smul,hz,hb,sub_self]
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  refine ⟨Fin.cons b a,?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,ha,add_sub_cancel]

lemma complete (hn : Fintype.card ι = ν+1) (f : Fin ν ↪ ι) :
    ∃ e : Fin (ν+1) ≃ ι, ∀ i, e i.succ = f i := by
  classical
  have hns : ¬ Function.Surjective f := by
    intro h
    have h' := Fintype.card_le_of_surjective _ h
    rw [hn,Fintype.card_fin] at h'
    omega
  obtain ⟨j,hj⟩ := not_forall.mp hns
  let g : Fin (ν+1) → ι := Fin.cons j f
  have hg : Function.Injective g := by
    intro a b
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp [g]
    · exact fun h ↦ (hj ⟨_,h.symm⟩).elim
    · exact fun h ↦ (hj ⟨_,h⟩).elim
  have hb := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,by simp [hn]⟩
  exact ⟨Equiv.ofBijective g hb,fun i ↦ by change g i.succ = _; simp [g]⟩
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- KernelMinor

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open Finset Module Submodule
noncomputable section
variable {ι : Type} [Fintype ι] {ν : ℕ} {c : ι → ℤ}

lemma det_one (e : Fin (ν+1) ≃ ι) (w : Fin (ν+1) → ι → ℤ)
    (hw : ∀ x, ∃ b : Fin (ν+1) → ℤ, ∑ i, b i • w i = x) :
    IsUnit (Matrix.of (fun i j ↦ w i (e j))).det := by
  classical
  choose b hb using fun k ↦ hw (fun j ↦ if e k = j then 1 else 0)
  have he : Matrix.of b * Matrix.of (fun i j ↦ w i (e j)) = 1 := by
    ext i j
    simpa [Matrix.mul_apply,Matrix.one_apply,Finset.sum_apply] using congrFun (hb i) (e j)
  have h := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_one] at h
  exact ⟨⟨_,_,(mul_comm _ _).trans h,h⟩,rfl⟩

theorem kernel_minor {l : Fin ν → ι → ℤ} {z : ι → ℤ}
    (hl : span ℤ (Set.range l) = LinearMap.ker (pairing c)) (hz : pairing c z ≠ 0)
    (hw : ∀ x, ∃ b : Fin (ν+1) → ℤ,
      ∑ i, b i • ((Fin.cons z l : Fin (ν+1) → ι → ℤ) i) = x)
    (e : Fin (ν+1) ≃ ι) : minor l (fun i ↦ e i.succ) ≤ |(c (e 0):ℝ)| := by
  classical
  let w : Fin (ν+1) → ι → ℤ := Fin.cons z l
  let N := Matrix.of (fun i j ↦ w i (e j))
  let M := N.updateCol 0 (fun k ↦ pairing c (w k))
  have he : M.det = c (e 0) * N.det := by
    have hh : ∀ k, pairing c (w k) = ∑ j, c (e j) • N k j := by
      intro k
      simpa [pairing,N,mul_comm] using (e.sum_comp (fun j ↦ w k j * c j)).symm
    unfold M
    simp_rw [hh]
    exact Matrix.det_updateCol_sum N 0 (c ∘ e)
  have he' : M.det = pairing c z * (Matrix.of fun i j ↦ l i (e j.succ)).det := by
    rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (0 : Fin (ν+1))]
    · have hm : M.submatrix (0 : Fin (ν+1)).succAbove Fin.succ =
          Matrix.of fun i j ↦ l i (e j.succ) := by
        ext i j
        simp [M,N,w]
      rw [hm]
      simp [M,w]
    · intro i _ hi
      cases i using Fin.cases with
      | zero => contradiction
      | succ i =>
        have hx : pairing c (l i) = 0 := LinearMap.mem_ker.mp
          (hl ▸ (show l i ∈ span ℤ (Set.range l) from subset_span ⟨i,rfl⟩))
        simp [M,w,hx]
    · simp
  have h := congrArg Int.natAbs (he'.symm.trans he)
  have hu : N.det.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp (det_one e w hw)
  simp only [Int.natAbs_mul,hu,mul_one] at h
  rw [minor_eq]
  simpa using Nat.cast_le (α := ℝ) |>.mpr
    ((Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hz)).trans_eq h)
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- NonunitReduction

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open Finset NumberField Height Real
noncomputable section
variable {ι : Type} [Fintype ι] {ν : ℕ} {l a : Fin ν → ι → ℤ} {f : Fin ν → ι}
  {K : Type} [Field K] {u : ι → K} {t : ι → ℤ}

variable [NumberField K] (v : FinitePlace K)

lemma unit_of_kernel (hu : ∀ i, u i ≠ 0)
    (hx : t ∈ LinearMap.ker (pairing fun i ↦ ord v (u i))) : v (∏ i, u i ^ t i) = 1 := by
  have he : ∑ i, t i * ord v (u i) = 0 := LinearMap.mem_ker.mp hx
  have hp : 0 < v (∏ i, u i ^ t i) := FinitePlace.pos_iff.mpr
    (prod_ne_zero_iff.mpr (fun i _ ↦ zpow_ne_zero (t i) (hu i)))
  apply log_injOn_pos hp (show (0:ℝ) < 1 by norm_num)
  change log (v (∏ i, u i ^ t i)) = log 1
  rw [map_prod,log_prod (fun i _ ↦ (FinitePlace.pos_iff.mpr (zpow_ne_zero _ (hu i))).ne'), log_one]
  calc
    _ = -((∑ i, t i * ord v (u i) : ℤ):ℝ) * log (normQ v) := by
      rw [Int.cast_sum,← sum_neg_distrib,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [map_zpow₀, log_zpow, Int.cast_mul, neg_mul,mul_assoc,← neg_log_eq v (hu i)]
      ring
    _ = _ := by simp [he]

theorem Reduced.mono {V B V' B' : ℝ} {w : Fin ν → K} {b : Fin ν → ℤ} {Δ : ℤ}
    (h : Reduced u t ν V B w b Δ) (hv : V ≤ V') (hb : B ≤ B') :
    Reduced u t ν V' B' w b Δ :=
  { h with height := h.height.trans hv, coeff := fun i ↦ (h.coeff i).trans hb }

theorem nonunit [NeZero ν] (hn : Fintype.card ι = ν+1)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (hv : v (∏ i, u i ^ t i) = 1) (hnv : ¬ ∀ i, v (u i) = 1)
    {B R : ℝ} (hB : 0 ≤ B) (hb : ∀ i, |(t i:ℝ)| ≤ B) (hR : ∀ i, ht u i ≤ R) :
    ∃ (w : Fin ν → K) (b : Fin ν → ℤ) (Δ : ℤ), (∀ i, v (w i) = 1) ∧
      Reduced u t ν (((Fintype.card ι:ℝ)*ν)^ν * (2 * ∏ i, ht u i))
        (ν.factorial * (B * R) * (2*R) * (36 * Module.finrank ℚ K)) w b Δ := by
  classical
  let c := fun i ↦ ord v (u i)
  obtain ⟨j,hj⟩ := not_forall.mp hnv
  have hc : c j ≠ 0 := fun he ↦ hj (by rw [place_zpow v (hu j),show ord v (u j) = 0 from he,neg_zero,zpow_zero])
  obtain ⟨l,z,hl,hs,hz,hw⟩ := basis_kernel ⟨j,hc⟩ hn
  have hk : t ∈ Submodule.span ℤ (Set.range l) := by
    rw [hs]
    exact LinearMap.mem_ker.mpr (ord_relation v hu hv)
  have hR' := (ht_pos hu hi j).trans_le (hR j)
  obtain ⟨f,a,b,Δ,ha,hr⟩ := reduce hu hi hl hk (X := B * R)
    (fun i ↦ mul_le_mul (hb i) (hR i) (ht_pos hu hi i).le hB)
  obtain ⟨e,he⟩ := complete hn f
  have hm : minor l f ≤ 2 * ht u (e 0) := by
    have hm := kernel_minor hs hz hw e
    rw [show (fun i ↦ e i.succ) = ⇑f from funext he] at hm
    exact hm.trans (ord_le_height v (hu _))
  refine ⟨powers u a,b,Δ,fun i ↦ unit_of_kernel v hu (hs ▸ ha i),hr.mono ?_ ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_right hm (prod_nonneg fun _ _ ↦ (ht_pos hu hi _).le)).trans_eq ?_
    rw [← e.prod_comp (ht u),Fin.prod_univ_succ,mul_assoc]
    simp_rw [he]
  · have hm' := hm.trans (mul_le_mul_of_nonneg_left (hR _) (by norm_num))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' (by positivity)) (by positivity)
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- ShortTransfer

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open Finset NumberField Height Real
noncomputable section
variable {ι : Type} [Fintype ι] {ν : ℕ} {l a : Fin ν → ι → ℤ} {f : Fin ν → ι}
  {K : Type} [Field K] {u : ι → K} {t : ι → ℤ}

variable [NumberField K] (v : FinitePlace K) {z y : K}

lemma close_nat (hy : v y = 1) (n : ℕ) : v (1-y^n) ≤ v (1-y) := by
  induction n with
  | zero => simpa using apply_nonneg v (1-y)
  | succ n ih =>
    rw [pow_succ,show 1-y^n*y = (1-y^n) + y^n*(1-y) by ring]
    refine (FinitePlace.add_le v _ _).trans (max_le ih ?_)
    rw [map_mul,map_pow,hy,one_pow,one_mul]

lemma close_int (hy : v y = 1) (n : ℤ) : v (1-y^n) ≤ v (1-y) := by
  obtain ⟨m,rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast]; exact close_nat v hy m
  rw [zpow_neg,zpow_natCast,← inv_pow]
  have hn : y ≠ 0 := by intro he; simp [he] at hy
  refine (close_nat v (by rw [map_inv₀,hy,inv_one]) m).trans_eq ?_
  rw [show 1-y⁻¹ = (y-1)/y by field_simp,map_div₀,hy,div_one,swap_sub]

lemma nontorsion {x : K} (hx : ∀ m : ℕ, 0 < m → x^m ≠ 1)
    (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1) {n : ℤ} (hn : n ≠ 0) : 1-(z*x)^n ≠ 0 := by
  obtain ⟨k,hk,hz⟩ := hz
  intro he
  have he' := congrArg (fun y : K ↦ y^k) (sub_eq_zero.mp he).symm
  rw [← zpow_natCast,← zpow_mul,mul_comm n,zpow_mul,zpow_natCast,mul_pow,hz,one_mul,one_pow] at he'
  obtain ⟨a,rfl|rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast,← pow_mul] at he'
    exact hx _ (Nat.mul_pos hk (by omega)) he'
  · rw [zpow_neg,inv_eq_one,zpow_natCast,← pow_mul] at he'
    exact hx _ (Nat.mul_pos hk (by omega)) he'

theorem Reduced.transfer {V B : ℝ} {w : Fin ν → K} {b : Fin ν → ℤ} {Δ : ℤ}
    (h : Reduced u t ν V B w b Δ) (hi : Independent u) (ht : t ≠ 0)
    (hv : v (∏ i, u i ^ t i) = 1) (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1) :
    (∃ k : ℕ, 0 < k ∧ (z^Δ)^k = 1) ∧ 1-z^Δ*∏ i, w i ^ b i ≠ 0 ∧
    -log (v (1-z*∏ i, u i ^ t i)) ≤ -log (v (1-z^Δ*∏ i, w i ^ b i)) := by
  rw [h.identity,← mul_zpow]
  have hn := nontorsion (monomial_not_root hi ht) hz h.ne
  obtain ⟨k,hk,hz⟩ := hz
  refine ⟨⟨k,hk,?_⟩,hn,neg_le_neg (log_le_log (FinitePlace.pos_iff.mpr hn)
    (close_int v (by rw [map_mul,hv,root_unit v hk hz,mul_one]) Δ))⟩
  rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,hz,one_zpow]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- DimensionConstants

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open Real
variable {s d q : ℕ} {V W B F δ : ℝ}

lemma coeff_step (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q) :
    C s d q * (1024 * (d:ℝ)^3) ≤ C (s+1) d q := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hlog := log_pos (twice_gt hd)
  have hlog' : 0 < log (2 * (s:ℝ) * d) := log_pos (by nlinarith)
  have hA : A s d * (1024 * (d:ℝ)^2) ≤ A (s+1) d := by
    let X : ℝ := 16 * exp 1 * d
    have hX : 1024 * (d:ℝ)^2 ≤ X^2 := by
      calc
        _ = (16 * 2 * (d:ℝ))^2 := by ring
        _ ≤ _ := by unfold X; gcongr; exact exp_ge_two
    have hp : 0 < X := by unfold X; positivity
    have hle : (s:ℝ) ≤ ↑(s+1:ℕ) := by exact_mod_cast Nat.le_succ _
    unfold A
    rw [show 2*(s+1+1) = 2*(s+1)+2 by omega,pow_add]
    change X^_ * _ * _ * _ * _ * _ ≤ X^_ * X^_ * _ * _ * _ * _
    calc
      _ = X^(2*(s+1)) * (1024 * (d:ℝ)^2) * s * sqrt s * log (2*(s:ℝ)*d) * log (2*(d:ℝ)) := by ring
      _ ≤ _ := by gcongr
  unfold C
  rw [div_mul_eq_mul_div,pow_succ]
  apply div_le_div_of_nonneg_right _ (log_pos (by exact_mod_cast hq : (1:ℝ) < q)).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA
    (by positivity : 0 ≤ (d:ℝ)^s * d)) (Nat.cast_nonneg q))
  exact le_of_eq (by ring)

lemma M_step (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q) :
    M s d q ≤ M (s+1) d q := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  have hl := log_pos (twice_gt hd)
  unfold M
  gcongr <;> omega

lemma M_large (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q) :
    2048 * (d:ℝ)^3 * N (s+1) d ≤ M (s+1) d q := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  refine le_trans ?_ (M_lower (s := s+1) (by omega) hd hq)
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hq')
  rw [N,Nat.add_sub_cancel,mul_pow,← pow_mul,mul_mul_mul_comm]
  have he : (2048:ℝ)*64^s ≤ 1024^(s+1+1) := by
    rw [show s+1+1 = s+2 by omega,pow_add,mul_comm (1024^s:ℝ)]
    gcongr <;> norm_num
  rw [← pow_add]
  exact mul_le_mul he (pow_le_pow_right₀ hd' (by omega)) (by positivity) (by positivity)

lemma J_step (s d : ℕ) : J (s+1) d = (4 * (d:ℝ)^2) * J s d := by
  unfold J
  rw [show 2*(s+1)+1 = 2*s+1+2 by omega,pow_add]
  ring

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- DimensionBudget

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open Real
variable {s d q : ℕ} {V W B F δ : ℝ}

lemma log_step (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hV : 0 < P (s+1) d V) (hW : 0 < P s d W)
    (hp : P s d W ≤ 256 * (d:ℝ)^3 * P (s+1) d V)
    (hF : 1 ≤ F) (hF' : 256 * (d:ℝ)^3 * F ≤ (M (s+1) d q * P (s+1) d V)^2) :
    max 1 (log (M s d q * P s d W / (δ/F))) ≤
      3 * max 1 (log (M (s+1) d q * P (s+1) d V / δ)) := by
  have hm := M_pos s hd hq
  have hm' := M_pos (s+1) hd hq
  have hf : 0 < F := by linarith
  have he : M s d q * P s d W / (δ/F) ≤ (M (s+1) d q * P (s+1) d V / δ)^3 := by
    rw [div_div_eq_mul_div,div_pow]
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · refine (mul_le_mul_of_nonneg_right (mul_le_mul (M_step hs hd hq) hp hW.le hm'.le) hf.le).trans ?_
      rw [pow_succ (M (s+1) d q * P (s+1) d V),mul_comm ((M (s+1) d q * P (s+1) d V)^2)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hF' (mul_pos hm' hV).le)
      exact le_of_eq (by ring)
    · exact pow_le_of_le_one hδ.le (by linarith) (by decide : (3:ℕ) ≠ 0)
  have hh := log_le_log (by positivity) he
  rw [log_pow,Nat.cast_ofNat] at hh
  exact max_le (by linarith [le_max_left 1 (log (M (s+1) d q * P (s+1) d V / δ))])
    (hh.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)))

theorem dimension_budget (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hV : 0 < V) (hW : 0 < W)
    (hw : W ≤ 256 * (d:ℝ)^2 * V) (hB : 1 ≤ B)
    (hF : 1 ≤ F) (hF' : 256 * (d:ℝ)^3 * F ≤ (M (s+1) d q * P (s+1) d V)^2) :
    U s d q W (F*B) (δ/F) ≤ U (s+1) d q V B δ := by
  have hv : 0 < P (s+1) d V := by unfold P; positivity
  have hw' : 0 < P s d W := by unfold P; positivity
  have hp : P s d W ≤ 256 * (d:ℝ)^3 * P (s+1) d V := by
    unfold P
    rw [Nat.add_sub_cancel,show (d:ℝ)^s = d^(s-1)*(d:ℝ) by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    field_simp
    linarith only [hw]
  have hmain : mainTerm s d q W (δ/F) ≤ 1024 * (d:ℝ)^3 * mainTerm (s+1) d q V δ := by
    have hlog := log_step hs hd hq hδ hδ' hv hw' hp hF hF'
    refine (mul_le_mul hp hlog (by positivity) (by positivity)).trans ?_
    unfold mainTerm
    linarith only [show 0 ≤ (d:ℝ)^3 * P (s+1) d V * max 1
      (log (M (s+1) d q * P (s+1) d V / δ)) by positivity]
  have hj : δ/F*(F*B)/J s d ≤ 1024 * (d:ℝ)^3 * (δ*B/J (s+1) d) := by
    rw [J_step,← mul_assoc,div_mul_cancel₀ _ (by linarith : F ≠ 0),
      div_mul_eq_div_div_swap,← mul_div_assoc, le_div_iff₀ (by positivity)]
    have ha : 0 ≤ δ*B / J s d := div_nonneg (by positivity) (J_pos _ hd).le
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    rw [mul_comm _ (4 * (d:ℝ)^2)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_right₀ hd' (by decide : 2 ≤ 3)]) ha
  have hc := C_pos hs hd hq
  have hmax := max_le_max hmain hj
  rw [← mul_max_of_nonneg _ _ (by positivity : 0 ≤ 1024 * (d:ℝ)^3)] at hmax
  refine (mul_le_mul_of_nonneg_left hmax hc.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coeff_step hs hd hq)
    (le_trans (hv.le.trans (mainTerm_ge _ _ _ hV.le _)) (le_max_left ..))

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- NonunitBudget

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open Real
variable {s d q : ℕ} {V W B F δ : ℝ}

noncomputable def inflation (s d : ℕ) (V : ℝ) : ℝ :=
  72 * d * (s-1).factorial * (N (s+1) d * P (s+1) d V)^2

def permits (s d : ℕ) : Prop := (s * (s-1))^(s-1) ≤ 128*d^2

lemma inflation_ge (s : ℕ) (hd : 0 < d) (h : 1 ≤ N (s+1) d * P (s+1) d V) :
    1 ≤ inflation s d V := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hf : (1:ℝ) ≤ (s-1).factorial := by exact_mod_cast Nat.factorial_pos (s-1)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hd') hf) (one_le_pow₀ h)

theorem inflation_le (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q) (hV : 0 < V) (h : permits s d) :
    256 * (d:ℝ)^3 * inflation s d V ≤ (M (s+1) d q * P (s+1) d V)^2 := by
  have hf : ((s-1).factorial : ℝ) ≤ 128 * (d:ℝ)^2 := by
    exact_mod_cast (Nat.factorial_le_pow (s-1)).trans ((Nat.pow_le_pow_left
      (Nat.le_mul_of_pos_left _ (show 0 < s by omega)) _).trans h)
  have hp : 0 < P (s+1) d V := by unfold P; positivity
  have hn := N_pos (s+1) hd
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (M_large hs hd hq) hp.le) 2)
  unfold inflation
  have h1 := mul_le_mul_of_nonneg_right hf
    (show 0 ≤ (d:ℝ)^4 * (N (s+1) d * P (s+1) d V)^2 by positivity)
  linarith only [h1,show 0 ≤ (d:ℝ)^6 * (N (s+1) d * P (s+1) d V)^2 by positivity]

lemma three_permits (hd : 0 < d) : permits 3 d := by
  have h : 1 ≤ d^2 := Nat.one_le_pow _ _ hd
  unfold permits
  norm_num
  omega

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
