import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Place1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Place2

/-!
Port of OAI RankCircuits Place.Frame and the approximation part of Place.Complete.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257GlueStageTwo

-- === BEGIN OAI.NumberTheory.RankCircuits.Place.Frame ===
section
namespace OAI.NumberTheory.RankCircuits
open Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits

open NumberField Module Filter Real

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

namespace AdFrame

open Frames Matrix Classical

variable {a : Divisor K}

def coord (a : Divisor K) (σ : Arch K) : K →+ ℝ where
  toFun x := exp (-a (.arch σ)) * hart σ x
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add]

omit [NumberField K] in
lemma coord_def (a : Divisor K) (σ : Arch K) (x : K) :
    coord a σ x = exp (-a (.arch σ)) * hart σ x := rfl

def mat (b : Chart a) : Matrix (Arch K) (Arch K) ℝ := .of fun σ i => coord a σ (b i)

lemma mat_vec (b : Chart a) (v : Arch K → ℤ) :
    mat b *ᵥ zv v = fun σ => coord a σ (b.equivFun.symm v) := by
  ext σ
  simp [mulVec,dotProduct,mat,zv,Basis.equivFun_symm_apply,mul_comm]

  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]

omit [NumberField K] in
lemma arch_abs_star (σ : Arch K) :
    Place.abs (Place.arch (star σ)) = Place.abs (Place.arch σ) := by
    ext x
    change ‖(star σ) x‖ = ‖σ x‖
    simp

omit [NumberField K] in
lemma star_apply (a : Divisor K) (σ : Arch K) : a (.arch (star σ)) = a (.arch σ) :=
  a.consistent (arch_abs_star _)

lemma coord_pair (a : Divisor K) (x y : K) :
    ∑ σ, coord a σ x * coord (-a) (star σ) y = (Algebra.traceForm ℚ K x y : ℝ) := by
  rw [Algebra.traceForm_apply, ← hart_pairing]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [coord_def, coord_def, Divisor.neg_apply, neg_neg, star_apply, mul_mul_mul_comm,
    ← exp_add, neg_add_cancel, exp_zero, one_mul]

lemma mat_polar (b : Chart a) (v : Arch K → ℤ) :
    ∃ y, Polar a y ∧ (mat b)ᵀ *ᵥ (fun σ => coord (-a) (star σ) y) = zv v := by
  obtain ⟨y,h,e⟩ := polar_vector b v
  refine ⟨y,h,funext fun i => ?_⟩
  simpa [e, mulVec, dotProduct, mat] using coord_pair a (b i) y


lemma mat_unit (b : Chart a) : IsUnit (mat b) := by
  choose y _ h using fun j : Arch K => mat_polar b (fun i => if i = j then 1 else 0)
  rw [isUnit_iff_isUnit_det, ← det_transpose, ← isUnit_iff_isUnit_det, isUnit_iff_exists_inv]
  refine ⟨.of (fun σ j => coord (-a) (star σ) (y j)), ?_⟩
  ext i j
  simpa [mulVec,dotProduct,Matrix.mul_apply,Matrix.one_apply,Matrix.transpose_apply,Matrix.of_apply]
    using congrFun (h j) i

def gl (b : Chart a) : GL (Arch K) ℝ := (mat_unit b).unit

lemma change_chart (b : Chart a) (k : GL (Arch K) ℤ) :
    ∃ c : Chart a, gl c = gl b * Frames.zg k := by
  let e := (GeneralLinearGroup.toLin k).toLinearEquiv
  let c : Chart a := (Pi.basisFun ℤ _).map (e.trans b.equivFun.symm)
  refine ⟨c,Units.ext ?_⟩
  ext σ j
  have he : e (Pi.basisFun ℤ _ j) = fun i => k.val i j := by
    change k.val *ᵥ _ = _
    ext; simp
  have hc : c j = b.equivFun.symm (fun i => k.val i j) := by
    rw [← he]; exact Basis.map_apply ..
  change coord a σ (c j) = _
  rw [hc]
  exact congrFun (mat_vec b _).symm σ

omit [NumberField K] in
lemma norm_scaled (a : Divisor K) (σ : Arch K) (x : K) (B : ℝ)
    (h : |coord a σ x| ≤ B) (h' : |coord a (star σ) x| ≤ B) :
    exp (-a (.arch σ)) * ‖σ x‖ ≤ B := by
  rw [coord_def, abs_mul, abs_of_pos (exp_pos _)] at h h'
  rw [star_apply] at h'
  rw [← le_div_iff₀' (exp_pos _)] at h h' ⊢
  exact norm_le_hart h h'

lemma dot_lower {x : K} (hx : x ≠ 0) (h : Healthy a x) (w : Arch K → ℝ)
    (hw : ∀ σ, ∃ i, coord a σ x = w i) :
    exp (-a.deg - rdLog K) ^ 2 ≤ w ⬝ᵥ w := by
  obtain ⟨σ,hσ⟩ := arch_min hx h
  have hb (τ : Arch K) : |coord a τ x| ≤ ‖w‖ := by
    obtain ⟨i,hi⟩ := hw τ
    rw [hi]
    exact norm_le_pi_norm w i
  apply le_trans _ (sup_sq_le_dot w)
  exact pow_le_pow_left₀ (exp_pos _).le (hσ.trans (norm_scaled a σ x _ (hb _) (hb _))) _


lemma primal (b : Chart a) :
    exp (-a.deg - rdLog K) ^ 2 ≤ minSq (gram (gl b)) := by
  apply le_minSq
  intro v hv
  rw [eval_gram, show (gl b).val = mat b from rfl, mat_vec]
  let x := b.equivFun.symm v
  have hx : (x : K) ≠ 0 := fun h => (map_ne_zero_iff _ b.equivFun.symm.injective |>.mpr hv)
    (Subtype.ext h)
  exact dot_lower hx (healthy_of_mem hx x.prop) _ fun σ => ⟨σ,rfl⟩

lemma dual (b : Chart a) :
    exp (a.deg - rdLog K) ^ 2 ≤ minSq (gram (star (gl b)⁻¹)) := by
  apply le_minSq
  intro v hv
  obtain ⟨y,hy,e⟩ := mat_polar b v
  have hn : y ≠ 0 := by
    rintro rfl
    apply hv
    apply zv_injective
    rw [← e]; ext; simp [mulVec,dotProduct]
  have hinv : (star (gl b)⁻¹).val * (mat b)ᵀ = 1 := by
    change star ((gl b)⁻¹).val * ((gl b).val)ᵀ = _
    simp [star_eq_conjTranspose, ← transpose_mul]
  rw [eval_gram, ← e, mulVec_mulVec, hinv, one_mulVec,
    show a.deg = -(-a).deg by simp]
  exact dot_lower hn (healthy_of_polar hn hy) _ fun σ => ⟨star σ,by simp⟩

open scoped Matrix.Norms.Frobenius

lemma factor_bound (n : ℕ) (hn : 0 < n) :
    basisFactor n ≤ exp (20 * (1 + log n)^2) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl := Divisor.log_nat_nonneg n
  have hc : (Nat.clog 2 n : ℝ) ≤ 2 * (1 + log n) := by
    cases e : Nat.clog 2 n with
    | zero => simp only [Nat.cast_zero]; linarith
    | succ k =>
      have hk : (2 : ℝ)^k ≤ n := by exact_mod_cast
        (Nat.pow_lt_of_lt_clog (show k < Nat.clog 2 n by omega)).le
      have h := log_le_log (by positivity) hk
      rw [log_pow] at h
      rw [Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2))
        (Nat.cast_nonneg (α := ℝ) k)]
  unfold basisFactor
  rw [← log_le_iff_le_exp (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_pow]
  calc
    _ ≤ (2 * (1 + log n)) * (10 * (1 + log n)) := by
      apply mul_le_mul hc
      · norm_num; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
      · have : 0 ≤ log 8 := log_nonneg (by norm_num)
        positivity
      · positivity
    _ = _ := by ring

def flatCost (K : Type*) [Field K] [NumberField K] :=
  10 * (1 + log (finrank ℚ K))^2 + rdLog K

lemma entry_bound (g : Matrix (Arch K) (Arch K) ℝ) (r : ℝ)
    (h : exp (r - rdLog K)^2 * ‖g‖^2 ≤ basisFactor (Fintype.card (Arch K)))
    (i j : Arch K) : |g i j| ≤ exp (flatCost K - r) := by
  have e : (g i j)^2 ≤ ‖g‖^2 := by
    rw [SPD.frob_sq]
    exact le_trans (Finset.single_le_sum (f := fun j => (g i j)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)) (Finset.single_le_sum (f := fun i => ∑ j, g i j ^ 2)
         (fun _ _ => by positivity) (Finset.mem_univ i))
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq_abs]
  apply e.trans
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (exp_pos (r - rdLog K)))
  refine h.trans ?_
  rw [card_arch, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  apply (factor_bound _ finrank_pos).trans
  apply le_of_eq; congr 1; unfold flatCost; push_cast; ring

lemma reduced (a : Divisor K) :
    ∃ b : Chart a, (∀ i j, |mat b i j| ≤ exp (flatCost K - a.deg)) ∧
      ∀ i j, |(gl b)⁻¹.val i j| ≤ exp (flatCost K - -a.deg) := by
  obtain ⟨b⟩ := chart_exists a
  obtain ⟨k,h,h'⟩ := Frames.basis (gl b)
  obtain ⟨c,hc⟩ := change_chart b k
  rw [← hc] at h h'
  exact ⟨c,entry_bound (gl c).val _
      ((mul_le_mul_of_nonneg_right (dual b) (sq_nonneg _)).trans h),
    entry_bound _ _ ((mul_le_mul_of_nonneg_right (primal b) (sq_nonneg _)).trans h')⟩

end AdFrame
end OAI.NumberTheory.RankCircuits
end
-- === END OAI.NumberTheory.RankCircuits.Place.Frame ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Place.Complete (approx only) ===
section
namespace OAI.NumberTheory.RankCircuits
open Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits

open NumberField Module Filter Real

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

namespace AdFrame

open Matrix Classical

private lemma round_avoid {ι : Type*} [Nonempty ι] {X : Type*} {f : (ι → ℤ) → X}
    (h : Function.Injective f) (x : X) (y : ι → ℝ) :
    ∃ v, f v ≠ x ∧ ∀ i, |(v i : ℝ) - y i| ≤ 1 := by
  let v i := ⌊y i⌋
  by_cases hv : f v = x
  · refine ⟨v + 1, fun he => ?_, fun i => ?_⟩
    · simpa using h (he.trans hv.symm)
    · simp [v,abs_le]
      constructor <;> linarith [Int.floor_le (y i), Int.lt_floor_add_one (y i)]
  · exact ⟨v,hv,fun i => by
      simp [v,abs_le]
      constructor <;> linarith [Int.floor_le (y i), Int.lt_floor_add_one (y i)]⟩

lemma round_arch (a : Divisor K) (ha : adelicCost K ≤ a.deg) (x : K) (y : Arch K → ℝ) :
    ∃ t : lat a, (t : K) ≠ x ∧ ∀ i, |coord a i t - y i| ≤ 1 := by
  obtain ⟨b,hb,_⟩ := reduced a
  let z := (gl b)⁻¹.val *ᵥ y
  have hz : mat b *ᵥ z = y := by
    change (gl b).val *ᵥ (_ *ᵥ _) = _
    simp [mulVec_mulVec]
  obtain ⟨v,hne,hv⟩ := round_avoid (Subtype.val_injective.comp b.equivFun.symm.injective) x z
  refine ⟨b.equivFun.symm v,hne,fun i => ?_⟩
  have e := mulVec_sub (mat b) (Frames.zv v) z
  rw [hz,mat_vec] at e
  change |((fun i => coord a i (b.equivFun.symm v)) - y) i| ≤ 1
  rw [← e]
  simp only [mulVec,dotProduct,Pi.sub_apply]
  calc
    _ ≤ ∑ _ : Arch K, exp (flatCost K - a.deg) :=
      (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hv j)).trans (hb i j))
    _ ≤ 1 := by
      rw [Finset.sum_const, Finset.card_univ, card_arch, nsmul_eq_mul,
        ← exp_log (deg_cast_pos K), ← exp_add, exp_le_one_iff]
      unfold flatCost
      unfold adelicCost at ha
      nlinarith [Divisor.log_nat_nonneg (finrank ℚ K)]

lemma approx (a : Divisor K) (ha : adelicCost K ≤ a.deg)
    (b : Place K → K) (hb : ∀ᶠ v in cofinite, b v = 0)
    (hb' : ∀ {v w : Place K}, v.abs = w.abs → b v = b w) :
    ∃ x ≠ 0, ∀ v : Place K, v.abs (x - b v) ≤ exp (a v) := by
  obtain ⟨x,hx⟩ := weak_fin (fun v => b (.fin v)) (fun v w h => hb' (v := .fin v) (w := .fin w) h)
    (fun v => exp (a (.fin v))) (fun _ => exp_pos _) (by
      simpa using (cofinite_place _).mp (hb.and a.cofinite))
  obtain ⟨t,hne,ht⟩ := round_arch a ha (-x) (fun σ => coord a σ (b (.arch σ) - x))
  have he (σ) : |coord a σ (t + x - b (.arch σ))| ≤ 1 := by
    rw [show t + x - b (.arch σ) = (t : K) - (b (.arch σ) - x) by abel, map_sub]
    exact ht σ
  refine ⟨t + x,mt eq_neg_of_add_eq_zero_left hne,?_⟩
  rintro (σ | v)
  · have h' := he (star σ)
    rw [hb' (arch_abs_star _)] at h'
    have h := norm_scaled _ _ _ _ (he σ) h'
    rwa [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one] at h
  · rw [add_sub_assoc]
    exact (FinPlace.ultra v ..).trans (max_le (t.prop v) (hx v))

end AdFrame

end OAI.NumberTheory.RankCircuits
end
-- === END OAI.NumberTheory.RankCircuits.Place.Complete ===

/-- The `approx` field of `PlaceAPI`: nonzero simultaneous adelic approximation. -/
theorem placeApprox
    {K : Type} [Field K] [NumberField K]
    (a : Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.Divisor K)
    (ha : Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.adelicCost K ≤ a.deg)
    (b : Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.Place K → K)
    (hb : ∀ᶠ v in Filter.cofinite, b v = 0)
    (hb' : ∀ {v w : Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.Place K}, v.abs = w.abs → b v = b w) :
    ∃ x ≠ 0, ∀ v : Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.Place K, v.abs (x - b v) ≤ Real.exp (a v) :=
  OAI.NumberTheory.RankCircuits.AdFrame.approx a ha b hb hb'

end Conjectures.Bsd.ShaAvApproxP257GlueStageTwo
