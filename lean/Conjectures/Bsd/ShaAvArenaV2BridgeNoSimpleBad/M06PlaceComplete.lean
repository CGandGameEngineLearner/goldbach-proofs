import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M05bFrames
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Frobenius
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Normal.Closure

/-!
Mechanically bundled verbatim port of:
  - OAI.NumberTheory.RankCircuits.Place.Frame
  - OAI.NumberTheory.RankCircuits.Place.Wild
  - OAI.NumberTheory.RankCircuits.Place.Inertia
  - OAI.NumberTheory.RankCircuits.Place.Uniformizer
  - OAI.NumberTheory.RankCircuits.Place.Split
  - OAI.NumberTheory.RankCircuits.Place.Complete

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! ## Source: OAI.NumberTheory.RankCircuits.Place.Frame -/

namespace Conjectures.Bsd.ShaAvBridgeV1.RC
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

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
    (Place.arch (star σ)).abs = (Place.arch σ).abs := by ext x; simp [Place.abs]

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
  simpa [e, mulVec, dotProduct, mat, zv] using coord_pair a (b i) y


lemma mat_unit (b : Chart a) : IsUnit (mat b) := by
  choose y _ h using fun j : Arch K => mat_polar b (fun i => if i = j then 1 else 0)
  rw [isUnit_iff_isUnit_det, ← det_transpose, ← isUnit_iff_isUnit_det, isUnit_iff_exists_inv]
  refine ⟨.of (fun σ j => coord (-a) (star σ) (y j)), ?_⟩
  ext i j
  change ∑ σ, mat b σ i * coord (-a) (star σ) (y j) = if i = j then 1 else 0
  have hj := congrFun (h j) i
  simpa [mulVec, dotProduct, mat, zv] using hj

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
    rw [← e]; ext; simp [mulVec,dotProduct,zv]
  have hinv : (star (gl b)⁻¹).val * (mat b)ᵀ = 1 := by
    change star ((gl b)⁻¹).val * ((gl b).val)ᵀ = _
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← transpose_mul]
    change (gl b * (gl b)⁻¹).valᵀ = 1
    simp
  rw [eval_gram, ← e, mulVec_mulVec, hinv, one_mulVec,
    show a.deg = -(-a).deg by simp [Divisor.deg]]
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
end Conjectures.Bsd.ShaAvBridgeV1.RC


/-! ## Source: OAI.NumberTheory.RankCircuits.Place.Wild -/

namespace Conjectures.Bsd.ShaAvBridgeV1.RC
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

namespace PadTrace

def stable (v : FinEmb K p) : Subgroup Gal(K/ℚ) where
  carrier := {σ | ∀ x, ‖v (σ x)‖ = ‖v x‖}
  one_mem' := fun _ => rfl
  mul_mem' {σ τ} h g := fun x => (h (τ x)).trans (g x)
  inv_mem' {σ} h x := by simpa using (h (σ⁻¹ x)).symm

lemma mem_stable (v : FinEmb K p) (σ : Gal(K/ℚ)) :
    σ ∈ stable v ↔ padAV (v.comp σ) = padAV v :=
  by rw [DFunLike.ext_iff]; rfl

variable [IsGalois ℚ K]


lemma stable_target {y : K} (hy : IsDual p y) (hne : y ≠ 0) (v : FinEmb K p) (z : ℚ)
    (hz : ‖(z : Cp p)‖ ≤ ‖v y‖) :
    ‖(finrank ℚ K : Cp p) * z‖ ≤ 1 := by
  classical
  have hp (w : FinEmb K p) : 0 < ‖w y‖ := norm_pos_iff.mpr ((map_ne_zero w).mpr hne)
  let x := (z : K) / y
  have hx : ‖v x‖ ≤ 1 := by
    rwa [show v x = z / v y by simp [x], norm_div, div_le_one (hp v)]
  obtain ⟨t,h,h'⟩ := weak_single v x hx (fun w => 1 / ‖w y‖) (fun w => one_div_pos.mpr (hp w))
  let f (σ : Gal(K/ℚ)) : Cp p := if σ ∈ stable v then z else 0
  have hb (σ : Gal(K/ℚ)) : f σ - v (σ (t * y)) ∈ cpInt p := by
    let w : FinEmb K p := v.comp σ
    change ‖f σ - w (t * y)‖ ≤ 1
    rw [norm_sub_rev, map_mul]
    unfold f
    split
    · rename_i hσ
      have e : w x * w y = z := by rw [← map_mul, div_mul_cancel₀ _ hne, map_ratCast]
      rw [← e, ← sub_mul, norm_mul, ← le_div_iff₀ (hp w)]
      exact (h w ((mem_stable ..).mp hσ)).le
    · rename_i hσ
      rw [sub_zero, norm_mul, ← le_div_iff₀ (hp w)]
      exact (h' w (mt (mem_stable ..).mpr hσ)).le
  have hsum : (∑ σ, f σ) ∈ cpInt p := by
    have ha : (∑ σ : Gal(K/ℚ), v (σ (t * y))) ∈ cpInt p := by
      rw [← map_sum, ← trace_eq_sum_automorphisms, eq_ratCast, map_ratCast]
      exact hy t
    rw [← sub_add_cancel (∑ σ, f σ) (∑ σ : Gal(K/ℚ), v (σ (t * y))), ← Finset.sum_sub_distrib]
    exact add_mem (sum_mem fun _ _ => hb _) ha
  have e : (∑ σ, f σ) = Nat.card (stable v) * z := by
    simp only [f, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Nat.card_eq_fintype_card]
    congr 2
    exact (Fintype.card_subtype _).symm
  obtain ⟨n,hn⟩ := (stable v).card_subgroup_dvd_card
  rw [← IsGalois.card_aut_eq_finrank, hn, mul_comm _ n, Nat.cast_mul, mul_assoc, ← e]
  exact mul_mem (natCast_mem (cpInt p) _) hsum


lemma dual_bound {y : K} (hy : IsDual p y) (v : FinEmb K p) :
    ‖v (((p.val : ℚ) * finrank ℚ K) • y)‖ ≤ 1 := by
  have hd : (finrank ℚ K : Cp p) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := K)).ne'
  have hp : (p.val : Cp p) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  by_cases hn : y = 0
  · simp [hn]
  rw [Rat.smul_def, map_mul, map_ratCast, norm_mul]
  by_contra! h
  have e := stable_target hy hn v (((p.val : ℚ) * finrank ℚ K)⁻¹) (by
    rw [Rat.cast_inv, norm_inv, inv_eq_one_div, div_le_iff₀' (by push_cast; exact norm_pos_iff.mpr (mul_ne_zero hp hd))]
    exact h.le)
  push_cast at e
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, norm_inv,
    inv_le_one₀ (norm_pos_iff.mpr hp)] at e
  exact (cp_p_lt p).not_ge e

open Real

lemma diff_bound :
    diffLog K p ≤ log p.val - log ‖(finrank ℚ K : Cp p)‖ := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have hd : 0 < (finrank ℚ K : ℝ) := by exact_mod_cast finrank_pos
  have h := discr_lb (K := K) p ((p.val : ℚ) * finrank ℚ K) (fun _ => dual_bound)
  push_cast at h
  rw [norm_mul, cp_norm_p] at h
  have hp : 0 < (p.val : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast p.prop.pos)
  have hd' : 0 < ‖(finrank ℚ K : Cp p)‖ := norm_pos_iff.mpr (by exact_mod_cast hd.ne')
  have h := log_le_log (pow_pos (mul_pos hp hd') _) h
  rw [log_pow, log_mul hp.ne' hd'.ne', log_inv] at h
  change 0 - log ‖(discr K : Cp p)‖ / finrank ℚ K ≤ log p.val - log ‖(finrank ℚ K : Cp p)‖
  rw [zero_sub, ← neg_div, div_le_iff₀ hd]
  linarith

lemma nat_log_sum {n : ℕ} (hn : n ≠ 0) (s : Finset Nat.Primes) :
    - (∑ p ∈ s, log ‖(n : Cp p)‖) ≤ log n := by
  classical
  obtain ⟨t,ht⟩ := out_finset (cofinite_nat_unit hn)
  have h := rat_product_formula n
  push_cast at h
  rw [abs_of_nonneg (by positivity), finsum_eq_sum_of_support_subset _ (s := s ∪ t)] at h
  · rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
    intro p _ _
    apply neg_nonneg.mpr; exact log_nonpos (norm_nonneg _) (natCast_mem (cpInt p) n)
  · intro p hp
    exact Finset.mem_union_right _ (by_contra fun hn => hp (by beta_reduce; rw [ht p hn, log_one]))

lemma rd_bound (s : Finset Nat.Primes) (hs : ∀ p, p ∉ s → Unram K p) :
    rdLog K ≤ log (finrank ℚ K) + ∑ p ∈ s, log p.val := by
  rw [rdLog_sum s hs]
  apply le_trans (Finset.sum_le_sum fun p _ => diff_bound (p := p) (K := K))
  rw [Finset.sum_sub_distrib, sub_eq_add_neg, add_comm]
  exact add_le_add (nat_log_sum finrank_pos.ne' s) le_rfl

end PadTrace

end Conjectures.Bsd.ShaAvBridgeV1.RC


/-! ## Source: OAI.NumberTheory.RankCircuits.Place.Inertia -/

namespace Conjectures.Bsd.ShaAvBridgeV1.RC
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

open NumberField Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

/-! ### Residue ideal helpers (from Place.Residue) -/

def cpIntEmb (v : FinEmb K p) : 𝓞 K →+* cpInt p :=
  (v.comp (algebraMap _ _)).codRestrict _ (finEmb_norm_le_one v)

def cpResEmb (v : FinEmb K p) : 𝓞 K →+* cpRes p := (cpRed p).comp (cpIntEmb v)

def padCenter (v : FinEmb K p) : Ideal (𝓞 K) := RingHom.ker (cpResEmb v)

lemma mem_padCenter (v : FinEmb K p) (x : 𝓞 K) : x ∈ padCenter v ↔ ‖v x‖ < 1 :=
  cpRed_zero (cpIntEmb v x)

lemma cpResEmb_eq (v : FinEmb K p) (x y : 𝓞 K) :
    cpResEmb v x = cpResEmb v y ↔ ‖v x - v y‖ < 1 :=
  cpRed_eq _ _

def padBase (p : Nat.Primes) : Ideal ℤ := Ideal.span {(p.val : ℤ)}

lemma padBase_ne (p : Nat.Primes) : padBase p ≠ ⊥ := by simp [padBase, p.prop.ne_zero]

local instance (p : Nat.Primes) : (padBase p).IsMaximal := by
  apply Ideal.IsPrime.isMaximal _ (padBase_ne p)
  have h := Nat.prime_iff_prime_int.mp p.prop
  exact (Ideal.span_singleton_prime h.ne_zero).mpr h

local instance (v : FinEmb K p) : (padCenter v).LiesOver (padBase p) :=
  ⟨by ext x; simp [padBase, Ideal.mem_span_singleton, mem_padCenter, cp_norm_int_lt]⟩

lemma padCenter_ne (v : FinEmb K p) : padCenter v ≠ ⊥ :=
  Ideal.ne_bot_of_liesOver_of_ne_bot (padBase_ne p) _

local instance (v : FinEmb K p) : (padCenter v).IsMaximal :=
  Ideal.IsPrime.isMaximal (RingHom.ker_isPrime _) (padCenter_ne v)

lemma padCenter_eq {v w : FinEmb K p} : padCenter v = padCenter w ↔ padAV v = padAV w := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨y,hy,hy'⟩ := weak_single w 1 (by simp) (fun _ => 1) (by simp)
    have hm : y ∈ padCenter w := h ▸ (mem_padCenter v y).mpr (hy' v hn)
    have a : cpResEmb w y = cpResEmb w 1 := (cpResEmb_eq ..).mpr (hy w rfl)
    have b : cpResEmb w y = 0 := hm
    simp [a] at b
  · intro h; ext x; rw [mem_padCenter, mem_padCenter]
    exact iff_of_eq (congrArg (fun (u : AbsoluteValue K ℝ) => u x < 1) h)

lemma padCongr_norm {v w : FinEmb K p} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x : 𝓞 K, ‖w x - v x ^ n‖ < 1) : padAV w = padAV v := by
  rw [← padCenter_eq]; ext x
  have e : cpResEmb w x = cpResEmb v x ^ n := by
    rw [← map_pow, cpResEmb, cpResEmb, RingHom.comp_apply, RingHom.comp_apply, cpRed_eq]
    change ‖w x - v (↑(x ^ n) : K)‖ < 1
    simpa using h x
  change cpResEmb w x = 0 ↔ cpResEmb v x = 0
  simp [e,hn]

lemma padCongr_ext {v w : FinEmb K p} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x : 𝓞 K, ‖w x - v x ^ n‖ < 1)
    (x : K) (hx : ‖v x‖ ≤ 1) :
    ‖w x - v x ^ n‖ < 1 := by
  have e := padCongr_norm hn h
  obtain ⟨y,hy,_⟩ := weak_single v x hx (fun _ => 1) (by simp)
  let a : cpInt p := ⟨v x,hx⟩
  let b : cpInt p := ⟨w x, show padAV w x ≤ 1 by rw [e]; exact hx⟩
  have h₁ := (cpRed_eq (cpIntEmb v y) a).mpr (hy v rfl)
  have h₂ := (cpRed_eq (cpIntEmb w y) b).mpr (hy w e)
  apply (cpRed_eq b (a^n)).mp
  rw [map_pow, ← h₁, ← h₂, ← map_pow, cpRed_eq]
  exact h y

local instance (p : Nat.Primes) : CharP (cpRes p) p.val := cpRes_charP p

abbrev padTwist (v : FinEmb K p) (σ : Gal(K/ℚ)) : FinEmb K p := v.comp σ

abbrev padInertia (v : FinEmb K p) : Subgroup Gal(K/ℚ) :=
  Ideal.inertia _ (padCenter v)

abbrev padE (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  (padBase p).ramificationIdxIn (𝓞 K)
abbrev padF (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  (padBase p).inertiaDegIn (𝓞 K)

lemma padBase_card (p : Nat.Primes) : Nat.card (ℤ ⧸ padBase p) = p.val := by
  haveI : NeZero p.val := ⟨p.prop.ne_zero⟩
  exact (Nat.card_congr (Int.quotientSpanNatEquivZMod p.val).toEquiv).trans (Nat.card_zmod p.val)


lemma padAV_smul_pow (v : FinEmb K p) (σ : Gal(K/ℚ)) (n : ℕ) (hn : n ≠ 0) :
    (∀ x : 𝓞 K, σ • x - x^n ∈ padCenter v) ↔ (∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x ^ n‖ < 1) := by
  simp only [mem_padCenter]
  change (∀ x : 𝓞 K, ‖v (σ x - (x:K)^n)‖ < 1) ↔ _
  simp only [map_sub, map_pow]
  constructor
  · intro h; exact padCongr_ext (w := padTwist v σ) hn h
  · intro h x; exact h x (finEmb_norm_le_one ..)

lemma mem_padInertia (v : FinEmb K p) (σ : Gal(K/ℚ)) :
    σ ∈ padInertia v ↔ IsInertia v σ := by
  change (∀ x : 𝓞 K, σ • x - x ∈ padCenter v) ↔ _
  unfold IsInertia
  simpa only [pow_one] using padAV_smul_pow v σ 1 one_ne_zero


lemma pad_isFrob (v : FinEmb K p) (σ : Gal(K/ℚ)) :
    IsFrobenius v σ ↔ IsArithFrobAt ℤ σ (padCenter v) := by
  unfold IsArithFrobAt AlgHom.IsArithFrobAt
  rw [← Ideal.over_def _ (padBase p), padBase_card]
  exact (padAV_smul_pow v σ _ p.prop.ne_zero).symm

scoped instance (v : FinEmb K p) : Finite (𝓞 K ⧸ padCenter v) :=
  Ring.HasFiniteQuotients.finiteQuotient (padCenter_ne v)

lemma IsFrobenius.av {v : FinEmb K p} {σ} (h : IsFrobenius v σ) :
    padAV (padTwist v σ) = padAV v :=
  padCongr_norm p.prop.ne_zero fun x => h _ (finEmb_norm_le_one v x)

variable [IsGalois ℚ K]

lemma card_padInertia (v : FinEmb K p) : Nat.card (padInertia v) = padE K p :=
  Ideal.card_inertia_eq_ramificationIdxIn _ _


lemma unram_iff_padE : Unram K p ↔ padE K p = 1 := by
  rw [Unram, not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp p.prop),
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  change (∀ P : Ideal (𝓞 K), ∀ [P.IsPrime], P.LiesOver (padBase p) → _) ↔ _
  constructor
  · intro h
    obtain ⟨v⟩ := (inferInstance : Nonempty (FinEmb K p))
    exact (Ideal.ramificationIdxIn_eq_ramificationIdx _ (padCenter v) Gal(K/ℚ)).trans
      (h _ inferInstance)
  · intro h P _ _
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (padBase p) P Gal(K/ℚ)]; exact h

lemma unram_iff_inertia (v : FinEmb K p) :
    Unram K p ↔ ∀ σ, IsInertia v σ → σ = 1 := by
  rw [unram_iff_padE, ← card_padInertia v, Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
  simp only [mem_padInertia]

lemma pad_frob_spec (v : FinEmb K p) : IsFrobenius v (frobeniusAt v) := by
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) (padCenter v)
  exact Classical.epsilon_spec ⟨σ,(pad_isFrob ..).mpr hσ⟩


lemma pad_frob_unique (h : Unram K p) {v : FinEmb K p} {σ} (hσ : IsFrobenius v σ) :
    σ = frobeniusAt v := by
  rw [← mul_inv_eq_one]
  apply (unram_iff_inertia v).mp h
  apply (mem_padInertia ..).mp
  exact IsArithFrobAt.mul_inv_mem_inertia ((pad_isFrob ..).mp hσ)
    ((pad_isFrob ..).mp (pad_frob_spec v))



lemma pad_frob_iter (v : FinEmb K p) (n : ℕ) (x : 𝓞 K) :
    Ideal.Quotient.mk (padCenter v) (frobeniusAt v ^ n • x) =
      Ideal.Quotient.mk (padCenter v) x ^ p.val ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (frobeniusAt v), mul_smul, pow_succ, pow_mul, ← ih, ← map_pow,
      Ideal.Quotient.eq]
    exact (padAV_smul_pow _ _ _ p.prop.ne_zero).mpr (pad_frob_spec v) _



lemma padF_pos : 0 < padF K p := Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(K/ℚ))

lemma padE_pos : 0 < padE K p := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (FinEmb K p))
  rw [← card_padInertia v]
  exact Nat.card_pos

lemma padCenter_card (v : FinEmb K p) :
    Nat.card (𝓞 K ⧸ padCenter v) = p.val ^ padF K p := by
  unfold padF
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ (padCenter v) Gal(K/ℚ), ← padBase_card p]
  exact (Ideal.cardQuot_pow_inertiaDeg (padBase p) (padCenter v)).symm

open Polynomial

lemma powFixed_bound {R : Type*} [Field R] (q : ℕ) (hq : 1 < q)
    (h : ∀ x : R, x^q=x) : Finite R ∧ Nat.card R ≤ q := by
  classical
  let f : R[X] := X^q-X
  have hcover (x : R) : x ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.X_pow_sub_X_ne_zero hq)]
    simp [IsRoot.def,h]
  let : Fintype R := ⟨_,hcover⟩
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact le_trans (Multiset.toFinset_card_le _) ((card_roots' f).trans
    (Polynomial.natDegree_X_pow_sub_X hq).le)


lemma Unram.orderOf_frobeniusAt (h : Unram K p) (v : FinEmb K p) :
    orderOf (frobeniusAt v) = padF K p := by
  let := Ideal.Quotient.field (padCenter v)
  apply le_antisymm
  · apply orderOf_le_of_pow_eq_one padF_pos
    apply (unram_iff_inertia v).mp h
    apply (mem_padInertia ..).mp
    intro x
    change _ ∈ padCenter v
    rw [← Ideal.Quotient.eq, pad_frob_iter, ← padCenter_card v]
    let := Fintype.ofFinite (𝓞 K ⧸ padCenter v)
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card _
  · rw [← Nat.pow_le_pow_iff_right p.prop.one_lt, ← padCenter_card v]
    refine (powFixed_bound _ (one_lt_pow₀ p.prop.one_lt (orderOf_pos _).ne') ?_).2
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← pad_frob_iter, pow_orderOf_eq_one, one_smul]

end Conjectures.Bsd.ShaAvBridgeV1.RC


/-! ## Source: OAI.NumberTheory.RankCircuits.Place.Uniformizer -/

/-! # Uniformizers -/

section

noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.RC
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open Real

def padRadius (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : ℝ :=
  exp (-log p.val / padE K p)

lemma padRadius_pos : 0 < padRadius K p := exp_pos _

variable [IsGalois ℚ K]

lemma padRadius_lt : padRadius K p < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (log_pos (by exact_mod_cast p.prop.one_lt)))
    (by exact_mod_cast (padE_pos (K := K) (p := p))))

lemma padRadius_pow : padRadius K p ^ padE K p = ‖(p.val : Cp p)‖ := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have he : (padE K p : ℝ) ≠ 0 := by exact_mod_cast (padE_pos (K := K) (p := p)).ne'
  rw [padRadius, ← exp_nat_mul, mul_div_cancel₀ _ he, exp_neg, exp_log, cp_norm_p]
  exact_mod_cast p.prop.pos


lemma padCenter_factor (v : FinEmb K p) :
    ∃ I, Ideal.span {(p.val : 𝓞 K)} = padCenter v ^ padE K p * I ∧ ¬ I ≤ padCenter v := by
  haveI : (padCenter v).IsPrime := RingHom.ker_isPrime _
  haveI : (padCenter v).LiesOver (padBase p) :=
    ⟨by ext x; simp [padBase, Ideal.mem_span_singleton, mem_padCenter, cp_norm_int_lt]⟩
  have m : (padBase p).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p.val : 𝓞 K)} := by
    simp [padBase, Ideal.map_span]
  have hn : (padBase p).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by rw [m]; simp [p.prop.ne_zero]
  have hu : ¬ IsUnit (padCenter v) := by rw [Ideal.isUnit_iff]; exact Ideal.IsPrime.ne_top inferInstance
  rw [padE, Ideal.ramificationIdxIn_eq_ramificationIdx _ (padCenter v) Gal(K/ℚ),
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hn, ← m]
  simp only [← Ideal.dvd_iff_le]
  exact (FiniteMultiplicity.of_not_isUnit hu hn).exists_eq_pow_mul_and_not_dvd

lemma le_padRadius_int (v : FinEmb K p) (x : 𝓞 K) (hx : x ∈ padCenter v) :
    ‖v x‖ ≤ padRadius K p := by
  obtain ⟨I,hi,hn⟩ := padCenter_factor v
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ I, y ∉ padCenter v := Set.not_subset.mp hn
  rw [mem_padCenter, not_lt] at hy'
  have hz : x ^ padE K p * y ∈ Ideal.span {(p.val : 𝓞 K)} :=
    hi.symm ▸ Ideal.mul_mem_mul (Ideal.pow_mem_pow hx _) hy
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hz
  apply le_of_pow_le_pow_left₀ (padE_pos (K := K) (p := p)).ne' padRadius_pos.le
  rw [padRadius_pow]
  have h := congrArg (fun t : 𝓞 K => ‖v t‖) hz
  simp [norm_mul] at h
  calc
    _ ≤ _ * ‖v y‖ := le_mul_of_one_le_right (by positivity) hy'
    _ ≤ _ := h.le.trans (mul_le_of_le_one_right (norm_nonneg _) (finEmb_norm_le_one ..))

lemma exists_uniform_int (v : FinEmb K p) :
    ∃ x : 𝓞 K, ‖v x‖ = padRadius K p := by
  by_contra! hn
  have h : ∀ n : ℕ, n ≠ 0 → ∀ x ∈ padCenter v ^ n, ‖v (x : 𝓞 K)‖ < padRadius K p ^ n := by
    intro n hp
    induction n, Nat.pos_of_ne_zero hp using Nat.le_induction with
    | base => simpa only [pow_one] using fun x hx => (le_padRadius_int v x hx).lt_of_ne (hn x)
    | succ n hp ih =>
      rw [pow_succ, pow_succ]
      intro x hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro y hy z hz
        have := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (ih (by omega) y hy)
          (le_padRadius_int v z hz) (norm_nonneg _) padRadius_pos
        simpa [norm_mul] using this
      · intro y z h₁ h₂
        change ‖v (↑y + ↑z)‖ < _
        rw [map_add]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..) (max_lt h₁ h₂)
  obtain ⟨I,hi,_⟩ := padCenter_factor v
  have m : (p.val : 𝓞 K) ∈ padCenter v ^ padE K p :=
    (Ideal.mul_le_left (J := I)) (by rw [← hi]; exact Ideal.mem_span_singleton_self _)
  simpa [padRadius_pow] using h _ padE_pos.ne' _ m

lemma le_padRadius (v : FinEmb K p) {x : K} (hx : ‖v x‖ < 1) :
    ‖v x‖ ≤ padRadius K p := by
  obtain ⟨y,hy,_⟩ := weak_single v x hx.le (fun _ => padRadius K p) (fun _ => padRadius_pos)
  have hy' : y ∈ padCenter v := by
    rw [mem_padCenter, ← sub_add_cancel (v y) (v x)]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..)
      (max_lt ((hy v rfl).trans padRadius_lt) hx)
  rw [← sub_add_cancel (v x) (v y)]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_sub_rev]
  exact max_le (hy v rfl).le (le_padRadius_int v y hy')

lemma Unram.le_inv_p (h : Unram K p) (v : FinEmb K p) {x : K} (hx : ‖v x‖ < 1) :
    ‖v x‖ ≤ (p.val : ℝ)⁻¹ := by
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [← cp_norm_p, ← padRadius_pow (K := K), unram_iff_padE.mp h, pow_one]
  exact le_padRadius v hx


lemma cp_norm_eq_of_sub_lt {x y : Cp p} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  apply le_antisymm
  · rw [← sub_add_cancel x y]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h.le le_rfl)
  · have h' := IsUltrametricDist.norm_add_le_max (y - x) x
    rw [sub_add_cancel, norm_sub_rev] at h'
    exact (le_max_iff.mp h').resolve_left h.not_ge

lemma exists_uniform_all (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes) :
    ∃ x : 𝓞 K, ∀ v : FinEmb K p, ‖v x‖ = padRadius K p := by
  let f (u : AbsoluteValue K ℝ) := Classical.epsilon fun x : 𝓞 K => u x = padRadius K p
  have hf (v : FinEmb K p) : ‖v (f (padAV v))‖ = padRadius K p :=
    Classical.epsilon_spec (exists_uniform_int v)
  obtain ⟨x,hx⟩ := weak_int (fun v : FinEmb K p => f (padAV v)) (by intros _ _ h; rw [h])
    (fun _ => finEmb_norm_le_one ..) _ (fun _ => padRadius_pos (K := K) (p := p))
  exact ⟨x, fun v => (cp_norm_eq_of_sub_lt ((hx v).trans_eq (hf v).symm)).trans (hf v)⟩

end Conjectures.Bsd.ShaAvBridgeV1.RC


/-! ## Source: OAI.NumberTheory.RankCircuits.Place.Split -/

/-! # Arbitrarily large completely split primes by the product formula -/

section

noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.RC
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open Real Topology IntermediateField

lemma exists_integral_primitive (K : Type*) [Field K] [NumberField K] :
    ∃ t : 𝓞 K, (t : K) ≠ 0 ∧ ℚ⟮(t : K)⟯ = ⊤ := by
  obtain ⟨a,ha⟩ := Field.exists_primitive_element ℚ K
  by_cases h : a = 0
  · exact ⟨1, by simp, top_unique (ha ▸ adjoin_simple_le_iff.mpr (h ▸ zero_mem _))⟩
  obtain ⟨n,hn,hi⟩ := integral_multiple a
  have hn' : (n : K) ≠ 0 := by exact_mod_cast hn
  refine ⟨⟨_,hi⟩, mul_ne_zero hn' h, ?_⟩
  change ℚ⟮(n : K) * a⟯ = ⊤
  apply top_unique
  rw [← ha, adjoin_simple_le_iff]
  simpa only [mul_div_cancel_left₀ a hn'] using div_mem (mem_adjoin_simple_self ℚ ((n:K)*a)) (intCast_mem _ n)

lemma center_of_large (x : 𝓞 K) (h : ∀ σ : Arch K, 1 < ‖σ x‖) :
    ∃ (p : Nat.Primes) (v : FinEmb K p), ‖v x‖ < 1 := by
  by_contra! hn
  have hz := psum_log (x : K)
  rw [psum_finite ∅] at hz
  · rw [Finset.sum_empty, add_zero] at hz
    exact (div_pos (Finset.sum_pos (fun σ _ => log_pos (h σ)) Finset.univ_nonempty) (Nat.cast_pos.mpr (finrank_pos (R := ℚ) (M := K)))).ne' hz
  · intro p _ v
    simp only [place_fin_abs, (finEmb_norm_le_one v x).antisymm (hn p v), log_one]

lemma center_outside (t : 𝓞 K) (ht : (t : K) ≠ 0) (s : Finset Nat.Primes) :
    ∃ (p : Nat.Primes), p ∉ s ∧ ∃ (v : FinEmb K p) (m : ℤ), cpResEmb v ((m:𝓞 K) * t) = 1 := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ σ : Arch K, 2 < n * ‖σ (finRad s * t)‖ := by
    rw [eventually_all]
    intro σ
    have hp : 0 < ‖σ (finRad s * t)‖ :=
      norm_pos_iff.mpr ((map_ne_zero σ).mpr (mul_ne_zero (by exact_mod_cast finRad_ne s) ht))
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually (eventually_gt_atTop _)
  obtain ⟨n,hn⟩ := h.exists
  let m := (n : ℤ) * finRad s
  obtain ⟨p,v,hv⟩ := center_of_large ((m:𝓞 K) * t - 1) (by
    intro σ
    change 1 < ‖σ ((m : K) * t - 1)‖
    rw [map_sub, map_one]
    apply lt_of_lt_of_le _ (norm_sub_norm_le ..)
    simp only [m, Int.cast_mul, Int.cast_natCast, mul_assoc, norm_one]
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    linarith [hn σ])
  have hz : cpResEmb v ((m:𝓞 K) * t - 1) = 0 := (mem_padCenter ..).mpr hv
  rw [map_sub, map_one, sub_eq_zero] at hz
  refine ⟨p, fun hp => ?_, v,m,hz⟩
  have h : (p.val : ℤ) ∣ m := dvd_mul_of_dvd_right ((p_dvd_rad _).mpr hp) _
  have : CharP (cpRes p) p.val := cpRes_charP p
  have : (m : cpRes p) = 0 := CharP.intCast_eq_zero_iff _ p.val m |>.mpr h
  simp [this] at hz

lemma cofinite_prime_gt (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val := by
  have h : ∀ᶠ m in cofinite, n < m := by simp [eventually_cofinite]; exact Set.finite_Iic _
  exact Subtype.val_injective.tendsto_cofinite.eventually h

lemma exists_frob_trivial (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ v : FinEmb K p, frobeniusAt v = 1 := by
  obtain ⟨t,hne,ht⟩ := exists_integral_primitive K
  have h : ∀ᶠ p in cofinite, ∀ (σ : Gal(K/ℚ)) (v : FinEmb K p),
      cpResEmb v (σ • t) = cpResEmb v t → σ = 1 := by
    rw [eventually_all]
    intro σ
    by_cases e : σ t = t
    · have h := (Field.primitive_element_iff_algHom_eq_of_eval ℚ K (Normal.splits inferInstance)
          (t : K) σ.toAlgHom).mp ht (1 : K →ₐ[ℚ] K) e
      have : σ = 1 := by ext x; exact DFunLike.congr_fun h x
      simp [this]
    · have h := cofinite_abs_eq_one (sub_ne_zero.mpr e)
      rw [cofinite_place, cofinite_finPlace] at h
      filter_upwards [h] with p hp v he
      exfalso; apply (cpResEmb_eq _ _ _ |>.mp he).ne
      exact (map_sub v _ _) ▸ hp v
  obtain ⟨s,hs⟩ := out_finset ((cofinite_prime_gt n).and h)
  obtain ⟨p,hp,v,m,hm⟩ := center_outside t hne s
  refine ⟨p,(hs p hp).1,v,(hs p hp).2 _ v ?_⟩
  let x := (m : 𝓞 K) * t
  have he : cpResEmb v (frobeniusAt v • x - x ^ p.val) = 0 :=
    (padAV_smul_pow _ _ _ p.prop.ne_zero).mpr (pad_frob_spec v) x
  rw [map_sub, sub_eq_zero, map_pow, hm, one_pow] at he
  have em : frobeniusAt v • (m : 𝓞 K) = (m : 𝓞 K) := map_intCast (MulSemiringAction.toAlgHom ℤ _ (frobeniusAt v)) m
  simp only [x, smul_mul', em, map_mul, map_intCast] at he hm
  exact mul_left_cancel₀ (left_ne_zero_of_mul (hm ▸ one_ne_zero)) (he.trans hm.symm)


lemma exists_split_galois (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ (v : FinEmb K p) (ρ : 𝓞 K →+* ZMod p.val),
      ∀ x : 𝓞 K, ‖v x - (ρ x).val‖ < 1 := by
  obtain ⟨p,hp,v,hv⟩ := exists_frob_trivial K n
  haveI : (padCenter v).IsMaximal :=
    Ideal.IsPrime.isMaximal (RingHom.ker_isPrime _) (padCenter_ne v)
  haveI : NeZero p.val := ⟨p.prop.ne_zero⟩
  letI : Field (𝓞 K ⧸ padCenter v) := Ideal.Quotient.field _
  letI : Fintype (𝓞 K ⧸ padCenter v) := Fintype.ofFinite _
  let q : 𝓞 K →+* (𝓞 K ⧸ padCenter v) := Ideal.Quotient.mk _
  have : CharP (𝓞 K ⧸ padCenter v) p.val := by
    rw [CharP.charP_iff_prime_eq_zero p.prop, ← map_natCast q]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa [mem_padCenter] using cp_p_lt p
  have hcard : Nat.card (𝓞 K ⧸ padCenter v) = p.val := by
    apply le_antisymm
    · refine (powFixed_bound _ p.prop.one_lt ?_).2
      intro y
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
      simpa [hv] using (pad_frob_iter v 1 x).symm
    · rw [padCenter_card v]
      exact Nat.le_self_pow padF_pos.ne' _
  let e := ZMod.ringEquiv (𝓞 K ⧸ padCenter v) (n := p.val)
    (by simpa [Nat.card_eq_fintype_card] using hcard)

  let ρ := e.symm.toRingHom.comp q
  refine ⟨p,hp,v,ρ,fun x => ?_⟩
  have he : q x = q (ρ x).val := by
    apply e.symm.injective
    rw [map_natCast, map_natCast, ZMod.natCast_zmod_val]
    rfl
  generalize (ρ x).val = r at he ⊢
  have hr : ((r : 𝓞 K) : K) = r := map_natCast (algebraMap _ _) _
  have h := (mem_padCenter ..).mp (Ideal.Quotient.eq.mp he)
  change ‖v (↑x - ((r : 𝓞 K) : K))‖ < 1 at h
  rwa [hr,map_sub,map_natCast] at h

lemma pad_exists_split (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ (v : FinEmb K p) (ρ : 𝓞 K →+* ZMod p.val),
      ∀ x : 𝓞 K, ‖v x - (ρ x).val‖ < 1 := by
  let L := ↥(normalClosure ℚ K ℂ)
  let a : K →ₐ[ℚ] L := (normalClosure.algHomEquiv ..).symm (IsAlgClosed.lift ..)
  let b : 𝓞 K →+* 𝓞 L := (a.toRingHom.comp (algebraMap _ _)).codRestrict _ (fun x =>
    x.prop.map (a.restrictScalars ℤ))
  have : NumberField L := { }
  have h : IsNormalClosure ℚ K L :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have : Normal ℚ L := h.normal
  have : IsGalois ℚ L := by constructor
  obtain ⟨p,hp,v,ρ,h⟩ := exists_split_galois L n
  exact ⟨p,hp,v.comp a.toRingHom,ρ.comp b,fun x => h (b x)⟩

end Conjectures.Bsd.ShaAvBridgeV1.RC


/-! ## Source: OAI.NumberTheory.RankCircuits.Place.Complete -/

/-! # Adelic approximation, completing Place API -/

section

noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.RC
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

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
  obtain ⟨x,hx⟩ := weak_fin (fun v => b (.fin v)) (fun _ _ => hb')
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
    exact (finPlace_ultra v _ _).trans (max_le (t.prop v) (hx v))

end AdFrame

theorem placeAPI : PlaceAPI where
  approx := AdFrame.approx
  unram_iff := unram_iff_inertia
  unram_norm := Unram.le_inv_p
  frobeniusAt_spec := pad_frob_spec
  eq_frobeniusAt := pad_frob_unique
  frobeniusAt_norm {K _ _ _ p} v x := by
    have he := padCongr_norm (v := v) (w := v.comp (frobeniusAt v)) p.prop.ne_zero
      (fun y => pad_frob_spec v y (finEmb_norm_le_one v y))
    exact congrArg (fun u : AbsoluteValue K ℝ => u x) he
  diffLog_le _ _ _ _ _ := PadTrace.diff_bound
  rdLog_le _ _ _ _ := PadTrace.rd_bound
  exists_split := pad_exists_split

end Conjectures.Bsd.ShaAvBridgeV1.RC

