import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.SchwarzInterpolation
import Mathlib.Data.Sym.Card
import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.ZeroStatement
import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.ZeroObstruction

-- HeightGrid

/-
SPDX-License-Identifier: Apache-2.0
The first two lemmas are adapted from Matveev/Liouville.lean in
lean-matveev-theorem v0.2.0 by Javier Cobos del Álamo and contributors.
https://github.com/jcobosmeta/lean-matveev-theorem
-/

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.HeightGrid
open NumberField Height Real
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- The logarithm of `|σ x|` is at most the (relative) logarithmic height of `x`. -/
theorem log_norm_le_logHeight₁ (σ : K →+* ℂ) (x : K) : log ‖σ x‖ ≤ logHeight₁ x := by
  set w := InfinitePlace.mk σ
  have hw : w x = ‖σ x‖ := InfinitePlace.apply σ x
  calc log ‖σ x‖ ≤ log⁺ (w x) := by rw [← hw]; exact le_max_right _ _
    _ ≤ w.mult * log⁺ (w x) := le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
    _ ≤ ∑ v : InfinitePlace K, v.mult * log⁺ (v x) :=
        Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * log⁺ (v x))
          (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
    _ ≤ (∑ v : InfinitePlace K, v.mult * log⁺ (v x)) + ∑ᶠ v : FinitePlace K, log⁺ (v x) :=
        le_add_of_nonneg_right (finsum_nonneg fun _ ↦ posLog_nonneg)
    _ = logHeight₁ x := (NumberField.logHeight₁_eq x).symm

/-- **Liouville's inequality.** For `x ∈ K` and a complex embedding `σ`,
`− D h(x) ≤ log |σ x|`. (Meaningful for `x ≠ 0`; for `x = 0` both sides are `0`
because of the junk value `log 0 = 0`.) -/
theorem neg_logHeight₁_le_log_norm (σ : K →+* ℂ) (x : K) :
    -logHeight₁ x ≤ log ‖σ x‖ := by
  have h := log_norm_le_logHeight₁ σ x⁻¹
  rw [map_inv₀, norm_inv, log_inv, logHeight₁_inv] at h
  linarith

def width (H : ℝ) := ⌊4 * exp H ^ 2⌋₊ + 1

def index (H x : ℝ) : Fin (width H) :=
  ⟨min ⌊2 * exp H * (x + exp H)⌋₊ ⌊4 * exp H ^ 2⌋₊, Nat.lt_succ_of_le (min_le_right _ _)⟩

lemma index_bounds {H x : ℝ} (hx : |x| ≤ exp H) :
    ((index H x).val:ℝ) ≤ 2 * exp H * (x + exp H) ∧
    2 * exp H * (x + exp H) < ((index H x).val:ℝ) + 1 := by
  obtain ⟨hx1,hx2⟩ := abs_le.mp hx
  have h0 : 0 ≤ 2 * exp H * (x + exp H) :=
    mul_nonneg (by positivity) (by linarith)
  have h1 : 2 * exp H * (x + exp H) ≤ 4 * exp H ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hx2 (exp_pos H).le]
  unfold index
  simp only [min_eq_left (Nat.floor_mono h1)]
  exact ⟨Nat.floor_le h0,Nat.lt_floor_add_one _⟩

lemma same_index {H x y : ℝ} (hx : |x| ≤ exp H) (hy : |y| ≤ exp H)
    (he : index H x = index H y) : 2 * exp H * |x-y| < 1 := by
  have h := index_bounds hx
  rw [he] at h
  rw [← abs_of_pos (show 0 < 2 * exp H by positivity),← abs_mul,abs_lt]
  constructor <;> linarith [index_bounds hy]

def grid (σ : K →+* ℂ) (H : ℝ) (x : K) := (index H (σ x).re, index H (σ x).im)

lemma radius (σ : K →+* ℂ) {H : ℝ} {x : K} (hx : logHeight₁ x ≤ H) :
    ‖σ x‖ ≤ exp H := by
  by_cases h : σ x = 0
  · simpa [h] using (exp_pos H).le
  exact (log_le_iff_le_exp (norm_pos_iff.mpr h)).mp ((log_norm_le_logHeight₁ σ x).trans hx)

theorem grid_eq (σ : K →+* ℂ) {H : ℝ} {x y : K}
    (hx : logHeight₁ x ≤ H) (hy : logHeight₁ y ≤ H) (hd : logHeight₁ (x-y) ≤ H)
    (he : grid σ H x = grid σ H y) : x = y := by
  have h1 := same_index ((Complex.abs_re_le_norm _).trans (radius σ hx))
    ((Complex.abs_re_le_norm _).trans (radius σ hy)) (congrArg Prod.fst he)
  have h2 := same_index ((Complex.abs_im_le_norm _).trans (radius σ hx))
    ((Complex.abs_im_le_norm _).trans (radius σ hy)) (congrArg Prod.snd he)
  have h3 := mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im (σ (x-y)))
    (exp_pos H).le
  by_contra hne
  have hn : σ (x-y) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (sub_ne_zero.mpr hne)
  have h4 : exp (-H) ≤ ‖σ (x-y)‖ := (le_log_iff_exp_le (norm_pos_iff.mpr hn)).mp
    ((neg_le_neg hd).trans (neg_logHeight₁_le_log_norm σ _))
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)] at h4
  rw [map_sub,Complex.sub_re,Complex.sub_im] at h3
  rw [map_sub] at h4
  linarith only [h1,h2,h3,h4]

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.HeightGrid

-- Siegel

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset HeightGrid
noncomputable section
variable {K : Type} [Field K] [NumberField K] {I κ : Type} [Fintype I] [Fintype κ]

lemma log_width_le {H : ℝ} (hH : 0 ≤ H) : log (width H) ≤ log 5 + 2*H := by
  have h0 : 0 < width H := Nat.succ_pos _
  have h1 : 1 ≤ exp H := one_le_exp_iff.mpr hH
  rw [← show log (exp H ^ 2) = 2*H by rw [Real.log_pow, log_exp]; norm_num,
    ← Real.log_mul (by norm_num) (by positivity)]
  apply log_le_log (by exact_mod_cast h0)
  rw [width,Nat.cast_add,Nat.cast_one]
  nlinarith [Nat.floor_le (show 0 ≤ 4 * exp H ^ 2 by positivity)]

lemma grid_count {H : ℝ} {C : ℕ} (hH : 0 ≤ H)
    (h : 2 * (log 5 + 2*H) * Fintype.card I < log (C+1:ℝ) * Fintype.card κ) :
    (width H * width H) ^ Fintype.card I < (C+1)^Fintype.card κ := by
  have h0 : 0 < width H := Nat.succ_pos _
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [← Real.log_lt_log_iff (by positivity) (by positivity)]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Real.log_pow,
    Real.log_mul (Nat.cast_ne_zero.mpr h0.ne') (Nat.cast_ne_zero.mpr h0.ne')]
  nlinarith [mul_le_mul_of_nonneg_left (log_width_le hH) (Nat.cast_nonneg (Fintype.card I) (α := ℝ))]

def rowSum (a : I → κ → K) (c : κ → ℤ) (i : I) := ∑ b, (c b:K) * a i b

/-- An integer solution from a uniform bound on the relative height of row sums. -/
theorem siegel_height (a : I → κ → K) {H : ℝ} {C : ℕ} (hH : 0 ≤ H)
    (h : 2 * (log 5 + 2*H) * Fintype.card I < log (C+1:ℝ) * Fintype.card κ)
    (hh : ∀ c : κ → ℤ, (∀ b, |(c b:ℝ)| ≤ C) → ∀ i, logHeight₁ (rowSum a c i) ≤ H) :
    ∃ c : κ → ℤ, c ≠ 0 ∧ (∀ b, |(c b:ℝ)| ≤ C) ∧ ∀ i, rowSum a c i = 0 := by
  classical
  let σ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom
  let vec (x : κ → Fin (C+1)) : κ → ℤ := fun b ↦ (x b).val
  let f (x : κ → Fin (C+1)) (i : I) := grid σ H (rowSum a (vec x) i)
  have hc : Fintype.card (I → Fin (width H) × Fin (width H)) <
      Fintype.card (κ → Fin (C+1)) := by
    simpa only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] using
      grid_count (I := I) (κ := κ) hH h
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have hv (z : κ → Fin (C+1)) (b : κ) : 0 ≤ (vec z b:ℝ) ∧ (vec z b:ℝ) ≤ C := by
    unfold vec
    push_cast
    exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Nat.le_of_lt_succ (z b).isLt)⟩
  have hv' (z : κ → Fin (C+1)) (b : κ) : |(vec z b:ℝ)| ≤ C := by
    rw [abs_of_nonneg (hv z b).1]
    exact (hv z b).2
  let c := vec x - vec y
  have hb (b : κ) : |(c b:ℝ)| ≤ C := by
    simp only [c,Pi.sub_apply,Int.cast_sub,abs_le]
    constructor <;> linarith [hv x b,hv y b]
  refine ⟨c,fun hz ↦ hne ?_,hb,fun i ↦ ?_⟩
  · funext b
    apply Fin.ext
    exact Int.ofNat_inj.mp (congrFun (sub_eq_zero.mp hz) b)
  · have heq : rowSum a c i = rowSum a (vec x) i - rowSum a (vec y) i := by
      simp only [rowSum,c,Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib]
    rw [heq]
    exact sub_eq_zero.mpr (grid_eq σ (hh _ (hv' x) i) (hh _ (hv' y) i)
      (heq ▸ hh c hb i) (congrFun he i))

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- MomentRows

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real Height Finset
noncomputable section
variable {ι κ : Type} [DecidableEq ι] {t a : ι → ℤ} {B D : ℝ}
    {K : Type} [Field K]

def padded (t : ι → ℤ) (j : ι) (a : ι → ℤ) (i : ι) :=
  if i = j then 1 else direction t j a i

def rowWeight (t : ι → ℤ) (j : ι) (a : ι → ℤ) (w : Multiset ι) :=
  (w.map (padded t j a)).prod

lemma rowWeight_le (ht : ∀ i, |(t i:ℝ)| ≤ B) (ha : ∀ i, |(a i:ℝ)| ≤ D) (h : 1 ≤ 2*B*D)
    (j : ι) (w : Multiset ι) : |(rowWeight t j a w:ℝ)| ≤ (2*B*D)^w.card := by
  induction w using Multiset.induction_on with
  | empty => simp [rowWeight]
  | @cons i w ih =>
    rw [show rowWeight t j a (i ::ₘ w) = padded t j a i * rowWeight t j a w by
      simp [rowWeight],Int.cast_mul,abs_mul,Multiset.card_cons,pow_succ']
    refine mul_le_mul ?_ ih (abs_nonneg _) (zero_le_one.trans h)
    rw [padded]
    split
    · simpa
    · exact direction_abs_le (a := fun _ : Unit ↦ a) (b := ()) ht ha j i

theorem moments_of_rows {A : Finset κ} {a : κ → ι → ℤ} {c : κ → K} {k : ℕ} {j : ι}
    (h : ∀ w : Sym ι k, ∑ b ∈ A, c b * (rowWeight t j (a b) w.val:K) = 0) :
    Moments A c a t j (k+1) := by
  intro d hd z
  by_cases hz : ∃ i, z i = j
  · obtain ⟨i,hi⟩ := hz
    refine sum_eq_zero fun b _ ↦ ?_
    rw [prod_eq_zero (mem_univ i) (by simp [direction,hi,mul_comm]),mul_zero]
  push Not at hz
  let w : Sym ι k := ⟨(univ : Finset (Fin d)).val.map z + Multiset.replicate (k-d) j,by
    rw [Multiset.card_add,Multiset.card_map,Multiset.card_replicate,← Finset.card_def,
      card_univ,Fintype.card_fin]
    omega⟩
  refine Eq.trans (sum_congr rfl fun b _ ↦ ?_) (h w)
  have he : rowWeight t j (a b) w.val = ∏ i, direction t j (a b) (z i) := by
    simp only [w,rowWeight,Multiset.map_add,Multiset.map_map,Multiset.map_replicate,
      Multiset.prod_add,Multiset.prod_replicate,← prod_eq_multiset_prod]
    simp [padded,hz]
  rw [he,Int.cast_prod]

variable [Fintype ι]

def auxRow (u : ι → K) (a : κ → ι → ℤ) (t : ι → ℤ) (j : ι) (M N k : ℕ)
    (r : Fin N × Sym ι k) (b : κ) : K :=
  (rowWeight t j (a b) r.2.val:K) * node u (a b) (M * r.1.val)

theorem auxRow_vanish [Fintype κ] {u : ι → K} {a : κ → ι → ℤ} {j : ι}
    {c : κ → ℤ} {M N k : ℕ} (h : ∀ r, rowSum (auxRow u a t j M N k) c r = 0) (n : ℕ)
    (hn : n < N) : Moments univ (atNode u c a (M*n)) a t j (k+1) := by
  apply moments_of_rows
  intro w
  refine Eq.trans (sum_congr rfl fun b _ ↦ ?_) (h (⟨n,hn⟩,w))
  simp only [atNode,auxRow]
  ring

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- InitialPolynomial

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real Height Finset
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    {K : Type} [Field K] [NumberField K] {u : ι → K}
    {a : κ → ι → ℤ} {t : ι → ℤ} {B D : ℝ} {C N k p r : ℕ}

def costAt (M : ℕ) (u : ι → K) (L R : ι → ℕ)
    (J : ℕ) (C B D : ℝ) (k n : ℕ) :=
  weightCost (Module.finrank ℚ K) J C B D k + (M * n : ℕ) * boxCost u L R

omit [DecidableEq ι] in
lemma boxCost_nonneg (u : ι → K) (L R : ι → ℕ) : 0 ≤ boxCost u L R :=
  sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (zero_le_logHeight₁ _)

theorem height_auxRow (M : ℕ) (hu : ∀ i, u i ≠ 0)
    (L R : ι → ℕ) (ha : ∀ b i, -(R i : ℤ) ≤ a b i ∧ a b i ≤ (L i : ℤ))
    (hD : 1 ≤ D) (ha' : ∀ b i, |(a b i:ℝ)| ≤ D)
    (hB : 1 ≤ B) (ht : ∀ i, |(t i:ℝ)| ≤ B) (j : ι)
    (hC : 1 ≤ C) (c : κ → ℤ) (hc : ∀ b, |(c b:ℝ)| ≤ C) (w : Fin N × Sym ι k) :
    logHeight₁ (rowSum (auxRow u a t j M N k) c w) ≤
      costAt M u L R (Fintype.card κ) C B D k w.1.val := by
  let c' := fun b ↦ c b * rowWeight t j (a b) w.2.val
  have he : rowSum (auxRow u a t j M N k) c w =
      rawValue u univ c' a (M*w.1.val) := by
    refine sum_congr rfl fun b _ ↦ ?_
    simp only [auxRow,c',Int.cast_mul,node,mul_assoc]
  rw [he]
  refine (raw_height hu c' L R (fun b _ ↦ ha b) (M*w.1.val)).trans
    (add_le_add ?_ le_rfl)
  have h1 : 1 ≤ 2*B*D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hB) hD
  have hC' : 1 ≤ (C:ℝ) := by exact_mod_cast hC
  have hc' (b) (_ : b ∈ univ) : |(c' b:ℝ)| ≤ C * (2*B*D)^k := by
    rw [show c' b = c b * rowWeight t j (a b) w.2.val from rfl, Int.cast_mul,abs_mul]
    exact mul_le_mul (hc b) (by simpa only [w.2.property] using rowWeight_le ht (ha' b) h1 j w.2.val) (abs_nonneg _) (Nat.cast_nonneg _)
  have hlog := log_sum_coeff_le (c := c') univ_nonempty
    (one_le_mul_of_one_le_of_one_le hC' (one_le_pow₀ h1 (n := k))) hc'
  rw [card_univ,log_mul (by linarith : (C:ℝ) ≠ 0) (pow_ne_zero _ (by linarith)),log_pow] at hlog
  exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)

theorem initial_polynomial (M : ℕ) (hu : ∀ i, u i ≠ 0)
    (L R : ι → ℕ) (ha : ∀ b i, -(R i : ℤ) ≤ a b i ∧ a b i ≤ (L i : ℤ))
    (hD : 1 ≤ D) (ha' : ∀ b i, |(a b i:ℝ)| ≤ D)
    (hB : 1 ≤ B) (ht : ∀ i, |(t i:ℝ)| ≤ B) (j : ι)
    (hC : 1 ≤ C) (N k : ℕ)
    (hcount : let H := costAt M u L R (Fintype.card κ) C B D k N
              2 * (log 5 + 2*H) * (N * (Nat.choose (Fintype.card ι + k - 1) k) : ℕ) <
                log (C+1:ℝ) * Fintype.card κ) :
    ∃ c : κ → ℤ, c ≠ 0 ∧ (∀ b, |(c b:ℝ)| ≤ C) ∧
      ∀ n < N, Moments univ (atNode u c a (M * n)) a t j (k+1) := by
  let H := costAt M u L R (Fintype.card κ) C B D k N
  have hH : 0 ≤ H := by
    have := log_natCast_nonneg (Fintype.card κ)
    have := log_natCast_nonneg C
    have h1 := log_nonneg (show 1 ≤ 2*B*D from one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hB) hD)
    have := boxCost_nonneg u L R
    unfold H costAt weightCost
    positivity
  have hc : 2 * (log 5 + 2*H) * Fintype.card (Fin N × Sym ι k) <
      log (C+1:ℝ) * Fintype.card κ := by
    rw [Fintype.card_prod,Fintype.card_fin,Sym.card_sym_eq_choose]
    exact hcount
  obtain ⟨c,hne,hb,he⟩ := siegel_height (auxRow u a t j M N k) hH hc
    (fun c hc w ↦ (height_auxRow M hu L R ha hD ha' hB ht j hC c hc w).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mul_le_mul_left _ w.1.isLt.le)) (boxCost_nonneg u L R))))
  exact ⟨c,hne,hb,auxRow_vanish he⟩

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- BoxMap

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Matveev Finset NumberField
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    {A : Finset κ} {c : κ → K} {a : κ → ι → ℤ} {t : ι → ℤ} {j : ι} {m : ℕ}

theorem Moments.multi (h : Moments A c a t j m) (μ : ι → ℕ)
    (hj : μ j = 0) (hμ : ∑ i, μ i < m) :
    ∑ b ∈ A, c b * ∏ i ∈ univ.erase j, (direction t j (a b) i : K) ^ μ i = 0 := by
  let e : Fin (∑ i, μ i) ≃ Σ i, Fin (μ i) := (Fintype.equivFinOfCardEq
    (by simp : Fintype.card (Σ i, Fin (μ i)) = ∑ i, μ i)).symm
  refine Eq.trans (sum_congr rfl fun b _ ↦ ?_) (h _ hμ fun k ↦ (e k).1)
  have he := e.prod_comp (fun x : Σ i, Fin (μ i) ↦ (direction t j (a b) x.1:K))
  rw [Fintype.prod_sigma] at he
  simp only [prod_const,card_univ,Fintype.card_fin] at he
  rw [prod_erase univ (by rw [hj,pow_zero])]
  exact congrArg (c b * ·) he.symm

def degrees (a : ι → ℕ) : Option ι → ℕ
  | none => 0
  | some i => a i

omit [Fintype ι] [DecidableEq ι] in
lemma degrees_injective : Function.Injective (degrees (ι := ι)) :=
  fun _ _ h ↦ funext fun i ↦ congrFun h (some i)

def coeffBox (a : κ → ι → ℕ) (c : κ → ℤ) : (Option ι → ℕ) → ℂ :=
  Function.extend (degrees ∘ a) (fun b ↦ (c b : ℂ)) (fun _ ↦ 0)

lemma mem_expBox {a L : ι → ℕ} (h : ∀ i, a i ≤ L i) : degrees a ∈ expBox (degrees L) := by
  rw [expBox,Fintype.mem_piFinset]
  rintro (_|i)
  · simp [degrees]
  · exact mem_range.mpr (Nat.lt_succ_of_le (h i))

lemma coeffBox_ne {a : κ → ι → ℕ} {L : ι → ℕ} {c : κ → ℤ}
    (ha : Function.Injective a) (hL : ∀ b i, a b i ≤ L i) (hc : c ≠ 0) :
    ∃ k ∈ expBox (degrees L), coeffBox a c k ≠ 0 := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hc
  refine ⟨degrees (a b),mem_expBox (hL b), ?_⟩
  rw [coeffBox,← Function.comp_apply (f := degrees) (g := a), (degrees_injective.comp ha).extend_apply]
  exact Int.cast_ne_zero.mpr hb

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- ZeroValues

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Matveev Finset NumberField
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {K : Type} [Field K]
    {a : κ → ι → ℕ} {u : ι → K} {t : ι → ℤ} {j : ι} {m M n : ℕ}
    {L : ι → ℕ} {c : κ → ℤ} (σ : K →+* ℂ)

def castExp (a : κ → ι → ℕ) (b : κ) (i : ι) : ℤ := a b i

omit [DecidableEq ι] in
lemma map_node (b : κ) (n M : ℕ) :
    σ (node u (castExp a b) (M*n)) = ∏ i, (σ (u i)^M) ^ (n*a b i) := by
  simp only [node,castExp,zpow_natCast,map_pow,map_prod,← prod_pow]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← pow_mul,← pow_mul]
  ring_nf

omit [DecidableEq ι] in
lemma Independent.no_collision (hi : Independent u) (hM : 0 < M)
    (l : ι → ℤ) (x : ℕ) (hx : 0 < x)
    (h : (∏ j, (σ (u j)^M) ^ l j)^x = 1) : l = 0 := by
  by_contra hl
  apply monomial_not_root hi hl (M*x) (Nat.mul_pos hM hx)
  apply σ.injective
  rw [map_one, map_pow,map_prod,pow_mul,← prod_pow]
  refine Eq.trans ?_ h
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  rw [map_zpow₀,← zpow_natCast,← zpow_mul, mul_comm,zpow_mul,zpow_natCast]

theorem zeroVal_of_moments (ha : Function.Injective a) (hL : ∀ b i, a b i ≤ L i)
    (h : Moments univ (atNode u c (castExp a) (M*n)) (castExp a) t j m)
    (μ₀ : ℕ) (μ : ι → ℕ) (hj : μ j = 0) (hμ : μ₀ + ∑ i, μ i < m) :
    zeroVal t j (fun i ↦ σ (u i)^M) (degrees L) (coeffBox a c) μ₀ μ n = 0 := by
  unfold zeroVal
  by_cases h0 : μ₀ = 0
  swap
  · refine sum_eq_zero fun k hk ↦ ?_
    have hk0 : k none = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
      (mem_range.mp ((Fintype.mem_piFinset.mp hk) none)))
    rw [hk0,Nat.descFactorial_of_lt (Nat.pos_of_ne_zero h0),Nat.cast_zero]
    ring
  subst μ₀
  have he := congrArg σ (h.multi μ hj (by omega))
  rw [map_sum,map_zero] at he
  refine Eq.trans (Eq.symm (sum_of_injOn (degrees ∘ a)
    (degrees_injective.comp ha).injOn (fun b _ ↦ mem_expBox (hL b)) ?_ ?_)) he
  · intro k _ hk
    have hn : ¬∃ b, (degrees ∘ a) b = k := by
      rintro ⟨b,rfl⟩
      exact hk ⟨b,mem_univ _,rfl⟩
    rw [coeffBox,Function.extend_apply' _ _ _ hn]
    simp
  · intro b _
    rw [coeffBox,(degrees_injective.comp ha).extend_apply]
    simp only [Function.comp_apply,degrees,atNode,map_mul,map_node,map_prod,map_pow,map_intCast,
      Nat.descFactorial_zero,Nat.cast_one,mul_one,Nat.sub_zero,pow_zero,castExp,direction]
    simp only [mul_comm (a b j : ℤ) (t _)]
    ring

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Torus

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Matveev Finset NumberField
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {K : Type} [Field K] [NumberField K]
    {a : κ → ι → ℕ} {u : ι → K} {t : ι → ℤ} {j : ι} {M : ℕ}
    {L : ι → ℕ} {c : κ → ℤ} {X Y : ℕ → ℕ} {N m : ℕ}

structure Schedule (L : ι → ℕ) (X Y : ℕ → ℕ) (N m : ℕ) : Prop where
  xmono : ∀ i < Fintype.card ι, X (i + 1) ≤ X i
  ymono : ∀ i < Fintype.card ι, Y (i + 1) ≤ Y i
  xsum : ∑ i ∈ range (Fintype.card ι + 1), X i < N
  ysum : ∑ i ∈ range (Fintype.card ι + 1), Y i < m
  transverse : ∀ ν ≤ Fintype.card ι, ∀ S : Finset (Option ι), S.card = ν + 1 →
      (ν + 1).factorial * ∏ i ∈ S, degrees L i <
        (X ν + 1) * (Y ν + ν + 1 - (if ν = Fintype.card ι then 1 else 0)).choose
          (ν + 1 - (if ν = Fintype.card ι then 1 else 0))

def LatticeBound (t : ι → ℤ) (L : ι → ℕ) (X Y : ℕ → ℕ) : Prop :=
  ∃ (ν : ℕ) (l : Fin ν → ι → ℤ), 1 ≤ ν ∧ ν ≤ Fintype.card ι ∧
    LinearIndependent ℤ l ∧ t ∈ Submodule.span ℤ (Set.range l) ∧
    ∀ J : Fin ν ↪ ι,
      (X (ν-1) + 1) * (Y (ν-1) + (ν-1)).choose (ν-1) *
      (Matrix.det (Matrix.of fun i k ↦ l i (J k))).natAbs ≤
        ν.factorial * ∏ k, L (J k)

theorem torus_obstruction (hu : ∀ i, u i ≠ 0) (hi : Independent u) (hM : 0 < M)
    (hj : t j ≠ 0) (ha : Function.Injective a) (hL : ∀ b i, a b i ≤ L i)
    (hc : c ≠ 0) (hs : Schedule L X Y N m)
    (h : ∀ n < N, Moments univ (atNode u c (castExp a) (M*n)) (castExp a) t j m) :
    LatticeBound t L X Y := by
  classical
  let σ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom
  have hϑ (i) : σ (u i)^M ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff σ σ.injective).mpr (hu i))
  have hx := hs.xsum
  have hy := hs.ysum
  obtain ⟨ν,e,l,hν,hν',hl,ht,hmin⟩ := Zero.obstruction t j hj _ hϑ
    (hi.no_collision σ hM) (degrees L) (N-1) (m-1) X Y hs.xmono (by omega) hs.ymono
    (by omega) hs.transverse _ (coeffBox_ne ha hL hc)
    (fun n hn μ₀ μ hμ hμ' ↦ zeroVal_of_moments σ ha hL (h n (by omega))
      μ₀ μ hμ (by omega))
  by_cases he : e
  · obtain ⟨J,hJ⟩ := Zero.exists_minor l hl
    have h1 := hmin J
    simp only [Zero.codim,ite_eq_left he,degrees,zero_mul,mul_zero] at h1
    have hdet := Int.natAbs_pos.mpr hJ
    have hch := Nat.choose_pos (show ν + 1 - 1 ≤ Y (ν + 1 - 1) + (ν + 1 - 1) by omega)
    exact False.elim ((not_lt_of_ge h1) (by positivity))
  · refine ⟨ν,l,hν,hν',hl,ht,fun J ↦ ?_⟩
    simpa only [Zero.codim,ite_eq_right he,degrees,add_zero,one_mul] using hmin J

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- TranslateSupport

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Finset NumberField
variable {ι κ : Type} {K : Type} [Field K] {A : Finset κ} {c : κ → K}
    {a : κ → ι → ℤ} {t : ι → ℤ} {j : ι} {m : ℕ}

lemma Moments.first (h : Moments A c a t j m) (i : ι) :
    Moments A (fun b ↦ c b * (direction t j (a b) i:K)) a t j (m-1) := by
  intro k hk w
  have he := h (k+1) (by omega) (Fin.cons i w)
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ] at he
  simpa only [mul_assoc] using he

lemma Moments.translate (h : Moments A c a t j m) (e : ι → ℤ) :
    Moments A c (fun b ↦ a b + e) t j m := by
  intro k
  induction k generalizing c m with
  | zero =>
    intro hk w
    simpa using h 0 hk w
  | succ k ih =>
    intro hk w
    have h1 := ih (h.first (w 0)) (by omega) (fun l ↦ w l.succ)
    have h2 := ih h (by omega) (fun l ↦ w l.succ)
    have he (b : κ) : (direction t j (a b + e) (w 0) : K) =
        (direction t j (a b) (w 0) : K) + (direction t j e (w 0) : K) := by
      simp only [direction, Pi.add_apply,Int.cast_sub,Int.cast_mul,Int.cast_add]
      ring
    simp only [Fin.prod_univ_succ, he, add_mul,mul_add,sum_add_distrib]
    simp only [mul_assoc] at h1
    rw [h1,zero_add]
    have h3 := congrArg ((direction t j e (w 0):K) * ·) h2
    rw [mul_zero,mul_sum] at h3
    refine Eq.trans ?_ h3
    refine sum_congr rfl fun b _ ↦ ?_
    ring

variable [Fintype ι] {u : ι → K}

lemma node_add (hu : ∀ i, u i ≠ 0) (a e : ι → ℤ) (n : ℕ) :
    node u (a+e) n = node u a n * node u e n := by
  unfold node
  simp only [Pi.add_apply, zpow_add₀ (hu _),prod_mul_distrib,mul_pow]

theorem Moments.restore {c : κ → ℤ} {n : ℕ} (e : ι → ℤ)
    (hu : ∀ i, u i ≠ 0)
    (h : Moments A (atNode u c (fun b ↦ a b - e) n) (fun b ↦ a b - e) t j m) :
    Moments A (atNode u c a n) a t j m := by
  have h1 := h.translate e
  simp only [sub_add_cancel] at h1
  intro k hk w
  have he := congrArg (node u e n * ·) (h1 k hk w)
  rw [mul_zero,mul_sum] at he
  refine Eq.trans (sum_congr rfl fun b _ ↦ ?_) he
  unfold atNode
  have hn : node u (a b) n = node u (a b - e) n * node u e n := by
    rw [← node_add hu, sub_add_cancel]
  rw [hn]
  ring

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Auxiliary

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r s : ℕ}
    {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {B : ℝ}
    {κ : Type} [Fintype κ] [Nonempty κ]

/-- Data for the construction. The initial number of derivatives is k+1.
Each pair of successive values of N and m specifies one extrapolation. -/
structure Auxiliary (v : FinitePlace K) (u : Fin (s-1) → K) (B : ℝ) (p r : ℕ)
    (a : κ → Fin (s-1) → ℕ) (L : Fin (s-1) → ℕ) (X Y : ℕ → ℕ) where
  injective : Function.Injective a
  M : ℕ
  d : ℕ
  o : Fin (s-1) → ℕ
  offset : ∀ i, o i ≤ L i
  step : ∀ b, Step v p r M d (∏ i, u i ^ (castExp a b i - (o i:ℤ)))
  degree : ∀ b i, a b i ≤ L i
  D : ℝ
  degree_one : 1 ≤ D
  degree_bound : ∀ i, (L i : ℝ) ≤ D
  C : ℕ
  coeff_one : 1 ≤ C
  k : ℕ
  steps : ℕ
  N : ℕ → ℕ
  m : ℕ → ℕ
  start : m 0 = k+1
  count : let H := costAt M u L 0 (Fintype.card κ) C B D k (N 0)
          2 * (log 5 + 2*H) * (N 0 * Nat.choose (Fintype.card (Fin (s-1)) + k - 1) k : ℕ) <
            log (C+1:ℝ) * Fintype.card κ
  cost : ∀ i < steps, ∀ n < N (i+1), ∀ l < m (i+1),
      let H := costAt M u L 0 (Fintype.card κ) C B D l n
      H < (N i * (m i-l):ℕ) * (log (normQ v)/2) ∧
      H + errorCost v p (N i) (m i-l) ≤
        T s (Module.finrank ℚ K) (normQ v) (∏ j, logHeight₁ (u j)) B
  finish : Schedule L X Y (N steps) (m steps)

variable {a : κ → Fin (s-1) → ℕ} {L : Fin (s-1) → ℕ} {X Y : ℕ → ℕ}

theorem LocalForm.obstruction (h : LocalForm (s := s) v u t B p r)
    (hsmall : ‖form v p r u t‖ <
      exp (-T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B))
    (P : Auxiliary (s := s) v u B p r a L X Y) : LatticeBound t L X Y := by
  obtain ⟨j,hj,hprop⟩ := h.propagate_many hsmall
  have hB := (window_ge s (show 0 < Module.finrank ℚ K from Module.finrank_pos)).trans h.large.le
  let E := fun i ↦ (P.o i:ℤ)
  let e := fun b ↦ castExp a b - E
  have hL (b i) : -(P.o i:ℤ) ≤ e b i ∧ e b i ≤ ((L-P.o) i:ℤ) := by
    have ha := P.degree b i
    have ho := P.offset i
    simp only [e,E,Pi.sub_apply,castExp]
    omega
  have hD (b i) : |(e b i:ℝ)| ≤ P.D := by
    have h1 := (Nat.cast_le (α := ℝ) |>.mpr (P.degree b i)).trans (P.degree_bound i)
    have h2 := (Nat.cast_le (α := ℝ) |>.mpr (P.offset i)).trans (P.degree_bound i)
    simp only [e,E,Pi.sub_apply,castExp,Int.cast_sub,Int.cast_natCast,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (a b i) (α := ℝ),Nat.cast_nonneg (P.o i) (α := ℝ)]
  have he : boxCost u (L-P.o) P.o = boxCost u L 0 := by
    refine sum_congr rfl fun i _ ↦ ?_
    simp [Nat.cast_sub (P.offset i)]
  obtain ⟨c,hne,hc,hinit⟩ := initial_polynomial P.M h.nonzero (L-P.o) P.o hL P.degree_one hD
    hB h.coeff j P.coeff_one (P.N 0) P.k (by unfold costAt; rw [he]; exact P.count)
  have hj' : t j ≠ 0 := by intro he; simp [he] at hj
  have hp := h.prime.pos
  have hfull : 0 < liftExp v p r :=
    Nat.mul_pos (Nat.sub_pos_of_lt (normQ_gt v)) (by positivity)
  obtain ⟨b⟩ := ‹Nonempty κ›
  have hM : 0 < P.M := Nat.pos_of_mul_pos_right
    (show 0 < P.M * P.d by rw [(P.step b).scale]; exact hfull)
  refine torus_obstruction h.nonzero h.indep hM hj' P.injective P.degree hne P.finish (fun n hn ↦ Moments.restore E h.nonzero ?_)
  suffices ∀ i ≤ P.steps, ∀ n < P.N i, Moments univ
      (atNode u c e (P.M * n)) e t j (P.m i) from
    this _ le_rfl n hn
  intro i
  induction i with
  | zero =>
    intro _
    rw [P.start]
    exact hinit
  | succ i ih =>
    intro hi n hn
    refine hprop univ c e (L-P.o) P.o P.C P.D P.M P.d (P.N i) (P.m i) n (P.m (i+1))
      univ_nonempty (P.step b).coprime (fun b _ ↦ P.step b) (fun b _ ↦ hL b)
      (by exact_mod_cast P.coeff_one) (fun b _ ↦ hc b) P.degree_one
      (fun b _ ↦ hD b) (ih (by omega)) ?_
    rw [card_univ,he]
    exact P.cost i hi n hn

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RankBounds

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset
variable {ι : Type} [Fintype ι] {t : ι → ℤ} {L : ι → ℕ} {X Y : ℕ → ℕ}

def minors {ν : ℕ} (l : Fin ν → ι → ℤ) (L : ι → ℕ) (X Y : ℕ → ℕ) : Prop :=
  ∀ J : Fin ν ↪ ι,
    (X (ν-1) + 1) * (Y (ν-1) + (ν-1)).choose (ν-1) *
    (Matrix.det (Matrix.of fun i k ↦ l i (J k))).natAbs ≤ ν.factorial * ∏ k, L (J k)

theorem Primitive.rank_one (ht : Primitive t) {l : Fin 1 → ι → ℤ}
    (hspan : t ∈ Submodule.span ℤ (Set.range l)) (hm : minors l L X Y) (i : ι) :
    (X 0 + 1) * (t i).natAbs ≤ L i := by
  obtain ⟨q,hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hspan
  rw [Fin.sum_univ_one] at hq
  have he (j) : q 0 * l 0 j = t j := congrFun hq j
  have hq' : (q 0).natAbs = 1 := by
    apply Nat.eq_one_of_dvd_one
    conv_rhs => rw [← show univ.gcd (fun i ↦ (t i).natAbs) = 1 from ht]
    refine dvd_gcd fun j _ ↦ ?_
    rw [← he j,Int.natAbs_mul]
    exact dvd_mul_right _ _
  let J : Fin 1 ↪ ι := ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  rw [← he i,Int.natAbs_mul,hq',one_mul]
  simpa [J,Matrix.det_fin_one,Fin.prod_univ_one] using! hm J

def fullCost (n : ℕ) (X Y : ℕ → ℕ) :=
  (X (n-1) + 1) * (Y (n-1) + (n-1)).choose (n-1)

theorem minors.full {l : Fin (Fintype.card ι) → ι → ℤ} (hm : minors l L X Y)
    (hl : LinearIndependent ℤ l) :
    fullCost (Fintype.card ι) X Y ≤ (Fintype.card ι).factorial * ∏ i, L i := by
  obtain ⟨J,hJ⟩ := Matveev.Zero.exists_minor l hl
  have hb := (Fintype.bijective_iff_injective_and_card J).mpr ⟨J.injective,Fintype.card_fin _⟩
  have he : ∏ k, L (J k) = ∏ i, L i := (Equiv.ofBijective J hb).prod_comp L
  refine (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hJ)).trans ((hm J).trans_eq ?_)
  rw [he]

def Interior (t : ι → ℤ) (L : ι → ℕ) (X Y : ℕ → ℕ) : Prop :=
  ∃ (ν : ℕ) (l : Fin ν → ι → ℤ), 2 ≤ ν ∧ ν < Fintype.card ι ∧
    LinearIndependent ℤ l ∧ t ∈ Submodule.span ℤ (Set.range l) ∧ minors l L X Y

theorem LatticeBound.interior (h : LatticeBound t L X Y) (ht : Primitive t)
    (hwide : ∃ i, L i < (X 0 + 1) * (t i).natAbs)
    (hfull : (Fintype.card ι).factorial * ∏ i, L i < fullCost (Fintype.card ι) X Y) :
    Interior t L X Y := by
  obtain ⟨ν,l,hν,hn,hl,hs,hm⟩ := h
  have h1 : ν ≠ 1 := by
    rintro rfl
    obtain ⟨i,hi⟩ := hwide
    exact (not_lt.mpr (ht.rank_one hs hm i)) hi
  have h2 : ν ≠ Fintype.card ι := by
    rintro rfl
    exact (not_lt.mpr (minors.full hm hl)) hfull
  exact ⟨ν,l,by omega,by omega,hl,hs,hm⟩

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- ResidueClass

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Finset
variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K) {κ : Type}

lemma unit_fraction {x : K} (hx : v x = 1) :
    ∃ a b : 𝓞 K, algebraMap (𝓞 K) K a = x * algebraMap (𝓞 K) K b ∧
      v (algebraMap (𝓞 K) K a) = 1 ∧ v (algebraMap (𝓞 K) K b) = 1 := by
  have hl : v.maximalIdeal.valuation K x ≤ 1 := by
    apply (WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal)).mp
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding'] at hx
    exact_mod_cast hx.le
  obtain ⟨a,b,hab⟩ := v.maximalIdeal.exists_primeCompl_mul_eq_of_integer x hl
  have hb : v (algebraMap (𝓞 K) K b) = 1 := (integer_eq v _).mpr b.property
  exact ⟨a,b,hab.symm,by rw [← hab,map_mul,hx,hb,one_mul],hb⟩

theorem unit_residues {x : κ → K} (hx : ∀ i, v (x i) = 1) :
    ∃ f : κ → Fin (normQ v - 1), ∀ i j, f i = f j → v (1 - x i / x j) < 1 := by
  classical
  let I := v.maximalIdeal.asIdeal
  let φ := algebraMap (𝓞 K) K
  let ψ := Ideal.Quotient.mk I
  have : Finite (𝓞 K ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp
    (ne_of_gt (lt_trans Nat.zero_lt_one (normQ_gt v)))
  let := Fintype.ofFinite (𝓞 K ⧸ I)
  let := Ideal.Quotient.field I
  have hcard : Fintype.card (𝓞 K ⧸ I)ˣ = normQ v - 1 := by
    rw [Fintype.card_units,← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard]
    rfl
  let e := Fintype.equivFinOfCardEq hcard
  choose a b hab ha hb using fun i ↦ unit_fraction v (hx i)
  have hn (a : 𝓞 K) (h : v (φ a) = 1) : ψ a ≠ 0 :=
    fun he ↦ (integer_eq v a).mp h (Ideal.Quotient.eq_zero_iff_mem.mp he)
  let g (i : κ) := Units.mk0 (ψ (a i) / ψ (b i)) (div_ne_zero (hn _ (ha i)) (hn _ (hb i)))
  refine ⟨fun i ↦ e (g i),?_⟩
  intro i j he
  have hc : ψ (a i) / ψ (b i) = ψ (a j) / ψ (b j) :=
    congrArg Units.val (e.injective he)
  have he' : a j * b i - a i * b j ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul,map_mul,sub_eq_zero]
    exact (div_eq_div_iff (hn _ (hb i)) (hn _ (hb j))).mp hc |>.symm
  have hl := (integer_lt v _).mpr he'
  rw [map_sub,map_mul,map_mul,hab i,hab j,
    show x j * φ (b j) * φ (b i) - x i * φ (b i) * φ (b j) =
      (x j - x i) * φ (b i) * φ (b j) by ring,map_mul,map_mul,hb i,hb j,mul_one,mul_one] at hl
  rw [one_sub_div (FinitePlace.pos_iff.mp (by rw [hx j]; exact one_pos)),
    map_div₀,hx j,div_one]
  exact hl

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- OrderClass

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real Finset
noncomputable section
variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    {ι : Type} [Fintype ι] {u : ι → K} {L a : ι → ℕ}

def orderWidth (u : ι → K) (L : ι → ℕ) := ∑ i, L i * (ord v (u i)).natAbs

def mono (u : ι → K) (a : ι → ℕ) := ∏ i, u i ^ a i

omit [NumberField K] in
lemma mono_ne (hu : ∀ i, u i ≠ 0) (a : ι → ℕ) : mono u a ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hu i)

lemma ord_mono (hu : ∀ i, u i ≠ 0) (a : ι → ℕ) :
    ord v (mono u a) = ∑ i, (a i:ℤ) * ord v (u i) := by
  apply Int.cast_injective (α := ℝ)
  apply mul_right_cancel₀ (logQ_pos v).ne'
  rw [← neg_log_eq v (mono_ne hu _),mono,map_prod,
    log_prod (fun i _ ↦ (FinitePlace.pos_iff.mpr (pow_ne_zero _ (hu i))).ne'),
    Int.cast_sum,sum_mul,← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Int.cast_mul,Int.cast_natCast,mul_assoc,← neg_log_eq v (hu i),map_pow,log_pow,mul_neg]

def orderTag (u : ι → K) (L a : ι → ℕ) :=
  ∑ i, (if ord v (u i) < 0 then L i - a i else a i) * (ord v (u i)).natAbs

lemma orderTag_le (ha : ∀ i, a i ≤ L i) (u : ι → K) :
    orderTag v u L a ≤ orderWidth v u L :=
  sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (by split; exact Nat.sub_le _ _; exact ha i)

lemma orderTag_eq (hu : ∀ i, u i ≠ 0) (ha : ∀ i, a i ≤ L i) :
    (orderTag v u L a:ℤ) = ord v (mono u a) + (orderTag v u L 0:ℤ) := by
  rw [ord_mono v hu,orderTag,orderTag,Nat.cast_sum,Nat.cast_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Nat.cast_mul,Int.natCast_natAbs,Pi.zero_apply,Nat.sub_zero]
  split
  next h =>
    rw [abs_of_neg h,Nat.cast_sub (ha i)]
    ring
  next h =>
    rw [abs_of_nonneg (not_lt.mp h)]
    simp

theorem classes {κ : Type} {a : κ → ι → ℕ} (hu : ∀ i, u i ≠ 0) (ha : ∀ b i, a b i ≤ L i) :
    ∃ f : κ → Fin (orderWidth v u L + 1) × Fin (normQ v - 1),
      ∀ b c, f b = f c → v (1 - mono u (a b) / mono u (a c)) < 1 := by
  obtain ⟨g,hg⟩ := unit_residues v (fun b ↦ localUnit_val v (mono_ne hu (a b)))
  refine ⟨fun b ↦ (⟨orderTag v u L (a b),Nat.lt_succ_of_le (orderTag_le v (ha b) u)⟩,g b),?_⟩
  intro b c he
  have h1 : orderTag v u L (a b) = orderTag v u L (a c) := congrArg (fun x ↦ x.1.val) he
  have h2 := congrArg (fun n : ℕ ↦ (n:ℤ)) h1
  rw [orderTag_eq v hu (ha b),orderTag_eq v hu (ha c)] at h2
  have h3 := hg b c (congrArg Prod.snd he)
  rw [localUnit,localUnit,add_right_cancel h2,
    div_div_div_cancel_right₀ (zpow_ne_zero _ (uniformizer_ne v))] at h3
  exact h3

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Slice

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Finset

lemma common_fiber {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (f : α → β) {J : ℕ}
    (h : (J-1) * Fintype.card β < Fintype.card α) :
    ∃ g : Fin J → α, Function.Injective g ∧ ∀ i j, f (g i) = f (g j) := by
  classical
  let S (b : β) := univ.filter fun x ↦ f x = b
  have ht : ∑ b, (S b).card = Fintype.card α := by
    simpa [S] using sum_card_fiberwise_eq_card_filter univ univ f
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun b ↦ (S b).card) univ_nonempty
  have hJ : J ≤ (S b).card := by
    by_contra! hle
    apply (not_lt.mpr _ h)
    rw [← ht,mul_comm,← smul_eq_mul,← card_univ,← sum_const]
    exact sum_le_sum fun i hi ↦ (hb i hi).trans (by omega)
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq hJ
  let e := (equivFinOfCardEq hc).symm
  refine ⟨fun i ↦ (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  have he (i) : f (e i).val = b := (mem_filter.mp (hT (e i).property)).2
  exact fun i j ↦ (he i).trans (he j).symm

variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → K} {L : ι → ℕ}

theorem box_slice (hu : ∀ i, u i ≠ 0) {J : ℕ} (hJ : 0 < J)
    (h : (J-1) * ((orderWidth v u L + 1) * (normQ v - 1)) < ∏ i, (L i + 1)) :
    ∃ (a : Fin J → ι → ℕ) (o : ι → ℕ), Function.Injective a ∧
      (∀ b i, a b i ≤ L i) ∧ (∀ i, o i ≤ L i) ∧
      ∀ b, v (1 - ∏ i, u i ^ (castExp a b i - (o i:ℤ))) < 1 := by
  classical
  let S := Fintype.piFinset fun i ↦ range (L i + 1)
  have hS : Fintype.card ↥S = ∏ i, (L i+1) := by
    simp [S,Fintype.card_piFinset]
  have ha (b : S) (i) : b.val i ≤ L i :=
    Nat.le_of_lt_succ (mem_range.mp ((Fintype.mem_piFinset.mp b.property) i))
  have : Nonempty (Fin (normQ v-1)) := ⟨⟨0,Nat.sub_pos_of_lt (normQ_gt v)⟩⟩
  obtain ⟨f,hf⟩ := classes v hu ha
  obtain ⟨g,hg,hg'⟩ := common_fiber f (J := J) (by
    rw [hS,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact h)
  let z : Fin J := ⟨0,hJ⟩
  refine ⟨fun b ↦ (g b).val,(g z).val,Subtype.val_injective.comp hg,fun b ↦ ha (g b),
    ha (g z),fun b ↦ ?_⟩
  have he := hf _ _ (hg' b z)
  simpa only [mono,castExp,zpow_sub₀ (hu _),zpow_natCast,prod_div_distrib] using he

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
