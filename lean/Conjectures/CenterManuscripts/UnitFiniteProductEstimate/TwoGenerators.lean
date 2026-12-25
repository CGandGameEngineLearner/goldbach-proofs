import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PolynomialConstruction
import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LocalAnalysis
import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.SchwarzInterpolation

-- Parameters

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r s : ℕ}
    {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {B : ℝ}

/-- All size conditions for one choice of a Laurent polynomial and the
successive sets of interpolation nodes. -/
structure Parameters (v : FinitePlace K) (u : Fin (s-1) → K) (B : ℝ) (p r : ℕ) where
  L : Fin (s-1) → ℕ
  J : ℕ
  positive : 0 < J
  capacity : (J-1) * ((orderWidth v u L + 1) * (normQ v - 1)) < ∏ i, (L i + 1)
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
  count : let H := costAt (p^r) u L 0 J C B D k (N 0)
          2 * (log 5 + 2*H) * (N 0 * Nat.choose (s-1 + k - 1) k : ℕ) <
            log (C+1:ℝ) * J
  cost : ∀ i < steps, ∀ n < N (i+1), ∀ l < m (i+1),
      let H := costAt (p^r) u L 0 J C B D l n
      H < (N i * (m i-l):ℕ) * (log (normQ v)/2) ∧
      H + errorCost v p (N i) (m i-l) ≤
        T s (Module.finrank ℚ K) (normQ v) (∏ j, logHeight₁ (u j)) B
  X : ℕ → ℕ
  Y : ℕ → ℕ
  finish : Schedule L X Y (N steps) (m steps)
  wide : D < (X 0 + 1 : ℕ) * B
  full : (s-1).factorial * ∏ i, L i < fullCost (s-1) X Y

theorem LocalForm.interior (h : LocalForm (s := s) v u t B p r)
    (hsmall : ‖form v p r u t‖ <
      exp (-T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B))
    (P : Parameters (s := s) v u B p r) : Interior t P.L P.X P.Y := by
  obtain ⟨a,o,ha,hL,ho,hm⟩ := box_slice v h.nonzero P.positive P.capacity
  have : Nonempty (Fin P.J) := ⟨⟨0,P.positive⟩⟩
  let A : Auxiliary (s := s) v u B p r a P.L P.X P.Y :=
    ⟨ha,p^r,normQ v-1,o,ho,fun b ↦ Step.reduced h.config h.norm (hm b),hL,P.D,
    P.degree_one,P.degree_bound,P.C,P.coeff_one,P.k,P.steps,P.N,P.m,P.start,
    by simpa only [Fintype.card_fin] using P.count,
    by simpa only [Fintype.card_fin] using P.cost,P.finish⟩
  apply (h.obstruction hsmall A).interior h.primitive
  · obtain ⟨i,hi⟩ := h.attained
    refine ⟨i, Nat.cast_lt (α := ℝ) |>.mp ?_⟩
    rw [Nat.cast_mul]
    simpa [← hi] using (P.degree_bound i).trans_lt P.wide
  · rw [Fintype.card_fin]
    exact P.full

theorem LocalForm.pair_log_lower (h : LocalForm (s := s) v u t B p r) (hs : s = 3)
    (P : Parameters (s := s) v u B p r) :
    exp (-T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B) ≤
      ‖form v p r u t‖ := by
  by_contra! he
  obtain ⟨ν,_,h1,h2,_⟩ := h.interior he P
  rw [Fintype.card_fin] at h2
  omega

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- PairSchedule

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset

def twice (x i : ℕ) := if i < 2 then x else 0

lemma twice_antitone (x : ℕ) : Antitone (twice x) := by
  intro i j hij
  unfold twice
  split_ifs <;> omega

lemma pair_product {L : Fin 2 → ℕ} (hL : ∀ i, 1 ≤ L i) (S : Finset (Option (Fin 2))) :
    ∏ i ∈ S, degrees L i ≤ ∏ i, L i := by
  let f := fun i ↦ max 1 (degrees L i)
  have he : ∏ i, f i = ∏ i, L i := by
    rw [Fintype.prod_option]
    simp [f,degrees,max_eq_right (hL _)]
  refine (prod_le_prod' (g := f) fun _ _ ↦ le_max_right _ _).trans ?_
  rw [← he]
  exact prod_le_prod_of_subset_of_one_le' (subset_univ _) (fun _ _ _ ↦ le_max_left _ _)

theorem pair_schedule {L : Fin 2 → ℕ} (hL : ∀ i, 1 ≤ L i)
    {x y N m : ℕ} (hx : 2*x < N) (hy : 2*y < m)
    (hxy : 2 * (∏ i, L i) < (x+1)*(y+1)) :
    Schedule L (twice x) (twice y) N m ∧
      (2:ℕ).factorial * ∏ i, L i < fullCost 2 (twice x) (twice y) := by
  refine ⟨⟨fun i _ ↦ twice_antitone _ (Nat.le_succ i),
    fun i _ ↦ twice_antitone _ (Nat.le_succ i),?_,?_,?_⟩,?_⟩
  · simp [sum_range_succ, twice]; omega
  · simp [sum_range_succ, twice]; omega
  · intro ν hν S hS
    have hh := pair_product hL S
    rw [Fintype.card_fin] at hν ⊢
    interval_cases ν
    · simp [twice]
      omega
    · have he : y+1 ≤ (y+1+1).choose 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
        omega
      refine lt_of_le_of_lt (Nat.mul_le_mul_left _ hh) ?_
      exact hxy.trans_le (Nat.mul_le_mul_left (x+1) he)
    · have he : S = univ := S.eq_univ_of_card (by simpa using hS)
      simp [he,Fintype.prod_option,degrees,twice]
  · simpa [fullCost,twice] using hxy

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- PairCriteria

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ}

theorem LocalForm.pair_criteria (h : LocalForm (s := 3) v u t B p r)
    (L : Fin 2 → ℕ) (J C k steps x y : ℕ) (D : ℝ) (N m : ℕ → ℕ)
    (hL : ∀ i, 1 ≤ L i) (hJ : 0 < J)
    (capacity : (J-1)*(normQ v-1) < ∏ i, (L i + 1))
    (hD : 1 ≤ D) (hLD : ∀ i, (L i : ℝ) ≤ D) (hC : 1 ≤ C)
    (start : m 0 = k+1)
    (count : let H := costAt (p^r) u L 0 J C B D k (N 0)
             2 * (log 5 + 2*H) * (N 0 * (k+1) : ℕ) < log (C+1:ℝ) * J)
    (cost : ∀ i < steps,
      let H := costAt (p^r) u L 0 J C B D (m (i+1) - 1) (N (i+1))
      H < (N i * (m i-(m (i+1)-1)):ℕ) * (log (normQ v)/2) ∧
      H + errorCost v p (N i) (m i) ≤
        T 3 (Module.finrank ℚ K) (normQ v) (∏ j, logHeight₁ (u j)) B)
    (hx : 2*x < N steps) (hy : 2*y < m steps)
    (hxy : 2 * (∏ i, L i) < (x+1)*(y+1)) (hw : D < (x+1:ℕ) * B) :
    exp (-T 3 (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B) ≤
      ‖form v p r u t‖ := by
  obtain ⟨hs,hf⟩ := pair_schedule hL hx hy hxy
  have hb := (window_ge 3 (show 0 < Module.finrank ℚ K from Module.finrank_pos)).trans h.large.le
  have hlog := log_nonneg (show 1 ≤ 2*B*D from one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hb) hD)
  have ho (i) : ord v (u i) = 0 := by
    have he := neg_log_eq v (h.nonzero i)
    rw [h.pair rfl i, log_one,neg_zero] at he
    exact_mod_cast (mul_eq_zero.mp he.symm).resolve_right (logQ_pos v).ne'
  refine h.pair_log_lower rfl ⟨L,J,hJ,?_,D,hD,hLD,C,hC,k,steps,N,m,start,?_,?_,
    twice x,twice y,hs,hw,hf⟩
  · simpa [orderWidth,ho] using capacity
  · have he : (3-1+k-1).choose k = k+1 := by
      rw [show 3-1+k-1 = k+1 by omega,Nat.choose_succ_self_right]
    rw [he]
    exact count
  · intro i hi n hn l hl
    have hbox := boxCost_nonneg u L 0
    have he : costAt (p^r) u L 0 J C B D l n ≤
        costAt (p^r) u L 0 J C B D (m (i+1) - 1) (N (i+1)) := by
      unfold costAt weightCost
      gcongr <;> omega
    constructor
    · refine (he.trans_lt (cost i hi).1).trans_le ?_
      have := logQ_pos v
      gcongr <;> omega
    · refine (add_le_add he ?_).trans (cost i hi).2
      have := h.config.loss_pos
      unfold errorCost
      gcongr
      exact Nat.sub_le _ _

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- FourSteps

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Four
open Real NumberField

def mult : ℕ → ℕ
  | 0 => 100
  | 1 => 50
  | 2 => 35
  | 3 => 25
  | _ => 15

lemma limits {w : ℝ} (hw : 8 ≤ w) {i : ℕ} (hi : i < 4) :
    9 + (mult (i+1):ℝ)/5 + 4*w^i < w^i * (mult i - (mult (i+1):ℝ))/2 ∧
    9 + (mult (i+1):ℝ)/5 + 4*w^i ≤ 6*w^3 ∧ w^i * (mult i:ℝ) ≤ 25*w^3 := by
  have h2 : 8*w ≤ w^2 := by nlinarith
  have h3 : 8*w^2 ≤ w^3 := by nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg w)]
  interval_cases i <;> norm_num [mult] <;> constructor <;> try constructor
  all_goals linarith

lemma coeff_exists {d J : ℕ} (hd : 0 < d) {W : ℝ} (hW : 0 < W)
    (hJ : d * (1 + log J) ≤ W) :
    ∃ C : ℕ, 1 ≤ C ∧ (d:ℝ)*(log J + log C) ≤ 9*W ∧ 8*W ≤ d * log (C+1:ℝ) := by
  let x : ℝ := 8*W/d
  have hx : 0 < x := by unfold x; positivity
  let C := ⌈exp x⌉₊
  have hlow : exp x ≤ C := Nat.le_ceil _
  have he := one_le_exp_iff.mpr hx.le
  have hpos := he.trans hlow
  have hhi : (C:ℝ) ≤ exp (1+x) := by
    refine (Nat.ceil_lt_add_one (exp_pos x).le).le.trans ?_
    rw [Real.exp_add]
    nlinarith [exp_ge_two]
  have hdx : (d:ℝ) * x = 8*W := mul_div_cancel₀ _ (by positivity)
  refine ⟨C,by exact_mod_cast hpos,?_,?_⟩
  · have hlog := (log_le_iff_le_exp (by linarith : 0 < (C:ℝ))).mpr hhi
    linarith only [hdx,hJ,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg d (α := ℝ))]
  · rw [← hdx]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (le_log_iff_exp_le (by positivity)).mpr (by linarith)

variable {K : Type} [Field K] [NumberField K] {u : Fin 2 → K}
    {L : Fin 2 → ℕ} {a b w M J C : ℕ} {B D q : ℝ}

lemma cost_le (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hw : 8 ≤ w)
    (hg : (Module.finrank ℚ K:ℝ) * (log J + log C) ≤ 9*(a*b*q))
    (he : Module.finrank ℚ K * log (2*B*D) ≤ a*q/5)
    (hf : (w:ℝ) * (M:ℝ) * boxCost u L 0 ≤ 4*b*q)
    (i : ℕ) {k : ℕ} (hk : k ≤ mult (i+1)*b) :
    costAt M u L 0 J C B D k (a*w^(i+1)) ≤
      (9 + (mult (i+1):ℝ)/5 + 4*(w:ℝ)^i) * (a*b*q) := by
  have h1 := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k (α := ℝ))
  have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hk)
    (show 0 ≤ a*q/5 by positivity)
  rw [Nat.cast_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left hf (show 0 ≤ (a:ℝ)*w^i by positivity)
  unfold costAt weightCost
  push_cast
  rw [pow_succ]
  linarith only [hg,h1,h2,h3]

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Four

-- FourCount

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Four
open Real NumberField
variable {K : Type} [Field K] [NumberField K] {u : Fin 2 → K}
    {L : Fin 2 → ℕ} {a b w M J C : ℕ} {B D q : ℝ}

lemma count (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hw : 8 ≤ w)
    (hg : (Module.finrank ℚ K:ℝ) * (log J + log C) ≤ 9*(a*b*q))
    (he : Module.finrank ℚ K * log (2*B*D) ≤ a*q/5)
    (hf : (w:ℝ) * (M:ℝ) * boxCost u L 0 ≤ 4*b*q)
    (h0 : 2 ≤ a*b*q)
    (hc : 8*(a*b*q) ≤ Module.finrank ℚ K * log (C+1:ℝ))
    (hJ : J = 1600 * Module.finrank ℚ K * a * b) :
    let H := costAt M u L 0 J C B D (100*b-1) a
    2 * (log 5 + 2*H) * (a * (100*b) : ℕ) < log (C+1:ℝ) * J := by
  intro H
  have h1 := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (100*b-1) (α := ℝ))
  have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (Nat.sub_le (100*b) 1))
    (show 0 ≤ a*q/5 by positivity)
  push_cast at h1 h2
  have h3 : (M:ℝ) * boxCost u L 0 ≤ b*q/2 := by
    have h4 := mul_le_mul_of_nonneg_right (show (8:ℝ) ≤ w by exact_mod_cast hw)
      (mul_nonneg (Nat.cast_nonneg M (α := ℝ)) (boxCost_nonneg u L 0))
    linarith only [hf,h4]
  have h4 : H ≤ 30*(a*b*q) := by
    unfold H costAt weightCost
    push_cast
    linarith only [hg,h1,h2,mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg a (α := ℝ)),h0]
  have hl : log 5 ≤ 4 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]
  have h5 : 2 * (log 5 + 2 * H) < 128*(a*b*q) := by linarith
  have h6 : (J:ℝ) = 1600 * Module.finrank ℚ K * a * b := by exact_mod_cast hJ
  rw [h6,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_lt_mul_of_pos_right h5 (by positivity)).trans_le ?_
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ 1600*(a:ℝ)*b by positivity)]

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Four

-- FourCost

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Four
open Real NumberField
variable {K : Type} [Field K] [NumberField K] {u : Fin 2 → K}
    {v : FinitePlace K} {p : ℕ}
    {L : Fin 2 → ℕ} {a b w M J C : ℕ} {B D q : ℝ}

lemma step_cost (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hw : 8 ≤ w)
    (hg : (Module.finrank ℚ K:ℝ) * (log J + log C) ≤ 9*(a*b*q))
    (he : Module.finrank ℚ K * log (2*B*D) ≤ a*q/5)
    (hf : (w:ℝ) * (M:ℝ) * boxCost u L 0 ≤ 4*b*q)
    (hl : 0 < loss v p) (i : ℕ) (hi : i < 4) :
    let H := costAt M u L 0 J C B D (mult (i+1)*b-1) (a*w^(i+1))
    H < (a*w^i * (mult i*b-(mult (i+1)*b-1)):ℕ) * (q/2) ∧
    H + errorCost v p (a*w^i) (mult i*b) ≤
      (a:ℝ)*b*w^3*(6*q+51*loss v p) := by
  intro H
  obtain ⟨h1,h2,h3⟩ := limits (show (8:ℝ) ≤ w by exact_mod_cast hw) hi
  have hm : H ≤ _ := cost_le hq ha hb hw hg he hf i (Nat.sub_le _ 1)
  have hpos : 0 < (a:ℝ)*b*q := by positivity
  constructor
  · have hd : ((mult i*b:ℕ):ℝ) - ((mult (i+1)*b:ℕ):ℝ) ≤
        ((mult i*b-(mult (i+1)*b-1):ℕ):ℝ) := by
      have hz : mult i*b ≤ mult i*b-(mult (i+1)*b-1) + mult (i+1)*b := by omega
      exact sub_le_iff_le_add.mpr (by exact_mod_cast hz)
    rw [Nat.cast_mul,Nat.cast_mul] at hd
    refine (hm.trans_lt (mul_lt_mul_of_pos_right h1 hpos)).trans_le ?_
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ (a:ℝ)*w^i*q by positivity)]
  · have he1 := hm.trans (mul_le_mul_of_nonneg_right h2 hpos.le)
    have he2 : 1 + 2 * (↑(a*w^i:ℕ):ℝ) * (↑(mult i*b:ℕ):ℝ) ≤ 51*(a:ℝ)*b*w^3 := by
      have hx : (1:ℝ) ≤ (a:ℝ)*b*w^3 := by
        exact_mod_cast (show 1 ≤ a*b*w^3 by exact Nat.succ_le_of_lt (by positivity))
      push_cast
      linarith only [hx,mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ (a:ℝ)*b by positivity)]
    unfold errorCost
    linarith only [he1,mul_le_mul_of_nonneg_right he2 hl.le]

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Four

-- FourBound

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real Height Finset
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ}

def columns (d a b : ℕ) := 1600 * d * a * b

theorem LocalForm.four_bound (h : LocalForm (s := 3) v u t B p r)
    (L : Fin 2 → ℕ) (a b w : ℕ) (D : ℝ)
    (hL : ∀ i, 1 ≤ L i) (ha : 0 < a) (hb : 0 < b) (hw : 8 ≤ w)
    (hD : 1 ≤ D) (hLD : ∀ i, (L i : ℝ) ≤ D)
    (hcap : (columns (Module.finrank ℚ K) a b-1)*(normQ v-1) < ∏ i, (L i + 1))
    (hvol : 8 * (∏ i, L i) < (a*w^4) * (15*b))
    (hwide : 2*D < ((a*w^4 : ℕ):ℝ)*B)
    (h0 : 2 ≤ a*b*log (normQ v))
    (hJ : Module.finrank ℚ K * (1 + log (columns (Module.finrank ℚ K) a b)) ≤ a*b*log (normQ v))
    (he : Module.finrank ℚ K * log (2*B*D) ≤ a*log (normQ v)/5)
    (hf : (w:ℝ) * (↑(p^r:ℕ):ℝ) * boxCost u L 0 ≤ 4*b*log (normQ v))
    (ht : (a:ℝ)*b*w^3*(6*log (normQ v)+51*loss v p) ≤
        T 3 (Module.finrank ℚ K) (normQ v) (∏ j, logHeight₁ (u j)) B) :
    exp (-T 3 (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B) ≤
      ‖form v p r u t‖ := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  let J := columns (Module.finrank ℚ K) a b
  let x := (a*w^4-1)/2
  let y := (15*b-1)/2
  have hq := logQ_pos v
  have hp : 0 < a*w^4 := by positivity
  obtain ⟨C,hC,hg,hc⟩ := Four.coeff_exists hd (by linarith only [h0] :
    0 < (a:ℝ)*b*log (normQ v)) hJ
  have hj : 0 < J := by unfold J columns; positivity
  refine h.pair_criteria L J C (100*b-1) 4 x y D (fun i ↦ a*w^i)
    (fun i ↦ Four.mult i * b) hL hj hcap hD hLD hC ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change 100*b = _
    omega
  · simp only [pow_zero,mul_one,Nat.sub_add_cancel (by omega : 1 ≤ 100*b)]
    exact Four.count hq ha hb hw hg he hf h0 hc rfl
  · intro i hi
    have hh := Four.step_cost hq ha hb hw hg he hf h.config.loss_pos i hi
    exact ⟨hh.1,hh.2.trans ht⟩
  · unfold x
    omega
  · change 2*y < 15*b
    unfold y
    omega
  · have h1 : a*w^4 ≤ 2*(x+1) := by unfold x; omega
    have h2 : 15*b ≤ 2*(y+1) := by unfold y; omega
    have h3 := hvol.trans_le (Nat.mul_le_mul h1 h2)
    nlinarith only [h3]
  · have h1 : (↑(a*w^4:ℕ):ℝ) ≤ 2*((x+1:ℕ):ℝ) := by
      exact_mod_cast (show a*w^4 ≤ 2*(x+1) by unfold x; omega)
    have hB := (window_ge 3 hd).trans h.large.le
    linarith only [hwide,mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hB)]

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- SquareBox

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Four
open Real NumberField

def side (d q a c : ℕ) := 1600*d*(q-1)*a*c

variable {d q a c w : ℕ} {B : ℝ}

lemma volume (hd : 0 < d) (hq : 1 < q) (ha : 0 < a) (hc : 0 < c)
    (hw : 8 * (1600*d*(q-1)) < 15 * w^4) :
    let l := side d q a c
    (columns d a (c*l)-1)*(q-1) < (l+1)^2 ∧ 8*l^2 < a*w^4*(15*(c*l)) := by
  intro l
  have hl : 0 < l := Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt hq)) ha) hc
  constructor
  · have he : columns d a (c*l)*(q-1) = l^2 := by unfold columns l side; ring
    exact (Nat.mul_le_mul_right _ (Nat.sub_le _ 1)).trans_lt (he ▸ (by nlinarith : l^2 < (l+1)^2))
  · have h := Nat.mul_lt_mul_of_pos_right hw (show 0 < a*c*l by positivity)
    unfold l side at h ⊢
    nlinarith only [h]

lemma size (hd : 0 < d) (hq : 1 < q) (ha : 0 < a) (hc : 0 < c) (hw : 8 ≤ w)
    (hl : (side d q a c:ℝ) ≤ B) (he : 5*d*log (2*B*B) ≤ a*log q) :
    let l := side d q a c
    let b := c*l
    2*(l:ℝ) < (↑(a*w^4:ℕ):ℝ)*B ∧ 2 ≤ a*b*log q ∧
    (d:ℝ)*(1 + log (columns d a b)) ≤ a*b*log q ∧
    (d:ℝ)*log (2*B*l) ≤ a*log q/5 := by
  intro l b
  have h1 : 0 < l := Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt hq)) ha) hc
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast (show 0 < b from Nat.mul_pos hc h1)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast h1
  change (l:ℝ) ≤ B at hl
  have hB := hl'.trans hl
  have hx : 0 < B := zero_lt_one.trans_le hB
  have hm : 2 ≤ 2*B*B := by nlinarith
  have hm' := half_log_two.trans (log_le_log (by norm_num) hm)
  have ht : 2 ≤ a*log q := by nlinarith
  have ht' := le_mul_of_one_le_right (by linarith : 0 ≤ a*log q) hb
  have heq : columns d a b * (q-1) = l^2 := by unfold columns b l side; ring
  have hJ : columns d a b ≤ l^2 := heq ▸ Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hq)
  have hJ' : (columns d a b:ℝ) ≤ 2*B*B := by
    have h2 : (columns d a b:ℝ) ≤ (l:ℝ)^2 := by exact_mod_cast hJ
    nlinarith
  have hJpos : 0 < columns d a b := by unfold columns b; positivity
  have h2 := log_le_log (by exact_mod_cast hJpos) hJ'
  refine ⟨?_,by linarith,?_,?_⟩
  · have hw' : (2:ℝ) < (↑(a*w^4:ℕ):ℝ) := by
      exact_mod_cast (show 2 < a*w^4 by
        have h3 := Nat.pow_le_pow_left hw 4
        exact lt_of_lt_of_le (by norm_num : 2 < (8:ℕ)^4)
          (h3.trans (Nat.le_mul_of_pos_left _ ha)))
    exact (mul_le_mul_of_nonneg_left hl (by norm_num)).trans_lt (mul_lt_mul_of_pos_right hw' hx)
  · have h3 : 1 + log (columns d a b) ≤ 5*log (2*B*B) := by linarith
    linarith only [he,ht',mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg d (α := ℝ))]
  · have h3 := log_le_log (by positivity) (mul_le_mul_of_nonneg_left hl
      (show 0 ≤ 2*B by positivity))
    linarith only [he,mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg d (α := ℝ))]

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Four

-- PairTrivial

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Four
open NumberField Height Finset Real
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {a c w : ℕ}

lemma side_ge (d : ℕ) {q : ℕ} (hq : 1 < q) (ha : 0 < a) (hc : 0 < c) :
    d ≤ side d q a c := by
  unfold side
  exact (((Nat.le_mul_of_pos_left _ (by norm_num : 0 < 1600)).trans
    (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hq))).trans
      (Nat.le_mul_of_pos_right _ ha)).trans (Nat.le_mul_of_pos_right _ hc)

lemma small_exponent (h : LocalForm (s := 3) v u t B p r)
    (ha : 0 < a) (hc : 0 < c) (hw : 8 ≤ w)
    (hvol : 8 * (1600*Module.finrank ℚ K*(normQ v-1)) < 15*w^4)
    (hf : (w:ℝ) * (↑(p^r:ℕ):ℝ) * (∑ i, logHeight₁ (u i)) ≤ 4*c*log (normQ v))
    (hB : B ≤ side (Module.finrank ℚ K) (normQ v) a c) :
    let b := c * side (Module.finrank ℚ K) (normQ v) a c;
    -log (v (1 - (∏ i, u i ^ t i) ^ liftExp v p r)) ≤
      (a:ℝ)*b*w^3*(6*log (normQ v) + 51*loss v p) := by
  intro b
  let d := Module.finrank ℚ K
  let l := side d (normQ v) a c
  let S := ∑ i, logHeight₁ (u i)
  let W := (a:ℝ)*b*w^3
  have hd : 0 < d := Module.finrank_pos
  have hq := normQ_gt v
  have hw' : 0 < w := by omega
  have hl : d ≤ l := side_ge _ hq ha hc
  have hq' : log 2 ≤ log (normQ v) := log_le_log (by norm_num) (by exact_mod_cast hq)
  have hlog := logQ_pos v
  have he : d ≤ a*b*w^3 :=
    ((hl.trans (Nat.le_mul_of_pos_left _ hc)).trans
      (Nat.le_mul_of_pos_left _ ha)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have he' : (d:ℝ)*log 2 ≤ W*log (normQ v) := by
    exact mul_le_mul (by unfold W; exact_mod_cast he) hq' (by linarith [half_log_two])
      (by unfold W; positivity)
  have h4 : 4*(normQ v-1) ≤ a*w^4 := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ ha)
    have h5 := Nat.le_mul_of_pos_left (normQ v-1) hd
    change 8 * (1600*d*(normQ v-1)) < 15*w^4 at hvol
    rw [mul_assoc 1600] at hvol
    omega
  have h6 : 4*(↑(normQ v-1:ℕ):ℝ) ≤ a*(w:ℝ)^4 := by exact_mod_cast h4
  have h7 : (↑(liftExp v p r):ℝ)*((l:ℝ)*S) ≤ W*log (normQ v) := by
    apply le_of_mul_le_mul_left _ (show 0 < (w:ℝ) by exact_mod_cast hw')
    have e1 := mul_le_mul_of_nonneg_left hf
      (show 0 ≤ (↑(normQ v-1:ℕ):ℝ)*l by positivity)
    have e2 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ (c:ℝ)*l*log (normQ v) by positivity)
    change _ ≤ (w:ℝ) * (a * (↑(c*l:ℕ):ℝ) * w^3 * log (normQ v))
    rw [liftExp,Nat.cast_mul,Nat.cast_mul]
    unfold S
    linarith only [e1,e2]
  have hp := h.prime.pos
  have hM : 0 < liftExp v p r :=
    Nat.mul_pos (Nat.sub_pos_of_lt hq) (by positivity)
  have hne := sub_ne_zero.mpr (monomial_not_root h.indep h.primitive.ne _ hM).symm
  have h' := (liouville v hne).trans (logHeight₁_sub_le _ _)
  rw [totalWeight_eq_finrank,logHeight₁_one,add_zero,logHeight₁_pow] at h'
  have hm := monomial_height u t (fun i ↦ (h.coeff i).trans hB)
  have h8 := (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (liftExp v p r) (α := ℝ))).trans h7
  refine h'.trans ((add_le_add he' h8).trans ?_)
  change W * _ + W * _ ≤ W * _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [h.config.loss_pos]) (by unfold W; positivity)

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Four

-- PairBudget

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real Height Finset
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ}

theorem LocalForm.square_bound (h : LocalForm (s := 3) v u t B p r)
    (a c w : ℕ) (ha : 0 < a) (hc : 0 < c) (hw : 8 ≤ w)
    (hvol : 8 * (1600*Module.finrank ℚ K*(normQ v-1)) < 15*w^4)
    (he : 5 * Module.finrank ℚ K * log (2*B*B) ≤ a*log (normQ v))
    (hf : (w:ℝ) * (↑(p^r:ℕ):ℝ) * (∑ i, logHeight₁ (u i)) ≤ 4*c*log (normQ v))
    (ht : let b := c * Four.side (Module.finrank ℚ K) (normQ v) a c
          (a:ℝ)*b*w^3*(6*log (normQ v)+51*loss v p) ≤
            T 3 (Module.finrank ℚ K) (normQ v) (∏ j, logHeight₁ (u j)) B) :
    -log (v (1-(∏ i, u i ^ t i) ^ liftExp v p r)) ≤
      T 3 (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B := by
  let d := Module.finrank ℚ K
  let l := Four.side d (normQ v) a c
  have hd : 0 < d := Module.finrank_pos
  have hq := normQ_gt v
  have hl : 0 < l := hd.trans_le (Four.side_ge _ hq ha hc)
  rcases le_total B (l:ℝ) with hb|hb
  · exact (Four.small_exponent h ha hc hw hvol hf hb).trans ht
  obtain ⟨h1,h2⟩ := Four.volume hd hq ha hc hvol
  obtain ⟨h3,h4,h5,h6⟩ := Four.size hd hq ha hc hw hb he
  apply h.to_principal
  refine h.four_bound (fun _ ↦ l) a (c*l) w l (fun _ ↦ hl) ha (by positivity) hw
    (by exact_mod_cast hl) (fun _ ↦ le_rfl) ?_ ?_ h3 h4 h5 h6 ?_ ht
  · simpa only [prod_const,card_univ,Fintype.card_fin] using h1
  · simpa only [prod_const,card_univ,Fintype.card_fin] using h2
  · simp only [boxCost, Pi.zero_apply,Nat.cast_zero,add_zero,← mul_sum,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg l (α := ℝ))]

namespace Four

theorem growth_exists (d q : ℕ) : ∃ w : ℕ, 8 ≤ w ∧ 8*(1600*d*(q-1)) < 15*w^4 := by
  let w := 8*(1600*d*(q-1)) + 8
  have h1 : w ≤ w^4 := Nat.le_self_pow (by decide) _
  exact ⟨w,by unfold w; omega,by unfold w at *; omega⟩

def growth (d q : ℕ) := Nat.find (growth_exists d q)
def nodes (d q : ℕ) (B : ℝ) := ⌈5*d*log (2*B*B) / log q⌉₊ + 1
def width (v : FinitePlace K) (p r w : ℕ) (u : Fin 2 → K) :=
  ⌈(w:ℝ) * (↑(p^r:ℕ):ℝ) * (∑ i, logHeight₁ (u i)) / (4*log (normQ v))⌉₊ + 1

end Four

def pairBudget (v : FinitePlace K) (u : Fin 2 → K) (B : ℝ) (p r : ℕ) :=
  let d := Module.finrank ℚ K
  let w := Four.growth d (normQ v)
  let a := Four.nodes d (normQ v) B
  let c := Four.width v p r w u
  let b := c * Four.side d (normQ v) a c
  (a:ℝ)*b*w^3*(6*log (normQ v)+51*loss v p)

theorem LocalForm.pair_budget (h : LocalForm (s := 3) v u t B p r)
    (ht : pairBudget v u B p r ≤
      T 3 (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B) :
    -log (v (1-(∏ i, u i ^ t i) ^ ((normQ v-1)*p^r))) ≤
      T 3 (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B := by
  let d := Module.finrank ℚ K
  let w := Four.growth d (normQ v)
  have hq := logQ_pos v
  have hw : 8 ≤ w ∧ 8*(1600*d*(normQ v-1)) < 15*w^4 := Nat.find_spec (Four.growth_exists _ _)
  refine h.square_bound (Four.nodes d (normQ v) B) (Four.width v p r w u) w
    (Nat.succ_pos _) (Nat.succ_pos _) hw.1 hw.2 ?_ ?_ ht
  · rw [← div_le_iff₀ hq]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  · rw [show 4*(Four.width v p r w u:ℝ)*log (normQ v) =
        Four.width v p r w u * (4*log (normQ v)) by ring,
        ← div_le_iff₀ (by positivity)]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Assembly

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r s : ℕ}
    {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {L : ℝ}

structure Exceptional (v : FinitePlace K) (u : Fin (s-1) → K) (t : Fin (s-1) → ℤ)
    (L : ℝ) (p r : ℕ) : Prop extends LocalForm (s := s) v u t L p r where
  small : ‖form v p r u t‖ <
      exp (-T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) L)
  high : T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) L <
      Module.finrank ℚ K * log 2 + liftExp v p r * logHeight₁ (∏ i, u i ^ t i)
  pair_gap : ∀ hs : s = 3, T s (Module.finrank ℚ K) (normQ v)
      (∏ i, logHeight₁ (u i)) L < pairBudget v (fun i ↦ u (Fin.cast (by omega) i)) L p r
  lattice : ∀ P : Parameters (s := s) v u L p r, Interior t P.L P.X P.Y

lemma Exceptional.no_parameters (h : Exceptional (s := s) v u t L p r) (hs : s = 3) :
    IsEmpty (Parameters (s := s) v u L p r) :=
  ⟨fun P ↦ h.small.not_ge (h.toLocalForm.pair_log_lower hs P)⟩

theorem LocalForm.exceptional (h : LocalForm (s := s) v u t L p r)
    (he : T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) L <
      -log (v (1-(∏ i, u i ^ t i) ^ ((normQ v-1)*p^r)))) :
    Exceptional (s := s) v u t L p r := by
  have hsmall := lt_of_not_ge (mt (h.to_principal) (not_le.mpr he))
  refine ⟨h,hsmall,?_,?_,h.interior hsmall⟩
  case refine_2 =>
    intro hs
    subst s
    exact lt_of_not_ge fun hle ↦ he.not_ge (h.pair_budget hle)
  have hp := h.prime.pos
  have hM : 0 < liftExp v p r :=
    Nat.mul_pos (Nat.sub_pos_of_lt (normQ_gt v)) (by positivity)
  have hne := sub_ne_zero.mpr (monomial_not_root h.indep h.primitive.ne _ hM).symm
  have h' := (liouville v hne).trans (logHeight₁_sub_le _ _)
  rw [totalWeight_eq_finrank,logHeight₁_one,add_zero,logHeight₁_pow] at h'
  exact he.trans_le h'

variable (v) {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}

theorem estimate_pair_nonunit (hs : s = 3) (hn : ¬∀ i, v (u i) = 1)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u) (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1)
    (hB : 1 ≤ B) (hb : ∀ i, |(b i:ℝ)| ≤ B) (hy : 1-z*∏ i, u i ^ b i ≠ 0)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    -log (v (1-z*∏ i, u i ^ b i)) ≤
      U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ := by
  refine from_local (s := s) (u := u) (b := b) (z := z) v ?_ (by omega) hu hi hz hB hb hy hδ hδ'
  intro t L p r g _ _ _ _ h
  exact (hn (h.pair hs)).elim

theorem exceptional_of_failure (hs : 2 ≤ s)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u) (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1)
    (hB : 1 ≤ B) (hb : ∀ i, |(b i:ℝ)| ≤ B) (hy : 1-z*∏ i, u i ^ b i ≠ 0)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (he : U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ <
      -log (v (1-z*∏ i, u i ^ b i))) :
    U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ <
      Module.finrank ℚ K * log 2 + ∑ i, |(b i:ℝ)| * logHeight₁ (u i) ∧
    ∃ (t : Fin (s-1) → ℤ) (L : ℝ) (p r g : ℕ), 0 < g ∧ (g:ℝ) ≤ B ∧
      (∀ i, b i = t i * (g:ℤ)) ∧ L ≤ B ∧ Exceptional (s := s) v u t L p r := by
  refine ⟨he.trans_le (local_bound v u b hz hy),?_⟩
  by_contra hnot
  apply he.not_ge
  refine from_local (s := s) (u := u) (b := b) (z := z) v ?_ hs hu hi hz hB hb hy hδ hδ'
  intro t L p r g hg hg' he' hL h
  exact le_of_not_gt fun hf ↦ hnot ⟨t,L,p,r,g,hg,hg',he',hL,h.exceptional hf⟩

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- BoostRadius

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}

lemma advance_log (hp : p.Prime) (hv : v (p:K) < 1) {x : K} (hx : v (1-x) < 1)
    (hn : 1-x^(p^r) ≠ 0) :
    ((r:ℝ)+1)*log (normQ v) ≤ -log (v (1-x^(p^r))) := by
  induction r with
  | zero => simpa using discrete v (by simpa using hn : 1-x ≠ 0) hx
  | succ r ih =>
    rw [pow_succ,pow_mul] at hn ⊢
    have hn' : 1-x^(p^r) ≠ 0 := by
      intro he
      apply hn
      rw [← sub_eq_zero.mp he,one_pow,sub_self]
    have hy := (power_progress v hp hv hx r).1
    have ha := ih hn'
    have hb : 0 < v (1-x^(p^r)) := FinitePlace.pos_iff.mpr hn'
    have hq := logQ_pos v
    rw [Nat.cast_succ]
    rcases lt_or_ge (v (1-x^(p^r))^(p-1)) (v (p:K)) with h|h
    · have hp' := Nat.cast_ne_zero (R := K) |>.mpr hp.ne_zero
      rw [(prime_step v hp hy).1 h,log_mul hb.ne' (FinitePlace.pos_iff.mpr hp').ne']
      linarith only [ha,discrete v hp' hv]
    · have hg := log_le_log (FinitePlace.pos_iff.mpr hn) ((prime_step v hp hy).2 h)
      rw [log_pow] at hg
      have hl : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
      linarith only [ha,hg,mul_le_mul_of_nonneg_right hl (neg_nonneg.mpr
        (log_nonpos hb.le hy.le)),mul_nonneg (Nat.cast_nonneg r (α := ℝ)) hq.le]

/-- Raising a principal unit to p improves the order by at least the smaller
of multiplication by p and addition of the order of p. -/
lemma improve_full {x : K} (hp : p.Prime) (hvp : v (p:K) < 1) (hx : v (1-x)<1) (hne : 1-x^p ≠ 0)
    (hprev : p = 2 → 2 * log (normQ v) ≤ -log (v (1-x)))
    (h : v (1-x)^(p-1) < v (p:K)) :
    loss v p + 1.5 * log (normQ v) ≤ -log (v (1-x^p)) := by
  have he := (prime_step v hp hx).1 h
  have hpos : 0 < v (1-x^p) := FinitePlace.pos_iff.mpr hne
  have hp' : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpos' : 0 < v (p:K) := FinitePlace.pos_iff.mpr hp'
  have ha := pos_of_mul_pos_left (he ▸ hpos : 0 < v (1-x)*v (p:K)) hpos'.le
  have h1 := log_le_log (by positivity) h.le
  rw [Real.log_pow] at h1
  have h2 : loss v p ≤ -log (v (1-x)) := by
    have h0 : 0 < ((p-1:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
    rw [loss, div_le_iff₀ h0]; linarith
  have h3 : log (normQ v) ≤ -log (v (p:K)) := by
    linarith [discrete v hp' hvp, logQ_pos v]
  rw [he,log_mul ha.ne' hpos'.ne']
  by_cases htwo : p = 2
  · specialize hprev htwo
    subst p
    norm_num [loss] at *
    linarith [logQ_pos v]
  have h4 : (2:ℝ) ≤ ↑(p-1:ℕ) := by exact_mod_cast (show 2 ≤ p-1 by have := hp.two_le;omega)
  have h5 : 2 * loss v p ≤ -log (v (p:K)) := by
    rw [loss,← mul_div_assoc,div_le_iff₀ (by linarith)]
    nlinarith [logQ_pos v]
  linarith [discrete v (FinitePlace.pos_iff.mp ha) hx]

lemma Depth.radius_full (hd : 2 ≤ Module.finrank ℚ K) (hn : 0 < r) (D : Depth v p r) (hr : 2 * Module.finrank ℚ K < p^r * (p-1))
    {x : K} (hx : v x = 1) :
    ‖localLog v p r x‖ ≤ exp (-(loss v p + 1.5 * log (normQ v))) := by
  let y := x^(normQ v-1)
  have hy : v (1-y)<1 := pow_residue v hx
  rw [D.log_norm hx, liftExp, pow_mul]
  change v (1-y^(p^r)) ≤ _
  by_cases hz : 1-y^(p^r) = 0
  · rw [hz,map_zero]; exact (exp_pos _).le
  have hpos : 0 < v (1-y^(p^r)) := FinitePlace.pos_iff.mpr hz
  rw [← log_le_iff_le_exp hpos, ← neg_le_neg_iff, neg_neg]
  have hq := logQ_pos v
  have h2 := D.prime.two_le
  have hp := D.prime.pos
  have hm : 3 ≤ p^r := by
    by_cases he : p = 2
    · subst p
      simp only [Nat.reduceSub,mul_one] at hr
      omega
    exact le_trans (by omega) (Nat.le_self_pow hn.ne' p)
  suffices h : loss v p + 1.5 * log (normQ v) ≤ -log (v (1-y^(p^r))) from h
  have hpow : v (1-y^(p^r)) ≤ v (1-y)^(p^r) ∨
      loss v p + 1.5 * log (normQ v) ≤ -log (v (1-y^(p^r))) := by
    cases r with
    | zero => left; simp
    | succ k =>
      have ha := power_progress v D.prime D.small hy k
      rw [pow_succ, pow_mul] at hz ⊢
      rcases lt_or_ge (v (1-y^(p^k))^(p-1)) (v (p:K)) with hb | hb
      · refine Or.inr (improve_full D.prime D.small ha.1 hz ?_ hb)
        intro he
        have hk : 1 ≤ k := by
          by_contra! ht
          rw [he,show k = 0 by omega] at hm
          norm_num at hm
        have hn' : 1-y^(p^k) ≠ 0 := by
          intro h
          apply hz
          rw [← sub_eq_zero.mp h,one_pow,sub_self]
        refine le_trans ?_ (advance_log D.prime D.small hy hn')
        have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      left
      rw [pow_mul]
      exact ((prime_step v D.prime ha.1).2 hb).trans
        (pow_le_pow_left₀ (apply_nonneg _ _) (ha.2.resolve_left (not_lt.mpr hb)) _)
  rcases hpow with h | h
  swap
  · exact h
  have hy0 : 1-y ≠ 0 := by
    intro e
    have : y = 1 := (sub_eq_zero.mp e).symm
    simp [this] at hz
  have hf := log_le_log hpos h
  rw [Real.log_pow] at hf
  have hk := mul_le_mul_of_nonneg_left (discrete v hy0 hy)
    (Nat.cast_nonneg (p^r) (α := ℝ))
  have hl : loss v p ≤ (↑(p^r:ℕ):ℝ) * log (normQ v)/2 := by
    rw [loss,div_le_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt D.prime.one_lt)]
    have h1 := mul_le_mul_of_nonneg_left (log_le_log (by positivity : 0 < (p:ℝ))
      (Nat.cast_le.mpr D.le)) (Nat.cast_nonneg (Module.finrank ℚ K) (α := ℝ))
    have h2' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hr.le) hq.le
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at h2'
    linarith only [h1,h2',nat_local v D.prime.ne_zero]
  have h3 : (3:ℝ) ≤ (↑(p^r:ℕ):ℝ) := by exact_mod_cast hm
  linarith only [hl,hf,hk,mul_le_mul_of_nonneg_right h3 hq.le]

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- ShiftSeries

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Interpolation
open Finset
noncomputable section
variable {F : Type} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  {c : ℕ → F} {A ρ : ℝ} {a : F}

def bump (c : ℕ → F) : ℕ → F
  | 0 => 0
  | n+1 => c n

omit [IsUltrametricDist F] [CompleteSpace F] in
lemma bump_quot (c : ℕ → F) : quotient (bump c) 0 = c := by
  funext k
  simp [quotient,series,zero_pow_eq,bump,ite_mul]

variable (h : Decay c A ρ) (hr : 0 < ρ)
include h hr
omit [CompleteSpace F] [IsUltrametricDist F] in
lemma Decay.bumped : Decay (bump c) (A * ρ⁻¹) ρ := by
  refine ⟨mul_nonneg h.nonneg (by positivity),h.rate,h.lt,?_⟩
  rintro (_|n)
  · simp only [bump,norm_zero,pow_zero,mul_one]
    exact mul_nonneg h.nonneg (by positivity)
  rw [UnitFiniteProductEstimate.Interpolation.bump,pow_succ,mul_assoc A,← mul_assoc (ρ⁻¹),mul_right_comm (ρ⁻¹),inv_mul_cancel₀ hr.ne',one_mul]
  exact h.bound _

lemma bump_zero (ha : ‖a‖ ≤ 1) : coeff (bump c) a 0 = a * coeff c a 0 := by
  have he := (h.bumped hr).eval_division (a := 0) (by simp) ha
  have hz : coeff (bump c) 0 0 = 0 := by simp [coeff_zero,series,zero_pow_eq,ite_mul,bump]
  simpa [hz,bump_quot] using he

lemma bump_succ (ha : ‖a‖ ≤ 1) (k : ℕ) :
    coeff (bump c) a (k+1) = coeff c a k + a * coeff c a (k+1) := by
  simpa [bump_quot] using (h.bumped hr).coeff_division (a := 0) (by simp) ha k

omit [CompleteSpace F] [IsUltrametricDist F] in
lemma Decay.shift (i : ℕ) : Decay (bump^[i] c) (A * ρ⁻¹ ^ i) ρ := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ,← mul_assoc]
    exact ih.bumped hr

lemma shift_coeff (ha : ‖a‖ ≤ 1) (i k : ℕ) :
    coeff (bump^[i] c) a k = ∑ j ∈ range (k+1), (i.choose j:F) * a^(i-j) * coeff c a (k-j) := by
  induction i generalizing k with
  | zero =>
    rw [sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < j)]
      simp
    · simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    cases k with
    | zero =>
      rw [bump_zero (h.shift hr i) hr ha,ih]
      simp [pow_succ]; ring
    | succ k =>
      rw [bump_succ (h.shift hr i) hr ha, ih, ih, mul_sum]
      conv_rhs => rw [sum_range_succ']
      rw [sum_range_succ' (n := k+1) (f := fun j ↦ a * _),← add_assoc,← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun j hj ↦ ?_
        rw [Nat.choose_succ_succ,Nat.cast_add,Nat.add_sub_add_right,Nat.add_sub_add_right]
        by_cases he : j+1 ≤ i
        · rw [show i-j = i-(j+1)+1 by omega,pow_succ]
          ring
        rw [Nat.choose_eq_zero_of_lt (by omega : i < j+1)]
        ring
      · simp [pow_succ]; ring

omit h hr in
lemma coeff_sum {I : Type} {s : Finset I} {f : I → ℕ → F} {D : I → ℝ}
    (hd : ∀ i ∈ s, Decay (f i) (D i) ρ) (ha : ‖a‖ ≤ 1) (k : ℕ) :
    coeff (fun n ↦ ∑ i ∈ s, f i n) a k = ∑ i ∈ s, coeff (f i) a k := by
  apply HasSum.tsum_eq
  refine (hasSum_sum fun i hi ↦ ((hd i hi).terms ha k).hasSum).congr_fun fun n ↦ ?_
  simp [term,mul_sum]

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Interpolation
