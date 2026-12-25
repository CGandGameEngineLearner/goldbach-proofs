import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.SparseEstimates

-- PrimeProjection

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K) {p : ℕ}

def projectPrime (p : ℕ) (x : K) := x ^ ord v (p:K) / (p:K) ^ ord v x

lemma prime_order (hp : 0 < p) (hs : v (p:K) < 1) (hq : p ≤ normQ v) :
    0 < ord v (p:K) ∧ ord v (p:K) ≤ Module.finrank ℚ K := by
  have hn : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hl := neg_log_eq v hn
  have hh := Real.log_neg (FinitePlace.pos_iff.mpr hn) hs
  constructor
  · have he : 0 < (ord v (p:K):ℝ) := pos_of_mul_pos_left (hl ▸ neg_pos.mpr hh :
      0 < (ord v (p:K):ℝ) * log (normQ v)) (logQ_pos v).le
    exact_mod_cast he
  · have he := (nat_local v hp.ne').trans (mul_le_mul_of_nonneg_left
      (log_le_log (by positivity : 0 < (p:ℝ)) (Nat.cast_le.mpr hq)) (Nat.cast_nonneg _))
    rw [hl] at he
    exact_mod_cast le_of_mul_le_mul_right he (logQ_pos v)

lemma projectPrime_ne (hp : 0 < p) {x : K} (hx : x ≠ 0) : projectPrime v p x ≠ 0 :=
  div_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne'))

lemma projectPrime_unit (hp : 0 < p) {x : K} (hx : x ≠ 0) : v (projectPrime v p x) = 1 := by
  rw [projectPrime,map_div₀,map_zpow₀,map_zpow₀,place_zpow v hx,
    place_zpow v (Nat.cast_ne_zero.mpr hp.ne' : (p:K) ≠ 0),← zpow_mul,← zpow_mul,neg_mul,neg_mul,
    mul_comm (ord v x),div_self (zpow_ne_zero _ (by have := normQ_gt v; positivity))]

lemma projectPrime_height (hp : 0 < p) (hs : v (p:K) < 1) (hq : p ≤ normQ v)
    {x : K} (hx : x ≠ 0) :
    logHeight₁ (projectPrime v p x) ≤ 2 * Module.finrank ℚ K * logHeight₁ x := by
  obtain ⟨he,he'⟩ := prime_order v hp hs hq
  have ha : |(ord v x:ℝ)| * log (normQ v) ≤ logHeight₁ x := by
    rw [← abs_of_pos (logQ_pos v),← abs_mul,← neg_log_eq v hx,abs_neg]
    exact abs_le.mpr ⟨neg_le.mp (liouville v hx),log_le_height v hx⟩
  have h1 := mul_le_mul_of_nonneg_right (show (ord v (p:K):ℝ) ≤ Module.finrank ℚ K by
    exact_mod_cast he') (zero_le_logHeight₁ x)
  have h2 := mul_le_mul_of_nonneg_left ((nat_height (K := K) p).trans
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity : 0 < (p:ℝ)) (Nat.cast_le.mpr hq))
      (Nat.cast_nonneg _))) (abs_nonneg (ord v x:ℝ))
  unfold projectPrime
  rw [div_eq_mul_inv]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv,logHeight₁_zpow,logHeight₁_zpow]
  simp only [Int.cast_abs,Nat.cast_natAbs,abs_of_pos (show 0 < (ord v (p:K):ℝ) by exact_mod_cast he)]
  linarith only [h1,h2,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (Module.finrank ℚ K) (α := ℝ))]

variable {ι : Type} [Fintype ι] {u : ι → K}
lemma projectPrime_prod (hp : 0 < p) (u : ι → K) (a : ι → ℤ) :
    ∏ i, projectPrime v p (u i) ^ a i =
    (∏ i, u i ^ a i) ^ ord v (p:K) / (p:K) ^ (∑ i, a i * ord v (u i)) := by
  have he (S : Finset ι) : ∏ i ∈ S, ((p:K) ^ ord v (u i)) ^ a i =
      (p:K) ^ (∑ i ∈ S, a i * ord v (u i)) := by
    classical
    induction S using Finset.induction with
    | empty => simp
    | @insert i S hi ih =>
      rw [prod_insert hi,sum_insert hi,ih,zpow_add₀ (Nat.cast_ne_zero.mpr hp.ne'),
        mul_comm (a i),zpow_mul]
  simp only [projectPrime,div_zpow,prod_div_distrib,he,← prod_zpow]
  congr 1
  exact prod_congr rfl (fun i _ ↦ by rw [← zpow_mul,← zpow_mul,mul_comm])

lemma unit_capacity (hv : ∀ i, v (u i) = 1) (L : ι → ℕ) {J : ℕ}
    (h : (J-1) * (normQ v - 1) < ∏ i, (L i + 1)) : Capacity v u L J := by
  have he (i) : ord v (u i) = 0 := by
    have hn : u i ≠ 0 := by intro hz; simpa [hz] using hv i
    have hl := neg_log_eq v hn
    rw [hv,log_one,neg_zero] at hl
    exact_mod_cast (mul_eq_zero.mp hl.symm).resolve_right (logQ_pos v).ne'
  left
  simpa [orderWidth,he] using h
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- WeightedApprox

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {ι : Type} [Fintype ι]

theorem weighted_approx (T : ι → ℕ) (ht : ∀ i, 0 < T i)
    (r : ι → ℤ) (hr : r ≠ 0) :
    ∃ (a : ι → ℤ) (k : ℤ) (j : ι), a j ≠ 0 ∧ r j ≠ 0 ∧
      (∀ i, |(a i:ℝ)| ≤ 2 * (∏ i, (T i:ℝ))) ∧
      ∀ i, |(a i:ℝ) - k * ((r i:ℝ) / r j)| * (T i:ℝ) < 1 := by
  classical
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hr
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i ↦ |(r i:ℝ)|) ⟨l,mem_univ l⟩
  have hne : r l ≠ 0 := hl
  have hjp : 0 < |(r j:ℝ)| := (abs_pos.mpr (by exact_mod_cast hne : (r l:ℝ) ≠ 0)).trans_le
    (hj l (mem_univ l))
  have hj' : (r j:ℝ) ≠ 0 := abs_pos.mp hjp
  let A := ∏ i, T i
  let f (x : Fin (A+1)) (i : ι) := (x.val:ℝ) * ((r i:ℝ) / r j)
  let g (x : Fin (A+1)) (i : ι) := Int.fract (f x i) * (T i:ℝ)
  have hg (x i) : 0 ≤ g x i := mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg _)
  let F : Fin (A+1) → ∀ i, Fin (T i) := fun x i ↦
    ⟨⌊g x i⌋₊,(Nat.floor_lt (hg x i)).mpr
      (mul_lt_of_lt_one_left (by exact_mod_cast ht i) (Int.fract_lt_one _))⟩
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    rw [Fintype.card_pi]; simp [A])
  let a (i : ι) := ⌊f x i⌋ - ⌊f y i⌋
  let k : ℤ := x.val - (y.val:ℤ)
  have ha (i) : |(a i:ℝ) - k * ((r i:ℝ) / r j)| * (T i:ℝ) < 1 := by
    have he' : ⌊g x i⌋₊ = ⌊g y i⌋₊ := congrArg Fin.val (congrFun he i)
    have h1 := Nat.floor_le (hg x i)
    have h2 := Nat.lt_floor_add_one (g x i)
    rw [he'] at h1 h2
    have h3 := Nat.floor_le (hg y i)
    have h4 := Nat.lt_floor_add_one (g y i)
    rw [← abs_of_nonneg (Nat.cast_nonneg (T i) (α := ℝ)),← abs_mul]
    have eq : ((a i:ℝ) - k * ((r i:ℝ) / r j)) * T i = g y i - g x i := by
      simp only [a,k,g,Int.fract,f,Int.cast_sub,Int.cast_natCast]
      ring
    rw [eq,abs_lt]
    constructor <;> linarith only [h1,h2,h3,h4]
  refine ⟨a,k,j,?_,by exact_mod_cast hj',?_,ha⟩
  · simp only [a,f,div_self hj',mul_one,Int.floor_natCast,sub_ne_zero,ne_eq,Nat.cast_inj]
    exact fun h ↦ hxy (Fin.ext h)
  intro i
  have hAp : (1:ℝ) ≤ A := by
    exact_mod_cast (show 0 < A from prod_pos (fun i _ ↦ ht i))
  have hk : |(k:ℝ)| ≤ A := by
    simp only [k,Int.cast_sub,Int.cast_natCast,abs_le]
    have hx : (x.val:ℝ) ≤ A := by exact_mod_cast Nat.le_of_lt_succ x.isLt
    have hy : (y.val:ℝ) ≤ A := by exact_mod_cast Nat.le_of_lt_succ y.isLt
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) x.val,Nat.cast_nonneg (α := ℝ) y.val]
  have hr' : |(r i:ℝ) / r j| ≤ 1 := by
    rw [abs_div,div_le_one hjp]; exact hj i (mem_univ i)
  have h1 := mul_le_mul hk hr' (abs_nonneg _) (Nat.cast_nonneg A)
  rw [← abs_mul,mul_one] at h1
  have h2 := (le_mul_of_one_le_right (abs_nonneg _)
    (show (1:ℝ) ≤ T i by exact_mod_cast ht i)).trans_lt (ha i)
  rw [← Nat.cast_prod]
  change _ ≤ 2 * (A:ℝ)
  rw [abs_lt] at h2
  rw [abs_le] at h1 ⊢
  constructor <;> linarith only [hAp,h1,h2]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- SmallTorsion

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {ι : Type} [Fintype ι] {w : ι → K}

lemma monomial_sub (hw : ∀ i, w i ≠ 0) (a b : ι → ℤ) (l k : ℤ) :
    ∏ i, w i ^ (a i * l - b i * k) =
      (∏ i, w i ^ a i)^l / (∏ i, w i ^ b i)^k := by
  simp only [zpow_sub₀ (hw _),zpow_mul,prod_div_distrib,prod_zpow]

theorem small_torsion_relation (hw : ∀ i, w i ≠ 0)
    (T : ι → ℕ) (ht : ∀ i, 0 < T i)
    (hh : ∀ i, 36 * (Module.finrank ℚ K:ℝ) * Fintype.card ι * logHeight₁ (w i) ≤ T i)
    (r : ι → ℤ) (hr : r ≠ 0) (he : ∏ i, w i ^ r i = 1) :
    ∃ (a : ι → ℤ) (j : ι), a j ≠ 0 ∧ r j ≠ 0 ∧
      (∀ i, |(a i:ℝ)| ≤ 2 * (∏ i, (T i:ℝ))) ∧
      ∃ l : ℕ, 0 < l ∧ (∏ i, w i ^ a i)^l = 1 := by
  obtain ⟨a,k,j,haj,hrj,hb,ha⟩ := weighted_approx T ht r hr
  refine ⟨a,j,haj,hrj,hb,?_⟩
  by_contra! hn
  let d := Module.finrank ℚ K
  let m := Fintype.card ι
  have hd : 0 < d := Module.finrank_pos
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨j⟩
  let x := ∏ i, w i ^ a i
  have hx : x ≠ 0 := prod_ne_zero_iff.mpr (fun i _ ↦ zpow_ne_zero _ (hw i))
  have hf := height_floor x hx hn
  let b (i : ι) := a i * r j - r i * k
  have hmain : |(r j:ℝ)| * logHeight₁ x ≤ ∑ i, |(b i:ℝ)| * logHeight₁ (w i) := by
    have eq : ∏ i, w i ^ b i = x ^ r j := by
      unfold b
      rw [monomial_sub hw,he,one_zpow,div_one]
    have h := logHeight₁_prod_le univ (fun i ↦ w i ^ b i)
    rw [eq] at h
    simpa only [logHeight₁_zpow,Nat.cast_natAbs,Int.cast_abs] using h
  have hrp : 0 < |(r j:ℝ)| := abs_pos.mpr (by exact_mod_cast hrj)
  have hterm (i) : |(b i:ℝ)| * logHeight₁ (w i) < |(r j:ℝ)| / (36 * d * m) := by
    have he' : |(b i:ℝ)| = |(a i:ℝ) - k * ((r i:ℝ) / r j)| * |(r j:ℝ)| := by
      rw [← abs_mul]
      congr 1
      have : (r j:ℝ) ≠ 0 := abs_pos.mp hrp
      simp only [b,Int.cast_sub,Int.cast_mul]
      field_simp
      <;> ring
    rw [he',lt_div_iff₀ (by positivity)]
    have h1 := (mul_le_mul_of_nonneg_left (hh i)
      (abs_nonneg _)).trans_lt (ha i)
    have h2 := mul_lt_mul_of_pos_right h1 hrp
    dsimp only [d,m]
    linarith only [h2]
  have hlt := hmain.trans_lt (sum_lt_sum_of_nonempty ⟨j,mem_univ j⟩ (fun i _ ↦ hterm i))
  rw [sum_const,card_univ,nsmul_eq_mul] at hlt
  apply (mul_le_mul_of_nonneg_left hf hrp.le).not_gt
  refine hlt.trans_eq ?_
  change (m:ℝ) * _ = _ * (1/(36*d))
  field_simp
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- PrimeRank

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (n+1) → K} {r : Fin (n+1) → ℤ}

lemma prime_complement (hp : 0 < p) (he : 0 < ord v (p:K))
    (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (hr : ∏ i, projectPrime v p (u i) ^ r i = 1)
    (j : Fin (n+1)) (hj : r j ≠ 0) :
    Independent (fun i ↦ projectPrime v p (u (j.succAbove i))) := by
  intro b hb
  let a := j.insertNth (α := fun _ ↦ ℤ) 0 b
  have ha : ∏ i, projectPrime v p (u i) ^ a i = 1 := by
    rw [Fin.prod_univ_succAbove _ j]
    simpa only [a,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,zpow_zero,one_mul] using hb
  let f (x : Fin (n+1) → ℤ) := ∑ i, x i * ord v (u i)
  have hrel (x : Fin (n+1) → ℤ) (hx : ∏ i, projectPrime v p (u i) ^ x i = 1) :
      (∏ i, u i ^ x i) ^ ord v (p:K) = (p:K) ^ f x := by
    rw [projectPrime_prod v hp] at hx
    exact (div_eq_one_iff_eq (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne'))).mp hx
  have hzero (x : Fin (n+1) → ℤ) (hx : (∏ i, u i ^ x i) ^ ord v (p:K) = 1) :
      ∀ i, x i = 0 := by
    rw [← prod_zpow] at hx
    simp only [← zpow_mul] at hx
    intro i
    exact (mul_eq_zero.mp (congrFun (hi _ hx) i)).resolve_right he.ne'
  have hfr : f r ≠ 0 := by
    intro h
    exact hj (hzero r (by rw [hrel _ hr,h,zpow_zero]) j)
  have eq : (∏ i, u i ^ (a i * f r - r i * f a)) ^ ord v (p:K) = 1 := by
    rw [monomial_sub hu,div_zpow,← zpow_mul,← zpow_mul,mul_comm (f r),mul_comm (f a),
      zpow_mul,zpow_mul,hrel _ ha,hrel _ hr,← zpow_mul,← zpow_mul,mul_comm (f a),
      div_self (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne'))]
  have hprop := hzero _ eq
  have hz := hprop j
  rw [show a j = 0 from Fin.insertNth_apply_same .., zero_mul,zero_sub,neg_eq_zero] at hz
  have hfa := (mul_eq_zero.mp hz).resolve_left hj
  funext i
  have h := hprop (j.succAbove i)
  simp only [hfa,mul_zero,sub_zero,a,Fin.insertNth_apply_succAbove] at h
  exact (mul_eq_zero.mp h).resolve_right hfr

omit [NumberField K] in
lemma erase_relation {w : Fin (n+1) → K} (hw : ∀ i, w i ≠ 0) (j : Fin (n+1))
    (b a : Fin (n+1) → ℤ) :
    ∏ i, w (j.succAbove i) ^ (b (j.succAbove i) * a j - a (j.succAbove i) * b j) =
      (∏ i, w i ^ b i) ^ a j / (∏ i, w i ^ a i) ^ b j := by
  simp only [← prod_zpow,← prod_div_distrib]
  rw [Fin.prod_univ_succAbove _ j,← zpow_mul,← zpow_mul,mul_comm (b j),
    div_self (zpow_ne_zero _ (hw j)),one_mul]
  exact prod_congr rfl fun i _ ↦ by rw [zpow_sub₀ (hw _),zpow_mul,zpow_mul]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- PrimeSize

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {d q : ℕ} {V : ℝ}

lemma projection_M (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q) :
    4 * (128 * (s:ℝ) * (d:ℝ)^3)^(s-1) ≤ M s d q := by
  have hr : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  have hl := log2d hd
  have he : 128 * (s:ℝ) ≤ exp (6*s+5) := by
    calc
      _ = 2^7 * (s:ℝ) := by norm_num
      _ ≤ (exp 1)^7 * exp s := by
        gcongr
        · exact exp_ge_two
        · linarith [add_one_le_exp (s:ℝ)]
      _ ≤ _ := by rw [← exp_nat_mul,← exp_add,exp_le_exp]; push_cast; linarith
  have h1 : (1:ℝ) ≤ 128 * s := by linarith
  have h2 : (4:ℝ) ≤ 128 * s := by linarith
  have h3 : 4 * (128*(s:ℝ))^(s-1) ≤ exp (((s:ℝ)+1)*(6*s+5)) := by
    rw [← Nat.cast_add_one,exp_nat_mul,pow_succ,mul_comm]
    exact mul_le_mul ((pow_le_pow_right₀ h1 (Nat.sub_le s 1)).trans
      (pow_le_pow_left₀ (by positivity) he _)) (h2.trans he) (by norm_num) (by positivity)
  rw [mul_pow,← pow_mul,← mul_assoc]
  refine le_trans (mul_le_mul h3 (pow_le_pow_right₀ hd' (by omega : 3*(s-1) ≤ 3*s))
    (by positivity) (by positivity)) ?_
  unfold M
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq'))
  linarith only [mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ exp (((s:ℝ)+1)*(6*s+5)) * (d:ℝ)^(3*s))]

lemma projection_scale (hs : 4 ≤ s) (hd : 0 < d) (hq : 1 < q)
    (hV : 0 < V) (hR : 1 ≤ N s d * P s d V) :
    36 * (d:ℝ)^2 * (2*d)^(s-2) ≤ M s d q * P s d V := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h : 1 ≤ (8:ℝ) := by norm_num
  have he : 36 * (d:ℝ)^2 ≤ (8:ℝ)^(s-2)*(16*d)^2 := by
    exact (by nlinarith : 36*(d:ℝ)^2 ≤ (16*d)^2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h))
  have hp : 0 < P s d V := by unfold P; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (large_M (by omega : 2 ≤ s) hd hq) hp.le)
  rw [mul_assoc _ (N s d)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hR)
  refine le_trans (mul_le_mul_of_nonneg_right he (by positivity)) ?_
  rw [mul_right_comm _ ((16*(d:ℝ))^2),← mul_pow,show (8:ℝ) * (2*d) = 16*d by ring,← pow_add,
    Nat.sub_add_cancel (by omega : 2 ≤ s)]

theorem projection_grid {u : Fin (s-1) → K} (hs : 2 ≤ s) (hq : 1 < q)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u) :
    let d := Module.finrank ℚ K
    ∃ T : Fin (s-1) → ℕ, (∀ i, 0 < T i) ∧
      (∀ i, 72 * (d:ℝ)^2 * (s:ℝ) * logHeight₁ (u i) ≤ T i) ∧
      4 * (∏ i, (T i:ℝ)) ≤ M s d q * P s d (∏ i, logHeight₁ (u i)) := by
  intro d
  have hd : 0 < d := Module.finrank_pos
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  let X i := 72 * (d:ℝ)^2 * (s:ℝ) * logHeight₁ (u i)
  let T i := ⌊X i⌋₊ + 1
  refine ⟨T,fun _ ↦ Nat.succ_pos _,fun i ↦ ?_,?_⟩
  · simpa only [T,Nat.cast_add,Nat.cast_one,X] using (Nat.lt_floor_add_one (X i)).le
  have hh (i) : (T i:ℝ) ≤ 128 * s * (d:ℝ)^3 * hAbs (u i) := by
    have hpos := zero_le_logHeight₁ (u i)
    have h1 : 1 ≤ logHeight₁ (u i) * (36*d) :=
      (div_le_iff₀ (by positivity)).mp (height_floor _ (hu i) (hi.not_root i))
    have h2 : 36 * (d:ℝ) ≤ 56 * d^2 * s := by
      nlinarith [le_mul_of_one_le_right (sq_nonneg (d:ℝ)) hs']
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hpos)
    rw [show (T i:ℝ) = (⌊X i⌋₊:ℝ) + 1 by simp [T]]
    refine le_trans (add_le_add_left (Nat.floor_le (by unfold X; positivity : 0 ≤ X i)) _) ?_
    change X i + 1 ≤ _ * (logHeight₁ (u i) / (d:ℝ))
    rw [← mul_div_assoc,show 128 * (s:ℝ) * (d:ℝ)^3 * logHeight₁ (u i) / d =
        128*s*d^2*logHeight₁ (u i) by field_simp]
    unfold X
    linarith only [h3]
  refine le_trans (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) (fun i _ ↦ hh i)) (by norm_num)) ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← mul_assoc,prod_hAbs u]
  apply mul_le_mul_of_nonneg_right (projection_M hs hd hq)
  unfold P
  exact div_nonneg (prod_nonneg (fun i _ ↦ zero_le_logHeight₁ _)) (by positivity)
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- PrimeBudget

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {s d q : ℕ} {B δ V W G F : ℝ}

def unitFactor (s d : ℕ) : ℝ := 2 * (2*(d:ℝ))^(s-1)

lemma projection_log (k : ℕ) (hM : 0 < W) (hV : 0 < V) (hδ : 0 < δ) (hs : δ ≤ 1/2)
    (hF : 0 < F) (h : W * F ≤ V^(k+1)) :
    max 1 (log (W/(δ/F))) ≤ ((k:ℝ)+1) * max 1 (log (V/δ)) := by
  have he : W/(δ/F) ≤ (V/δ)^(k+1) := by
    rw [div_div_eq_mul_div,div_pow]
    exact div_le_div₀ (by positivity) h (by positivity)
      (pow_le_of_le_one hδ.le (by linarith) (by omega))
  have hl := log_le_log (by positivity) he
  rw [log_pow,Nat.cast_succ] at hl
  exact max_le (one_le_mul_of_one_le_of_one_le (by simp) (le_max_left ..))
    (hl.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)))

lemma prime_budget_same (hs : 4 ≤ s) (hd : 0 < d) (hq : 1 < q)
    (hδ : 0 < δ) (hsδ : δ ≤ 1/2) (hB : 1 ≤ B) (hV : 0 < V) (hW : 0 < W)
    (hR : 1 ≤ N s d * P s d V) (hw : W ≤ (2*(d:ℝ))^(s-1)*V) :
    U s d q W B δ / unitFactor s d ≤ U s d q V B δ := by
  let G := (2*(d:ℝ))^(s-1)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hg : 1 ≤ G := one_le_pow₀ (by linarith)
  have hx : G ≤ M s d q * P s d V := by
    refine le_trans ?_ (projection_scale hs hd hq hV hR)
    unfold G
    rw [show s-1 = s-2+1 by omega,pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hp : P s d W ≤ G * P s d V := by
    unfold P
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hw (by positivity)
  have hm := M_pos s hd hq
  have hpw : 0 < P s d W := by unfold P; positivity
  have hpv : 0 < P s d V := by unfold P; positivity
  have hl := projection_log 1 (mul_pos hm hpw) (mul_pos hm hpv) hδ hsδ
    (show (0:ℝ) < 1 by norm_num) (by
      rw [mul_one,pow_succ,pow_one]
      exact (mul_le_mul_of_nonneg_left hp hm.le).trans (by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_right hx (by positivity)))
  norm_num only [Nat.cast_one,Nat.cast_ofNat,div_one] at hl
  have hU : 1 ≤ unitFactor s d := one_le_mul_of_one_le_of_one_le (by norm_num) hg
  have h1 : mainTerm s d q W δ ≤ unitFactor s d * mainTerm s d q V δ := by
    refine (mul_le_mul hp hl (by positivity) (by positivity)).trans_eq ?_
    unfold mainTerm unitFactor G
    ring
  have h2 : δ*B/J s d ≤ unitFactor s d * (δ*B/J s d) :=
    le_mul_of_one_le_left (div_nonneg (by positivity) (J_pos _ hd).le) hU
  rw [div_le_iff₀ (by linarith : 0 < unitFactor s d),U,U,mul_comm _ (unitFactor s d),
    mul_left_comm (unitFactor s d),mul_max_of_nonneg _ _ (by linarith : 0 ≤ unitFactor s d)]
  exact mul_le_mul_of_nonneg_left (max_le_max h1 h2) (C_pos (by omega) hd hq).le

lemma prime_budget_drop (hs : 3 ≤ s) (hd : 0 < d) (hq : 1 < q)
    (hδ : 0 < δ) (hsδ : δ ≤ 1/2) (hB : 1 ≤ B) (hV : 0 < V) (hW : 0 < W)
    (hR : 1 ≤ N (s+1) d * P (s+1) d V)
    (hw : W ≤ 36 * d * (2*(d:ℝ))^(s-1)*V) :
    let F := M (s+1) d q * P (s+1) d V
    U s d q W (F*B) (δ/F) / unitFactor s d ≤ U (s+1) d q V B δ := by
  intro F
  let G := 36 * (d:ℝ)^2 * (2*d)^(s-1)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hg : 0 < G := by unfold G; positivity
  have hx : G ≤ F := projection_scale (by omega : 4 ≤ s+1) hd hq hV hR
  have hf := hg.trans_le hx
  have hm := M_pos s hd hq
  have hpw : 0 < P s d W := by unfold P; positivity
  have hpv : 0 < P (s+1) d V := by unfold P; positivity
  have hp : P s d W ≤ G * P (s+1) d V := by
    refine le_trans (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ (d:ℝ)^(s-1))) ?_
    unfold G P
    rw [Nat.add_sub_cancel,show (d:ℝ)^s = (d:ℝ)^(s-1)*d by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    exact le_of_eq (by field_simp)
  have hl := projection_log 2 (mul_pos hm hpw) hf hδ hsδ hf (by
    rw [pow_succ,sq]
    apply mul_le_mul_of_nonneg_right _ hf.le
    refine (mul_le_mul (M_step (by omega : 2 ≤ s) hd hq) hp hpw.le (M_pos _ hd hq).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right hx hf.le)
  norm_num only [Nat.cast_one,Nat.cast_ofNat,div_one] at hl
  have h1 : mainTerm s d q W (δ/F) ≤ (3*G) * mainTerm (s+1) d q V δ := by
    refine (mul_le_mul hp hl (by positivity) (by positivity)).trans_eq ?_
    unfold mainTerm F
    ring
  have h2 : δ/F*(F*B)/J s d ≤ (3*G) * (δ*B/J (s+1) d) := by
    rw [← mul_assoc,div_mul_cancel₀ _ hf.ne',J_step,div_mul_eq_div_div_swap,← mul_div_assoc,
      le_div_iff₀ (by positivity),mul_comm _ (4 * (d:ℝ)^2)]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (by positivity) (J_pos _ hd).le)
    have h := le_mul_of_one_le_right (by positivity : 0 ≤ 36 * (d:ℝ)^2)
      (one_le_pow₀ (n := s-1) (show 1 ≤ 2 * (d:ℝ) by linarith))
    unfold G
    linarith
  have hc := C_pos (by omega : 2 ≤ s) hd hq
  have hu : 0 < unitFactor s d := by unfold unitFactor; positivity
  have he : 3*G ≤ 1024 * (d:ℝ)^3 * unitFactor s d := by
    unfold G unitFactor
    rw [← mul_assoc 3,← mul_assoc (1024 * (d:ℝ)^3)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_right₀ hd' (by decide : 2 ≤ 3)]) (by positivity)
  rw [div_le_iff₀ hu,U,U,mul_right_comm _ _ (unitFactor s d)]
  have hmax := max_le_max h1 h2
  rw [← mul_max_of_nonneg _ _ (by positivity : 0 ≤ 3*G)] at hmax
  refine (mul_le_mul_of_nonneg_left hmax hc.le).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (le_trans (hpv.le.trans
    (mainTerm_ge _ _ _ hV.le _)) (le_max_left ..))
  refine (mul_le_mul_of_nonneg_left he hc.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coeff_step (by omega) hd hq) hu.le
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- UnitFailure

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}

structure UnitFailure (v : FinitePlace K) (s : ℕ) (u : Fin (s-1) → K)
    (b : Fin (s-1) → ℤ) (z : K) (B δ : ℝ) : Prop where
  size : 4 ≤ s
  unit : ∀ i, v (u i) = 1
  nonzero : ∀ i, u i ≠ 0
  indep : Independent u
  active : b ≠ 0
  root : ∃ k : ℕ, 0 < k ∧ z^k = 1
  large : 1 ≤ B
  bounded : ∀ i, |(b i:ℝ)| ≤ B
  nz : 1-z*∏ i, u i ^ b i ≠ 0
  pos : 0 < δ
  small : δ ≤ 1/2
  fail : U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ /
    unitFactor s (Module.finrank ℚ K) < -log (v (1-z*∏ i, u i ^ b i))

def UnitCounter (v : FinitePlace K) (s : ℕ) := ∃ u b z B δ, UnitFailure v s u b z B δ

variable {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {B δ : ℝ}

lemma UnitFailure.capacity (h : UnitFailure v s u b z B δ) {L : Fin (s-1) → ℕ} {J : ℕ}
    (hc : (J-1) * (normQ v - 1) < ∏ i, (L i + 1)) : Capacity v u L J :=
  unit_capacity v h.unit _ hc

omit [NumberField K] in
lemma torsion_product {y : K} (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1)
    (hy : ∃ k : ℕ, 0 < k ∧ y^k = 1) (m n : ℤ) :
    ∃ k : ℕ, 0 < k ∧ (z^m*y^n)^k = 1 := by
  obtain ⟨k,hk,hz⟩ := hz
  obtain ⟨l,hl,hy⟩ := hy
  refine ⟨k*l,Nat.mul_pos hk hl,?_⟩
  have hs (x : K) (a : ℤ) (e : ℕ) (he : x^e = 1) : (x^a)^e = 1 := by
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,he,one_zpow]
  rw [mul_pow,pow_mul,hs _ _ _ hz,one_pow,mul_comm k,pow_mul,hs _ _ _ hy,one_pow,one_mul]

lemma Violation.unit_transfer (h : Violation v s u b z B δ)
    (hn : 4 ≤ n) {w : Fin (n-1) → K} {c : Fin (n-1) → ℤ} {ξ : K}
    {Δ : ℤ} {B' δ' : ℝ} (hΔ : Δ ≠ 0)
    (hu : ∀ i, v (w i) = 1) (hw : ∀ i, w i ≠ 0) (hi : Independent w)
    (hz : ∃ l : ℕ, 0 < l ∧ ξ^l = 1)
    (he : ξ * ∏ i, w i ^ c i = (z*∏ i, u i ^ b i)^Δ)
    (hB : 1 ≤ B') (hb : ∀ i, |(c i:ℝ)| ≤ B') (hd : 0 < δ') (hd' : δ' ≤ 1/2)
    (hle : U n (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (w i)) B' δ' /
        unitFactor n (Module.finrank ℚ K) ≤
      U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ) :
    UnitCounter v n := by
  obtain ⟨_,hne,hv⟩ := h.data
  have hnz := monomial_not_root h.indep hne
  have hy := nontorsion hnz h.root hΔ
  have hx : v (z*∏ i, u i ^ b i) = 1 := by
    obtain ⟨k,hk,hz⟩ := h.root
    rw [map_mul,hv,root_unit v hk hz,one_mul]
  refine ⟨w,c,ξ,B',δ',hn,hu,hw,hi,?_,hz,hB,hb,by rw [he]; exact hy,hd,hd',?_⟩
  · intro h0
    obtain ⟨l,hl,hξ⟩ := hz
    simp only [h0,Pi.zero_apply,zpow_zero,prod_const_one,mul_one] at he
    rw [he,← zpow_natCast,← zpow_mul] at hξ
    exact nontorsion hnz h.root (mul_ne_zero hΔ (Int.natCast_ne_zero.mpr hl.ne'))
      (sub_eq_zero.mpr hξ.symm)
  · rw [he]
    exact hle.trans_lt (h.fail.trans_le (neg_le_neg (log_le_log
      (FinitePlace.pos_iff.mpr hy) (close_int v hx Δ))))

lemma Violation.unit_original (h : Violation v s u b z B δ) (hv : ∀ i, v (u i) = 1) :
    UnitCounter v s := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hd' : (1:ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast hd
  have hV : 0 < ∏ i, logHeight₁ (u i) := prod_pos (fun i _ ↦ ht_pos h.nonzero h.indep i)
  refine h.unit_transfer h.four (Δ := 1) one_ne_zero hv h.nonzero h.indep h.root
    (by rw [zpow_one]) h.large h.bounded h.pos h.small ?_
  exact prime_budget_same h.four hd (normQ_gt v) h.pos h.small h.large hV hV
    (prod_control (s := s) h.nonzero h.indep).1
    (le_mul_of_one_le_left hV.le (one_le_pow₀ (by linarith)))
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- UnitRoute

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}

variable {u : Fin (n+1) → K} {b : Fin (n+1) → ℤ} {z : K} {B δ : ℝ}

theorem Violation.project (h : Violation v (n+2) u b z B δ) (hn : 5 ≤ n+2) :
    UnitCounter v (n+2) ∨ UnitCounter v (n+1) := by
  obtain ⟨p,hp,hs,f,hf,hq⟩ := residue_prime v
  have hpq : p ≤ normQ v := by rw [hq]; exact Nat.le_self_pow hf.ne' _
  let d := Module.finrank ℚ K
  let e := ord v (p:K)
  let w i := projectPrime v p (u i)
  let V := ∏ i, logHeight₁ (u i)
  let F := M (n+2) d (normQ v) * P (n+2) d V
  have hd : 0 < d := Module.finrank_pos
  have he : 0 < e := (prime_order v hp.pos hs hpq).1
  have hw (i) : w i ≠ 0 := projectPrime_ne v hp.pos (h.nonzero i)
  have hv (i) : v (w i) = 1 := projectPrime_unit v hp.pos (h.nonzero i)
  have hh (i) : logHeight₁ (w i) ≤ 2 * (d:ℝ) * logHeight₁ (u i) :=
    projectPrime_height v hp.pos hs hpq (h.nonzero i)
  have hV : 0 < V := prod_pos (fun i _ ↦ ht_pos h.nonzero h.indep i)
  have hR := (prod_control (s := n+2) h.nonzero h.indep).1
  have hid : ∏ i, w i ^ b i = (∏ i, u i ^ b i) ^ e := by
    unfold w
    erw [projectPrime_prod v hp.pos,ord_relation v h.nonzero h.data.2.2,zpow_zero,div_one]
  by_cases hi : Independent w
  · left
    have hz : ∃ k : ℕ, 0 < k ∧ (z^e)^k = 1 := by
      simpa only [zpow_zero,mul_one] using torsion_product h.root h.root e 0
    refine h.unit_transfer (by omega : 4 ≤ n+2) he.ne' hv hw hi hz
      (by erw [hid,mul_zpow]; rfl) h.large h.bounded h.pos h.small ?_
    refine prime_budget_same (by omega : 4 ≤ n+2) hd (normQ_gt v) h.pos h.small h.large hV
      (prod_pos (fun i _ ↦ ht_pos hw hi i)) hR ?_
    refine le_trans (prod_le_prod₀ (fun _ _ ↦ zero_le_logHeight₁ _) (fun i _ ↦ hh i)) ?_
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  right
  unfold Independent at hi
  push Not at hi
  obtain ⟨r,hr,hr'⟩ := hi
  obtain ⟨T,ht,hth,htp⟩ := projection_grid (s := n+2) (by omega) (normQ_gt v) h.nonzero h.indep
  have hT (i) : 36 * (d:ℝ) * Fintype.card (Fin (n+1)) * logHeight₁ (w i) ≤ T i := by
    refine le_trans (mul_le_mul_of_nonneg_left (hh i) (by positivity)) (le_trans ?_ (hth i))
    rw [Fintype.card_fin]
    change _ ≤ 72 * (d:ℝ)^2 * ((n+2:ℕ):ℝ) * _
    push_cast
    linarith only [mul_nonneg (sq_nonneg (d:ℝ)) (zero_le_logHeight₁ (u i))]
  obtain ⟨a,j,haj,hrj,ha,hroot⟩ := small_torsion_relation hw T ht hT r hr' hr
  let y := ∏ i, w i ^ a i
  let w' i := w (j.succAbove i)
  let c i := b (j.succAbove i) * a j - a (j.succAbove i) * b j
  have hi' : Independent w' := prime_complement hp.pos he h.nonzero h.indep hr j hrj
  have hF : 1 ≤ F := by
    refine le_trans hR (mul_le_mul_of_nonneg_right ?_ (by unfold P; positivity))
    exact (le_mul_of_one_le_right (N_pos _ hd).le
      (show (1:ℝ) ≤ normQ v by exact_mod_cast (normQ_gt v).le)).trans
      (Nq_le_M (by omega) hd (normQ_gt v))
  have hf' : 0 < F := by linarith
  have hB := zero_le_one.trans h.large
  have hcb (i) : |(c i:ℝ)| ≤ F*B := by
    let k := j.succAbove i
    simp only [c,Int.cast_sub,Int.cast_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,mul_comm |(b (j.succAbove i):ℝ)|]
    have hb' (l l') := mul_le_mul (ha l) (h.bounded l') (abs_nonneg _) (by positivity)
    refine (add_le_add (hb' j k) (hb' k j)).trans ?_
    change _ ≤ F*B
    have hll : 4 * (∏ i : Fin (n+1), (T i:ℝ)) ≤ F := htp
    linarith only [mul_le_mul_of_nonneg_right hll hB]
  have hW : 0 < ∏ i, logHeight₁ (w' i) := prod_pos
    (fun i _ ↦ ht_pos (fun i ↦ hw _) hi' i)
  have hc : ∏ i, logHeight₁ (w' i) ≤ 36 * d * (2*(d:ℝ))^n * V := by
    refine le_trans (prod_le_prod₀ (fun _ _ ↦ zero_le_logHeight₁ _)
      (fun i _ ↦ hh (j.succAbove i))) ?_
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    have h1 : 1 ≤ logHeight₁ (u j) * (36*d) := (div_le_iff₀ (by positivity)).mp
      (height_floor _ (h.nonzero j) (h.indep.not_root j))
    unfold V
    rw [Fin.prod_univ_succAbove _ j]
    refine le_trans (le_mul_of_one_le_left (by
      exact mul_nonneg (by positivity) (prod_nonneg (fun i _ ↦ zero_le_logHeight₁ _))) h1) ?_
    exact le_of_eq (by ring)
  have hξ := torsion_product h.root hroot (e * a j) (b j)
  refine h.unit_transfer (by omega : 4 ≤ n+1) (mul_ne_zero he.ne' haj)
    (w := w') (c := c) (fun i ↦ hv _) (fun i ↦ hw _) hi' hξ ?_
    (one_le_mul_of_one_le_of_one_le hF h.large) hcb (div_pos h.pos hf')
    ((div_le_self h.pos.le hF).trans h.small)
    (prime_budget_drop (by omega : 3 ≤ n+1) hd (normQ_gt v) h.pos h.small h.large hV hW hR hc)
  change z^(e*a j) * y^(b j) * (∏ i, w (j.succAbove i) ^ c i) = _
  unfold c
  rw [erase_relation hw j b a,hid,← zpow_mul,mul_assoc,
    mul_div_cancel₀ _ (zpow_ne_zero _ (prod_ne_zero_iff.mpr (fun i _ ↦ zpow_ne_zero _ (hw i)))),
    mul_zpow]
  rfl

theorem Counter.to_units (h : Counter v s) :
    ∃ m ≤ s, UnitCounter v m := by
  obtain ⟨m,hm,u,b,z,B,δ,h⟩ := least_failure h
  have hs := h.toViolation.four
  by_cases h4 : m ≤ 4
  · exact ⟨m,hm,h.toViolation.unit_original (h.flat h4)⟩
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  rcases h.toViolation.project (by omega) with h' | h'
  · exact ⟨_,hm,h'⟩
  · exact ⟨_,by omega,h'⟩
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
