import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z14ProbGrid

section PartAnalog
noncomputable section
namespace Shape
open Finset Quarter BH04 Complex ComplexConjugate
open scoped Classical
variable {K k n : ℕ} {ω : Pick K} {t : ℝ}

lemma osc_diff (s t u : ℝ) : ‖osc t u - osc s u‖ ≤ |t-s| * |u| := by
  have h : osc t u - osc s u = (Complex.exp (I*((↑((t-s)*u)):ℂ)) - 1) * osc s u := by
    rw [sub_mul,one_mul]
    congr 1
    unfold osc
    rw [←Complex.exp_add];congr 1;push_cast;ring
  rw [h,norm_mul,osc_norm,mul_one,←abs_mul,←Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma m_log (hK : minK ≤ (K:ℝ)) (e : BlkIdx K) :
    |Real.log (mBlk K e)| ≤ base K := by
  have h1 := (aBox_bounds hK).hN_ge1
  have hn := (aBox_bounds hK).hN_pos
  have hh := (blk_basic_bounds hK).1 e
  have hm := h1.trans hh.1
  rw [abs_of_nonneg (Real.log_nonneg hm)]
  apply (Real.log_le_log (by linarith) hh.2).trans
  rw [Real.log_mul (by norm_num) hn.ne']
  have hx := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9)
  unfold base
  linarith [logK_small hK,(aBox_bounds hK).hlogN,(cap_bounds_aux hK)]
where
  cap_bounds_aux (hK : minK ≤ (K:ℝ)) : (K:ℝ) ≤ ((K^2:ℕ):ℝ) := by
    rw [Nat.cast_pow];nlinarith [(aBox_bounds hK).hK_ge]

lemma cpick_diff (hK : minK ≤ (K:ℝ)) (hc : Counts k ω) (b : Bool) (s t : ℝ) :
    ‖cpick K k (freqW K b t) ω - cpick K k (freqW K b s) ω‖ ≤
      |t-s| * base K * (7*K) := by
  rw [cpick,cpick,←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hc.centered (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [←sub_mul,freqW,freqW,←mul_sub,norm_mul,norm_mul,norm_real,norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (mul_le_of_le_one_left (norm_nonneg _) (flag_le ..)).trans
    ((osc_diff ..).trans (mul_le_mul_of_nonneg_left (m_log hK e) (abs_nonneg _)))

lemma cpick_abs (hc : Counts k ω) (b : Bool) (t : ℝ) :
    ‖cpick K k (freqW K b t) ω‖ ≤ 7*K := by
  apply (norm_sum_le ..).trans
  refine le_trans (sum_le_sum fun e _ => ?_) hc.centered
  rw [norm_mul,norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (freqW_le ..)

lemma cpick_sign (k : ℕ) (ω : Pick K) (b : Bool) (t : ℝ) :
    ‖cpick K k (freqW K b t) ω‖ = ‖cpick K k (freqW K b |t|) ω‖ := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
  have he : cpick K k (freqW K b (-t)) ω = conj (cpick K k (freqW K b t) ω) := by
    unfold cpick freqW osc
    simp only [map_sum,map_mul,←Complex.exp_conj,conj_ofReal,conj_I,neg_mul,ofReal_neg,mul_neg]
  rw [abs_of_nonpos h,he,norm_conj]

def freqL (K : ℕ) (t : ℝ) := 3 * Real.log (base K) + Real.log (1+|t|)

lemma freqL_ge (hK : minK ≤ (K:ℝ)) (t : ℝ) : 1 ≤ freqL K t := by
  unfold freqL base;linarith [(aBox_bounds hK).hlogN,Real.log_nonneg (show 1 ≤ 1+|t| by simp)]

lemma near_grid (hK : minK ≤ (K:ℝ)) (hc : Counts k ω) (b : Bool) (t : ℝ) :
    let n := ⌊|t| * (base K)^2⌋₊
    ‖cpick K k (freqW K b |t|) ω - cpick K k (freqGrid K b n) ω‖ ≤ 1 ∧
      budgetL K n ≤ freqL K t := by
  intro n
  have hn := (aBox_bounds hK).hN_pos
  have hp : 0 < base K := hn
  have hl : (n:ℝ) ≤ |t| * (base K)^2 := Nat.floor_le (by positivity)
  have hu : |t| * (base K)^2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  constructor
  · apply (cpick_diff hK hc b _ _).trans
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr hl))]
    calc
      _ ≤ 1/(base K)^2 * base K * (7*K) := by
        gcongr
        rw [sub_le_iff_le_add,←add_div,le_div_iff₀ (by positivity)];linarith
      _ ≤ _ := by
        have h0 : 7*(K:ℝ) ≤ base K := by
          rw [base,Nat.cast_pow];nlinarith [(aBox_bounds hK).hK_ge]
        field_simp;linarith
  · have hh : (n:ℝ)+1 ≤ (base K)^2 * (1+|t|) := by
      nlinarith only [hl,one_le_pow₀ (aBox_bounds hK).hN_ge1 (n:=2)]
    unfold budgetL freqL
    have h1 := Real.log_le_log (by positivity) hh
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,Nat.cast_ofNat] at h1
    linarith

theorem cpick_uniform (h : Raw K k) (hg : GoodGrid k ω) (b : Bool) (t : ℝ) :
    ‖cpick K k (freqW K b t) ω‖ ≤ 11*Real.sqrt K*Real.sqrt (freqL K t) := by
  have hc := good_counts h hg
  have ht : 1 ≤ Real.sqrt (freqL K t) := Real.one_le_sqrt.mpr (freqL_ge h.hK t)
  have hk : 1 ≤ Real.sqrt K := Real.one_le_sqrt.mpr (by linarith [(aBox_bounds h.hK).hK_ge])
  obtain ⟨h1,h2⟩ := near_grid h.hK hc b t
  let n := ⌊|t| * base K^2⌋₊
  by_cases h3 : budgetL K n ≤ K
  · rw [cpick_sign]
    apply (norm_le_norm_sub_add _ (cpick K k (freqGrid K b n) ω)).trans
    apply (add_le_add h1 (hg b n h3)).trans
    have h4 : Real.sqrt (budgetL K n) ≤ Real.sqrt (freqL K t) := Real.sqrt_le_sqrt h2
    nlinarith [mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg K)]
  · apply (cpick_abs hc b t).trans
    have h4 : Real.sqrt K ≤ Real.sqrt (freqL K t) :=
      Real.sqrt_le_sqrt ((le_of_not_ge h3).trans h2)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) K)]

end Shape
end
end PartAnalog

section PartMixed
noncomputable section
namespace Shape
open Finset Quarter BH04
open scoped Classical
variable {K k m l r : ℕ} {V x : ℝ} {ω : Pick K}

def applyL (k : ℕ) (ω : Pick K) (l : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  ∑ J ∈ layers K l, coeff k ω J * f (x / raw K J)

def comb (k : ℕ) (ω : Pick K) (l r : ℕ) (x : ℝ) :=
  applyL k ω l (rem K k r) x

lemma comb_row (k : ℕ) (ω : Pick K) (l r : ℕ) (x : ℝ) :
    comb k ω l r x = ∑ J ∈ layers K l, ∑ n ∈ ps K r,
      coeff k ω J * pw K k r n * saw (x / ((raw K J * n : ℕ):ℝ)) := by
  simp only [comb,applyL,rem,remainder,id_eq,Nat.cast_mul,mul_sum,mul_assoc,div_div]

lemma comb_swap (k : ℕ) (ω : Pick K) (l r : ℕ) (x : ℝ) :
    comb k ω l r x = ∑ n ∈ ps K r, pw K k r n * applyL k ω l saw (x/n) := by
  rw [comb_row,sum_comm]
  exact sum_congr rfl fun n hn => by
    rw [applyL,mul_sum]
    exact sum_congr rfl fun J hJ => by rw [div_div,Nat.cast_mul,mul_comm (n:ℝ)];ring

lemma comb_base (k : ℕ) (ω : Pick K) (r : ℕ) (x : ℝ) :
    comb k ω 0 r x = rem K k r x := by
  simp [comb,applyL,layers,coeff,raw]

lemma no_mean (K k : ℕ) (x : ℝ) : rem K k 0 x = saw x := by
  rw [rem,remainder]
  change ∑ n ∈ ps K 0, pw K k 0 n * saw (x/n) = _
  rw [power_real (mBlk K) (mean K k) 0 (fun n => saw (x/n))]
  simp [num,row]

lemma no_center (k : ℕ) (ω : Pick K) (l : ℕ) (x : ℝ) :
    comb k ω l 0 x = applyL k ω l saw x := by
  rw [comb,show rem K k 0 = saw by funext;exact no_mean ..]

lemma saw_ds (hx : 0 ≤ x) : |saw x| ≤ x^ds := by
  rcases lt_or_ge x 1 with h|h
  · rw [saw,Nat.floor_eq_zero.mpr h,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg hx]
    rcases hx.eq_or_lt with rfl|hp
    · exact Real.zero_rpow ds_pos.ne' |>.symm.le
    simpa using Real.rpow_le_rpow_of_exponent_ge hp h.le (show ds ≤ 1 by norm_num [ds])
  exact (saw_le hx).trans (Real.one_le_rpow h ds_pos.le)

def loss (K r : ℕ) := Real.sqrt (grow K ^ r)
lemma loss_pos (hK : minK ≤ (K:ℝ)) (r : ℕ) : 0 < loss K r := by
  have h := (aBox_bounds hK).hK_pos
  unfold loss grow;positivity

lemma rem_all (hRH : RiemannHypothesis) (h : Raw K k) (r : ℕ) (hx : 0 ≤ x) :
    |rem K k r x| ≤ x^ds / loss K r := by
  rcases r with _|r
  · simpa [loss,no_mean] using saw_ds hx
  exact rem_det hRH h (by omega) hx

lemma layer_bounds {J : Finset (BlkIdx K)} (hj : J ∈ layers K l) :
    base K ^ l ≤ (raw K J:ℝ) ∧ (raw K J:ℝ) ≤ (cap K : ℝ)^l := by
  rw [cap_cast]
  exact raw_bounds (J:=∅) (by simpa only [parts,sdiff_empty] using hj)

def funC (K k r : ℕ) (x : ℝ) (J : Finset (BlkIdx K)) :=
  parity J * rem K k r (x / raw K J)

lemma comb_chaos (k : ℕ) (ω : Pick K) (l r : ℕ) (x : ℝ) :
    comb k ω l r x = chaos (qBlk K k) l (funC K k r x) ω := by
  unfold comb applyL chaos
  refine sum_congr rfl fun J _ => ?_
  rw [coeff_eq,funC];ring

lemma funC_bound (hRH : RiemannHypothesis) (h : Raw K k) (r : ℕ) (hx : 0 ≤ x)
    {J : Finset (BlkIdx K)} (hJ : J ∈ layers K l) :
    |funC K k r x J| ≤ (x/base K^l)^ds / loss K r := by
  have hp := (aBox_bounds h.hK).hN_pos
  rw [funC,abs_mul,parity_abs,one_mul]
  exact (rem_all hRH h r (by positivity)).trans
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hx (by positivity) (layer_bounds hJ).1) ds_pos.le)
      (loss_pos h.hK r).le)

def price (K l r : ℕ) (V : ℝ) :=
  (1/(base K ^ l))^ds / loss K r * (V * dev K l)^l * V^(l+r)

lemma price_pos (hK : minK ≤ (K:ℝ)) (hv : 0 < V) (l r : ℕ) : 0 < price K l r V := by
  have hl := loss_pos hK r
  have hd := dev_pos K l
  have hn := (aBox_bounds hK).hN_pos
  unfold price; positivity

lemma Budget.mixed_pt (h : Budget K k m V) (hRH : RiemannHypothesis)
    (hl : 1 ≤ l) (r : ℕ) (hx : 0 < x) :
    High (qBlk K k) (cost K (l+r))
      (fun ω => |comb k ω l r x| ≤ x^ds * price K l r V) := by
  have hp := (aBox_bounds h.hK).hN_pos
  have hc := loss_pos h.hK r
  have hf := h.full hl r (B:=(x/base K^l)^ds / loss K r) (by positivity) (funC K k r x)
    (fun _ hJ => funC_bound hRH h.toRaw r hx.le hJ)
  refine hf.map fun ω hw => ?_
  rw [comb_chaos,price]
  refine hw.trans_eq ?_
  rw [div_eq_mul_one_div x,Real.mul_rpow hx.le (by positivity)];ring

end Shape
end
end PartMixed

section PartAffine
noncomputable section
namespace Shape
open Finset Quarter BH04
open scoped Classical
variable {K k m l r : ℕ} {V x : ℝ}

lemma ps_pos (hK : minK ≤ (K:ℝ)) {n : ℕ} (h : n ∈ ps K r) : 1 ≤ n := by
  have hl := (one_le_pow₀ (aBox_bounds hK).hN_ge1).trans (ps_bounds h).1
  exact_mod_cast hl

lemma layer_big (hK : minK ≤ (K:ℝ)) (hl : 1 ≤ l)
    {J : Finset (BlkIdx K)} (hJ : J ∈ layers K l) : 1 < raw K J := by
  have hn : 100 ≤ base K := by exact_mod_cast N_ge hK
  have hr := (le_self_pow₀ (by linarith : 1 ≤ base K) (by omega : l ≠ 0)).trans (layer_bounds hJ).1
  exact_mod_cast (by linarith : 1 < (raw K J:ℝ))

lemma layer_card (hK : minK ≤ (K:ℝ)) (l : ℕ) :
    ((layers K l).card:ℝ) ≤ (cap K : ℝ)^l := by
  have hh : (layers K l).image (raw K) ⊆ Icc 1 ((cap K)^l) := by
    intro n hn
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨by exact_mod_cast raw_pos hK J, by exact_mod_cast (layer_bounds hJ).2⟩
  have hm := card_le_card hh
  have hinj : Function.Injective (raw K) := prod_inj hK
  rw [card_image_iff.mpr hinj.injOn,Nat.card_Icc,Nat.add_sub_cancel] at hm
  exact_mod_cast hm

lemma coeff_le (hq : QBlkProps K k) (ω : Pick K) (J : Finset (BlkIdx K)) :
    |coeff k ω J| ≤ 1 := by
  rw [coeff_eq,abs_mul,parity_abs,one_mul,abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun e _ => ?_
  rw [etaE,abs_le]
  obtain ⟨h1,h2⟩ := hq.hq01 e
  split <;> constructor <;> linarith

lemma layer_mass (h : Raw K k) (ω : Pick K) (l : ℕ) :
    (∑ J ∈ layers K l, |coeff k ω J|) ≤ (cap K:ℝ)^l := by
  refine (sum_le_sum (s:=layers K l) (fun J _ => coeff_le h.hq ω J)).trans ?_
  simpa using layer_card h.hK l

lemma cap_bounds (hK : minK ≤ (K:ℝ)) :
    (K:ℝ) ≤ base K ∧ base K ≤ (cap K:ℝ) := by
  have h1 : 1 ≤ (K:ℝ) := by linarith [(aBox_bounds hK).hK_ge]
  rw [cap_cast,base,Nat.cast_pow]
  exact ⟨by nlinarith,by nlinarith⟩

lemma pw_mass_cap (h : Raw K k) (r : ℕ) :
    ∑ n ∈ ps K r, |pw K k r n| ≤ (cap K:ℝ)^r := by
  rw [cap_cast]
  exact (pw_mass h.hK h.hq r).trans
    (pow_le_pow_left₀ (by positivity) (by linarith [h.hM,(cap_bounds h.hK).1,Nat.cast_nonneg (α:=ℝ) K]) _)

lemma comb_mass (h : Raw K k) (ω : Pick K) (l r : ℕ) (hx : 0 ≤ x) :
    |comb k ω l r x| ≤ (cap K:ℝ)^(l+r) := by
  rw [comb_row,pow_add]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul (layer_mass h ω l)
    (pw_mass_cap h r) (by positivity) (by positivity)))
  rw [sum_mul]
  refine sum_le_sum fun J _ => ?_
  rw [mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun n _ => ?_
  rw [abs_mul,abs_mul]
  exact mul_le_of_le_one_right (by positivity) (saw_le (by positivity))

lemma saw_step {n : ℕ} (hn : 1 < n) (x : ℝ) :
    saw (x / n) = saw ((⌊x⌋₊:ℝ) / n) + (x-⌊x⌋₊) * saw (1/n) := by
  have hf : ⌊(1:ℝ)/n⌋₊ = 0 :=
    Nat.floor_eq_zero.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast hn))
  simp only [saw,hf,Nat.floor_div_natCast,Nat.floor_natCast]
  push_cast;ring

lemma comb_step (hK : minK ≤ (K:ℝ)) (hl : 1 ≤ l) (ω : Pick K) (k r : ℕ) (x : ℝ) :
    comb k ω l r x = comb k ω l r ⌊x⌋₊ + (x-⌊x⌋₊) * comb k ω l r 1 := by
  simp only [comb_row,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun J hJ => sum_congr rfl fun n hn => ?_
  have h : 1 < raw K J * n := (layer_big hK hl hJ).trans_le
    (Nat.le_mul_of_pos_right _ (ps_pos hK hn))
  rw [saw_step h x]
  ring

lemma comb_zero (k : ℕ) (ω : Pick K) (l r : ℕ) :
    comb k ω l r 0 = 0 := by simp [comb_row,saw]

lemma floor_interpolate {f : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C) (hf : f 0 = 0)
    (ha : ∀ x : ℝ, f x = f ⌊x⌋₊ + (x-⌊x⌋₊)*f 1)
    (hn : ∀ n : ℕ, 1 ≤ n → |f n| ≤ (n:ℝ)^ds * C)
    (hx : 0 ≤ x) : |f x| ≤ 2 * (x^ds * C) := by
  have hh : |f 1| ≤ C := by simpa using hn 1 le_rfl
  rw [ha x]
  apply (abs_add_le ..).trans
  rw [two_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx))]
  have hp : 0 ≤ x^ds*C := by positivity
  apply add_le_add
  · rcases Nat.eq_zero_or_pos ⌊x⌋₊ with he|he
    · simpa [he,hf] using hp
    exact (hn _ he).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (Nat.floor_le hx) ds_pos.le) hc)
  exact mul_le_mul (by
    rw [← neg_sub,← abs_of_nonpos (by linarith [Nat.floor_le hx] : (⌊x⌋₊:ℝ)-x ≤ 0)]
    exact saw_ds hx) hh (abs_nonneg _) (by positivity)

end Shape
end
end PartAffine

section PartSweep
noncomputable section
namespace Shape
open Finset Quarter BH04
open scoped Classical
variable {K k m l r : ℕ} {V x : ℝ}

lemma Raw.root (h : Raw K k) : grow K ≤ (K:ℝ) :=
  (le_self_pow₀ (by linarith [h.hw] : 1 ≤ grow K)
    (by decide : (100000:ℕ) ≠ 0)).trans_eq (grow_pow K)

lemma Budget.price_lo (h : Budget K k m V) (l r : ℕ) :
    1 / Real.sqrt ((cap K:ℝ)^(l+r)) ≤ price K l r V := by
  have hn := (aBox_bounds h.hK).hN_ge1
  have hp := (aBox_bounds h.hK).hN_pos
  have hv : 1 ≤ V := by linarith [h.hv]
  have hl := loss_pos h.hK r
  have hd := dev_pos K l
  have hs : (base K^l)^ds ≤ Real.sqrt ((cap K:ℝ)^l) := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hn) (by norm_num [ds] : ds ≤ 1/2)).trans
      (Real.rpow_le_rpow (by positivity)
        (pow_le_pow_left₀ hp.le (cap_bounds h.hK).2 _) (by norm_num))
  have hw : loss K r ≤ Real.sqrt ((cap K:ℝ)^r) := by
    refine Real.sqrt_le_sqrt (pow_le_pow_left₀ (by linarith [h.hw] : 0 ≤ grow K)
      (h.toRaw.root.trans ((cap_bounds h.hK).1.trans (cap_bounds h.hK).2)) _)
  rw [price,Real.div_rpow zero_le_one (by positivity),Real.one_rpow,
    div_div, pow_add,Real.sqrt_mul (by positivity)]
  have hx : 0 < (base K^l)^ds * loss K r := by positivity
  apply le_trans (div_le_div_of_nonneg_left zero_le_one hx (mul_le_mul hs hw hl.le (by positivity)))
  exact le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀
    (one_le_mul_of_one_le_of_one_le hv (dev_ge K l)) (n:=l)))
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hv))

private lemma tail_ext {U p : ℝ} (hu : 1 ≤ U) (hp : 1/Real.sqrt U ≤ p) (hx : U^7 ≤ x) :
    U ≤ x^ds * p := by
  have hu' : 0 < U := by linarith
  have hx' := (pow_pos hu' 7).trans_le hx
  apply le_trans _ (mul_le_mul (Real.rpow_le_rpow (by positivity) hx ds_pos.le)
    hp (by positivity) (by positivity))
  rw [←Real.log_le_log_iff hu' (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_one,Real.log_sqrt hu'.le,
    Real.log_rpow (by positivity),Real.log_pow]
  norm_num [ds]
  linarith [Real.log_nonneg hu]

def Mixed (k l r : ℕ) (V : ℝ) (ω : Pick K) :=
  ∀ x : ℝ, 0 ≤ x → |comb k ω l r x| ≤ 2 * (x^ds * price K l r V)

lemma grid7 (hK : minK ≤ (K:ℝ)) (l : ℕ) :
    ((Icc 1 ((cap K ^l)^7)).card:ℝ) * cost K l ≤ (1/100:ℝ)^l := by
  have hh := cap_lb hK
  have hp : (0:ℝ) < cap K := by linarith
  rw [Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_pow,Nat.cast_pow,←pow_mul,mul_comm l 7,pow_mul,cost,←mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [show (8:ℕ)=7+1 by decide,pow_succ _ 7]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hh (pow_pos hp 7).le]

lemma Budget.mixed (h : Budget K k m V) (hRH : RiemannHypothesis) (hl : 1 ≤ l) (r : ℕ) :
    High (qBlk K k) ((1/100:ℝ)^(l+r)) (Mixed (K:=K) k l r V) := by
  let P (n : ℕ) (ω : Pick K) := |comb k ω l r n| ≤ (n:ℝ)^ds * price K l r V
  let s := Icc 1 ((cap K ^(l+r))^7)
  have hh : ∀ n ∈ s, High (qBlk K k) (cost K (l+r)) (P n) :=
    fun n hn => h.mixed_pt hRH hl r (by exact_mod_cast (mem_Icc.mp hn).1)
  refine ((high_fin h.hq.hq01 s hh).weaken (grid7 h.hK _)).map ?_
  intro ω hω x hx
  refine floor_interpolate (price_pos h.hK h.vpos l r).le (comb_zero ..) (comb_step h.hK hl ω k r) ?_ hx
  intro n hn
  by_cases hh : n ≤ (cap K ^(l+r))^7
  · exact hω n (mem_Icc.mpr ⟨hn,hh⟩)
  exact (comb_mass h.toRaw ω l r (Nat.cast_nonneg n)).trans
    (tail_ext (one_le_pow₀ (by linarith [h.big])) (h.price_lo l r)
      (by exact_mod_cast le_of_not_ge hh))

lemma Budget.every_mixed (h : Budget K k m V) (hRH : RiemannHypothesis) :
    High (qBlk K k) (1/50)
      (fun ω => ∀ l r : ℕ, 1 ≤ l → Mixed k l r V ω) := by
  let P (a r : ℕ) := Mixed (K:=K) k (a+1) r V
  have hh (a r : ℕ) : High (qBlk K k) ((1/100)^((a+1):ℕ) * (1/100:ℝ)^r) (P a r) := by
    rw [←pow_add]; exact h.mixed hRH (by omega) r
  have hu (a : ℕ) : High (qBlk K k) ((1/99)*(1/100:ℝ)^a) (fun ω => ∀ r, P a r ω) := by
    refine (high_geom h.hq.hq01 (hh a)).weaken (le_of_eq ?_)
    rw [pow_succ];ring
  refine ((high_geom h.hq.hq01 hu).weaken (by norm_num : (1/99:ℝ)*(100/99) ≤ 1/50)).map ?_
  rintro ω hw (_|l) r hl
  · omega
  · exact hw l r

end Shape
end
end PartSweep
