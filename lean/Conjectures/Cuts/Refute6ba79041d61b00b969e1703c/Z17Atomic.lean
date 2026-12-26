import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z16Change

section PartAtomic
noncomputable section
namespace Shape
open PowerSeries Finset
open scoped Classical

variable {ι : Type} {A : Type} [CommRing A] {n d : ℕ}

def mon (d : ℕ) (a : A) : PowerSeries A := C a * X ^ d

lemma read_mon (a : A) (d n : ℕ) :
    PowerSeries.coeff n (mon d a) = if n = d then a else 0 := coeff_C_mul_X_pow a d n
lemma mon_const {d : ℕ} (h : d ≠ 0) (a : A) : constantCoeff (mon d a) = 0 := by
  rw [←coeff_zero_eq_constantCoeff,read_mon,ite_eq_right (Ne.symm h)]
lemma mon_mul (n d : ℕ) (a b : A) : mon n a * mon d b = mon (n+d) (a*b) := by
  simp only [mon,map_mul,pow_add];ring
lemma mon_pow (a : A) (d : ℕ) : (mon 1 a)^d = mon d (a^d) := by simp [mon,mul_pow]

lemma read_sub_mon [Algebra ℚ A] (f : PowerSeries A) (a : A) (n : ℕ) :
    PowerSeries.coeff n (f.subst (mon 1 a)) = PowerSeries.coeff n f * a^n := by
  rw [subst_short (mon_const (by decide) _) f (le_refl n),sum_eq_single_of_mem n
    (mem_range.mpr (by omega))]
  · rw [mon_pow, read_mon,ite_eq_left rfl]
  · intro i _ hi
    rw [mon_pow, read_mon,ite_eq_right (Ne.symm hi),mul_zero]

def blockLog [Algebra ℚ A] (s : Finset ι) (a : ι → A) :=
  ∑ i ∈ s, lg (mon 1 (a i))

def mult (s : Finset ι) (a : ι → A) := ∏ i ∈ s, (1 + mon 1 (a i))

lemma block_const [Algebra ℚ A] (s : Finset ι) (a : ι → A) :
    constantCoeff (blockLog s a) = 0 := by
  rw [blockLog,map_sum]
  exact sum_eq_zero fun i _ => lg_const (mon_const (by decide) _)

lemma mult_const (s : Finset ι) (a : ι → A) : constantCoeff (mult s a) = 1 := by
  rw [mult,map_prod]
  exact prod_eq_one fun i _ => by rw [map_add,map_one,mon_const (by decide),add_zero]

lemma ex_block [Algebra ℚ A] (s : Finset ι) (a : ι → A) : ex (blockLog s a) = mult s a := by
  rw [blockLog, ex_sum _ _ (fun _ _ => lg_const (mon_const (by decide) _))]
  exact prod_congr rfl fun i _ => ex_log (mon_const (by decide) _)

lemma prod_mon (s : Finset ι) (a : ι → A) : (∏ i ∈ s, mon 1 (a i)) = mon s.card (∏ i ∈ s, a i) := by
  simp [mon,prod_mul_distrib, map_prod]

lemma mult_coeff (s : Finset ι) (a : ι → A) (n : ℕ) :
    PowerSeries.coeff n (mult s a) = ∑ J ∈ s.powersetCard n, ∏ i ∈ J, a i := by
  rw [mult,prod_one_add,map_sum]
  simp_rw [prod_mon,read_mon]
  rw [←sum_filter]
  congr 1
  ext J; simp [eq_comm]

lemma block_coeff [Algebra ℚ A] (s : Finset ι) (a : ι → A) (n : ℕ) :
    PowerSeries.coeff n (blockLog s a) = PowerSeries.coeff n (PowerSeries.log A) * ∑ i ∈ s, a i ^ n := by
  rw [blockLog,map_sum,mul_sum]
  exact sum_congr rfl fun _ _ => read_sub_mon .. 

lemma block_one (s : Finset ι) (a : ι → Wave) (t : ℝ) :
    PowerSeries.coeff 1 (blockLog s a) t = ∑ i ∈ s, a i t := by
  rw [block_coeff,coeff_one_log,one_mul,wave_sum]
  simp only [pow_one]

lemma block_high (s : Finset ι) (a : ι → Wave) (n : ℕ) (t : ℝ) :
    ‖PowerSeries.coeff n (blockLog s a) t‖ ≤ ∑ i ∈ s, ‖a i t‖^n := by
  rw [block_coeff,Pi.mul_apply,norm_mul,wave_sum]
  refine (mul_le_of_le_one_left (norm_nonneg _) (lgcoef ..)).trans ?_
  simpa only [Pi.pow_apply,norm_pow] using norm_sum_le s (fun i => a i t ^ n)

lemma block_pn {r t : ℝ} (hr : 0 ≤ r) (M : ℕ) (s : Finset ι) (a : ι → Wave)
    (h : ∀ i ∈ s, r*‖a i t‖ ≤ 1/2) :
    pn M r t (blockLog s a) ≤
      r * ‖∑ i ∈ s, a i t‖ + 2*r^2*(∑ i ∈ s, ‖a i t‖^2) := by
  rw [pn,sum_range_succ',coeff_zero_eq_constantCoeff,block_const,Pi.zero_apply,norm_zero,mul_zero,add_zero]
  rcases M with _|m
  · simp only [range_zero,sum_empty];positivity
  rw [sum_range_succ',zero_add,block_one,pow_one,add_comm _ (r * _)]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ n ∈ range m, ∑ i ∈ s, (r*‖a i t‖)^n * (r^2*‖a i t‖^2) := by
      refine sum_le_sum fun n _ => ?_
      refine (mul_le_mul_of_nonneg_left (block_high ..) (by positivity)).trans_eq ?_
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [mul_pow];ring
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [←sum_mul]
      exact (mul_le_mul_of_nonneg_right (geom2 (by positivity) (h _ hi) m)
        (by positivity)).trans_eq (by ring)

end Shape
end
end PartAtomic

section PartCenter
noncomputable section
namespace Shape
open Finset Quarter BH04 PowerSeries
open scoped Classical
variable {K k l : ℕ} {V R r t η : ℝ} {ω : Pick K}

def atom (u : ℝ) : Wave := fun t => osc t u
def markW (k : ℕ) (ω : Pick K) (e : BlkIdx K) : Wave := fun t =>
  ((sgnBlk K e * etaE (qBlk K k) e ω:ℝ):ℂ) * atom (Real.log (mBlk K e)) t

def coreLog (k : ℕ) (ω : Pick K) : PS := blockLog univ (markW k ω)
def coreP (k : ℕ) (ω : Pick K) : PS := mult univ (markW k ω)
def recip (k : ℕ) (ω : Pick K) : PS := ex (-coreLog k ω)
lemma coreLog_const (k : ℕ) (ω : Pick K) : constantCoeff (coreLog k ω) = 0 := block_const ..
lemma coreP_const (k : ℕ) (ω : Pick K) : constantCoeff (coreP k ω) = 1 := mult_const ..
lemma coreP_ex (k : ℕ) (ω : Pick K) : ex (coreLog k ω) = coreP k ω := ex_block ..
lemma coreP_recip (k : ℕ) (ω : Pick K) : coreP k ω * recip k ω = 1 := by
  rw [←coreP_ex,recip,ex_cancel (coreLog_const ..)]

lemma markW_norm (hK : minK ≤ (K:ℝ)) (k : ℕ) (ω : Pick K) (t : ℝ) (e : BlkIdx K) :
    ‖markW k ω e t‖ = |etaE (qBlk K k) e ω| := by
  rw [markW,atom,norm_mul,osc_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,(blk_basic_bounds hK).2.1 e,one_mul]
lemma eta_one (h : QBlkProps K k) (ω : Pick K) (e : BlkIdx K) :
    |etaE (qBlk K k) e ω| ≤ 1 := by
  have ⟨hu,hv⟩ := h.hq01 e
  rw [etaE,abs_le]; split <;> constructor <;> linarith
lemma markW_sq (h : Chosen k V R ω) (t : ℝ) :
    ∑ e, ‖markW k ω e t‖^2 ≤ 7*K := by
  simp_rw [markW_norm h.hK]
  apply le_trans (sum_le_sum ?_) h.centered
  exact fun e _ => pow_le_of_le_one (abs_nonneg _) (eta_one h.hq ω e) (by decide)

lemma atom_prod {ι : Type} (s : Finset ι) (u : ι → ℝ) (t : ℝ) :
    (∏ e ∈ s, atom (u e) t) = atom (∑ e ∈ s, u e) t := by
  unfold atom osc
  rw [mul_sum,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

lemma markW_prod (hK : minK ≤ (K:ℝ)) (k : ℕ) (ω : Pick K) (t : ℝ)
    (J : Finset (BlkIdx K)) :
    (∏ i ∈ J, markW k ω i) t = (Shape.coeff k ω J:ℂ) * atom (Real.log (raw K J)) t := by
  rw [prod_apply_aux,raw,Nat.cast_prod,Real.log_prod
    (fun e _ => by exact_mod_cast (mpos hK e).ne')]
  unfold markW Shape.coeff
  rw [prod_mul_distrib,Complex.ofReal_prod,atom_prod]
where
  prod_apply_aux {ι : Type} (s : Finset ι) (f : ι → Wave) (t : ℝ) :
      (∏ i ∈ s, f i) t = ∏ i ∈ s, f i t := Finset.prod_apply ..

lemma coreP_coeff (hK : minK ≤ (K:ℝ)) (k : ℕ) (ω : Pick K) (l : ℕ) (t : ℝ) :
    PowerSeries.coeff l (coreP k ω) t =
      ∑ J ∈ layers K l, (Shape.coeff k ω J:ℂ) * atom (Real.log (raw K J)) t := by
  rw [coreP,mult_coeff,wave_sum]
  exact sum_congr rfl fun _ _ => markW_prod hK .. 

def sbase (K : ℕ) (V : ℝ) := Real.sqrt K * V

lemma cheap_log {L : ℝ} (hL : 1 ≤ L) (hV : 200 * L ≤ V) (hη : 22/V ≤ η) (t : ℝ) :
    22 * Real.sqrt (3*L+Real.log (1+|t|))/V + 14/V^2 ≤ 1 + η * Real.log (1+|t|) := by
  have hv : 200 ≤ V := by linarith
  have hp : 0 < V := by linarith
  have ht := Real.log_nonneg (by simp : 1 ≤ 1+|t|)
  have hu : Real.sqrt (3*L+Real.log (1+|t|)) ≤ 3*L+Real.log (1+|t|) :=
    Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have h1 : 22*(3*L)/V ≤ 1/2 := by rw [div_le_iff₀ hp];linarith
  have h2 : 14/V^2 ≤ 1/2 := by rw [div_le_iff₀ (by positivity)];nlinarith
  have h3 : 22 * Real.sqrt (3*L+Real.log (1+|t|))/V ≤ 22*(3*L)/V + 22/V*Real.log (1+|t|) := by
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 22))
      hp.le).trans_eq (by ring)
  linarith [mul_le_mul_of_nonneg_right hη ht]

lemma Chosen.log_norm (h : Chosen k V R ω) (hV : 200 * Real.log (base K) ≤ V)
    (hη : 22/V ≤ η) (M : ℕ) (t : ℝ) :
    pn M (1/sbase K V) t (coreLog k ω) ≤ 1 + η * Real.log (1+|t|) := by
  have hp := (aBox_bounds h.hK).hK_pos
  have hv : 0 < V := by linarith [h.hv]
  have h1 : 2 ≤ sbase K V :=
    h.hv.trans (le_mul_of_one_le_left hv.le (Real.one_le_sqrt.mpr
      (by linarith [(aBox_bounds h.hK).hK_ge])))
  have hs : 0 < sbase K V := by linarith
  have he (e) (_ : e ∈ univ) : 1/sbase K V * ‖markW k ω e t‖ ≤ 1/2 := by
    rw [markW_norm h.hK]
    exact (mul_le_of_le_one_right (by positivity) (eta_one h.hq ω e)).trans
      (one_div_le_one_div_of_le (by norm_num) h1)
  apply (block_pn (by positivity) M _ _ he).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (h.center t) (by positivity : 0 ≤ 1/sbase K V))
    (mul_le_mul_of_nonneg_left (markW_sq h t) (by positivity))).trans
  have hL : 1 ≤ Real.log (base K) := by unfold base;linarith [(aBox_bounds h.hK).hlogN]
  apply le_trans _ (cheap_log hL hV hη t)
  unfold sbase freqL
  rw [div_pow,mul_pow (Real.sqrt K),Real.sq_sqrt hp.le]
  field_simp
  <;> exact le_of_eq (by ring)

end Shape
end
end PartCenter
