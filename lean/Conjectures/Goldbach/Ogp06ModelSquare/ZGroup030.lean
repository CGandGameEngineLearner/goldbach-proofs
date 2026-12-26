import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup028
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup029

-- Fund
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

open Sound

lemma gentle.prod (h : gentle W) (hw : PosMul W) (hp : primes P) (hN : 0 < N) :
    localProd N W P ≤ Real.exp (pop P W + 288*squares P) := by
  rw [← cash_one hw]
  refine (cash_cost hw _ _ _).trans (Real.exp_le_exp.mpr ?_)
  rw [pop,squares,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hh => ?_
  rw [mul_one_div]
  exact (h.cost (hp _ hh) N).resolve_right hN.ne'

lemma prim_cap (hw : PosMul W) (hp : primes P) (hy : 0 < m) (hs : σ ≤ 1) :
    localProd 1 W P ≤ pop (Icc 1 m) W + cash 1 σ W P / (m:ℝ)^(1-σ) := by
  let D := box 1 P \ Icc 1 m
  have he : pop (box 1 P) W = localProd 1 W P := by
    simpa only [tilt,Real.rpow_one,cash_one hw,pop] using box_tilt hw hp 1 1
  rw [← he]
  have hu := rankin hw hp (show D ⊆ box 1 P from sdiff_subset) (Nat.cast_pos.mpr hy)
    (fun n hn => Nat.cast_le.mpr (le_of_not_ge (fun h => (mem_sdiff.mp hn).2
      (mem_Icc.mpr ⟨box_pos (mem_sdiff.mp hn).1,h⟩)))) hs
  refine le_trans ?_ (add_le_add_right hu _)
  have hd : Disjoint (Icc 1 m) D := disjoint_left.mpr (fun _ hn hd => (mem_sdiff.mp hd).2 hn)
  rw [show pop (Icc 1 m) W + pop D W = pop (Icc 1 m ∪ D) W from (sum_union hd).symm]
  exact pop_mono hw (fun n hn => mem_union.mpr (or_iff_not_imp_left.mpr
    (fun h => mem_sdiff.mpr ⟨hn,h⟩)))

lemma prim_cut (hw : PosMul W) (hg : gentle W)
    (hN : 1 ≤ Real.log N) (h1 : ∑ p ∈ small N, Real.log p / p ≤ 2*Real.log N)
    (hj : 25 + 16*squares (small N) ≤ (j:ℝ)) :
    Real.exp (pop (small N) W - 16*squares (small N)) ≤
      2 * pop (Icc 1 (N^j)) W := by
  have hl : 0 < Real.log N := by linarith
  have hn := (Real.log_pos_iff (Nat.cast_nonneg _)).mp hl
  have hn' : 0 < N := Nat.cast_pos.mp (zero_lt_one.trans hn)
  let σ := 1-1/Real.log N
  have hs : σ ≤ 1 := sub_le_self _ (by positivity)
  have he := prim_cap hw (small_primes N) (pow_pos hn' j) hs
  have ha := exp_pop hw (P:=small N) (fun p hh => hg.val (small_primes N _ hh)) Nat.one_pos
  have hc : cash 1 σ W (small N) ≤ Real.exp (pop (small N) W + 24) :=
    (first_cost hw hg hN).trans (Real.exp_le_exp.mpr (add_le_add_right
      ((div_le_iff₀ hl).mpr (by linarith)) _))
  have hu : ((↑(N^j):ℝ))^(1-σ) = Real.exp j := by
    rw [Real.rpow_def_of_pos (by positivity),Nat.cast_pow,Real.log_pow]
    unfold σ
    rw [sub_sub_cancel]
    field_simp
  rw [hu] at he
  have ht := (div_le_div_of_nonneg_right hc (Real.exp_pos (j:ℝ)).le).trans
    (le_of_eq (Real.exp_sub _ _).symm)
  have hy := Real.exp_le_exp.mpr (show pop (small N) W + 24 - j ≤
    pop (small N) W - 16*squares (small N) - 1 from by linarith)
  rw [Real.exp_sub _ 1] at hy
  have hv : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hz := div_le_div_of_nonneg_left
    (Real.exp_pos (pop (small N) W - 16*squares (small N))).le (by norm_num : (0:ℝ) < 2) hv
  linarith only [ha,he,ht,hy,hz]
end Sift

end DM
end

-- Treasury
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

open Sound

lemma sm_all (N : ℕ) : sm N (small N) = Icc 1 N := by
  ext n
  rw [sm,mem_filter,mem_Ioc,mem_Icc]
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  intro p hp
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact mem_small.mpr ⟨hp,(Nat.le_of_dvd h.1 hd).trans h.2⟩

lemma global_pop (hw : Weight W) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 1 ≤ Real.log N →
      pop (Icc 1 N) W ≤ B*Real.log N := by
  obtain ⟨B,hB,h⟩ := OGP.Sieve.upper_square hw
  refine ⟨B,hB,fun N hN => ?_⟩
  exact (pop_mono (weight hw) (Icc_subset_Icc le_rfl (Nat.le_mul_self N))).trans (h N hN)

def primeMass (W : ℕ → ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
  |pop (small N) W - Real.log (Real.log N)| ≤ C

lemma tlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma prime_mass (hw : Weight W) (hg : gentle W) : primeMass W := by
  obtain ⟨C,hC,hs⟩ := square_const
  obtain ⟨B,hB,h⟩ := global_pop hw
  obtain ⟨D,hD,h'⟩ := hw.lower
  obtain ⟨k,hk⟩ := exists_nat_gt (25+16*C)
  have hk0 : 1 ≤ (k:ℝ) := by linarith
  have hk1 : 0 < (k:ℝ) := by linarith
  let V := 2*B*(k:ℝ)
  have hv : 0 < V := by unfold V;positivity
  refine ⟨|Real.log V|+|Real.log D|+304*C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,tlog.eventually_ge_atTop 1,h',first_twice] with N hn hl hd ht
  have hl0 : 0 < Real.log N := by linarith
  have hm := sm_pop (weight hw) (small_primes N) N
  rw [sm_all] at hm
  have h1 := hd.trans (hm.trans (hg.prod (weight hw) (small_primes N) hn))
  have h2 := Real.log_le_log (mul_pos hD hl0) h1
  rw [Real.log_mul hD.ne' hl0.ne',Real.log_exp] at h2
  have hx := hs (small N)
  have h3 := prim_cut (j:=k) (weight hw) hg hl ht (by linarith)
  have h4 := h (N^k) (by
    rw [Nat.cast_pow,Real.log_pow];exact one_le_mul_of_one_le_of_one_le hk0 hl)
  rw [Nat.cast_pow,Real.log_pow] at h4
  have h5 := h3.trans ((mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (show 2*(B*(k*Real.log N)) = V*Real.log N from by unfold V;ring))
  have h6 := Real.log_le_log (Real.exp_pos _) h5
  rw [Real.log_exp,Real.log_mul hv.ne' hl0.ne'] at h6
  rw [abs_le]
  constructor
  · linarith only [hx,hC,h2,neg_abs_le (Real.log D),abs_nonneg (Real.log V)]
  · linarith only [hx,hC,h6,le_abs_self (Real.log V),abs_nonneg (Real.log D)]

lemma ordinary_mass : primeMass (fun _ => 1) := by
  open ErdosStraus.PrimeEstimates.Mertens in
  obtain ⟨C,hC,h⟩ := mertensSecond
  open ErdosStraus.PrimeEstimates.Mertens in
  refine ⟨|mertensSecondConstant|+C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,tlog.eventually_ge_atTop 1] with N hn hl
  have hu := h N (by exact_mod_cast hn)
  rw [Nat.floor_natCast] at hu
  have h1 := hu.trans (div_le_self hC.le hl)
  rw [msmall]
  unfold ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum at h1
  unfold pop
  open ErdosStraus.PrimeEstimates.Mertens in
  linarith [abs_sub_le (∑ p ∈ primesUpTo N, 1/(p:ℝ)) (Real.log (Real.log N)+mertensSecondConstant)
    (Real.log (Real.log N)),show |Real.log (Real.log N)+mertensSecondConstant-
      Real.log (Real.log N)| = |mertensSecondConstant| by ring_nf]
end Sift

end DM
end

-- Convolve
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Mark
open Sound Sift

variable {N n m q d p r Q : ℕ} {W U V : ℕ → ℝ} {f : ℕ → ℂ} {P S D T : Finset ℕ}
  {x y z σ E B c : ℝ}

def con (D : Finset ℕ) (W U : ℕ → ℝ) (n : ℕ) := ∑ d ∈ hits D n, W d*U (n/d)

def twice (P : Finset ℕ) (W U : ℕ → ℝ) := con P W (con P W U)

lemma con_cast (D : Finset ℕ) (W U : ℕ → ℝ) :
    (fun n => (con D W U n:ℂ)) = add D W (fun n => (U n:ℂ)) := by
  funext n; simp only [con,add,Complex.ofReal_sum,Complex.ofReal_mul]

lemma twice_cast (P : Finset ℕ) (W U : ℕ → ℝ) :
    (fun n => (twice P W U n:ℂ)) = two P W (fun n => (U n:ℂ)) := by
  rw [twice,con_cast,con_cast,two]

lemma vs (N : ℕ) : Icc 1 N = Ioc 0 N := by ext; simp;omega

lemma con_pre (hd : ∀ d ∈ D, 0 < d) (h : Character c f) (W U : ℕ → ℝ) (x : ℝ) :
    pre (con D W U) f x = ∑ d ∈ D, (W d:ℂ)*f d*pre U f (x/d) := by
  change (∑ n ∈ Icc 1 ⌊x⌋₊, (fun k => (con D W U k:ℂ)) n*f n) = _
  rw [con_cast,vs,add_test hd]
  refine sum_congr rfl fun d he => ?_
  rw [pre,Nat.floor_div_natCast,vs,mul_sum,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [h.mul d b (hd d he) (mem_Ioc.mp hb).1]
  ring

lemma con_disc (hd : ∀ d ∈ D, 0 < d) (h : Character c f) (W U : ℕ → ℝ) (x : ℝ) :
    discrepancy (con D W U) f (c*pop D W) x =
      ∑ d ∈ D, (W d:ℂ)*f d*discrepancy U f c (x/d) := by
  rw [discrepancy,con_pre hd h]
  simp only [discrepancy,mul_sub,sum_sub_distrib]
  congr 1
  rw [pop,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun d hh => ?_
  by_cases hc : c = 0
  · simp [hc]
  rw [h.main hc _ (hd d hh)]
  push_cast
  ring
end Mark

end DM
end

-- Multiply
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Mark
open Sound Sift

variable {N n m q d p r Q : ℕ} {W U V : ℕ → ℝ} {f : ℕ → ℂ} {P S D T : Finset ℕ}
  {x y z σ E B c : ℝ}

lemma con_law (hd : ∀ d ∈ D, 0 < d) (hl : law N Q U c σ E) (he : 0 ≤ E)
    (hv : PosMul V) (hw : ∀ d ∈ D, 0 ≤ W d ∧ W d ≤ V d)
    (hb : ∑ d ∈ D, tilt σ V d ≤ B) :
    law N Q (con D W U) (c*pop D W) σ (E*B) := by
  intro a ha x hx hu
  rw [center_mul,con_disc hd (bare_char a c)]
  have hh (d : ℕ) (hh : d ∈ D) :
      ‖(W d:ℂ) * bare a d * discrepancy U (bare a) (center a c) (x/d)‖ ≤
        tilt σ V d * (E*x^σ) := by
    have ht := hl a ha (x/d) (by positivity)
      ((div_le_self hx (by exact_mod_cast hd d hh : (1:ℝ) ≤ d)).trans hu)
    refine le_trans ?_ (term_bound hv (bare_char a c) (hd d hh) hx _ _ ht)
    rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (hw d hh).1,Complex.norm_real,Real.norm_of_nonneg (hv.nn _)]
    gcongr
    exact (hw d hh).2
  refine (norm_sum_le ..).trans ((sum_le_sum hh).trans ?_)
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ E*x^σ)).trans_eq (by ring)

lemma prime_tilt (hp : primes P) (hg : ∀ p ∈ P, geom W 4 p)
    (hc : ∀ p ∈ P, Real.log p*(1-σ) ≤ 1) :
    ∑ p ∈ P, tilt σ W p ≤ 12*invs P := by
  rw [invs,mul_sum]
  refine sum_le_sum fun p he => ?_
  have hh := (hg p he).bound (by norm_num) (hp p he) (hc p he) 1
  simpa only [pow_one,mul_one_div,show (3:ℝ)*4 = 12 by norm_num] using hh

lemma twice_law (hl : law N Q U c σ E) (he : 0 ≤ E) (hw : PosMul W)
    (hp : primes P) (hg : ∀ p ∈ P, geom W 4 p)
    (hc : ∀ p ∈ P, Real.log p*(1-σ) ≤ 1) :
    law N Q (twice P W U) (c*pop P W*pop P W) σ (E*(12*invs P)*(12*invs P)) := by
  have hd (p) (h : p ∈ P) := (hp _ h).pos
  have hW (p) (_ : p ∈ P) : 0 ≤ W p ∧ W p ≤ W p := ⟨hw.nn p,le_rfl⟩
  have ht := prime_tilt hp hg hc
  have h1 := con_law hd hl he hw hW ht
  have hu : 0 ≤ invs P := sum_nonneg fun _ _ => by positivity
  exact con_law hd h1 (by positivity) hw hW ht

lemma con_supp (hr : ∀ d ∈ D, Rough r d) (hu : supported r U) (W : ℕ → ℝ) :
    supported r (con D W U) := by
  intro n hn h
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨hh,he⟩ := mem_filter.mp hd
  have hp := pos_div hn he
  have hc : ¬ Rough r (n/d) := by
    intro hh'
    have hb := (rough_mul r (Nat.pos_of_dvd_of_pos he hn) hp).mpr ⟨hr d hh,hh'⟩
    exact h (by rwa [Nat.mul_div_cancel' he] at hb)
  rw [hu _ hp hc,mul_zero]
end Mark

end DM
end

-- SplitPart
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Mark
open Sound Sift

variable {N n m q d p r Q : ℕ} {W U V : ℕ → ℝ} {f : ℕ → ℂ} {P S D T : Finset ℕ}
  {x y z σ E B c : ℝ}

lemma split_weight (hp : primes P) (hw : PosMul W) (hn : 0 < n) :
    W n = W (part P n) * W (n/part P n) := by
  have he := part_dvd hp n
  have hh := hw.mul (part P n) _ (part_pos hp n) (pos_div hn he)
    (clear_cop (part_pos hp n) (part_clear hp hn) (part_smooth hp n)).symm
  rwa [Nat.mul_div_cancel' he] at hh

lemma con_away (hp : primes P) (hn : 0 < n) (hd : d ∈ hits (sm N P) n)
    (he : d ≠ part P n) (W U : ℕ → ℝ) : W d * Sift.strip P U (n/d) = 0 := by
  obtain ⟨hh,hu⟩ := mem_filter.mp hd
  unfold Sift.strip
  split
  next ha =>
    have ht := part_mul hp (sm_pos hh) (pos_div hn hu) (mem_filter.mp hh).2 ha
    rw [Nat.mul_div_cancel' hu] at ht
    exact (he ht.symm).elim
  next => ring

lemma con_part (hp : primes P) (hn : 0 < n) (N : ℕ) (W U : ℕ → ℝ) :
    con (sm N P) W (Sift.strip P U) n =
      if part P n ≤ N then W (part P n)*U (n/part P n) else 0 := by
  by_cases h : part P n ≤ N
  · have hh : part P n ∈ hits (sm N P) n := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨part_pos hp _,h⟩,part_smooth hp _⟩,part_dvd hp n⟩
    rw [ite_eq_left h,con,sum_eq_single_of_mem _ hh (fun _ hx he => con_away hp hn hx he _ _),
      Sift.strip,ite_eq_left (part_clear hp hn)]
  rw [ite_eq_right h]
  refine sum_eq_zero fun d hd => con_away hp hn hd ?_ _ _
  exact fun he => h (he ▸ sm_le (mem_filter.mp hd).1)

lemma hits_part (hp : primes P) (hn : 0 < n) : hits P n = hits P (part P n) := by
  ext p
  rw [hits,hits,mem_filter,mem_filter,and_congr_right_iff]
  intro he
  rw [(hp _ he).dvd_iff_one_le_factorization hn.ne',
    (hp _ he).dvd_iff_one_le_factorization (part_pos hp n).ne',part,pow_fac hp,ite_eq_left he]

lemma clear_sm (h : Disjoint P T) (hp : primes P)
    (hn : 0 < n) (hs : smoothOn T n) : clearOf P n := by
  intro p hh hd
  exact disjoint_left.mp h hh (hs ((hp p hh).mem_primeFactors hd hn.ne'))

lemma hits_clear (hp : primes P) (h : clearOf P m) (n : ℕ) :
    hits P (m*n) = hits P n := by
  ext p
  rw [hits,hits,mem_filter,mem_filter,and_congr_right_iff]
  intro hh
  rw [(hp _ hh).dvd_mul,or_iff_right (h _ hh)]

lemma strip_sm (W : ℕ → ℝ) (hp : primes P) (ht : primes T) (h : Disjoint P T)
    (n : ℕ) : Sift.strip P W (part T n) = W (part T n) := by
  rw [Sift.strip,ite_eq_left (clear_sm h hp (part_pos ht n) (part_smooth ht n))]
end Mark

end DM
end

-- Ticket
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Mark
open Sound Sift

variable {N n m q d p r Q : ℕ} {W U V : ℕ → ℝ} {f : ℕ → ℂ} {P S D T : Finset ℕ}
  {x y z σ E B c : ℝ}

def fee (P : Finset ℕ) (n : ℕ) :=
  let v := ((hits P n).card:ℝ)
  1 / ((v+1)*(v+2)*(v+3))

def paid (P : Finset ℕ) (W : ℕ → ℝ) (n : ℕ) := W n * fee P n

lemma fee_nn (P : Finset ℕ) (n : ℕ) : 0 ≤ fee P n := by unfold fee;dsimp;positivity

lemma fee_le (P : Finset ℕ) (n : ℕ) : fee P n ≤ 1 := by
  unfold fee;dsimp only
  exact div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity))
      (by linarith [Nat.cast_nonneg (α:=ℝ) (hits P n).card]))
    (by linarith [Nat.cast_nonneg (α:=ℝ) (hits P n).card]))

lemma paid_le (h : PosMul W) (P : Finset ℕ) (n : ℕ) :
    0 ≤ paid P W n ∧ paid P W n ≤ W n :=
  ⟨mul_nonneg (h.nn _) (fee_nn _ _),mul_le_of_le_one_right (h.nn _) (fee_le _ _)⟩

lemma con_paid (hw : PosMul W) (hp : primes P) (hn : 0 < n) (hu : n ≤ N) :
    con (sm N P) (paid P W) (Sift.strip P W) n = paid P W n := by
  rw [con_part hp hn,ite_eq_left (sm_le (part_mem hp hn hu)),paid,paid,
    fee,fee,← hits_part hp hn,split_weight (P:=P) hp hw hn]
  ring

lemma law_congr (hl : law N Q U c σ E) (h : ∀ n, 0 < n → n ≤ N → U n = V n) :
    law N Q V c σ E := by
  intro a ha x hx he
  have hh : pre V (bare a) x = pre U (bare a) x := by
    refine sum_congr rfl fun n hn => ?_
    rw [← h n (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans (Nat.floor_le_of_le he))]
  rw [discrepancy,hh]
  exact hl a ha x hx he

lemma paid_law (hp : primes P) (hw : PosMul W) (he : 0 ≤ E)
    (hl : law N Q (Sift.strip P W) c σ E) :
    law N Q (paid P W) (c*pop (sm N P) (paid P W)) σ (E*cash N σ W P) :=
  law_congr (con_law (fun _ h => sm_pos h) hl he hw (fun _ _ => paid_le hw _ _)
    (sm_tilt hw hp N σ)) (fun _ hn hu => con_paid hw hp hn hu)

lemma paid_sub (hw : PosMul W) (hp : primes P) (N : ℕ) :
    pop (sm N P) (paid P W) ≤ localProd N W P :=
  le_trans (sum_le_sum (fun n _ => div_le_div_of_nonneg_right (paid_le hw P n).2
    (Nat.cast_nonneg _))) (sm_pop hw hp N)

lemma paid_supp (hu : supported r W) (P : Finset ℕ) : supported r (paid P W) := by
  intro n hn hh
  rw [paid,hu n hn hh,zero_mul]

lemma paid_mul (hw : PosMul W) (hp : primes P) (hn : 0 < n) (hm : 0 < m)
    (hc : n.Coprime m) (h : clearOf P n) :
    paid P W (n*m) = W n * paid P W m := by
  rw [paid,fee,hits_clear hp h,hw.mul _ _ hn hm hc,mul_assoc];rfl
end Mark

end DM
end

-- Bill
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Mark
open Sound Sift

variable {N n m q d p r Q : ℕ} {W U V : ℕ → ℝ} {f : ℕ → ℂ} {P S D T : Finset ℕ}
  {x y z σ E B c : ℝ}

structure Field (r N : ℕ) (W : ℕ → ℝ) : Prop extends PosMul W where
  supp : supported r W
  root : 96 ≤ r
  lower : r ≤ N
  grow : ∀ p : ℕ, p.Prime → r < p → geom W 4 p

structure Pool (r N : ℕ) (P : Finset ℕ) : Prop where
  prime : primes P
  lower : ∀ p ∈ P, r < p
  upper : ∀ p ∈ P, p ≤ N

lemma Field.pp (h : Field r N W) (hp : p.Prime) (he : r < p) :
    0 ≤ W p ∧ W p ≤ 4 :=
  ⟨h.nn _,by simpa using h.grow p hp he 1⟩

lemma Pool.abs (g : Pool r N P) (h : Field r N W) :
    ∀ p ∈ P, |W p| ≤ 4 := by
  intro p hh
  rw [abs_of_nonneg (h.nn _)]
  exact (h.pp (g.prime _ hh) (g.lower _ hh)).2

lemma Pool.rough (g : Pool r N P) : ∀ p ∈ P, Rough r p :=
  fun p hp => (rough_prime (g.prime _ hp)).mpr (g.lower p hp)

lemma Pool.large (g : Pool r N P) (h : Field r N W) (hh : p ∈ P) : 96 ≤ (p:ℝ) := by
  exact_mod_cast h.root.trans (g.lower p hh).le

lemma Pool.cost (g : Pool r N P) (h : Field r N W) (hs : ∀ p ∈ P, Real.log p*(1-σ) ≤ 1) :
    cash N σ W P ≤ Real.exp (24*invs P) := by
  rw [show (24:ℝ) = 6*4 from by norm_num]
  exact cash_geom h.toPosMul (by norm_num) g.prime (fun p hh => ⟨h.grow _ (g.prime p hh)
    (g.lower p hh),by linarith [g.large h hh],hs _ hh⟩) _

def column (P : Finset ℕ) (W : ℕ → ℝ) := twice P W (paid P W)
def bill (N : ℕ) (P : Finset ℕ) (W : ℕ → ℝ) (c : ℝ) :=
  c/localProd N W P * pop (sm N P) (paid P W) * pop P W * pop P W
def toll (P : Finset ℕ) (E : ℝ) :=
  E*Real.exp (48*invs P)*Real.exp (24*invs P)*(12*invs P)*(12*invs P)

lemma column_law (g : Pool r N P) (h : Field r N W) (hs : ∀ p ∈ P, Real.log p*(1-σ) ≤ 1)
    (hl : law N Q W c σ E) (he : 0 ≤ E) :
    law N Q (column P W) (bill N P W c) σ (toll P E) := by
  have hg (p) (hh : p ∈ P) := h.grow p (g.prime _ hh) (g.lower _ hh)
  have hu := hl.strip h.toPosMul he g.prime (fun p hp => ⟨hg _ hp,by linarith [g.large h hp],hs _ hp⟩)
  have ht := paid_law g.prime h.toPosMul (by positivity) hu
  have hb := ht.mono (mul_le_mul_of_nonneg_left (g.cost h hs) (by positivity))
  exact twice_law hb (by positivity) h.toPosMul g.prime hg hs

lemma column_supp (g : Pool r N P) (h : Field r N W) : supported r (column P W) :=
  con_supp g.rough (con_supp g.rough (paid_supp h.supp _) _) _

lemma bill_bounds (hw : PosMul W) (hp : primes P) (hc : 0 ≤ c) (N : ℕ) :
    0 ≤ bill N P W c ∧ bill N P W c ≤ c * (pop P W)^2 := by
  have h0 : 0 ≤ pop (sm N P) (paid P W) :=
    sum_nonneg fun n _ => div_nonneg (paid_le hw P n).1 (by positivity)
  have h1 := pop_nn hw P
  have h2 := zero_lt_one.trans_le (local_lb hw N P)
  constructor
  · unfold bill;positivity
  rw [bill,sq,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ h1
  apply mul_le_mul_of_nonneg_right _ h1
  exact (mul_le_mul_of_nonneg_left (paid_sub hw hp N) (div_nonneg hc h2.le)).trans_eq
    (div_mul_cancel₀ _ h2.ne')
end Mark

end DM
end
