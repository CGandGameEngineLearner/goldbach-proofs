import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup024

-- Fast
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift
open Sound

variable {N p r n m : ℕ} {a : Sound} {P : Finset ℕ} {x Y E J : ℝ}

def fast (a : Sound) (E : ℝ) := a.ch ≠ 1 ∨ (a.t ≠ 0 ∧ 1/|a.t| ≤ E)

lemma fast.main (ha : fast a E) (he : 0 ≤ E) (hx : 0 < x) :
    ‖Arch.main a.pri a.t x‖ ≤ E*x := by
  rcases ha with ha | ⟨h1,h2⟩
  · rw [Arch.main,pri,ite_eq_right ha,zero_mul,norm_zero];positivity
  rw [Arch.main,norm_mul,norm_div,Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have h3 : ((a.t:ℂ)*Complex.I+1).re = 1 := by simp
  have h4 : |a.t| ≤ ‖(a.t:ℂ)*Complex.I+1‖ := by
    simpa using Complex.abs_im_le_norm ((a.t:ℂ)*Complex.I+1)
  rw [h3,Real.rpow_one]
  refine (mul_le_of_le_one_left (by positivity) (show ‖a.pri‖ ≤ 1 by unfold pri;split <;> simp)).trans ?_
  exact (div_le_div_of_nonneg_left hx.le (abs_pos.mpr h1) h4).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h2 hx.le))

lemma fast.small (ha : fast a E) (hq : a.qualified Y) (he : allows Y E r)
    (hx : (r:ℝ) ≤ x) (hx' : x ≤ Y) : ‖Arch.sums a.logPrime x‖ ≤ 2*E*x := by
  have hh := a.tracks_prime hq he hx' x ⟨hx,le_rfl⟩
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hh
    (ha.main he.nonneg (zero_lt_one.trans_le (he.1.trans hx)))).trans_eq (by ring))

lemma logPrime_eq (a : Sound) (r N : ℕ) :
    ∑ p ∈ band r N, (Real.log p:ℂ)*a.val p =
      ∑ n ∈ Ioc r N, a.logPrime n := by
  rw [band,Nat.floor_natCast,Nat.floor_natCast,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  simp only [logPrime,BWA.w]
  split <;> simp

lemma fast.interval (ha : fast a E) (hq : a.qualified Y) (he : allows Y E r)
    (hn : (N:ℝ) ≤ Y) :
    ‖∑ p ∈ band r N, (Real.log p:ℂ)*a.val p‖ ≤ 4*E*N := by
  have h0 := he.nonneg
  rw [logPrime_eq]
  by_cases h : r ≤ N
  swap
  · rw [Ioc_eq_empty_of_le (le_of_not_ge h),sum_empty,norm_zero];positivity
  have h1 := ha.small hq he (Nat.cast_le.mpr h) hn
  have h2 := ha.small hq he le_rfl ((Nat.cast_le.mpr h).trans hn)
  have hs : Icc 0 N = Icc 0 r ∪ Ioc r N := by ext;rw [mem_union,mem_Icc,mem_Icc,mem_Ioc];omega
  have hd : Disjoint (Icc 0 r) (Ioc r N) :=
    disjoint_left.mpr fun _ t u => (mem_Ioc.mp u).1.not_ge (mem_Icc.mp t).2
  rw [Arch.sums,Nat.floor_natCast,hs,sum_union hd] at h1
  rw [Arch.sums,Nat.floor_natCast] at h2
  have ht := norm_sub_le ((∑ n ∈ Icc 0 r, a.logPrime n)+(∑ n ∈ Ioc r N, a.logPrime n))
    (∑ n ∈ Icc 0 r, a.logPrime n)
  rw [add_sub_cancel_left] at ht
  have h3 : (r:ℝ) ≤ N := by exact_mod_cast h
  nlinarith
end Sift

end DM
end

-- LogSwap
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift
open Sound

variable {N p r n m : ℕ} {a : Sound} {P : Finset ℕ} {x Y E J : ℝ}

lemma swap_bands {A : Type*} [AddCommMonoid A] (f : ℕ → ℕ → A) (N r : ℕ) :
    ∑ p ∈ band r N, ∑ b ∈ Ioc 0 (N/p), f p b =
      ∑ b ∈ Ioc 0 N, ∑ p ∈ band r ((N/b:ℕ):ℝ), f p b := by
  rw [sum_sigma',sum_sigma']
  refine sum_nbij' (fun x => ⟨x.2,x.1⟩) (fun x => ⟨x.2,x.1⟩) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨p,b⟩ h
    obtain ⟨hp,hb⟩ := mem_sigma.mp h
    obtain ⟨⟨h1,_⟩,h2⟩ := band_nat.mp hp
    obtain ⟨h3,h4⟩ := mem_Ioc.mp hb
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨h3,h4.trans (Nat.div_le_self _ _)⟩,
      band_nat.mpr ⟨⟨h1,(Nat.le_div_iff_mul_le h3).mpr
        ((mul_comm p b).le.trans ((Nat.le_div_iff_mul_le h2.pos).mp h4))⟩,h2⟩⟩
  · rintro ⟨b,p⟩ h
    obtain ⟨hb,hp⟩ := mem_sigma.mp h
    obtain ⟨⟨h1,h4⟩,h2⟩ := band_nat.mp hp
    obtain ⟨h3,_⟩ := mem_Ioc.mp hb
    exact mem_sigma.mpr ⟨band_nat.mpr ⟨⟨h1,h4.trans (Nat.div_le_self _ _)⟩,h2⟩,
      mem_Ioc.mpr ⟨h3,(Nat.le_div_iff_mul_le h2.pos).mpr
        ((mul_comm b p).le.trans ((Nat.le_div_iff_mul_le h3).mp h4))⟩⟩

lemma sim_sum (N r : ℕ) (a : Sound) :
    ∑ n ∈ Ioc 0 N, logSim r N a n =
      ∑ b ∈ Ioc 0 N, (∑ p ∈ band r ((N/b:ℕ):ℝ), (Real.log p:ℂ)*a.val p) * stripped r a b := by
  unfold logSim
  simp only [sum_mul]
  rw [Mark.sum_hits (D := band r N) (fun _ h => (band_prime h).pos)
    N (fun _ p b => (Real.log p:ℂ)*a.val p*stripped r a b)]
  exact swap_bands (fun p b => (Real.log p:ℂ)*a.val p*stripped r a b) _ _

lemma fast.sim (ha : fast a E) (hq : a.qualified Y) (he : allows Y E r)
    (hn : (N:ℝ) ≤ Y) :
    ‖∑ n ∈ Ioc 0 N, logSim r N a n‖ ≤ 4*E*N * (1+Real.log N) := by
  have h0 := he.nonneg
  have ht : ∑ n ∈ Ioc 0 N, 1/(n:ℝ) ≤ 1+Real.log N := by
    have h := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc,icc_eq] at h
    push_cast at h
    simpa only [one_div] using h
  rw [sim_sum]
  refine (norm_sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*E*N)))
  rw [mul_sum]
  refine sum_le_sum fun n hh => ?_
  rw [norm_mul]
  have hb : ‖stripped r a n‖ ≤ 1 := by
    rw [stripped,Sound.column]
    split
    · exact a.bound _
    · simp
  have hd := (Nat.cast_le.mpr (Nat.div_le_self N n)).trans hn
  refine (mul_le_of_le_one_right (norm_nonneg _) hb).trans ((ha.interval hq he hd).trans ?_)
  rw [mul_assoc (4*E) (N:ℝ),mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ (Nat.cast_pos.mpr (mem_Ioc.mp hh).1)]
  exact_mod_cast Nat.div_mul_le_self N n
end Sift

end DM
end

-- LogBound
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift
open Sound

variable {N p r n m : ℕ} {a : Sound} {P : Finset ℕ} {x Y E J : ℝ}

lemma sim_diff (hr : 0 < r) (N : ℕ) (a : Sound) :
    ‖(∑ n ∈ Ioc 0 N, logWave r a n) - ∑ n ∈ Ioc 0 N, logSim r N a n‖ ≤
      N/(r:ℝ)*Real.log N := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun _ h => wave_loss h r a)).trans ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (square_card hr N) (Real.log_natCast_nonneg _)

lemma fast.raw (ha : fast a E) (hq : a.qualified Y) (he : allows Y E r)
    (hn : (N:ℝ) ≤ Y) (hb : 1/(r:ℝ) ≤ E) :
    ‖∑ n ∈ Ioc 0 N, logWave r a n‖ ≤ 5*E*N*(1+Real.log N) := by
  have h1 := zero_lt_one.trans_le he.1
  have he0 := he.nonneg
  have hh := Real.log_natCast_nonneg N
  have hu := sim_diff (Nat.cast_pos.mp h1) N a
  have hv : (N:ℝ)/r ≤ E*N := by
    rw [div_eq_mul_one_div,mul_comm E]
    exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hu (ha.sim hq he hn)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hv hh,
    mul_nonneg he0 (Nat.cast_nonneg (α:=ℝ) N)]

def down (n : ℕ) : ℝ := 1 / ((n:ℝ)*Real.log n)

lemma pay (hr : 0 < m) {n : ℕ} (hn : n ∈ block m) (a : Sound) (r : ℕ) :
    down n • logWave r a n = stripped r a n / n := by
  have h0 := (mem_Ioc.mp hn).1
  have h1 : 1 < n := by omega
  have hp : 0 < Real.log n := Real.log_pos (by exact_mod_cast h1)
  have he : (Real.log n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [down,logWave,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_one,
    Complex.ofReal_natCast]
  field_simp

lemma down_nn (n : ℕ) : 0 ≤ down n :=
  div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))

lemma down_step (hn : 1 < n) : down (n+1) ≤ down n := by
  have hp : 1 < (n:ℝ) := by exact_mod_cast hn
  have h1 := Real.log_pos hp
  unfold down
  apply one_div_le_one_div_of_le (by positivity)
  gcongr
  all_goals exact le_of_lt (Nat.lt_succ_self _)
end Sift

end DM
end

-- High
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift
open Sound

variable {N p r n m : ℕ} {a : Sound} {P : Finset ℕ} {x Y E J : ℝ}

lemma fast.prefix_bound (ha : fast a E) (hq : a.qualified Y) (he : allows Y E r)
    (hm : 1 ≤ Real.log m) (hn : 2*(m:ℝ) ≤ Y) (hb : 1/(r:ℝ) ≤ E)
    (i : ℕ) (hi : i ≤ 2*m) :
    ‖∑ n ∈ Ioc 0 i, logWave r a n‖ ≤ 30*E*m*Real.log m := by
  have h0 : 0 < m := Nat.pos_of_ne_zero (by intro h0;rw [h0] at hm;norm_num at hm)
  have h1 : (i:ℝ) ≤ 2*m := by exact_mod_cast hi
  have he' := he.nonneg
  have h2 : 1 + Real.log i ≤ 3*Real.log m := by
    by_cases hi' : i = 0
    · rw [hi',Nat.cast_zero,Real.log_zero];linarith
    have ht := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi')) h1
    rw [Real.log_mul (by norm_num) (by positivity : (m:ℝ) ≠ 0)] at ht
    linarith [Real.log_two_lt_d9]
  refine (ha.raw hq he (h1.trans hn) hb).trans ?_
  calc
    _ ≤ 5*E*(2*m)*(3*Real.log m) := by
      have hx := Real.log_natCast_nonneg i
      gcongr
    _ = _ := by ring

lemma fast.read_bound (ha : fast a E) (hq : a.qualified Y) (he : allows Y E r)
    (hm : 1 ≤ Real.log m) (hn : 2*(m:ℝ) ≤ Y) (hb : 1/(r:ℝ) ≤ E) :
    ‖read (roughBlock r m) (fun _ => 1) a‖ ≤ 60*E := by
  have h0 : 0 < m := Nat.pos_of_ne_zero (by intro h0;rw [h0] at hm;norm_num at hm)
  have hv : m < 2*m := by omega
  have he' := he.nonneg
  have hl := zero_lt_one.trans_le hm
  have hh := abel_down (logWave r a) down (by simp [logWave]) hv
    (ha.prefix_bound hq he hm hn hb) (fun n _ => down_nn n)
    (fun n he => down_step (show 1 < n by have := (mem_Ioc.mp he).1;omega))
  have heq : read (roughBlock r m) (fun _ => 1) a =
      ∑ n ∈ Ioc m (2*m), down n • logWave r a n := by
    rw [Sound.read,roughBlock,sum_filter]
    refine sum_congr rfl fun n hx => ?_
    rw [pay h0 hx,stripped,Sound.column]
    split <;> simp
  rw [heq]
  refine hh.trans ?_
  have h1 : down (m+1) ≤ 1/((m:ℝ)*Real.log m) :=
    down_step (by
      by_contra! he
      have h2 : m = 1 := by omega
      rw [h2] at hm; norm_num at hm)
  refine le_trans (b := 2*(1/((m:ℝ)*Real.log m))*(30*E*m*Real.log m)) ?_
    (le_of_eq (by field_simp;ring))
  gcongr
end Sift

end DM
end

-- Orthogonal
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift
open Sound

variable {N p r n m : ℕ} {a : Sound} {P : Finset ℕ} {x Y E J : ℝ}

lemma grid_cross {b : Sound} (ha : a.grid) (hb : b.grid) : (a.cross b).grid := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  refine ⟨i-j,?_⟩
  change a.t-b.t = _
  rw [hi,hj];push_cast;ring

def RegularBlock (m r N : ℕ) (σ B J H : ℝ) : Prop :=
  rate (flat (small r)) (fun _ => 1) (density (small r)) σ B N ∧
  0 ≤ B ∧ 0 < m ∧ 2*m ≤ N ∧ σ ≤ 1 ∧ lowCost m σ B J ≤ H

variable {σ B H T : ℝ} {Q : ℕ}

lemma RegularBlock.mass (h : RegularBlock m r N σ B J H) (hj : 0 ≤ J) :
    |invs (roughBlock r m) - density (small r)*Window.dy| ≤ H := by
  obtain ⟨h,h0,h1,h2,h3,h4⟩ := h
  have hx := h.harmonic (y:=J) h0 h1 h2 h3 0 (by rwa [abs_zero])
  rw [flat_block,Arch.integ_zero (by positivity : 0 < (m:ℝ)) (by linarith),dy_eq h1] at hx
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_mul,
    Sound.invs,Complex.ofReal_sum]
  refine le_trans (le_of_eq ?_) (hx.trans h4)
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,zero_mul,ph,
    Complex.ofReal_zero,Complex.exp_zero]

lemma RegularBlock.slow (h : RegularBlock m r N σ B J H) {b : Sound} (ha : a.q ≤ r)
    (hb : b.q ≤ r) (hg : (a.cross b).grid)
    (hn : ¬ alike r a b) (hc : (a.cross b).ch = 1) (ht : |(a.cross b).t| ≤ J) :
    ‖read (roughBlock r m) (fun _ => 1) (a.cross b)‖ ≤ H := by
  obtain ⟨h,h0,h1,h2,h3,h4⟩ := h
  have hx := flat_near h h0 h1 h2 h3 (a.cross b) ht (fun n he => by
    obtain ⟨hn',hr⟩ := sifted_block r m n he
    rw [hc]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).2
      ((hr.cop hn' a.pos ha).mul_right (hr.cop hn' b.pos hb))))
  have hv : (a.cross b).t ≠ 0 := sub_ne_zero.mpr (fun ht' =>
    hn ⟨same.of_cross ha hb hc,ht'⟩)
  rw [grid_zero h1 _ hg hv,mul_zero,sub_zero] at hx
  exact hx.trans h4

lemma RegularBlock.off (h : RegularBlock m r N σ B J H)
    (hm : 1 ≤ Real.log m) (hy : 2*(m:ℝ) ≤ Y) (hy' : 16 ≤ Y) (hQ : Q ≤ r)
    (hr : (r:ℝ)^2 ≤ Y) (ht : T ≤ 32*Y) (hj : 0 < J)
    (he : allows Y (1/J) r) (hb : 1/(r:ℝ) ≤ 1/J) (hz : 60*(1/J) ≤ H) :
    off r Q T H (roughBlock r m) := by
  intro a b ha hb' hn
  have h1 := ha.1.trans hQ
  have h2 := hb'.1.trans hQ
  have hq : (a.cross b).qualified Y := by
    refine ⟨hy',?_,?_⟩
    · change ((a.q*b.q:ℕ):ℝ) ≤ _
      rw [Nat.cast_mul]
      exact (mul_le_mul (Nat.cast_le.mpr h1) (Nat.cast_le.mpr h2) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)).trans ((sq (r:ℝ)).ge.trans hr)
    change |a.t-b.t| ≤ _
    linarith only [abs_sub a.t b.t,ha.2.1,hb'.2.1,ht]
  by_cases hf : fast (a.cross b) (1/J)
  · exact (hf.read_bound hq he hm hy hb).trans hz
  have hc : (a.cross b).ch = 1 := by_contra fun ne => hf (.inl ne)
  apply h.slow h1 h2 (grid_cross ha.2.2 hb'.2.2) hn hc
  by_contra! hh
  exact hf (.inr ⟨abs_pos.mp (hj.trans hh),one_div_le_one_div_of_le hj hh.le⟩)
end Sift

end DM
end

-- Part
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

def powers (P : Finset ℕ) (v : ℕ → ℕ) := ∏ p ∈ P, p^(v p)

lemma pow_pos' (hP : primes P) (v : ℕ → ℕ) : 0 < powers P v :=
  prod_pos fun p hp => pow_pos (hP p hp).pos _

lemma pow_fac (hP : primes P) (v : ℕ → ℕ) (q : ℕ) :
    (powers P v).factorization q = if q ∈ P then v q else 0 := by
  unfold powers
  rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (hP p hp).ne_zero)]
  refine Eq.trans (sum_congr rfl (fun p hp => show _ = (if p = q then v p else 0) from ?_)) ?_
  · rw [(hP p hp).factorization_pow,Finsupp.single_apply]
  · simp

def part (P : Finset ℕ) (n : ℕ) := powers P n.factorization

lemma part_pos (hP : primes P) (n : ℕ) : 0 < part P n := pow_pos' hP _

lemma part_dvd (hP : primes P) (n : ℕ) : part P n ∣ n := by
  by_cases hn : n = 0
  · rw [hn];exact dvd_zero _
  rw [← Nat.factorization_le_iff_dvd (part_pos hP _).ne' hn]
  intro q
  rw [part,pow_fac hP]
  split <;> simp

lemma part_smooth (hP : primes P) (n : ℕ) : smoothOn P (part P n) := by
  intro p hp
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have he := hp.factorization_pos_of_dvd hn hd
  by_contra ha
  rw [part,pow_fac hP,ite_eq_right ha] at he
  exact lt_irrefl _ he

lemma part_clear (hP : primes P) (hn : 0 < n) : clearOf P (n/part P n) := by
  intro p hp hd
  have he := (hP p hp).factorization_pos_of_dvd (Mark.pos_div hn (part_dvd hP _)).ne' hd
  rw [Nat.factorization_div (part_dvd hP _),Finsupp.tsub_apply,part,pow_fac hP,
    ite_eq_left hp,tsub_self] at he
  exact lt_irrefl _ he

lemma smoothOn.zero (h : smoothOn P n) (hp : p ∉ P) :
    n.factorization p = 0 := by
  exact not_not.mp fun hn => hp (h (show p ∈ n.factorization.support from
    Finsupp.mem_support_iff.mpr hn))

lemma part_mul (hP : primes P) (hm : 0 < m) (hn : 0 < n)
    (h : smoothOn P m) (g : clearOf P n) : part P (m*n) = m := by
  apply Nat.eq_of_factorization_eq (part_pos hP _).ne' hm.ne'
  intro p
  rw [part,pow_fac hP,Nat.factorization_mul hm.ne' hn.ne',Finsupp.add_apply]
  split
  next hp => rw [Nat.factorization_eq_zero_of_not_dvd (g _ hp),add_zero]
  next hp => exact (h.zero hp).symm

def sm (N : ℕ) (P : Finset ℕ) := (Ioc 0 N).filter (smoothOn P)
def free (N : ℕ) (P : Finset ℕ) := (Ioc 0 N).filter (clearOf P)

lemma sm_pos (h : n ∈ sm N P) : 0 < n := (mem_Ioc.mp (mem_filter.mp h).1).1

lemma sm_le (h : n ∈ sm N P) : n ≤ N := (mem_Ioc.mp (mem_filter.mp h).1).2

lemma part_mem (hP : primes P) (hn : 0 < n) (he : n ≤ N) : part P n ∈ sm N P :=
  mem_filter.mpr ⟨mem_Ioc.mpr ⟨part_pos hP _,(Nat.le_of_dvd hn (part_dvd hP n)).trans he⟩,
    part_smooth hP _⟩
end Sift

end DM
end

-- Box
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

def box (N : ℕ) (P : Finset ℕ) := (powers P (fun _ => N)).divisors

lemma box_pos (h : n ∈ box N P) : 0 < n := Nat.pos_of_mem_divisors h

lemma sm_sub_box (hP : primes P) (N : ℕ) : sm N P ⊆ box N P := by
  intro n hn
  have he := (pow_pos' hP (fun _ => N)).ne'
  rw [box,Nat.mem_divisors,← Nat.factorization_le_iff_dvd (sm_pos hn).ne' he]
  refine ⟨fun p => ?_,he⟩
  rw [pow_fac hP]
  split
  next => exact (Nat.factorization_lt _ (sm_pos hn).ne').le.trans (sm_le hn)
  next hp => exact (smoothOn.zero (mem_filter.mp hn).2 hp).le

lemma box_smooth (hP : primes P) (h : n ∈ box N P) : smoothOn P n := by
  intro p hp
  have he := (pow_pos' hP (fun _ => N)).ne'
  have hu := (Nat.factorization_le_iff_dvd (box_pos h).ne' he).mpr (Nat.mem_divisors.mp h).1 p
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  by_contra h'
  rw [pow_fac hP,ite_eq_right h'] at hu
  exact (hp.factorization_pos_of_dvd hn hd).not_ge hu

lemma box_out (hP : primes P) (h : n ∈ box N P) (he : n ∉ sm N P) : N < n := by
  exact lt_of_not_ge fun hu =>
    he (mem_filter.mpr ⟨mem_Ioc.mpr ⟨box_pos h,hu⟩,box_smooth hP h⟩)

open ArithmeticFunction in
lemma box_prod {R : Type*} [CommSemiring R] (hP : primes P) (N : ℕ)
    (g : ℕ → R) (h1 : g 1 = 1)
    (hg : ∀ m n, 0 < m → 0 < n → m.Coprime n → g (m*n) = g m*g n) :
    ∑ n ∈ box N P, g n = ∏ p ∈ P, ∑ j ∈ range (N+1), g (p^j) := by
  let a : ArithmeticFunction R := ⟨fun n => if n = 0 then 0 else g n, by simp⟩
  have he {n : ℕ} (hn : 0 < n) : a n = g n := ite_eq_right hn.ne'
  have ha : a.IsMultiplicative := by
    refine ⟨(he Nat.one_pos).trans h1,?_⟩
    intro m n hmn
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    rw [he (Nat.pos_of_ne_zero (mul_ne_zero hm hn)),he (Nat.pos_of_ne_zero hm),
      he (Nat.pos_of_ne_zero hn),hg _ _ (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hmn]
  have hz := ha.mul isMultiplicative_zeta.natCast
  have ht := hz.map_prod (fun p => p^N) P (by
    intro p hp q hq h
    exact Nat.Coprime.pow _ _ ((hP p hp).coprime_iff_not_dvd.mpr
      (mt (Nat.prime_dvd_prime_iff_eq (hP p hp) (hP q hq)).mp h)))
  simp only [coe_mul_zeta_apply] at ht
  refine Eq.trans (sum_congr rfl (fun n hn => (he (box_pos hn)).symm)) (ht.trans ?_)
  refine prod_congr rfl fun p hp => ?_
  rw [Nat.sum_divisors_prime_pow (hP p hp)]
  exact sum_congr rfl fun _ _ => he (pow_pos (hP p hp).pos _)
end Sift

end DM
end

-- Money
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

def cash (N : ℕ) (σ : ℝ) (W : ℕ → ℝ) (P : Finset ℕ) :=
  ∏ p ∈ P, (1 + tail N σ W p)

lemma cash_one (h : PosMul W) (P : Finset ℕ) (N : ℕ) :
    cash N 1 W P = localProd N W P := by
  refine prod_congr rfl fun p _ => ?_
  rw [add_comm]
  simp only [total,tail,tilt,localW,sum_range_succ',pow_zero,h.one,div_one,
    Nat.cast_pow,Real.rpow_one]

lemma cash_lb (h : PosMul W) (N : ℕ) (σ : ℝ) (P : Finset ℕ) :
    1 ≤ cash N σ W P := one_le_prod₀ (fun _ _ => le_add_of_nonneg_right (tail_nn h _ _ _))

lemma cash_cost (h : PosMul W) (N : ℕ) (σ : ℝ) (P : Finset ℕ) :
    cash N σ W P ≤ Real.exp (unitCost N σ W P) := by
  rw [unitCost,Real.exp_sum]
  exact prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (tail_nn h _ _ p))
    (fun p _ => (add_comm _ _).le.trans (Real.add_one_le_exp _))

lemma cash_geom (h : PosMul W) (hb : 0 ≤ B) (hp : primes P)
    (hs : ∀ p ∈ P, geom W B p ∧ 6*B ≤ (p:ℝ) ∧ Real.log p * (1-σ) ≤ 1) (N : ℕ) :
    cash N σ W P ≤ Real.exp (6*B*Sound.invs P) := by
  refine (cash_cost h N σ P).trans (Real.exp_le_exp.mpr ?_)
  rw [unitCost,Sound.invs,mul_sum]
  refine sum_le_sum fun p hh => ?_
  obtain ⟨hg,hp',he⟩ := hs p hh
  exact (hg.tail hb (hp _ hh) hp' he N).trans_eq (by ring)

lemma PosMul.tilt (h : PosMul W) (σ : ℝ) : PosMul (Sift.tilt σ W) := by
  refine ⟨fun _ => tilt_nn h _ _,by simp [Sift.tilt,h.one],?_⟩
  intro m n hm hn hc
  simp only [Sift.tilt,h.mul m n hm hn hc,Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n),div_mul_div_comm]

lemma box_tilt (h : PosMul W) (hp : primes P) (N : ℕ) (σ : ℝ) :
    ∑ n ∈ box N P, tilt σ W n = cash N σ W P := by
  rw [box_prod hp N _ (h.tilt σ).one (h.tilt σ).mul]
  exact prod_congr rfl fun p _ => by
    rw [sum_range_succ',pow_zero,(h.tilt σ).one,add_comm];rfl

lemma sm_tilt (h : PosMul W) (hp : primes P) (N : ℕ) (σ : ℝ) :
    ∑ n ∈ sm N P, tilt σ W n ≤ cash N σ W P := by
  rw [← box_tilt h hp]
  exact sum_le_sum_of_subset_of_nonneg (sm_sub_box hp _) fun _ _ _ => tilt_nn h _ _

lemma sm_pop (h : PosMul W) (hp : primes P) (N : ℕ) :
    Sound.pop (sm N P) W ≤ localProd N W P := by
  simpa only [tilt,Real.rpow_one,cash_one h,Sound.pop] using sm_tilt h hp N 1

lemma shift_tilt (h : PosMul W) (hn : 0 < n) (hy : 0 < y) (he : y ≤ n)
    (hσ : σ ≤ 1) :
    W n / (n:ℝ) ≤ tilt σ W n / y^(1-σ) := by
  have hp : 0 < (n:ℝ) := by positivity
  calc
    _ = tilt σ W n / (n:ℝ)^(1-σ) := by
      rw [tilt,Real.rpow_sub hp,Real.rpow_one]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (tilt_nn h _ _) (by positivity)
      (Real.rpow_le_rpow hy.le he (sub_nonneg.mpr hσ))

lemma rankin (h : PosMul W) (hp : primes P) (hs : S ⊆ box N P) (hy : 0 < y)
    (he : ∀ n ∈ S, y ≤ n) (hσ : σ ≤ 1) :
    Sound.pop S W ≤ cash N σ W P / y^(1-σ) := by
  rw [← box_tilt h hp]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => tilt_nn h _ σ)) (by positivity))
  rw [sum_div]
  exact sum_le_sum fun _ hh => shift_tilt h (box_pos (hs hh)) hy (he _ hh) hσ
end Sift

end DM
end
