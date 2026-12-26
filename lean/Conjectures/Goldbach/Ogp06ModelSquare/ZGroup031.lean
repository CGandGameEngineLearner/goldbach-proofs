import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup030

-- Envelope
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Mark
open Sound Sift

variable {N n m q d p r Q : ℕ} {W U V : ℕ → ℝ} {f : ℕ → ℂ} {P S D T : Finset ℕ}
  {x y z σ E B c : ℝ}

def rect (N : ℕ) (T : Finset ℕ) (U : ℕ → ℝ) (n : ℕ) :=
  if part T n ≤ N ∧ n/part T n ≤ N then U n else 0

def cap (B : ℝ) (W U : ℕ → ℝ) (n : ℕ) := if W n ≤ B then U n else 0

def tailCap (B : ℝ) (W U : ℕ → ℝ) (n : ℕ) := U n - cap B W U n

def through (N : ℕ) (P T : Finset ℕ) (W U : ℕ → ℝ) :=
  two P W (fun n => (rect N T U n:ℂ))

lemma rect_eq (ht : primes T) (hn : 0 < n) (hu : n ≤ N) (U : ℕ → ℝ) :
    rect N T U n = U n := by
  rw [rect,ite_eq_left ⟨sm_le (part_mem ht hn hu),(Nat.div_le_self _ _).trans hu⟩]

lemma rect_le (h : 0 ≤ U n) (N : ℕ) (T : Finset ℕ) :
    0 ≤ rect N T U n ∧ rect N T U n ≤ U n := by
  rw [rect];split <;> simp [h]

lemma rect_short (ht : primes T) (N : ℕ) (U : ℕ → ℝ) :
    Short (N^2) (fun n => (rect N T U n:ℂ)) := by
  intro n hn
  have h : ¬(part T n ≤ N ∧ n/part T n ≤ N) := by
    rintro ⟨h1,h2⟩
    have he := Nat.mul_le_mul h1 h2
    rw [Nat.mul_div_cancel' (part_dvd ht _),← sq] at he
    exact hn.not_ge he
  simp only [rect,ite_eq_right h,Complex.ofReal_zero]

def outside (N : ℕ) (T : Finset ℕ) (U : ℕ → ℝ) :=
  Sift.strip T (fun n => if n ≤ N then U n else 0)

lemma rect_con (hw : PosMul W) (hp : primes P) (ht : primes T) (hs : Disjoint P T)
    (N n : ℕ) (hn : 0 < n) :
    rect N T (paid P W) n = con (sm N T) W (outside N T (paid P W)) n := by
  have hq := pos_div hn (part_dvd ht _)
  have h0 := part_pos ht n
  have hh := (clear_cop h0 (part_clear ht hn) (part_smooth ht _)).symm
  have he := paid_mul hw hp h0 hq hh (clear_sm hs hp h0 (part_smooth ht _))
  rw [Nat.mul_div_cancel' (part_dvd ht _)] at he
  rw [outside,con_part ht hn,rect,he]
  by_cases h1 : part T n ≤ N <;> by_cases h2 : n/part T n ≤ N <;> simp [h1,h2]

lemma cap_tail (h : 0 ≤ U n) (h' : U n ≤ W n) (hb : 0 < B) :
    (0 ≤ cap B W U n ∧ cap B W U n ≤ W n ∧ cap B W U n ≤ B) ∧
    (0 ≤ tailCap B W U n ∧ tailCap B W U n ≤ W n ∧ tailCap B W U n ≤ W n^2/B) := by
  rw [tailCap,cap]
  split
  next he =>
    rw [sub_self]
    exact ⟨⟨h,h',h'.trans he⟩,le_rfl,h.trans h',by positivity⟩
  next he =>
    rw [sub_zero]
    refine ⟨⟨le_rfl,h.trans h',hb.le⟩,h,h',h'.trans ?_⟩
    rw [le_div_iff₀ hb,sq]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge he) (h.trans h')

lemma rect_diff (N : ℕ) (T : Finset ℕ) (B : ℝ) (W U : ℕ → ℝ) :
    (fun n => (rect N T (tailCap B W U) n:ℂ)) =
    (fun n => (rect N T U n:ℂ) - (rect N T (cap B W U) n:ℂ)) := by
  funext n
  unfold rect
  split <;> simp [tailCap]
end Mark

end DM
end

-- Trade
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Mark
open Sound Sift

variable {N n m q d p r Q : ℕ} {W U V : ℕ → ℝ} {f : ℕ → ℂ} {P S D T : Finset ℕ}
  {x y z σ E B c : ℝ}

def market (r N : ℕ) (T : Finset ℕ) := band r N \ T

lemma market_prime (r N : ℕ) (T : Finset ℕ) : primes (market r N T) :=
  fun _ hp => band_prime (mem_sdiff.mp hp).1

lemma market_in (hr : Rough r n) (hc : clearOf T n) (hn : n ≤ N) :
    smoothOn (market r N T) n := by
  intro p hp
  obtain ⟨hh,hd,he⟩ := Nat.mem_primeFactors.mp hp
  refine mem_sdiff.mpr ⟨?_,fun h => hc _ h hd⟩
  exact (mem_band (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
    ⟨⟨Nat.cast_lt.mpr (hr p hp),Nat.cast_le.mpr
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero he) hd).trans hn)⟩,hh⟩

lemma Field.gentle (h : Field r N W) : gentle W := by
  intro p hp
  by_cases he : r < p
  · exact Or.inr ⟨h.grow _ hp he,by exact_mod_cast (show 24 ≤ p from by have := h.root;omega)⟩
  left
  intro j
  have ht := pow_pos hp.pos (j+1)
  exact h.supp _ ht (fun hc => he (hc p (hp.mem_primeFactors
    (dvd_pow_self _ (Nat.succ_ne_zero j)) ht.ne')))

lemma market_pop (hw : PosMul W) (hu : supported r U)
    (hg : ∀ n, 0 < n → 0 ≤ U n ∧ U n ≤ W n) (N : ℕ) (T : Finset ℕ) :
    pop (Ioc 0 N) (outside N T U) ≤ localProd N W (market r N T) := by
  refine le_trans ?_ (sm_pop hw (market_prime r N T) _)
  rw [pop,pop,sm,sum_filter]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hh,he⟩ := mem_Ioc.mp hn
  rw [outside,Sift.strip,ite_eq_left he]
  by_cases hr : Rough r n ∧ clearOf T n
  · rw [ite_eq_left hr.2,ite_eq_left (market_in hr.1 hr.2 he)]
    exact div_le_div_of_nonneg_right (hg n hh).2 (by positivity)
  have ht : (if clearOf T n then U n else 0) = 0 := by
    split
    next h => exact hu _ hh (fun h1 => hr ⟨h1,h⟩)
    next => rfl
  rw [ht,zero_div]
  split
  · exact div_nonneg (hw.nn _) (by positivity)
  next => exact le_rfl

lemma outside_nn (hw : PosMul W) (P T : Finset ℕ) (N n : ℕ) :
    0 ≤ outside N T (paid P W) n := by
  unfold outside Sift.strip
  exact ite_nonneg (ite_nonneg (paid_le hw _ _).1 le_rfl) le_rfl

lemma outside_short (N : ℕ) (T : Finset ℕ) (U : ℕ → ℝ) :
    Short N (fun n => (outside N T U n:ℂ)) := by
  intro n hn
  simp [outside,Sift.strip,hn.not_ge]

lemma rect_read (hw : PosMul W) (hp : primes P) (ht : primes T) (hs : Disjoint P T)
    (N : ℕ) (a : Sound) :
    poly (Ioc 0 (N^2)) (rect N T (paid P W)) a =
      poly (sm N T) W a * poly (Ioc 0 N) (outside N T (paid P W)) a := by
  have hd (d) (h : d ∈ sm N T) : 0 < d ∧ d*N ≤ N^2 :=
    ⟨sm_pos h,by rw [sq];exact Nat.mul_le_mul_right _ (sm_le h)⟩
  have hu := one_poly (outside_short N T (paid P W)) hd W a
  rw [← con_cast] at hu
  refine Eq.trans ?_ hu
  refine sum_congr rfl fun n hn => ?_
  simp only [rect_con hw hp ht hs N n (mem_Ioc.mp hn).1]
end Mark

end DM
end

-- Pitch
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Mark
open Sound Sift

variable {N n m q d p r Q : ℕ} {W U V : ℕ → ℝ} {f : ℕ → ℂ} {P S D T : Finset ℕ}
  {x y z σ E B c : ℝ}

def outsideCost (r N : ℕ) (T : Finset ℕ) (W : ℕ → ℝ) :=
  Real.exp (pop (market r N T) W + 288*squares (market r N T))

def pitch (N : ℕ) (T : Finset ℕ) (W : ℕ → ℝ) (σ z : ℝ) :=
  Real.exp ((174*pop T W+24*invs T+720/Real.log z)/210 + 576*squares T) +
  Real.exp (24*invs T)/(N:ℝ)^(1-σ)

lemma pitch_nn (N : ℕ) (T : Finset ℕ) (W : ℕ → ℝ) (σ z : ℝ) :
    0 ≤ pitch N T W σ z := by unfold pitch;positivity

lemma Field.pos (h : Field r N W) : 0 < N :=
  lt_of_lt_of_le (by decide : 0 < 96) (h.root.trans h.lower)

lemma out_read (h : Field r N W) (P T : Finset ℕ) (a : Sound) :
    ‖poly (Ioc 0 N) (outside N T (paid P W)) a‖ ≤ outsideCost r N T W := by
  refine (poly_small a (fun n _ => outside_nn h.toPosMul _ _ _ n)).trans ?_
  exact (market_pop h.toPosMul (paid_supp h.supp P) (fun n _ => paid_le h.toPosMul _ n) N T).trans
    (h.gentle.prod h.toPosMul (market_prime r N T) h.pos)

variable {a : Sound} {Y L : ℝ} {R : ℕ}

lemma pitch_read (h : Field r N W) (g : Pool r N (band z y))
    (hr : Room Y L z y r R) (hz : 1 < z)
    (hs : σ ≤ 1) (ht : ∀ p ∈ band z y, Real.log p*(1-σ) ≤ 1)
    (ha : a.q ≤ r) (hm : 1 ≤ |a.t|) (hu : |a.t| ≤ 10*Y) :
    ‖poly (sm N (band z y)) W a‖ ≤ pitch N (band z y) W σ z := by
  refine (chord_bound h.toPosMul a g.prime (fun p hp => ⟨h.grow p
    (g.prime _ hp) (g.lower _ hp),by linarith [g.large h hp]⟩) h.pos hs).trans ?_
  refine add_le_add (Real.exp_le_exp.mpr (add_le_add_left ?_ _))
    (div_le_div_of_nonneg_right (g.cost h ht) (by positivity))
  exact (le_div_iff₀' (by norm_num : (0:ℝ) < 210)).mpr (hr.price hz ha hm hu W
    (fun _ hp => h.pp (g.prime _ hp) (g.lower _ hp)))

lemma rect_bound (h : Field r N W) (hp : primes P) (g : Pool r N (band z y))
    (hd : Disjoint P (band z y)) (hr : Room Y L z y r R) (hz : 1 < z)
    (hs : σ ≤ 1) (ht : ∀ p ∈ band z y, Real.log p*(1-σ) ≤ 1)
    (ha : a.q ≤ r) (hm : 1 ≤ |a.t|) (hu : |a.t| ≤ 10*Y) :
    ‖poly (Ioc 0 (N^2)) (rect N (band z y) (paid P W)) a‖ ≤
      pitch N (band z y) W σ z * outsideCost r N (band z y) W := by
  rw [rect_read h.toPosMul hp g.prime hd,norm_mul]
  exact mul_le_mul (pitch_read h g hr hz hs ht ha hm hu) (out_read h P _ a)
    (norm_nonneg _) (pitch_nn _ _ _ _ _)
end Mark

end DM
end

-- Burden
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Mark
open Sound Sift

variable {N n m q d p r Q : ℕ} {W U V : ℕ → ℝ} {f : ℕ → ℂ} {P S D T : Finset ℕ}
  {x y z σ E B c : ℝ}

def burden (N : ℕ) := Real.exp (96*invs (small N))

lemma power (hw : PosMul W) (j : ℕ) : PosMul (fun n => W n^j) :=
  ⟨fun n => pow_nonneg (hw.nn _) _,by simp [hw.one],
   fun m n hm hn h => by rw [hw.mul _ _ hm hn h,mul_pow]⟩

lemma Field.tail_sq (h : Field r N W) (hp : p.Prime) (n : ℕ) :
    Sift.tail n 1 (fun m => W m^2) p ≤ 96/p := by
  by_cases hr : r < p
  · have hg : geom (fun m => W m^2) 16 p := by
      intro j
      refine (pow_le_pow_left₀ (h.nn _) (h.grow p hp hr j) 2).trans_eq ?_
      rw [← pow_mul,mul_comm j,pow_mul];norm_num
    have hu : 96 ≤ (p:ℝ) := by exact_mod_cast h.root.trans hr.le
    exact (hg.tail (by norm_num) hp (by linarith) (by simp : Real.log p*(1-1) ≤ 1) n).trans_eq
      (by norm_num)
  have he (j : ℕ) : W (p^(j+1)) = 0 := by
    have ht := pow_pos hp.pos (j+1)
    exact h.supp _ ht (fun hc => hr (hc p (hp.mem_primeFactors
      (dvd_pow_self _ (Nat.succ_ne_zero j)) ht.ne')))
  simp only [Sift.tail,tilt,he,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,sum_const_zero]
  positivity

lemma Field.square (h : Field r N W) (n : ℕ) :
    pop (Ioc 0 n) (fun m => W m^2) ≤ burden n := by
  have h0 := power h.toPosMul 2
  have hu := sm_pop h0 (small_primes n) n
  rw [sm_all,vs,← cash_one h0] at hu
  refine hu.trans ((cash_cost h0 _ _ _).trans (Real.exp_le_exp.mpr ?_))
  rw [invs,mul_sum]
  exact sum_le_sum fun p hp => (h.tail_sq (small_primes n p hp) n).trans_eq (by ring)

lemma cap_price (h : Field r N W) (P T : Finset ℕ) (hb : 0 < B) (a : Sound) :
    ‖poly (Ioc 0 (N^2)) (rect N T (tailCap B W (paid P W))) a‖ ≤ burden (N^2)/B := by
  have hh (n) := (cap_tail (paid_le h.toPosMul P n).1 (paid_le h.toPosMul P n).2 hb).2
  have he (n) := rect_le (hh n).1 N T
  refine (poly_small a (fun _ _ => (he _).1)).trans
    (le_trans ?_ (div_le_div_of_nonneg_right (h.square (N^2)) hb.le))
  rw [pop,pop,sum_div]
  refine sum_le_sum fun n _ => ?_
  exact (div_le_div_of_nonneg_right ((he _).2.trans (hh _).2.2)
    (Nat.cast_nonneg n)).trans_eq (by ring)

lemma rect_sq (h : Field r N W) (hu : ∀ n, 0 ≤ U n ∧ U n ≤ W n) (T : Finset ℕ) (m : ℕ) :
    sqsum (Ioc 0 m) (fun n => (rect N T U n:ℂ)) ≤ burden m := by
  refine le_trans ?_ (h.square m)
  refine sum_le_sum fun n _ => ?_
  obtain ⟨h1,h2⟩ := rect_le (hu n).1 N T
  rw [Complex.norm_real,Real.norm_of_nonneg h1]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h1 (h2.trans (hu n).2) 2) (Nat.cast_nonneg n)
end Mark

end DM
end

-- Tally
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Mark
open Sound Sift

variable {N n m q d p r Q : ℕ} {W U V : ℕ → ℝ} {f : ℕ → ℂ} {P S D T : Finset ℕ}
  {x y z σ E B c : ℝ}

lemma through_read (g : Pool r N P) (ht : primes T) (W U : ℕ → ℝ) (a : Sound) :
    read (Ioc 0 (N^4)) (through N P T W U) a =
      poly P W a^2 * poly (Ioc 0 (N^2)) (rect N T U) a := by
  refine two_poly (M:=N^3) (rect_short ht N U) (fun p hp => ⟨(g.prime p hp).pos,?_,?_⟩) W a
  · exact (Nat.mul_le_mul_right _ (g.upper _ hp)).trans_eq (by ring)
  · exact (Nat.mul_le_mul_right _ (g.upper _ hp)).trans_eq (by ring)

lemma through_sub (P T : Finset ℕ) (N : ℕ) (B : ℝ) (W U : ℕ → ℝ) :
    through N P T W (tailCap B W U) =
      fun n => through N P T W U n - through N P T W (cap B W U) n := by
  unfold through
  rw [rect_diff]
  funext n
  exact two_sub _ _ _ _ _

lemma con_congr (hh : ∀ d, 0 < d → d ≤ n → U d = V d) (hn : 0 < n)
    (W : ℕ → ℝ) (P : Finset ℕ) : con P W U n = con P W V n := by
  refine sum_congr rfl fun d hd => ?_
  rw [hh _ (pos_div hn (mem_filter.mp hd).2) (Nat.div_le_self _ _)]

lemma through_eq (ht : primes T) (hn : 0 < n) (hu : n ≤ N)
    (P : Finset ℕ) (W U : ℕ → ℝ) :
    through N P T W U n = (twice P W U n:ℂ) := by
  rw [through,← twice_cast]
  have he : twice P W (rect N T U) n = twice P W U n := by
    unfold twice
    refine con_congr (fun d hd hh => ?_) hn W P
    exact con_congr (fun _ h1 h2 => rect_eq ht h1 (h2.trans (hh.trans hu)) U) hd W P
  exact congrArg Complex.ofReal he

def expense (N : ℕ) (P : Finset ℕ) := markCost (N^4) P * (markCost (N^4) P * burden (N^4))

lemma invs_nn (P : Finset ℕ) : 0 ≤ invs P := sum_nonneg fun _ _ => by positivity

lemma through_sq (h : Field r N W) (g : Pool r N P) (T : Finset ℕ)
    (hu : ∀ n, 0 ≤ U n ∧ U n ≤ W n) :
    sqsum (Ioc 0 (N^4)) (through N P T W U) ≤ expense N P := by
  have h0 : 0 ≤ markCost (N^4) P :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)) (invs_nn _)
  exact (second g.prime (g.abs h) _ _).trans (mul_le_mul_of_nonneg_left
    ((second g.prime (g.abs h) _ _).trans (mul_le_mul_of_nonneg_left
      (rect_sq h hu T _) h0)) h0)

lemma twice_bound (g : Pool r N P) (h : Field r N W) (hb : 0 < B)
    (hn : 0 < n) (hu : n ≤ N) :
    ‖(twice P W (cap B W (paid P W)) n:ℂ)‖ ≤ 64*Real.log N^2*B := by
  change ‖(fun j => (twice P W (cap B W (paid P W)) j:ℂ)) n‖ ≤ _
  rw [twice_cast]
  have hl := Real.log_natCast_nonneg N
  have he (i : ℕ) (hi : 0 < i) (hi' : i ≤ n) := Real.log_le_log
    (Nat.cast_pos.mpr hi) (Nat.cast_le.mpr (hi'.trans hu))
  have ht (i : ℕ) (hi : 0 < i) (hi' : i ≤ n) :
      ‖add P W (fun j => (cap B W (paid P W) j:ℂ)) i‖ ≤ 2*Real.log N*(4*B) := by
    refine (add_bound hi g.prime (g.abs h) hb.le (fun j _ _ => ?_)).trans
      (by have := he i hi hi';gcongr)
    have hh := (cap_tail (paid_le h.toPosMul P j).1 (paid_le h.toPosMul P j).2 hb).1
    rw [Complex.norm_real,Real.norm_of_nonneg hh.1];exact hh.2.2
  refine (add_bound hn g.prime (g.abs h) (by positivity) ht).trans ?_
  have hk := he n hn le_rfl
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ 4*(2*Real.log N*(4*B)))).trans_eq (by ring)
end Mark

end DM
end

-- FlatRead
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Mark
open Sound Sift

variable {N n m q d p r Q : ℕ} {W U V : ℕ → ℝ} {f : ℕ → ℂ} {P S D T : Finset ℕ}
  {x y z σ E B c : ℝ}

variable {M A K R : ℕ} {a : Sound} {J Y L H G F Z Δ δ : ℝ}

lemma read_sub (S : Finset ℕ) (u v : ℕ → ℂ) (a : Sound) :
    read S (fun n => u n-v n) a = read S u a - read S v a := by
  simp only [Sound.read,sub_mul,sub_div,sum_sub_distrib]

lemma read_const (S : Finset ℕ) (c : ℝ) (a : Sound) :
    read S (fun _ => (c:ℂ)) a = (c:ℂ)*read S (fun _ => 1) a := by
  simp only [Sound.read,mul_sum,one_mul,mul_div_assoc]

lemma read_supp {v : ℕ → ℂ} (h : ∀ n, 0 < n → ¬ Rough r n → v n = 0) (M : ℕ) (a : Sound) :
    read (roughBlock r M) v a = read (block M) v a := by
  rw [← read_column]
  refine sum_congr rfl fun n hn => ?_
  rw [Sound.column]
  split
  next => rfl
  next hh => rw [h n (block_pos hn) hh]

structure Reference (N Q r M : ℕ) (σ J Y Z G F : ℝ) : Prop where
  regular : RegularBlock M r N σ G J F
  period : 1 ≤ Real.log M
  size : 2*(M:ℝ) ≤ Y
  big : 16 ≤ Y
  q : Q ≤ r
  small : (r:ℝ)^2 ≤ Y
  top : Z ≤ 32*Y
  large : 0 < J
  allowed : allows Y (1/J) r
  cut : 1/(r:ℝ) ≤ 1/J
  saving : 60*(1/J) ≤ F

lemma Reference.off (h : Reference N Q r M σ J Y Z G F) :
    off r Q Z F (roughBlock r M) :=
  h.regular.off h.period h.size h.big h.q h.small h.top h.large h.allowed h.cut h.saving

lemma Reference.high (h : Reference N Q r M σ J Y Z G F) (ha : a.inBox Q Z)
    (ht : fast a (1/J)) : ‖read (roughBlock r M) (fun _ => 1) a‖ ≤ F := by
  have hh := h.small
  have ht' := h.top
  have hb := h.big
  have hq : a.qualified Y := ⟨hb,(Nat.cast_le.mpr (ha.1.trans h.q)).trans (by nlinarith),
    ha.2.1.trans (by linarith)⟩
  exact (ht.read_bound hq h.allowed h.period h.size h.cut).trans h.saving

lemma Reference.low (h : Reference N Q r M σ J Y Z G F) (ha : a.inBox Q Z)
    (ht : |a.t| ≤ J) :
    ‖read (roughBlock r M) (fun _ => 1) a - Sift.avg a M (Sift.density (Sift.small r))‖ ≤ F := by
  by_cases hc : a.ch = 1
  · obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h.regular
    rw [Sift.avg,Sift.center,ite_eq_left hc]
    exact (flat_near h0 h1 h2 h3 h4 a ht (fun n hn => by
      obtain ⟨hp,hr⟩ := sifted_block r M n hn
      rw [hc]
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).2
        (hr.cop hp a.pos (ha.1.trans h.q))))).trans h5
  rw [Sift.avg,Sift.center,ite_eq_right hc,Complex.ofReal_zero,zero_mul,sub_zero]
  exact h.high ha (.inl hc)

lemma density_pos (hp : primes P) : 0 < Sift.density P := by
  refine prod_pos fun p hh => sub_pos.mpr ?_
  have ht : (1:ℝ) < p := by exact_mod_cast (hp _ hh).one_lt
  exact (div_lt_one (by linarith : 0 < (p:ℝ))).mpr ht

lemma avg_eq (M r : ℕ) (a : Sound) (c : ℝ) :
    Sift.avg a M c = ((c / Sift.density (Sift.small r):ℝ):ℂ) * Sift.avg a M (Sift.density (Sift.small r)) := by
  have hh := (density_pos (small_primes r)).ne'
  rw [Sift.avg,Sift.avg,← mul_assoc,← Complex.ofReal_mul]
  unfold Sift.center
  split
  next => rw [div_mul_cancel₀ _ hh]
  next => rw [mul_zero]
end Mark

end DM
end

-- Discount
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Mark
open Sound Sift

variable {N n m q d p r Q : ℕ} {W U V : ℕ → ℝ} {f : ℕ → ℂ} {P S D T : Finset ℕ}
  {x y z σ E B c : ℝ}

variable {M A K R : ℕ} {a : Sound} {J Y L H G F Z Δ δ : ℝ}

def target (P : Finset ℕ) (W : ℕ → ℝ) (B d : ℝ) (n : ℕ) :=
  (twice P W (cap B W (paid P W)) n : ℂ) - (d:ℂ)

def upper (N : ℕ) (P T : Finset ℕ) (W : ℕ → ℝ) (B : ℝ) :=
  through N P T W (cap B W (paid P W))

def lost (N : ℕ) (P T : Finset ℕ) (W : ℕ → ℝ) (B : ℝ) :=
  through N P T W (tailCap B W (paid P W))

lemma supp_cap (h : supported r U) (B : ℝ) (W : ℕ → ℝ) : supported r (cap B W U) := by
  intro n hn hh
  simp [cap,h n hn hh]

lemma discount_read (h : Field r N W) (g : Pool r N P) (ht : primes T)
    (hn : 2*M ≤ N) (B d : ℝ) (a : Sound) :
    read (roughBlock r M) (target P W B d) a =
      read (block M) (upper N P T W B) a - (d:ℂ)*read (roughBlock r M) (fun _ => 1) a := by
  have hs := con_supp g.rough (con_supp g.rough (supp_cap (paid_supp h.supp P) B W) W) W
  unfold target
  rw [read_sub,read_const,read_supp (r:=r) (v:=fun n =>
    (twice P W (cap B W (paid P W)) n:ℂ)) (fun n hp hh => by
      rw [twice,hs _ hp hh,Complex.ofReal_zero])]
  refine congrArg (fun z => z - _) ?_
  refine sum_congr rfl fun n he => ?_
  rw [upper,through_eq ht (block_pos he) ((mem_Ioc.mp he).2.trans hn)]

lemma lost_read (ht : primes T) (hn : 2*M ≤ N) (P : Finset ℕ) (W : ℕ → ℝ) (B : ℝ)
    (a : Sound) :
    read (block M) (lost N P T W B) a =
      read (block M) (fun n => (column P W n:ℂ)) a - read (block M) (upper N P T W B) a := by
  rw [lost,through_sub,read_sub]
  refine congrArg (fun z => z - _) ?_
  refine sum_congr rfl fun n he => ?_
  rw [through_eq ht (block_pos he) ((mem_Ioc.mp he).2.trans hn),column]

lemma discount_high (h : Field r N W) (g : Pool r N P) (ht : primes T)
    (hr : Reference N Q r M σ J Y Z G F) (ha : a.inBox Q Z) (he : J < |a.t|) (B d : ℝ) :
    ‖read (roughBlock r M) (target P W B d) a‖ ≤
      ‖read (block M) (upper N P T W B) a‖ + |d| * F := by
  rw [discount_read h g ht hr.regular.2.2.2.1]
  refine (norm_sub_le ..).trans (add_le_add_right ?_ _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hr.high ha (Or.inr
    ⟨abs_pos.mp (hr.large.trans he),one_div_le_one_div_of_le hr.large he.le⟩)) (abs_nonneg _)

lemma lost_diff (A B C d D : ℂ) (e f : ℝ) (hh : ‖A-D‖ ≤ e)
    (hg : ‖C-B‖ ≤ f) (he : D = d*B) :
    ‖A - d*C‖ ≤ e + ‖d‖*f := by
  rw [show A-d*C = (A-D) - d*(C-B) by rw [he];ring]
  refine (norm_sub_le ..).trans (add_le_add hh ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hg (norm_nonneg _)

def ratio (r : ℕ) (c : ℝ) := c / Sift.density (small r)

lemma discount_low (h : Field r N W) (g : Pool r N P) (ht : primes T)
    (hr : Reference N Q r M σ J Y Z G F) (ha : a.inBox Q Z) (he : |a.t| ≤ J)
    (hl : law N Q (column P W) c σ E) (hn : 0 ≤ E) (B : ℝ) :
    ‖read (roughBlock r M) (target P W B (ratio r c)) a‖ ≤
      ‖read (block M) (lost N P T W B) a‖ + (lowCost M σ E J + |ratio r c| * F) := by
  obtain ⟨_,_,hM,hN,hσ,_⟩ := hr.regular
  rw [discount_read h g ht hN,lost_read ht hN]
  let X := read (block M) (fun n => (column P W n:ℂ)) a
  let Y := read (block M) (upper N P T W B) a
  let D := (ratio r c:ℂ)*read (roughBlock r M) (fun _ => 1) a
  change ‖Y-D‖ ≤ ‖X-Y‖ + _
  rw [show Y-D = (X-D)-(X-Y) by ring,add_comm ‖X-Y‖]
  refine (norm_sub_le ..).trans (add_le_add_left ?_ _)
  have hx := hl.low (column_supp g h) hn hM hN hσ ha.1 hr.q he
  have hy := lost_diff _ _ _ _ _ _ _ hx (hr.low ha he) (avg_eq M r a c)
  rwa [Complex.norm_real,Real.norm_eq_abs] at hy

end Mark

end DM
end
