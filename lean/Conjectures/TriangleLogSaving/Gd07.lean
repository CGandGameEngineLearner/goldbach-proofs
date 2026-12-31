import Conjectures.TriangleLogSaving.Gu03

/- The sieve estimates used here are from Gu03. We apply them twice,
   first to triples at a fixed sum and then to the possible sums. -/
open Finset SiftU3
open scoped Classical
noncomputable section
namespace GridPair
def lim (n : ℕ) := ⌈8 * Real.sqrt (Real.log n)⌉₊
def turns (n m : ℕ) (e : ℤ) := (idx n m (lim n) e).image fun j : ℕ => e * (j:ℤ) * (2*(m:ℤ))
def steps (n m : ℕ) := turns n m 1 ∪ turns n m (-1)
def fee (n : ℕ) (d : ℤ) := penalty (disc n d) ^ 3

lemma fee_ge (n : ℕ) (d : ℤ) : 1 ≤ fee n d := by
  apply one_le_pow₀
  exact one_le_prod₀ fun p hp => by
    have h : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by have := (mem_filter.mp hp).2; omega)
    exact one_le_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ h)) |>.mpr (by simp)

lemma step_spec {n m : ℕ} (hm : 0 < m) {d : ℤ} (hd : d ∈ steps n m) :
    d ≠ 0 ∧ d.natAbs < n := by
  suffices ∀ e : ℤ, e ≠ 0 → d ∈ turns n m e → d ≠ 0 ∧ d.natAbs < n by
    rcases mem_union.mp hd with h|h
    · exact this 1 one_ne_zero h
    exact this (-1) (by decide) h
  intro e he h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  unfold idx at hj
  have hj0 : 1 ≤ j := (mem_Icc.mp (mem_filter.mp hj).1).1
  have hj1 : 0 < j := by omega
  exact ⟨mul_ne_zero (mul_ne_zero he (by positivity)) (by positivity), (mem_filter.mp hj).2⟩

lemma fees : ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → 1024 ≤ n → 0 < m →
    (∃ j : ℕ, m = 2^j) → ∑ d ∈ steps n m, fee n d ≤ K * Real.sqrt (Real.log n) := by
  obtain ⟨K,hK,N,h⟩ := average
  refine ⟨K+K,by positivity,N,?_⟩
  intro n m hn h1 hm h2
  have aux (e : ℤ) (he : e = 1 ∨ e = -1) :
      ∑ d ∈ turns n m e, fee n d ≤ K * Real.sqrt (Real.log n) := by
    refine le_trans (sum_image_le_of_nonneg (s := idx n m (lim n) e) (g := fun j : ℕ => e * (j:ℤ) * (2*(m:ℤ))) (f := fee n) ?_) (h n hn h1 m hm h2 e he)
    exact fun i _ => zero_le_one.trans (fee_ge _ _)
  rw [add_mul]
  have g := sum_union_inter (s₁ := turns n m 1) (s₂ := turns n m (-1)) (f := fee n)
  unfold steps
  refine le_trans ?_ (add_le_add (aux 1 (.inl rfl)) (aux (-1) (.inr rfl)))
  rw [← g]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => zero_le_one.trans (fee_ge _ _))

def shiftN (n : ℕ) (d : ℤ) := ((n:ℤ)-d).natAbs

lemma price {n m : ℕ} (hm : 0 < m) {d : ℤ} (hd : d ∈ steps n m) :
    (shiftN n d : ℝ) / (Nat.totient (shiftN n d) : ℝ) ≤ 3 * fee n d := by
  let s := shiftN n d
  obtain ⟨hd0,hdn⟩ := step_spec hm hd
  have hs : 0 < s := by unfold s shiftN; omega
  have hp : 0 < disc n d := Nat.mul_pos (Int.natAbs_pos.mpr hd0) hs
  let f := fun p : ℕ => (1-(p:ℝ)⁻¹)⁻¹
  have small (p : ℕ) (hh : 2 ≤ p) : 1 ≤ f p := by
    have hx : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p from hh)
    apply (one_le_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hx))).mpr
    simp
  have hf : (s:ℝ) / s.totient = ∏ p ∈ s.primeFactors, f p := by
    have ht : 0 < (s.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hs
    rw [show (∏ p ∈ s.primeFactors, f p) =
        ∏ p ∈ s.primeFactors, (p:ℝ)/((p-1:ℕ):ℝ) from by
      refine prod_congr rfl fun p h => ?_
      have hh := (Nat.prime_of_mem_primeFactors h).two_le
      have h1 : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p from hh)
      have h0 : (p:ℝ) ≠ 0 := by linarith
      unfold f
      rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one, ← div_self h0, ← one_div]
      field_simp]
    rw [prod_div_distrib,div_eq_div_iff ht.ne' (ne_of_gt (prod_pos fun p h => by
      have hh := (Nat.prime_of_mem_primeFactors h).two_le
      exact_mod_cast (show 0 < p - 1 by omega))),mul_comm _ (s.totient:ℝ)]
    have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors s).symm
    simp only [Nat.cast_mul, Nat.cast_prod] at he
    exact he
  let P := (disc n d).primeFactors.filter fun i => 3 < i
  have incl : s.primeFactors ⊆ ({2,3} : Finset ℕ) ∪ P := by
    intro p hv
    have h2 := (Nat.prime_of_mem_primeFactors hv).two_le
    by_cases h3 : 3 < p
    · exact mem_union_right _ (mem_filter.mpr ⟨Nat.primeFactors_mono
        (show s ∣ disc n d from dvd_mul_left _ _) hp.ne' hv,h3⟩)
    simp only [mem_union,mem_insert,mem_singleton]
    omega
  have dis : Disjoint ({2,3} : Finset ℕ) P := by
    apply disjoint_left.mpr
    intro x hx hx'
    have := (mem_filter.mp hx').2
    simp at hx
    omega
  change (s:ℝ) / _ ≤ _
  rw [hf]
  refine (prod_le_prod_of_subset_of_one_le₀ incl
    (fun i hi => zero_le_one.trans (small _ (Nat.prime_of_mem_primeFactors hi).two_le)) ?_).trans ?_
  · intro p hq _
    apply small
    rcases mem_union.mp hq with h|h
    · simp at h; omega
    have := (mem_filter.mp h).2
    omega
  rw [prod_union dis,show (∏ i ∈ ({2,3} : Finset ℕ), f i) = 3 by norm_num [f]]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_prod₀ fun i h =>
    small i (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).two_le) (by decide : (3:ℕ) ≠ 0)) (by norm_num)

lemma size_log {n r : ℕ} (hn : 1024 ≤ n) (hr : n ≤ 2*r) :
    Real.log n ≤ 2 * Real.log r := by
  have hh : n ≤ r^2 := by nlinarith
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have := Real.log_le_log h (show (n:ℝ) ≤ (r:ℝ)^2 by exact_mod_cast hh)
  rwa [Real.log_pow, Nat.cast_ofNat] at this

lemma lim_bound {n r : ℕ} (hn : 1024 ≤ n) (hr : n ≤ 2*r) : lim n ≤ 2*lim r := by
  apply Nat.ceil_le.mpr
  have h := size_log hn hr
  have ha : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have hb := Real.sqrt_le_sqrt (show Real.log n ≤ (2 * Real.sqrt (Real.log r))^2 by
    rw [mul_pow,Real.sq_sqrt ha]; linarith)
  rw [Real.sqrt_sq (by positivity)] at hb
  push_cast
  have hu : 8 * Real.sqrt (Real.log r) ≤ (lim r:ℝ) := Nat.le_ceil _
  linarith

lemma turn {n r m : ℕ} (hn : 1024 ≤ n) (hr : n ≤ 2*r)
    (hm : 0 < m) (hu : n ≤ lim n * (2*(2*m)))
    {x y : ℕ} (he : x % (2*m) = y % (2*m)) (hne : x ≠ y)
    (hb : 4 * ((y:ℤ)-x).natAbs ≤ n) : ((y:ℤ)-x) ∈ steps r m := by
  have hh := lim_bound hn hr
  have h1 : n ≤ 4 * (lim r * (2*m)) := by nlinarith
  have h2 : ((y:ℤ)-x).natAbs < r := by omega
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd (n := 2*m)).mp he
  have h3 := congrArg Int.natAbs hz
  rw [Int.natAbs_mul,Int.natAbs_natCast] at h3
  have h4 : z.natAbs ≤ lim r := Nat.le_of_mul_le_mul_left (by
    rw [← h3,mul_comm (2*m)];omega) (by omega : 0 < 2*m)
  have h5 : 1 ≤ z.natAbs := by
    exact Int.natAbs_pos.mpr (fun h => by rw [h,mul_zero] at hz; omega)
  have aux (e : ℤ) (h : (y:ℤ)-x = e * (z.natAbs:ℤ) * (2*(m:ℤ))) :
      (y:ℤ)-x ∈ turns r m e :=
    mem_image.mpr ⟨z.natAbs,mem_filter.mpr ⟨mem_Icc.mpr ⟨h5,h4⟩,by rw [← h]; exact h2⟩,h.symm⟩
  push_cast at hz
  rcases le_total 0 z with h|h
  · exact mem_union_left _ (aux 1 (by rw [Int.natCast_natAbs,abs_of_nonneg h,hz];ring))
  exact mem_union_right _ (aux (-1) (by rw [Int.natCast_natAbs,abs_of_nonpos h,hz];ring))

def strip (n : ℕ) (d : ℤ) := (range n).filter fun x =>
  ∃ a b : ℕ, x+a=n ∧ (x:ℤ)+b = (n:ℤ)-d ∧ x.Prime ∧ a.Prime ∧ b.Prime ∧
    n < x^4 ∧ n < a^4 ∧ n < b^4
def pool (n m : ℕ) := (steps n m).biUnion (strip n)
lemma sieve {n y t : ℕ} (d : ℤ) (hy : 2 ≤ y) (hy' : (y:ℝ)^4 ≤ n)
    (ht : (t:ℝ) ≤ Real.exp (Real.log n / 4)) :
    ((strip n d).card:ℝ) ≤ 2 * (n:ℝ) / mass y t n (disc n d) + (y:ℝ)^48 := by
  have hn : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hy'
  have ht' : (t:ℝ)^4 ≤ n := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 4).trans
    rw [← Real.exp_nat_mul]
    norm_num
    rw [show 4 * (Real.log n / 4) = Real.log n by ring, Real.exp_log hn]
  have nv (u v : ℕ) (hv : v.Prime) (h : n < v^4) (hu : (u:ℝ)^4 ≤ n)
      (p : ℕ) (hp : p ∈ u.primesLE) : ¬p ∣ v := by
    intro e
    have h1 := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primesLE hp) hv).mp e
    have h2 := Nat.pow_le_pow_left ((Nat.mem_primesLE.mp hp).1) 4
    have h3 : u^4 ≤ n := by exact_mod_cast hu
    rw [h1] at h2
    omega
  apply counted n y t d n ((n:ℤ)-d) (.inl ⟨rfl,rfl⟩) hy
  intro x hx
  obtain ⟨hxn,a,b,ha,hb,px,pa,pb,h1,h2,h3⟩ := mem_filter.mp hx
  refine ⟨mem_range.mp hxn,fun p hp => ⟨nv y x px h1 hy' p hp,?_⟩,fun p hp => ?_⟩
  · rw [show (x:ℤ)-n = -(a:ℤ) by omega,dvd_neg]
    exact_mod_cast nv y a pa h2 hy' p hp
  · rw [show (x:ℤ)-((n:ℤ)-d) = -(b:ℤ) by omega,dvd_neg]
    exact_mod_cast nv t b pb h3 ht' p hp

lemma mainPool : ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → 1024 ≤ n →
    16 ≤ Real.log n → 0 < m → (∃ j : ℕ, m = 2^j) →
      ((pool n m).card:ℝ) * Real.sqrt (Real.log n)^5 ≤ K * n * ((n:ℝ) / n.totient) := by
  obtain ⟨C,hC,P,h⟩ := scales
  obtain ⟨B,hB,Q,hb⟩ := fees
  refine ⟨4*C*B,by positivity,max P Q,?_⟩
  intro n m hn h1 h2 hm he
  let L := Real.log n
  have hl : 16 ≤ L := h2
  have hp : 0 < L := by linarith
  let Y := (n:ℝ)/L^2*n/n.totient
  have hu : 4 * (L/4) ≤ L := by linarith
  have hs : Real.sqrt L ≤ L/4 := by nlinarith [Real.sq_sqrt hp.le]
  obtain ⟨y,t,hy,hy',ht,hbound⟩ := h n (by omega) h1 _ hs hu
  have step (d : ℤ) (hd : d ∈ steps n m) :
      ((strip n d).card:ℝ) * (L/4) ≤ C*Y*fee n d := by
    obtain ⟨hz,hlt⟩ := step_spec hm hd
    exact (mul_le_mul_of_nonneg_right (sieve d hy hy' ht) (by positivity : 0 ≤ L/4)).trans
      (hbound _ (Nat.mul_pos (Int.natAbs_pos.mpr hz) (by omega)))
  have aux : ((pool n m).card:ℝ) ≤ ∑ d ∈ steps n m, ((strip n d).card:ℝ) := by
    exact_mod_cast (card_biUnion_le (s := steps n m) (t := strip n))
  have sum : ((pool n m).card:ℝ) * (L/4) ≤ C*Y*(B*Real.sqrt L) := by
    refine (mul_le_mul_of_nonneg_right aux (by positivity : 0 ≤ L/4)).trans ?_
    rw [sum_mul]
    refine (sum_le_sum step).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hb n m (by omega) h1 hm he) (by unfold Y; positivity)
  apply le_of_mul_le_mul_right _ (show 0 < Real.sqrt L by positivity)
  change ((pool n m).card:ℝ) * Real.sqrt L^5 * _ ≤ _
  calc
    _ = ((pool n m).card:ℝ) * (L/4) * (4 * L^2) := by
      rw [mul_assoc,← pow_succ,show 5+1=2*3 by rfl,pow_mul,Real.sq_sqrt hp.le]
      ring
    _ ≤ C*Y*(B*Real.sqrt L) * (4 * L^2) := mul_le_mul_of_nonneg_right sum (by positivity)
    _ = _ := by unfold Y; field_simp

def window (n m : ℕ) := (steps n m).filter fun d => 4 * d.natAbs ≤ n
def whole (n m : ℕ) := (window n m).sigma fun d => pool (shiftN n d) m

lemma edge {n : ℕ} (hn : 1024 ≤ n) (a : ℕ) (ha : n ≤ 4*a) :
    2*n < a^4 := by
  have : 256 ≤ a := by omega
  have h : a^2 ≤ a^4 := Nat.pow_le_pow_right (by omega) (by decide)
  nlinarith

lemma pack (n m : ℕ) (hn : 1024 ≤ n) (hm : 0 < m) (hu : n ≤ lim n * (2*(2*m)))
    (u x z : ℕ) (pu : u.Prime) (px : x.Prime) (pz : z.Prime)
    (h1 : n ≤ 4*u) (h2 : n ≤ 4*x) (h3 : n ≤ 4*z)
    (h4 : 4 * ((n:ℤ)-u-x).natAbs ≤ n) (h5 : 4 * ((x:ℤ)-z).natAbs ≤ n)
    (h7 : z ≠ x)
    (he : ((n:ℤ)-u-x) ∈ steps n m) (hz : z % (2*m) = x % (2*m)) :
    Sigma.mk ((n:ℤ)-u-x) u ∈ whole n m := by
  let d : ℤ := (n:ℤ)-u-x
  have hs : shiftN n d = u+x := by unfold shiftN d; omega
  have ht : (x:ℤ)-z ∈ steps (u+x) m :=
    turn hn (by omega) hm hu hz h7 h5
  apply mem_sigma.mpr
  refine ⟨mem_filter.mpr ⟨he,h4⟩,?_⟩
  change u ∈ pool (shiftN n d) m
  rw [hs]
  apply mem_biUnion.mpr
  refine ⟨_,ht,mem_filter.mpr ⟨mem_range.mpr (by omega),x,z,rfl,by omega,pu,px,pz,?_,?_,?_⟩⟩
  · have := edge hn _ h1; omega
  · have := edge hn _ h2; omega
  · have := edge hn _ h3; omega

lemma total : ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → 1024 ≤ n →
    32 ≤ Real.log n → 0 < m → (∃ j : ℕ, m = 2^j) →
      ((whole n m).card:ℝ) * Real.log n^2 ≤ K * n := by
  obtain ⟨C,hC,P,h⟩ := mainPool
  obtain ⟨B,hB,Q,hb⟩ := fees
  refine ⟨192*C*B,by positivity,max Q (2 * max P 1024),?_⟩
  intro n m hn h1 h2 hm he
  let L := Real.log n
  have hl : 32 ≤ L := h2
  have hp : 0 < L := by linarith
  have step (d : ℤ) (hd : d ∈ window n m) :
      ((pool (shiftN n d) m).card:ℝ) * Real.sqrt L ^ 5 ≤ 192*C*n*fee n d := by
    obtain ⟨hz,hlt⟩ := mem_filter.mp hd
    let r := shiftN n d
    have hr : n ≤ 2*r ∧ r ≤ 2*n := by unfold r shiftN;omega
    have hlr := size_log h1 hr.1
    have hpos : 16 ≤ Real.log r := by linarith
    have hrr : Real.sqrt L ≤ 2 * Real.sqrt (Real.log r) := by
      have ha := Real.sqrt_le_sqrt (show L ≤ (2 * Real.sqrt (Real.log r))^2 by
        rw [mul_pow,Real.sq_sqrt (show 0 ≤ Real.log r by linarith)];unfold L;linarith)
      rwa [Real.sqrt_sq (by positivity)] at ha
    have hr2 : (r:ℝ) ≤ 2 * (n:ℝ) := by exact_mod_cast hr.2
    have hj : P ≤ r ∧ 1024 ≤ r := by omega
    calc
      _ ≤ ((pool r m).card:ℝ) * (2 * Real.sqrt (Real.log r))^5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrr _) (by positivity)
      _ = 32 * (((pool r m).card:ℝ) * Real.sqrt (Real.log r)^5) := by ring
      _ ≤ 32 * (C * r * ((r:ℝ)/r.totient)) :=
        mul_le_mul_of_nonneg_left (h r m hj.1 hj.2 hpos hm he) (by positivity)
      _ ≤ 32 * (C * (2*n) * (3 * fee n d)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hr2 hC.le)
          (price hm hz) (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hp)
  rw [whole,card_sigma,Nat.cast_sum]
  change (∑ d ∈ window n m, ((pool (shiftN n d) m).card:ℝ)) * L^2 * Real.sqrt L ≤ _
  rw [mul_assoc,show L^2 * Real.sqrt L = Real.sqrt L^5 by
    rw [show 5 = 2*2+1 by rfl,pow_succ (Real.sqrt L),pow_mul,Real.sq_sqrt hp.le],sum_mul]
  refine (sum_le_sum step).trans ?_
  rw [← mul_sum]
  have hw : ∑ d ∈ window n m, fee n d ≤ B * Real.sqrt L :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ =>
      zero_le_one.trans (fee_ge _ _))).trans (hb n m (by omega) h1 hm he)
  exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 192*C*(n:ℝ))).trans_eq (by ring)

def box (A : Finset ℕ) (m i : ℕ) := A.filter fun x => x % (2*m) = i
def off (A B : Finset ℕ) := (A ×ˢ B).filter fun p => p.1 ≠ p.2

lemma many {A B : Finset ℕ} (ha : 2 ≤ A.card) :
    A.card * B.card ≤ 2 * (off A B).card := by
  let diag := (A ×ˢ B).filter fun p => ¬p.1 ≠ p.2
  have h : diag.card ≤ B.card := by
    apply card_le_card_of_injOn Prod.snd
    · exact fun p hp => (mem_product.mp (mem_filter.mp hp).1).2
    intro p hp q hq he
    have hp' := not_not.mp (mem_filter.mp hp).2
    have hq' := not_not.mp (mem_filter.mp hq).2
    exact Prod.ext (hp'.trans (he.trans hq'.symm)) he
  have g : (off A B).card + diag.card = A.card * B.card :=
    (card_filter_add_card_filter_not (s := A ×ˢ B) (fun p => p.1 ≠ p.2)).trans (card_product _ _)
  have := Nat.mul_le_mul_right B.card ha
  omega

def acts (m : ℕ) (A B : Finset ℕ) (i : ℕ) :=
  if 2 ≤ (box A m i).card then off (box A m i) (box B m i) else ∅

lemma stage (n m : ℕ) (hn : 1024 ≤ n) (hm : 0 < m) (hu : n ≤ lim n * (2*(2*m)))
    (A B : Finset ℕ) (p q : ℕ → ℕ)
    (hA : ∀ x ∈ A, n ≤ 4*x ∧ 2*x < n ∧ (p x).Prime)
    (hB : ∀ x ∈ B, n ≤ 4*x ∧ 2*x < n ∧ (q x).Prime)
    (dir : (p = id ∧ q = fun i => n-i) ∨ (q = id ∧ p = fun i => n-i)) :
    ∑ i ∈ range (2*m), (acts m A B i).card ≤ (whole n m).card := by
  let Z := (range (2*m)).sigma (fun i => acts m A B i)
  let enc : (Σ _ : ℕ, ℕ × ℕ) → (Σ _ : ℤ, ℕ) :=
    fun a => ⟨(n:ℤ)-q a.2.2-p a.2.1,q a.2.2⟩
  have membershipInfo {i x y : ℕ} (h : Sigma.mk i (x,y) ∈ Z) :
      x ∈ A ∧ y ∈ B ∧ x % (2*m) = i ∧ y % (2*m) = i ∧ x ≠ y ∧
      ∃ z ∈ A, z % (2*m) = i ∧ z ≠ x := by
    have ha := (mem_sigma.mp h).2
    unfold acts at ha
    split at ha
    next hh =>
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp ha).1
      obtain ⟨u,hu',v,hv,huv⟩ := one_lt_card.mp hh
      refine ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1,(mem_filter.mp hx).2,
        (mem_filter.mp hy).2,(mem_filter.mp ha).2,?_⟩
      by_cases he : u = x
      · exact ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2,by omega⟩
      exact ⟨u,(mem_filter.mp hu').1,(mem_filter.mp hu').2,he⟩
    simp at ha
  rw [← card_sigma]
  change Z.card ≤ _
  apply card_le_card_of_injOn enc
  · rintro ⟨i,x,y⟩ h
    obtain ⟨hx,hy,ex,ey,hne,z,hz,ez,hzx⟩ := membershipInfo h
    obtain ⟨h1,h2,h3⟩ := hA x hx
    obtain ⟨h4,h5,h6⟩ := hB y hy
    obtain ⟨h7,h8,h9⟩ := hA z hz
    have aux : ((n:ℤ)-q y-p x) ∈ steps n m := by
      rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp only [id_eq]
        rw [show (n:ℤ)-((n-y:ℕ):ℤ)-x = (y:ℤ)-x by omega]
        exact turn hn (by omega) hm hu (ex.trans ey.symm) hne (by omega)
      simp only [id_eq]
      rw [show (n:ℤ)-y-((n-x:ℕ):ℤ) = (x:ℤ)-y by omega]
      exact turn hn (by omega) hm hu (ey.trans ex.symm) hne.symm (by omega)
    have hzmod : p z % (2*m) = p x % (2*m) := by
      rcases dir with ⟨rfl,_⟩|⟨_,rfl⟩
      · exact ez.trans ex.symm
      apply Nat.modEq_iff_dvd.mpr
      rw [show ((n-x:ℕ):ℤ)-((n-z:ℕ):ℤ) = (z:ℤ)-x by omega]
      exact (Nat.modEq_iff_dvd.mp (ex.trans ez.symm))
    apply pack n m hn hm hu (q y) (p x) (p z) h6 h3 h9 _ _ _ _ _ _ aux hzmod
    all_goals rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> (try simp only [id_eq]) <;> omega
  · rintro ⟨i,x,y⟩ ha ⟨j,u,v⟩ hb h
    obtain ⟨hx,hy,ex,ey,_⟩ := membershipInfo ha
    obtain ⟨hu',hv,eu,ev,_⟩ := membershipInfo hb
    have bx := (hA x hx).2.1
    have by' := (hB y hy).2.1
    have bu := (hA u hu').2.1
    have bv := (hB v hv).2.1
    have he1 : (n:ℤ)-q y-p x = (n:ℤ)-q v-p u := congrArg Sigma.fst h
    have he2 : q y = q v := congrArg (fun a : (Σ _ : ℤ, ℕ) => a.2) h
    have ee : x = u ∧ y = v := by
      rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [id_eq] at * <;> omega
    obtain ⟨rfl,rfl⟩ := ee
    rw [← ex,← eu]

lemma not_one {n : ℕ} (hn : 1024 ≤ n) (hl : 1 ≤ Real.log n) : ¬ n ≤ lim n * (2 * 1) := by
  intro h
  have h1 : 1024 ≤ (n:ℝ) := by exact_mod_cast hn
  have h2 : 0 < (n:ℝ) := by linarith
  have ht : (lim n:ℝ) < 8*Real.sqrt (Real.log n)+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hs := Real.sq_sqrt (show 0 ≤ Real.log n by linarith)
  have hx := Real.log_le_sub_one_of_pos h2
  have hb : (n:ℝ) ≤ (lim n:ℝ) * (2*1) := by exact_mod_cast h
  nlinarith [sq_nonneg (Real.sqrt (Real.log n)-32)]

lemma per (A B : Finset ℕ) (m i : ℕ) :
    (if 3 ≤ (box A m i).card + (box B m i).card then
       (box A m i).card * (box B m i).card else 0) ≤
        2*(acts m A B i).card + 2*(acts m B A i).card := by
  by_cases hh : 3 ≤ (box A m i).card + (box B m i).card
  · rw [if_pos hh]
    by_cases h : 2 ≤ (box A m i).card
    · apply Nat.le_add_right_of_le
      unfold acts
      rw [if_pos h]
      exact many h
    have hb : 2 ≤ (box B m i).card := by omega
    apply Nat.le_add_left_of_le
    unfold acts
    rw [if_pos hb,Nat.mul_comm (box A m i).card]
    exact many hb
  rw [if_neg hh]
  exact Nat.zero_le _
end GridPair
end

open GridPair
set_option maxHeartbeats 1700000 in
theorem Conjectures.TriangleLogSaving.Gd07 : (open scoped Classical in
∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let L := Real.log n
let pow := fun z : ℝ => (Finset.range (n+1)).sup fun j : ℕ =>
  if (2 : ℝ)^j ≤ z then (2 : ℕ)^j else 0
let m := pow ((n : ℝ) / (8 * Real.sqrt L))
let cnt := fun (S : Finset ℕ) (i : ℕ) => (S.filter fun x => x % m = i).card
let U := ∑ i ∈ Finset.range m,
  if 3 ≤ cnt A i + cnt B i then cnt A i * cnt B i else 0
(U : ℝ) ≤ C * n / L^2) := by
  classical
  obtain ⟨K,hK,N,h⟩ := total
  refine ⟨4*K,by positivity,?_⟩
  have lg : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply Filter.eventually_atTop.mp
  filter_upwards [Filter.eventually_ge_atTop N,lg.eventually_ge_atTop 32] with n hn hL
  intro h1 _ I A B L pw m cnt U
  have hl : 32 ≤ Real.log n := hL
  have hA (x) (hx : x ∈ A) : n ≤ 4*x ∧ 2*x < n ∧ Nat.Prime x := by
    have g := (mem_filter.mp (mem_filter.mp hx).1).2
    exact ⟨g.1,g.2,(mem_filter.mp hx).2⟩
  have hB (x) (hx : x ∈ B) : n ≤ 4*x ∧ 2*x < n ∧ Nat.Prime (n-x) := by
    have g := (mem_filter.mp (mem_filter.mp hx).1).2
    exact ⟨g.1,g.2,(mem_filter.mp hx).2⟩
  have hh : 0 < m ∧ (∃ j : ℕ, m = 2^j) ∧ n ≤ lim n * (2*m) :=
    SiftU3.mLevel n h1 (by linarith)
  obtain ⟨hm,⟨j,he⟩,hu⟩ := hh
  obtain ⟨r,hp,hr,em⟩ : ∃ r : ℕ, 0 < r ∧ (∃ j : ℕ, r = 2^j) ∧ m = 2*r := by
    cases j with
    | zero =>
      rw [he,pow_zero] at hu
      exact (GridPair.not_one h1 (by linarith) hu).elim
    | succ j => exact ⟨2^j,by positivity,⟨_,rfl⟩,by rw [he,pow_succ']⟩
  rw [em] at hu
  have aa := stage n r h1 hp hu A B id (fun x => n-x) hA hB (.inl ⟨rfl,rfl⟩)
  have bb := stage n r h1 hp hu B A (fun x => n-x) id hB hA (.inr ⟨rfl,rfl⟩)
  have ub : U ≤ 4 * (whole n r).card := by
    have t := sum_le_sum (s := range (2*r)) (fun i _ => per A B r i)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at t
    unfold U cnt
    rw [em]
    exact t.trans (by omega)
  have ur : (U:ℝ) ≤ 4 * ((whole n r).card:ℝ) := by exact_mod_cast ub
  have hh' : 0 < L := by unfold L;linarith
  apply (le_div_iff₀ (by positivity : 0 < L^2)).mpr
  refine (mul_le_mul_of_nonneg_right ur (sq_nonneg L)).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h n r hn h1 hl hp hr) (by norm_num)
