import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup051

-- Damping
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound Mark

lemma hits_disjoint (hp : primes P) (he : n.Coprime m) :
    Disjoint (hits P n) (hits P m) := by
  refine disjoint_left.mpr fun p h1 h2 => ?_
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p,hp p (mem_filter.mp h1).1,(mem_filter.mp h1).2,(mem_filter.mp h2).2⟩) he

lemma hits_join (hp : primes P) (n m : ℕ) :
    hits P (n*m) = hits P n ∪ hits P m := by
  ext p
  simp only [hits,mem_union,mem_filter]
  by_cases he : p ∈ P
  · simp [he,(hp _ he).dvd_mul]
  simp [he]

lemma hits_sum (hp : primes P) (he : n.Coprime m) :
    (hits P (n*m)).card = (hits P n).card + (hits P m).card := by
  rw [hits_join hp,card_union_of_disjoint (hits_disjoint hp he)]

lemma hits_p (hp : primes P) (ht : p.Prime) :
    hits P p = if p ∈ P then {p} else ∅ := by
  ext q
  simp only [hits,mem_filter]
  split
  next h =>
    rw [mem_singleton]
    exact ⟨fun ⟨he,hd⟩ => (Nat.prime_dvd_prime_iff_eq (hp _ he) ht).mp hd,
      by rintro rfl;exact ⟨h,dvd_refl _⟩⟩
  next h =>
    simp only [notMem_empty,iff_false]
    exact fun ⟨he,hd⟩ => h ((Nat.prime_dvd_prime_iff_eq (hp _ he) ht).mp hd ▸ he)

lemma hits_nest (hp : primes P) (hq : primes Q) (hs : P ⊆ Q) (hn : 0 < n) :
    hits P (part Q n) = hits P n := by
  rw [hits_part hp (part_pos hq n),part_nest hp hq hs,← hits_part hp hn]

def damp (W : ℕ → ℝ) (P : Finset ℕ) (n : ℕ) := W n * (1/16:ℝ)^(hits P n).card

lemma damp_mul (hw : PosMul W) (hp : primes P) : PosMul (damp W P) := by
  refine ⟨fun n => mul_nonneg (hw.nn _) (by positivity),?_,?_⟩
  · have he : hits P 1 = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun p h =>
        (hp p (mem_filter.mp h).1).not_dvd_one (mem_filter.mp h).2
    simp [damp,he,hw.one]
  · intro n m hn hm he
    rw [damp,damp,damp,hw.mul _ _ hn hm he,hits_sum hp he,pow_add,mul_mul_mul_comm]

lemma damp_le (hw : PosMul W) (P : Finset ℕ) (n : ℕ) : damp W P n ≤ W n :=
  mul_le_of_le_one_right (hw.nn n) (pow_le_one₀ (by norm_num) (by norm_num))

lemma damp_pop (hp : primes P) (hq : primes Q) (hs : P ⊆ Q) (W : ℕ → ℝ) :
    pop Q (damp W P) = pop Q W - (15/16) * pop P W := by
  rw [show pop P W = ∑ p ∈ Q with p ∈ P, W p / p from by
    rw [filter_mem_eq_inter,inter_eq_right.mpr hs];rfl,pop,pop,sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p he => ?_
  rw [damp,hits_p hp (hq _ he)]
  split <;> simp only [card_singleton,pow_one,card_empty,pow_zero] <;> ring

lemma damp_cover (hw : PosMul W) (hn : (hits P n).card ≤ 2) :
    W n ≤ 256 * damp W P n := by
  have he := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num) hn
  unfold damp
  nlinarith [mul_le_mul_of_nonneg_left he (hw.nn n)]
end Twin

end DM
end

-- Price
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound

structure Price (J : ℕ) (Z : ℝ) (W : ℕ → ℝ) : Prop extends PosMul W where
  size : 96 ≤ J
  base : 1 ≤ Z
  cost : ∀ N, localProd N W (small J) ≤ Z
  geom : ∀ p : ℕ, p.Prime → J < p → Sift.geom W 4 p

lemma Tame.price (h : Tame J κ Z W) : Price J Z W := by
  refine ⟨h.toPosMul,h.size,h.base,fun N => ?_,fun p hp he => square_geom (h.out p he hp)⟩
  simpa only [sub_zero,cash_one h.toPosMul] using h.limit 0 (by linarith [h.pos]) N

lemma prod_mono (hw : PosMul W) (_hp : primes P)
    (he : ∀ p ∈ P, ∀ k : ℕ, W (p^k) ≤ V (p^k)) (N : ℕ) :
    localProd N W P ≤ localProd N V P := by
  refine prod_le_prod₀ (fun p _ => zero_le_one.trans (total_lb hw N p))
    (fun p h => sum_le_sum (fun k _ => ?_))
  exact div_le_div_of_nonneg_right (he p h k) (by positivity)

lemma Price.front (h : Price J Z W) (hr : J ≤ r) : Price J Z (Twin.front W r) := by
  refine ⟨front_mul h.toPosMul r,h.size,h.base,fun N => ?_,fun p hp he k => ?_⟩
  · refine (prod_mono (front_mul h.toPosMul r) (small_primes _) (fun p hb k => ?_) N).trans
      (h.cost N)
    rw [front_pp h.toPosMul (small_primes _ _ hb),ite_eq_left ((mem_small.mp hb).2.trans hr)]
  · rw [front_pp h.toPosMul hp]
    split
    · exact h.geom p hp he k
    · exact one_le_pow₀ (by norm_num)

lemma Price.damp (h : Price J Z W) (hp : primes P) : Price J Z (Twin.damp W P) := by
  refine ⟨damp_mul h.toPosMul hp,h.size,h.base,fun N => ?_,fun p ht he k =>
    (damp_le h.toPosMul P _).trans (h.geom p ht he k)⟩
  exact (prod_mono (damp_mul h.toPosMul hp) (small_primes _)
    (fun _ _ _ => damp_le h.toPosMul P _) N).trans (h.cost N)

lemma Price.bound (h : Price J Z W) (hp : primes P) (hs : small J ⊆ P) (hn : 0 < n)
    (hx : squares (P \ small J) ≤ x) :
    pop (sm n P) W ≤ Z * Real.exp (pop P W + 288*x) := by
  have hw := h.toPosMul
  have hg : Mark.Field J J (onRough W J) := by
    refine ⟨onRough_mul hw _,onRough_supp _ _,h.size,le_rfl,?_⟩
    intro p ht he k
    rw [onRough_pow _ ht he]
    exact h.geom _ ht he k
  have hq : primes (P \ small J) := fun p he => hp p (mem_sdiff.mp he).1
  have he : localProd n W (P \ small J) = localProd n (onRough W J) (P \ small J) :=
    prod_congr rfl fun p ht => (total_strip (small_primes J) (hq p ht) (mem_sdiff.mp ht).2).symm
  refine (sm_pop hw hp n).trans ?_
  rw [show localProd n W P = localProd n W (P \ small J) * localProd n W (small J) from
    (prod_sdiff hs).symm,mul_comm,he]
  refine mul_le_mul (h.cost _) ((hg.gentle.prod hg.toPosMul hq hn).trans
    (Real.exp_le_exp.mpr (add_le_add ?_ (by gcongr))))
    (zero_le_one.trans (local_lb hg.toPosMul _ _)) (zero_le_one.trans h.base)
  refine (sum_le_sum (g:=fun p => W p / p) (fun p _ =>
    div_le_div_of_nonneg_right (strip_le hw (small J) p) (Nat.cast_nonneg p))).trans ?_
  exact pop_mono hw sdiff_subset
end Twin

end DM
end

-- MarketPrice
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound

lemma Profile.premium (h : Profile W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, pop (small r) W ≤ invs (small r) + C := by
  obtain ⟨A,ha,h1⟩ := h.mass
  obtain ⟨B,hb,h2⟩ := ordinary_mass
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h1.and h2)
  have hp := pop_nn h.toPosMul (small N)
  refine ⟨A+B+pop (small N) W,by positivity,fun r => ?_⟩
  rcases le_total r N with he|he
  · have hu : 0 ≤ invs (small r) := pop_nn Sift.unit _
    linarith [pop_mono h.toPosMul (small_sub he)]
  obtain ⟨hh,hg⟩ := hN r he
  change |invs (small r) - _| ≤ B at hg
  linarith [(abs_le.mp hh).2,(abs_le.mp hg).1]

lemma front_market (hw : PosMul W) (hr : r ≤ t) :
    pop (small t) (front W r) = invs (small t) - invs (small r) + pop (small r) W := by
  have hs := small_sub hr
  have hu : pop (small r) (front W r) = pop (small r) W := by
    refine sum_congr rfl fun p h => ?_
    obtain ⟨hp,he⟩ := mem_small.mp h
    rw [front_p hw hp,ite_eq_left he]
  have hv : pop (small t \ small r) (front W r) = invs (small t \ small r) := by
    refine sum_congr rfl fun p h => ?_
    obtain ⟨hp,he⟩ := mem_sdiff.mp h
    have ht := small_primes _ _ hp
    rw [front_p hw ht,ite_eq_right (fun h => he (mem_small.mpr ⟨ht,h⟩))]
  rw [show pop (small t) (front W r) =
    pop (small t \ small r) (front W r) + pop (small r) (front W r) from (sum_sdiff hs).symm,
    hu,hv,show invs (small t \ small r) = _ from sum_sdiff_eq_sub (f:=fun p : ℕ => 1/(p:ℝ)) hs]
  rfl

lemma price_bound (hy : 0 < y) (hu : 0 < u) (hd : 0 < δ) (J : ℕ) (Z T a : ℝ) (hz : 1 ≤ Z) :
    ∀ᶠ H : ℕ in atTop, ∀ W, Price J Z W → pop (zone y H) W ≤ a*ll H + T →
      pop (boxes y u H) W ≤ Scale.pw (a+δ) H := by
  obtain ⟨C,_,hc⟩ := square_const
  have ht : line a (fun H => a*ll H + T + 288*C) := by
    simpa using ((line_id.mul a).add (line.const T)).add (line.const (288*C))
  have he := ht.exp.left (zero_le_one.trans hz)
  filter_upwards [he.le (show a < a+δ by linarith),contains J hy,
    (bottom_big hu).eventually_gt_atTop 0] with H hh hs hn W hw hp
  refine (hw.bound (zone_p y H) hs hn (hc _)).trans (le_trans ?_ hh)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add_left hp _)) (zero_le_one.trans hz)

lemma Tame.full_price (h : Tame J κ Z W) (hy : 0 < y) (hu : 0 < u) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, pop (boxes y u H) W ≤ Scale.pw (y+δ) H := by
  obtain ⟨C,_,hc⟩ := small_at h.mass hy
  filter_upwards [hc,price_bound hy hu hd J Z C y h.base] with H hh he
  exact he _ h.price (by unfold zone;linarith [(abs_le.mp hh).2])

lemma Tame.front_price (h : Tame J κ Z W) (hy : 0 < y) (hu : 0 < u) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ r, J ≤ r → r ≤ Scale.bottom y H →
      pop (boxes y u H) (front W r) ≤ Scale.pw (y+δ) H := by
  obtain ⟨C,_,hc⟩ := invs_at hy
  obtain ⟨D,_,he⟩ := h.toProfile.premium
  filter_upwards [hc,price_bound hy hu hd J Z (C+D) y h.base] with H hh hf r hr ht
  refine hf _ (h.price.front hr) ?_
  rw [zone,front_market h.toPosMul ht]
  linarith [(abs_le.mp hh).2,he r]
end Twin

end DM
end

-- WeakPools
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound

def grain : ℝ := 1/100000

lemma grain_pos : 0 < grain := by norm_num [grain]

lemma Tame.damp_price (h : Tame J κ Z W) (hy : 0 < y) (hu : 0 < u) (x : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ P, P ⊆ zone y H → x*ll H ≤ pop P W →
      pop (boxes y u H) (damp W P) ≤ Scale.pw (y-15/16*x+grain) H := by
  obtain ⟨C,_,hc⟩ := small_at h.mass hy
  filter_upwards [hc,price_bound hy hu grain_pos J Z C (y-15/16*x) h.base]
    with H hh he P hp ht
  have h1 : primes P := fun p h => zone_p _ _ _ (hp h)
  refine he _ (h.price.damp h1) ?_
  rw [damp_pop h1 (zone_p _ _) hp]
  unfold zone
  linarith [(abs_le.mp hh).2]

lemma line_floor (h : line x W) (he : y < x) :
    ∀ᶠ H : ℕ in atTop, y * ll H ≤ W H := by
  filter_upwards [h.lower he] with H hh
  exact Real.exp_le_exp.mp hh

lemma line_ceiling (h : line x W) (he : x < y) :
    ∀ᶠ H : ℕ in atTop, W H ≤ y * ll H := by
  filter_upwards [h.exp.le he] with H hh
  exact Real.exp_le_exp.mp hh

lemma belt_in (hH : 0 ≤ ll H) (hv : v ≤ y) (x : ℝ) : belt x v H ⊆ zone y H :=
  (belt_zone x v H).trans (small_sub (bot_mono hH hv))

lemma Tame.mark_price (h : Tame J κ Z W) (hy : highMark < y) (hu : 0 < u) :
    ∀ᶠ H : ℕ in atTop, pop (boxes y u H) (damp W (marks H)) ≤ Scale.pw (y-6/1000) H := by
  have h1 := belt_at h.mass (by norm_num [lowMark] : 0 < lowMark)
    (by norm_num [highMark,lowMark] : lowMark ≤ highMark)
  have he := line_floor h1 (by norm_num [lowMark,highMark] : (67:ℝ)/10000 < highMark-lowMark)
  have hy0 := lt_trans (by norm_num [highMark] : 0 < highMark) hy
  filter_upwards [grow_ll.nn,he,h.damp_price hy0 hu (67/10000)] with H hh ht hd
  exact (hd _ (belt_in hh hy.le _) ht).trans (pw_mono hh (by unfold grain;linarith))

def witness := belt (3/4) (7/8)

lemma Tame.witness_price (h : Tame J κ Z W) (hy : highMark < y) (hu : 0 < u) :
    ∀ᶠ H : ℕ in atTop, pop (boxes y u H) (damp W (witness H)) ≤ Scale.pw (y-9/100) H := by
  have h1 := belt_at h.mass (by norm_num : (0:ℝ) < 3/4) (by norm_num : (3:ℝ)/4 ≤ 7/8)
  have he := line_floor h1 (by norm_num : (1:ℝ)/10 < 7/8-3/4)
  have hy0 := lt_trans (by norm_num [highMark] : 0 < highMark) hy
  have hy1 := le_trans (by norm_num [highMark] : 7/8 ≤ highMark) hy.le
  filter_upwards [grow_ll.nn,he,h.damp_price hy0 hu (1/10)] with H hh ht hd
  exact (hd _ (belt_in hh hy1 _) ht).trans (pw_mono hh (by unfold grain;linarith))
end Twin

end DM
end

-- OptionCost
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound ChowlaPoolTypeI ASingle ASingle.Atypical

def window := belt (1/16) (7/16)

lemma rem_window (hH : 16 ≤ H) (hh : 0 < Real.log H) (S : Finset ℕ) :
    remaining eta H S ⊆ window H := by
  intro p hp
  obtain ⟨j,hj,hjp⟩ := mem_biUnion.mp hp
  obtain ⟨hpr,_,h1,h2⟩ := poolH_mem_bounds (by norm_num [eta] : 0 < eta)
    (by norm_num [eta]) hH (mem_range.mp (mem_sdiff.mp hj).1) hjp
  rw [window,mem_belt]
  unfold Scale.bottom Scale.top
  rw [pw_eq hh,pw_eq hh]
  norm_num [eta] at h1 h2
  exact ⟨⟨(Nat.floor_lt (Real.exp_pos _).le).mpr (by convert h1 using 1),
    Nat.le_floor (by convert h2 using 1)⟩,hpr⟩

lemma pool_est (i : ℕ) :
    ∀ᶠ H : ℕ in atTop, ((options eta H i).card:ℝ) ≤ Scale.pw (1/16) H ∧
      ∀ S ∈ options eta H i, remaining eta H S ⊆ window H ∧
        (5/16)*ll H ≤ invs (remaining eta H S) := by
  have he : 0 < eta := by norm_num [eta]
  have he' : eta < 1 := by norm_num [eta]
  have h := pool_bounds (B:=1) he he' i
    (ASingle.mertens_sharp (η:=eta/16) he he' (by positivity))
  filter_upwards [h,eventually_ge_atTop 16] with H hh hH
  obtain ⟨hl,ho,hg⟩ := hh
  have hu := zero_lt_one.trans_le hl
  constructor
  · rw [pw_eq hu,show (1:ℝ)/16 = eta/8 by norm_num [eta]]
    linarith [Nat.cast_nonneg (α:=ℝ) (options eta H i).card]
  · intro S hs
    obtain ⟨_,_,hh,_⟩ := hg 1 le_rfl (by simpa using hl) S hs
    refine ⟨rem_window hH hu S,?_⟩
    rw [show (5:ℝ)/16 = 1/2-3*eta/8 by norm_num [eta]]
    exact hh

lemma Price.leftover (h : Price J Z W) (hs : S ⊆ window H) (hj : J ≤ Scale.bottom (1/16) H) :
    pop (window H) W - 4 * (invs (window H) - invs S) ≤ pop S W := by
  have he : pop (window H \ S) W ≤ 4 * invs (window H \ S) := by
    rw [invs,mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨⟨hu,_⟩,ht⟩ := mem_belt.mp (mem_sdiff.mp hp).1
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by simpa using h.geom p ht (hj.trans_lt hu) 1)
      (Nat.cast_nonneg p)
  unfold pop invs at *
  rw [sum_sdiff_eq_sub hs,sum_sdiff_eq_sub hs] at he
  linarith

lemma Tame.pool_price (h : Tame J κ Z W) :
    ∀ᶠ H : ℕ in atTop, ∀ P ⊆ window H, (5/16)*ll H ≤ invs P → (1/10)*ll H ≤ pop P W := by
  have h1 := belt_at h.mass (by norm_num : (0:ℝ)<1/16) (by norm_num : (1:ℝ)/16 ≤ 7/16)
  have h2 := belt_invs (by norm_num : (0:ℝ)<1/16) (by norm_num : (1:ℝ)/16 ≤ 7/16)
  filter_upwards [line_floor h1 (by norm_num : (374:ℝ)/1000 < 7/16-1/16),
    line_ceiling h2 (by norm_num : (7:ℝ)/16-1/16 < 376/1000),
    (bottom_big (by norm_num : (0:ℝ)<1/16)).eventually_ge_atTop J,grow_ll.nn]
    with H hh he hj hl P hp ht
  refine le_trans ?_ (h.price.leftover hp hj)
  unfold window
  linarith
end Twin

end DM
end

-- Masked
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound ChowlaPoolTypeI ASingle ASingle.Atypical

def mask (W : ℕ → ℝ) (H i n : ℕ) :=
  ∑ S ∈ options eta H i, damp W (remaining eta H S) n

lemma damp_nn (hw : PosMul W) (P : Finset ℕ) (n : ℕ) : 0 ≤ damp W P n :=
  mul_nonneg (hw.nn n) (by positivity)

lemma mask_nn (hw : PosMul W) (H i n : ℕ) : 0 ≤ mask W H i n :=
  sum_nonneg fun _ _ => damp_nn hw _ _

lemma damp_free (W : ℕ → ℝ) (he : clearOf P n) : damp W P n = W n := by
  have hz : Mark.hits P n = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun p h => he p (mem_filter.mp h).1 (mem_filter.mp h).2
  simp [damp,hz]

lemma misses {i : ℕ} (h : ¬Typical eta H i n) :
    ∃ S ∈ options eta H i, clearOf (remaining eta H S) n := by
  let R := (range (poolB eta H)).filter fun j => hitH eta H j n
  refine ⟨R,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),lt_of_not_ge h⟩,?_⟩
  intro p hp hd
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  exact hj' (mem_filter.mpr ⟨hj,(hitH_iff_exists_poolH eta H j n).mpr ⟨p,hp,hd⟩⟩)

lemma mask_le {i : ℕ} (hw : PosMul W) (hd : m ∣ n) (ht : ¬Typical eta H i n) :
    W m ≤ mask W H i m := by
  obtain ⟨S,hs,he⟩ := misses ht
  have hu : clearOf (remaining eta H S) m := fun p h hp => he p h (dvd_trans hp hd)
  exact (damp_free W hu).ge.trans (single_le_sum
    (f:=fun S => damp W (remaining eta H S) m) (fun _ _ => damp_nn hw _ _) hs)

lemma Tame.mask_price (h : Tame J κ Z W) (hy : highMark < y) (hu : 0 < u) (i : ℕ) :
    ∀ᶠ H : ℕ in atTop, pop (boxes y u H) (mask W H i) ≤ Scale.pw (y-3/100) H := by
  have hy0 := lt_trans (by norm_num [highMark] : 0 < highMark) hy
  have hy1 := le_trans (by norm_num [highMark] : 7/16 ≤ highMark) hy.le
  filter_upwards [h.pool_price,pool_est i,h.damp_price hy0 hu (1/10),grow_ll.nn]
    with H ha hb hc hh
  have he : ∀ S ∈ options eta H i,
      pop (boxes y u H) (damp W (remaining eta H S)) ≤ Scale.pw (y-15/16*(1/10)+grain) H := by
    intro S hs
    obtain ⟨h1,h2⟩ := hb.2 S hs
    exact hc _ (h1.trans (belt_in hh hy1 _)) (ha _ h1 h2)
  simp only [pop,mask,sum_div]
  rw [sum_comm]
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hb.1 (pw_pos _ _).le).trans (by
    rw [← pw_add];exact pw_mono hh (by unfold grain;linarith))
end Twin

end DM
end

-- Controlled
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

def threshold (x : ℝ) := -(16*x+7)

structure Normal (y u : ℝ) (H n : ℕ) : Prop where
  short : Twin.short y u H n
  count : (n.primeFactors.card:ℝ) ≤ Scale.pw grain H
  clean : Sift.clean (Scale.bottom (1/4) H) n
  rest : tau (Twin.rest y H n) ≤ Scale.pw grain H

structure SoundPair (J : ℕ) (l : ℤ) (x y u : ℝ) (H n : ℕ) : Prop where
  size : burden J l n ≤ Scale.pw x H
  start : H * Scale.pw (threshold x) H ≤ n
  root : short zeroCut (65/100) H n
  left : Normal y u H n
  right : Normal y u H (move l n)

structure Control (J : ℕ) (κ : ℝ) (l : ℤ) (x y u : ℝ) : Prop where
  big : 200 ≤ x
  gap : highMark < y
  wider : y < u
  thin : u < 1
  tail : ∀ᶠ H in atTop, ∀ S, scope H l S →
    (∀ n ∈ S, ¬SoundPair J l x y u H n) → light J κ l H S

lemma choose_control (hl : l ≠ 0) (hk : 0 < κ) (hk' : κ ≤ 1) (J : ℕ) :
    ∃ x y u, Control J κ l x y u := by
  obtain ⟨x,hx,hb⟩ := choose_budget hl hk hk' J
  let z := threshold x
  obtain ⟨y,hy,hy',hr⟩ := scarce_rest grain_pos z
  obtain ⟨u,hu,hu'⟩ := exists_between hy'
  have he := lt_trans (by norm_num [highMark] : 0 < highMark) hy
  have h1 := (scarce_start z).left l
  have h2 := (scarce_part (by norm_num [zeroCut] : 0 < zeroCut)
    (by norm_num [zeroCut] : zeroCut < 65/100) z).left l
  have h3 := (scarce_part he hu z).both l
  have h4 := (scarce_omega grain_pos z).both l
  have h5 := (scarce_square (by norm_num : (0:ℝ)<1/4) z).both l
  have h6 := hr.both l
  have h7 := h1.union (h2.union (h3.union (h4.union (h5.union h6))))
  refine ⟨x,y,u,hx,hy,hu,hu',?_⟩
  filter_upwards [hb,h7 _ (by unfold z threshold;linarith : z < -(16*x+6))] with H hh hf S hs ht
  apply hh S hs
  apply hf _ (hs.sub (filter_subset _ _))
  intro n hn
  obtain ⟨hn,ha⟩ := mem_filter.mp hn
  by_contra! hd
  exact ht _ hn ⟨ha,hd.1,hd.2.1,
    ⟨hd.2.2.1.1,hd.2.2.2.1.1,hd.2.2.2.2.1.1,hd.2.2.2.2.2.1⟩,
    ⟨hd.2.2.1.2,hd.2.2.2.1.2,hd.2.2.2.2.1.2,hd.2.2.2.2.2.2⟩⟩

lemma Control.ypos (h : Control J κ l x y u) : 0 < y :=
  lt_trans (by norm_num [highMark] : 0 < highMark) h.gap

lemma Control.upos (h : Control J κ l x y u) : 0 < u :=
  h.ypos.trans h.wider

lemma Normal.full (h : Normal y u H n) (hw : Tame J κ Z W)
    (hj : J ≤ Scale.bottom y H) (hn : 0 < n) :
    W n ≤ Scale.pw (2*grain) H * W (part (zone y H) n) := by
  have he := part_dvd (zone_p y H) n
  have hh : clearOf (small J) (Twin.rest y H n) :=
    fun p hp => part_clear (zone_p y H) hn p (small_sub hj hp)
  rw [Mark.split_weight (zone_p y H) hw.toPosMul hn,mul_comm]
  refine mul_le_mul_of_nonneg_right ((hw.rough (Mark.pos_div hn he) hh).trans
    ((pow_le_pow_left₀ (tau_nn _) h.rest 2).trans_eq ?_)) (hw.nn _)
  rw [pw_pow,Nat.cast_ofNat,mul_comm]
end Twin

end DM
end
