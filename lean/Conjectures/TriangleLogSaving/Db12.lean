import Mathlib
import Conjectures.TriangleLogSaving.Dc05
import Conjectures.TriangleLogSaving.Db11
/- SPDX-License-Identifier: Apache-2.0
DB12. A layered network for almost all endpoints in the short window.

For each thin outer slice we route through the corresponding inner interval.
The two ends take alternating half-slices; the intermediate bands can be
shared. For any cut, sum the weighted potential drops. At each interior
layer the total charge is at most one copy of that cut, by the width bound.
At the two ends this follows from disjointness. The resulting integral flow
has distinct products, since the only overlapping internal levels are 1
and 2K. The alternating exchange gives the required divisor identities.

Uses Wdg geometry, price and prime estimates from Dc05 (allezgavin),
the verified estimates of Db11 (zzgtzsgm), including its copy of the
Lad infrastructure of Da09 (allezgavin), and Dc04. The cell estimates
adapt the method of Da09/Bill and Da09/Pay to unequal interval widths.
-/

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Zt
open Wdg

structure Band where
  lo : ℝ
  hi : ℝ
def Band.len (A : Band) := A.hi - A.lo
def Band.pts (A : Band) (Y : ℕ) := Wdg.box Y A.lo A.hi
def rect (Y N : ℕ) (A B : Band) := Wdg.pair Y N A.lo B.lo A.hi B.hi
def toll (Y N : ℕ) (A B : Band) (S T : Set ℕ) :=
  ((rect Y N A B).filter fun e => e.1 ∈ S ∧ e.2 ∉ T).card
def bill (E : Finset (ℕ × ℕ)) (S T : Set ℕ) :=
  (E.filter fun e => e.1 ∈ S ∧ e.2 ∉ T).card
def whole (Y N m : ℕ) (P : ℕ → ℕ → Band) (j : ℕ) :=
  (range m).biUnion fun i => rect Y N (P i j) (P i (j+1))

def mesh (δ : ℝ) (m : ℕ) := δ / ((m:ℝ)+2)
def outer (d δ : ℝ) (m i c : ℕ) : Band :=
  ⟨d*(1+(2*(i:ℝ)+2+c)*mesh δ m/2), d*(1+(2*(i:ℝ)+3+c)*mesh δ m/2)⟩
def inner (V δ : ℝ) (m i : ℕ) : Band :=
  ⟨V*exp (-δ), V*exp (-(((i:ℝ)+2)*mesh δ m))⟩
def area (V d δ : ℝ) (m i : ℕ) := (inner V δ m i).len * (outer d δ m i 0).len

structure Valid (Y N : ℕ) (A B : Band) : Prop where
  a : 100 ≤ A.lo
  b : 100 ≤ B.lo
  ay : (Y:ℝ) ≤ A.lo^4
  byy : (Y:ℝ) ≤ B.lo^4
  al : A.lo < A.hi
  bl : B.lo < B.hi
  au : A.hi ≤ 2*A.lo
  bu : B.hi ≤ 2*B.lo
  ayu : A.hi ≤ Y
  byu : B.hi ≤ Y
  ll : (N:ℝ)/4 ≤ A.lo * B.lo
  uu : A.hi * B.hi ≤ (N:ℝ)/2

structure Plan (Y N K D m : ℕ) (V d δ : ℝ) (P : ℕ → ℕ → Band) : Prop where
  first : ∀ i < m, P i 0 = outer d δ m i 0 ∧ P i 1 = inner V δ m i
  last : ∀ i < m, P i (2*K+1) = outer d δ m i 1 ∧ P i (2*K) = inner V δ m i
  valid : ∀ i < m, ∀ j ≤ 2*K, Valid Y N (P i j) (P i (j+1))
  enough : ∀ i < m, ∀ j, 1 ≤ j → j < 2*K →
    3*(m:ℝ) * area V d δ m i ≤ 2*(P i j).len*(P i (j+1)).len
  bounds : ∀ i < m, ∀ j ≤ 2*K+1, ∀ p ∈ (P i j).pts Y,
    V * exp (-δ) ≤ p ∧ (D < p ↔ j = 0 ∨ j = 2*K+1)
  apart : ∀ i < m, ∀ k < m, ∀ j ≤ 2*K+1, ∀ l ≤ 2*K+1, ∀ p ∈ (P i j).pts Y,
    p ∈ (P k l).pts Y → (j = l ∨ (j = 1 ∧ l = 2*K) ∨ (j = 2*K ∧ l = 1)) ∧
      (j = 0 ∨ j = 2*K+1 → i = k)



/- The two oriented sums adapt the rectangular cut argument from Da09/Bill
and Da09/Pay to the separate lengths of the two bands, using Dc05.Nice. -/
def density (Y : ℕ) (A : Band) (S : Set ℕ) :=
  (∑ p ∈ (A.pts Y).filter (· ∈ S), log p) / A.len

private def cellFlux (Y N : ℕ) (A B : Band) (S : Set ℕ) :=
  ∑ e ∈ (rect Y N A B).filter (fun e => e.1 ∈ S), Wdg.val N e

private lemma cellFluxRows (Y N : ℕ) (A B : Band) (S : Set ℕ) :
    cellFlux Y N A B S =
      ∑ p ∈ (A.pts Y).filter (· ∈ S), log p * Wdg.amount Y N p B.lo B.hi := by
  rw [cellFlux,rect,Wdg.pair,filter_filter,sum_filter,sum_product,sum_filter,Band.pts]
  refine sum_congr rfl fun p _ => ?_
  simp only [Wdg.amount,sum_filter,mul_sum]
  by_cases hp : p ∈ S
  · simp only [hp,and_true,↓reduceIte,Wdg.val,mul_ite,mul_zero]
  · simp [hp]

private lemma cellFluxApprox {Y N D : ℕ} {X V d δ : ℝ}
    (g : Wdg.Geo Y N D X V d δ) (hn : Wdg.Nice Y N)
    {A B : Band} (h : Valid Y N A B) (S : Set ℕ) :
    |cellFlux Y N A B S - Wdg.sg N * (A.len * B.len) * density Y A S| ≤
      log Y * (Y / (log Y)^12) := by
  have hA : 0 < A.lo := by linarith only [h.a]
  have hB : 0 < B.lo := by linarith only [h.b]
  have hl : 0 ≤ log Y := by linarith only [g.large]
  have h1 : (Y:ℝ)/8 ≤ A.lo * B.lo := by
    have hp : (Y:ℝ) ≤ N := by exact_mod_cast g.nz
    linarith only [h.ll,hp,Nat.cast_nonneg (α := ℝ) Y]
  have h2 : A.hi * B.hi ≤ 2*(Y:ℝ)/3 := by
    have hp : (8:ℝ)*N ≤ 9*Y := by exact_mod_cast g.zn
    linarith only [h.uu,hp,Nat.cast_nonneg (α := ℝ) Y]
  have hab : A.lo * B.lo ≤ Y := by
    have hle := mul_le_mul h.al.le h.bl.le hB.le (hA.trans h.al).le
    linarith only [hle,h2,Nat.cast_nonneg (α := ℝ) Y]
  have hh := hn _ _ _ _ hA hB h.ay h.byy h.al.le h.au h.bl.le h.bu h1 h2
  have ha : 0 < A.len := sub_pos.mpr h.al
  have eq : Wdg.sg N * (A.len * B.len) * density Y A S =
      (∑ p ∈ (A.pts Y).filter (· ∈ S), log p) * (Wdg.sg N * (B.hi-B.lo)) := by
    rw [density,show B.hi - B.lo = B.len from rfl]
    field_simp
  rw [cellFluxRows,eq,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hh.trans (div_le_div_of_nonneg_right hab (by positivity))) hl)
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (filter_subset (· ∈ S) (A.pts Y)) (fun _ _ _ => mul_nonneg hl (abs_nonneg _)))
  intro p hp
  obtain ⟨hp2,hpy⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hpp : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  rw [← mul_sub,abs_mul,abs_of_nonneg (log_nonneg hpp)]
  exact mul_le_mul_of_nonneg_right (log_le_log (by linarith) (Nat.cast_le.mpr hpy)) (abs_nonneg _)

private lemma cellFluxDiff (Y N : ℕ) (A B : Band) (S T : Set ℕ)
    {C : ℝ} (hc : ∀ e ∈ rect Y N A B, Wdg.val N e ≤ C) :
    cellFlux Y N A B S - cellFlux Y N B A T ≤ (toll Y N A B S T:ℝ)*C := by
  have swap : cellFlux Y N B A T =
      ∑ e ∈ (rect Y N A B).filter (fun e => e.2 ∈ T), Wdg.val N e := by
    unfold cellFlux
    refine sum_bij (fun e _ => e.swap) ?_ (fun _ _ _ _ he => Prod.swap_injective he) ?_ ?_
    · rintro ⟨p,q⟩ he
      simpa [rect,Wdg.pair,mul_comm,and_comm,and_assoc,and_left_comm] using he
    · rintro ⟨p,q⟩ he
      exact ⟨(q,p),by simpa [rect,Wdg.pair,mul_comm,and_comm,and_assoc,and_left_comm] using he,rfl⟩
    · rintro ⟨p,q⟩ _
      simp [Wdg.val,mul_comm,mul_left_comm]
  rw [swap,cellFlux,toll,← nsmul_eq_mul,← sum_const,sum_filter,sum_filter,sum_filter,
    ← sum_sub_distrib]
  refine sum_le_sum fun e he => ?_
  obtain ⟨hab,hr⟩ := mem_filter.mp he
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have hlog (x : ℕ) (hx : x.Prime) : 0 ≤ log x :=
    log_nonneg (by exact_mod_cast hx.one_lt.le)
  have hw : 0 ≤ Wdg.val N e :=
    mul_nonneg (hlog _ (mem_filter.mp ha).2.1)
      (mul_nonneg (hlog _ (mem_filter.mp hb).2.1) (hlog _ hr))
  have hh := hc e he
  by_cases hs : e.1 ∈ S <;> by_cases ht : e.2 ∈ T <;> simp [hs,ht,hw,hh]

theorem cell {Y N D : ℕ} {X V d δ : ℝ} (g : Wdg.Geo Y N D X V d δ) (hn : Wdg.Nice Y N)
    {A B : Band} (h : Valid Y N A B) (S T : Set ℕ) {C : ℝ}
    (hc : ∀ e ∈ rect Y N A B, Wdg.val N e ≤ C) :
    Wdg.sg N * (A.len * B.len) * (density Y A S - density Y B T) ≤
      (toll Y N A B S T:ℝ)*C + 2*(log Y)*(Y/(log Y)^12) := by
  have h' : Valid Y N B A := ⟨h.b,h.a,h.byy,h.ay,h.bl,h.al,h.bu,h.au,h.byu,h.ayu,
    by rw [mul_comm]; exact h.ll,by rw [mul_comm]; exact h.uu⟩
  have hS := (abs_le.mp (cellFluxApprox g hn h S)).1
  have hT := (abs_le.mp (cellFluxApprox g hn h' T)).2
  rw [mul_comm B.len A.len] at hT
  linarith only [hS,hT,cellFluxDiff Y N A B S T hc]

theorem weigh {Y N D : ℕ} {X V d δ : ℝ} (g : Wdg.Geo Y N D X V d δ)
    {A B : Band} (h : Valid Y N A B) (e : ℕ × ℕ) (he : e ∈ rect Y N A B) :
    Wdg.val N e ≤ (3/10)*(log Y)^3 := by
  obtain ⟨hab,hr⟩ := mem_filter.mp he
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hp,hpl,hpu⟩ := (mem_filter.mp ha).2
  obtain ⟨hq,hql,hqu⟩ := (mem_filter.mp hb).2
  have hn : (8:ℝ)*N ≤ 9*Y := by exact_mod_cast g.zn
  have hy : 0 ≤ (Y:ℝ) := Nat.cast_nonneg _
  have hpp : 0 < (e.1:ℝ) := Nat.cast_pos.mpr hp.pos
  have hqp : 0 < (e.2:ℝ) := Nat.cast_pos.mpr hq.pos
  have hprod : (e.1:ℝ) * e.2 ≤ Y := by
    have hhi := mul_le_mul hpu.le hqu.le hqp.le (hpp.trans hpu).le
    linarith only [hhi,h.uu,hn,hy]
  have hrest : N-e.1*e.2 ≤ Y := by
    have hlo := h.ll.trans (mul_le_mul hpl hql (by linarith only [h.b]) hpp.le)
    have hle : N ≤ Y + e.1*e.2 := by
      exact_mod_cast (show (N:ℝ) ≤ (Y:ℝ) + (e.1:ℝ)*e.2 by linarith only [hlo,hn,hy])
    omega
  have hsum := Real.log_le_log (mul_pos hpp hqp) hprod
  rw [Real.log_mul hpp.ne' hqp.ne'] at hsum
  have hlp := Real.log_nonneg (show (1:ℝ) ≤ e.1 by exact_mod_cast hp.one_lt.le)
  have hlq := Real.log_nonneg (show (1:ℝ) ≤ e.2 by exact_mod_cast hq.one_lt.le)
  have hlr := Real.log_nonneg (show (1:ℝ) ≤ (N-e.1*e.2:ℕ) by exact_mod_cast hr.one_lt.le)
  have hly : 0 ≤ log Y := by linarith only [g.large]
  have hpair : log e.1 * log e.2 ≤ (log Y)^2/4 := by
    have hsq := pow_le_pow_left₀ (add_nonneg hlp hlq) hsum 2
    linarith only [hsq,sq_nonneg (log e.1 - log e.2)]
  have hrem := Real.log_le_log (Nat.cast_pos.mpr hr.pos) (Nat.cast_le (α := ℝ) |>.mpr hrest)
  rw [Wdg.val,← mul_assoc]
  refine (mul_le_mul hpair hrem hlr (by positivity)).trans ?_
  linarith only [pow_nonneg hly 3]

theorem outerSum {Y N K D m : ℕ} {V d δ : ℝ} {P : ℕ → ℕ → Band}
    (pl : Plan Y N K D m V d δ P) {j : ℕ} (hj : j = 0 ∨ j = 2*K) (S T : Set ℕ) :
    (∑ i ∈ range m, toll Y N (P i j) (P i (j+1)) S T) = bill (whole Y N m P j) S T := by
  unfold bill whole toll
  rw [filter_biUnion]
  symm
  apply card_biUnion
  intro i hi k hk hik
  apply disjoint_left.mpr
  intro e he he'
  have hi' := mem_range.mp hi
  have hk' := mem_range.mp hk
  have hp := mem_product.mp (mem_filter.mp (mem_filter.mp he).1).1
  have hq := mem_product.mp (mem_filter.mp (mem_filter.mp he').1).1
  apply hik
  rcases hj with hj | hj
  · exact (pl.apart i hi' k hk' j (by omega) j (by omega) _ hp.1 hq.1).2 (.inl hj)
  · exact (pl.apart i hi' k hk' (j+1) (by omega) (j+1) (by omega) _ hp.2 hq.2).2
      (.inr (by omega))

/- Product and counting arguments adapted from allezgavin, 7ac7d8984f,
   lean/Conjectures/TriangleLogSaving/Da09/Product.lean and
   lean/Conjectures/TriangleLogSaving/Da09/Exchange.lean.
   Here a layer is a union of rectangles and positions 1 and 2*K may coincide. -/
namespace DispatchTools

open Lad

variable {Y N K D m : ℕ} {X V d δ : ℝ} {P : ℕ → ℕ → Band}

private theorem pieces {j : ℕ} {e : ℕ × ℕ} (he : e ∈ whole Y N m P j) :
    ∃ i < m, e.1 ∈ (P i j).pts Y ∧ e.2 ∈ (P i (j+1)).pts Y ∧ (N-e.1*e.2).Prime := by
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
  obtain ⟨h,hp⟩ := mem_filter.mp he
  exact ⟨i,mem_range.mp hi,(mem_product.mp h).1,(mem_product.mp h).2,hp⟩

private theorem different (hk : 4 ≤ K) (pl : Plan Y N K D m V d δ P)
    {j : ℕ} (hj : j ≤ 2*K) {e : ℕ × ℕ} (he : e ∈ whole Y N m P j) : e.1 ≠ e.2 := by
  obtain ⟨i,hi,hp,hq,_⟩ := pieces he
  intro h
  rw [← h] at hq
  have H := (pl.apart i hi i hi j (by omega) (j+1) (by omega) _ hp hq).1
  omega

private theorem factorEq {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (ha : a.Prime)
    (hd : a ∣ p*q) : a = p ∨ a = q :=
  (ha.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq ha hp).mp
    (Nat.prime_dvd_prime_iff_eq ha hq).mp

private theorem material (g : Wdg.Geo Y N D X V d δ) (hk : 4 ≤ K)
    (hz : 2*D < N/2) (pl : Plan Y N K D m V d δ P)
    {i : ℕ} (hi : i ≤ 2*K) {e : ℕ × ℕ} (he : e ∈ whole Y N m P i) :
    e.1*e.2 ∈ fine N ∧ ¬ (e.1*e.2).Prime ∧ ∀ d : ℕ, 2 ≤ d → d ≤ D →
    (d ∣ e.1*e.2 ↔ d = e.1 ∨ d = e.2) := by
  obtain ⟨u,hu,ha,hb,hco⟩ := pieces he
  obtain ⟨hp,plow,pu⟩ := (mem_filter.mp ha).2
  obtain ⟨hq,ql,qu⟩ := (mem_filter.mp hb).2
  have v := pl.valid u hu i hi
  have h1 : N ≤ 4*(e.1*e.2) := by
    have H := v.ll.trans (mul_le_mul plow ql (by linarith only [v.b]) (Nat.cast_nonneg _))
    exact_mod_cast (show (N:ℝ) ≤ 4*(e.1*(e.2:ℝ)) by linarith only [H])
  have h2 : 2*(e.1*e.2) < N := by
    have H := (mul_lt_mul pu qu.le (by exact_mod_cast hq.pos) (by linarith only [v.a,v.al])).trans_le v.uu
    exact_mod_cast (show 2*(e.1*(e.2:ℝ)) < N by linarith only [H])
  have hpq := Nat.mul_pos hp.pos hq.pos
  have hne : e.1*e.2 ≠ 1 := by
    have := Nat.mul_le_mul hp.two_le hq.two_le
    omega
  refine ⟨?_,Nat.not_prime_mul hp.ne_one hq.ne_one,?_⟩
  · simp only [fine, mem_filter, mem_Icc]
    refine ⟨⟨⟨⟨by omega,by omega⟩,h1,h2⟩,hco,?_⟩,?_⟩
    · rcases factorEq hp hq (Nat.minFac_prime hne) (Nat.minFac_dvd _) with hm|hm
      · rw [hm]
        exact Wdg.pcube g hp (pl.bounds u hu i (by omega) e.1 ha).1
      · rw [hm]
        exact Wdg.pcube g hq (pl.bounds u hu (i+1) (by omega) e.2 hb).1
    · rintro ⟨a,hh⟩
      obtain ⟨b,hb'⟩ := hp.dvd_of_dvd_pow (show e.1 ∣ a^2 by rw [hh]; exact dvd_mul_right _ _)
      have eq : e.2 = e.1*b^2 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← hh,hb']; ring)
      exact different hk pl hi he ((Nat.prime_dvd_prime_iff_eq hp hq).mp ⟨_,eq⟩)
  · intro d hd hD
    have lt : d < e.1*e.2 := by omega
    constructor
    · rintro ⟨b,eq⟩
      rcases hp.dvd_mul.mp (show e.1 ∣ d*b by rw [← eq]; exact dvd_mul_right _ _) with h|h
      · obtain ⟨a,rfl⟩ := h
        have eq' : e.2 = a*b := Nat.eq_of_mul_eq_mul_left hp.pos (by rwa [← mul_assoc])
        rcases (Nat.dvd_prime hq).mp (show a ∣ e.2 from ⟨b,eq'⟩) with h|h
        · exact .inl (by rw [h,mul_one])
        · rw [h] at lt
          exact (lt_irrefl _ lt).elim
      · obtain ⟨a,rfl⟩ := h
        have eq' : e.2 = d*a := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [eq,mul_left_comm])
        exact .inr (((Nat.dvd_prime hq).mp ⟨_,eq'⟩).resolve_left (by omega))
    · rintro (rfl|rfl)
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _

private theorem unique (hk : 4 ≤ K) (pl : Plan Y N K D m V d δ P)
    {i j : ℕ} (hi : i ≤ 2*K) (hj : j ≤ 2*K) {e f : ℕ × ℕ}
    (he : e ∈ whole Y N m P i) (hf : f ∈ whole Y N m P j)
    (hx : e.1*e.2 = f.1*f.2) : i = j ∧ e = f := by
  obtain ⟨u,hu,ha,hb,_⟩ := pieces he
  obtain ⟨v,hv,hc,hd,_⟩ := pieces hf
  have hp := (mem_filter.mp ha).2.1
  rcases factorEq (mem_filter.mp hc).2.1 (mem_filter.mp hd).2.1 hp
      (by rw [← hx]; exact dvd_mul_right _ _) with h|h
  · have h' : e.2 = f.2 := Nat.eq_of_mul_eq_mul_left hp.pos (by rwa [← h] at hx)
    rw [← h] at hc
    rw [← h'] at hd
    have A := (pl.apart u hu v hv i (by omega) j (by omega) _ ha hc).1
    have B := (pl.apart u hu v hv (i+1) (by omega) (j+1) (by omega) _ hb hd).1
    exact ⟨by omega,Prod.ext h h'⟩
  · have h' : e.2 = f.1 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hx,h,mul_comm])
    rw [← h] at hd
    rw [← h'] at hc
    have A := (pl.apart u hu v hv i (by omega) (j+1) (by omega) _ ha hd).1
    have B := (pl.apart u hu v hv (i+1) (by omega) j (by omega) _ hb hc).1
    omega

private theorem tally (R : ℕ → Finset (ℕ × ℕ)) (f : ℕ → ℕ) (m : ℕ)
    (hu : ∀ i < m, ∀ j < m, ∀ e ∈ R (f i), ∀ a ∈ R (f j),
      e.1*e.2 = a.1*a.2 → i = j ∧ e = a)
    (q : ℕ → Prop) [DecidablePred q] :
    (((range m).biUnion fun i => (R (f i)).image fun e => e.1*e.2).filter q).card =
      ∑ i ∈ range m, ((R (f i)).filter fun e => q (e.1*e.2)).card := by
  let s := fun i => (R (f i)).filter fun e => q (e.1*e.2)
  rw [← card_sigma (range m) s]
  symm
  apply card_bij (fun a _ => a.2.1 * a.2.2)
  · intro a ha
    obtain ⟨hi, he, hq⟩ := (show a.1 ∈ range m ∧ a.2 ∈ R (f a.1) ∧ q (a.2.1*a.2.2) by
      simpa only [mem_sigma, s, mem_filter] using ha)
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_, hi, mem_image_of_mem _ he⟩, hq⟩
  · rintro ⟨i,e⟩ he ⟨j,a⟩ ha h
    simp only [mem_sigma, mem_range, s, mem_filter] at he ha
    obtain ⟨rfl, rfl⟩ := hu i he.1 j ha.1 e he.2.1 a ha.2.1 h
    rfl
  · intro x hx
    obtain ⟨hx,hq⟩ := mem_filter.mp hx
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hx
    obtain ⟨e,heR,rfl⟩ := mem_image.mp he
    exact ⟨⟨i,e⟩, mem_sigma.mpr ⟨hi, mem_filter.mpr ⟨heR,hq⟩⟩, rfl⟩

private theorem matchSum (K : ℕ) (a b : ℕ → ℕ)
    (ha : a 0 = 0) (hb : b (2*K) = 0) (hc : ∀ i < 2*K, b i = a (i+1)) :
    (∑ i ∈ range K, (a (2*i+1) + b (2*i+1))) =
      ∑ i ∈ range (K+1), (a (2*i) + b (2*i)) := by
  rw [sum_add_distrib, sum_add_distrib, sum_range_succ' (fun i => a (2*i)),
    sum_range_succ (fun i => b (2*i)), hb, mul_zero, ha, add_zero, add_zero, add_comm]
  apply congrArg₂ Nat.add
  · exact sum_congr rfl fun i hi => by
      rw [hc _ (by simp at hi; omega), show 2*i+1+1 = 2*(i+1) by omega]
  · exact sum_congr rfl fun i hi => (hc _ (by simp at hi; omega)).symm

end DispatchTools

open Lad DispatchTools in
theorem dispatch {Y N K D m t : ℕ} {X V d δ : ℝ} {P : ℕ → ℕ → Band}
    (g : Wdg.Geo Y N D X V d δ) (hk : 4 ≤ K) (hz : 2*D < N/2)
    (pl : Plan Y N K D m V d δ P) (ht : t ≤ (Lad.gold N).card)
    (cut : ∀ U : ℕ → Set ℕ, U 0 = Set.univ → U (2*K+1) = ∅ →
      t ≤ ∑ j ∈ range (2*K+1), bill (whole Y N m P j) (U j) (U (j+1))) :
    ∃ S T : Finset ℕ, S ⊆ Lad.fine N ∧ T ⊆ Lad.fine N ∧ Disjoint S T ∧
      (∀ d ∈ Icc 1 D, (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card) ∧
      S.card = (K+1)*t ∧ T.card = (K+1)*t ∧
      (S.filter Nat.Prime).card = t ∧ (T.filter Nat.Prime).card = 0 := by
  obtain ⟨R,hr,hb⟩ := Lad.layers (2*K) (whole Y N m P) t cut
  obtain ⟨G,hG,hkG⟩ := exists_subset_card_eq ht
  let F (c m : ℕ) := (range m).biUnion fun i => (R (2*i+c)).image fun e => e.1*e.2
  have inj (c m : ℕ) (hm : ∀ i < m, 2*i+c ≤ 2*K) (q : ℕ → Prop) [DecidablePred q] :
      ((F c m).filter q).card =
        ∑ i ∈ range m, ((R (2*i+c)).filter fun e => q (e.1*e.2)).card := by
    apply tally R (fun i => 2*i+c) m
    intro i hi j hj e he a ha hx
    obtain ⟨hij,hea⟩ := DispatchTools.unique hk pl (hm i hi) (hm j hj)
      ((hr _ (hm i hi)).1 he) ((hr _ (hm j hj)).1 ha) hx
    exact ⟨by omega,hea⟩
  have size (c m : ℕ) (hm : ∀ i < m, 2*i+c ≤ 2*K) : (F c m).card = m*t := by
    have H := inj c m hm (fun _ => True)
    simp only [filter_true] at H
    rw [H, sum_congr rfl (g := fun _ => t) (fun i hi => (hr _ (hm i (mem_range.mp hi))).2)]
    simp
  have good (c m : ℕ) (hm : ∀ i < m, 2*i+c ≤ 2*K) (x : ℕ) (hx : x ∈ F c m) :
      x ∈ fine N ∧ ¬ x.Prime := by
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx'
    have H := material g hk hz pl (hm i (mem_range.mp hi)) ((hr _ (hm i (mem_range.mp hi))).1 he)
    exact ⟨H.1,H.2.1⟩
  have ho : ∀ i < K, 2*i+1 ≤ 2*K := by omega
  have ht : ∀ i < K+1, 2*i+0 ≤ 2*K := by omega
  have gp (x : ℕ) (hx : x ∈ G) := mem_filter.mp (show x ∈ (fine N).filter Nat.Prime from hG hx)
  have dis : Disjoint G (F 1 K) := disjoint_left.mpr fun x hx hy =>
    (good _ _ ho x hy).2 (gp x hx).2
  have cs : (G ∪ F 1 K).card = (K+1)*t := by
    rw [card_union_of_disjoint dis, hkG, size _ _ ho]; ring
  have ct := size _ _ ht
  refine ⟨G ∪ F 1 K, F 0 (K+1), union_subset (fun x hx => (gp x hx).1)
    (fun x hx => (good _ _ ho x hx).1), fun x hx => (good _ _ ht x hx).1,
    ?_, ?_, cs, ct, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hx with hg | hs
    · exact (good _ _ ht x hy).2 (gp x hg).2
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hs
    obtain ⟨j,hj,hy'⟩ := mem_biUnion.mp hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx'
    obtain ⟨a,ha,heq⟩ := mem_image.mp hy'
    have hij := (DispatchTools.unique hk pl (ht j (mem_range.mp hj)) (ho i (mem_range.mp hi))
      ((hr _ (ht j (mem_range.mp hj))).1 ha) ((hr _ (ho i (mem_range.mp hi))).1 he) heq).1
    omega
  · intro d hd
    obtain ⟨hd1,hdD⟩ := mem_Icc.mp hd
    by_cases h1 : d = 1
    · subst d
      simpa using cs.trans ct.symm
    have hd2 : 2 ≤ d := by omega
    have hg0 : G.filter (fun x => d ∣ x) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro x hx hdx
      obtain ⟨hf,hp⟩ := gp x hx
      have he := ((Nat.dvd_prime hp).mp hdx).resolve_left h1
      simp only [fine, mem_filter] at hf
      have hl := hf.1.1.2.1
      omega
    rw [filter_union, hg0, empty_union, inj _ _ ho, inj _ _ ht]
    let a (i : ℕ) := ((R i).filter fun e => e.1 = d).card
    let b (i : ℕ) := ((R i).filter fun e => e.2 = d).card
    have eq (i : ℕ) (hi : i ≤ 2*K) :
        ((R i).filter fun e => d ∣ e.1*e.2).card = a i + b i := by
      unfold a b
      rw [← card_union_of_disjoint]
      · congr 1
        ext e
        simp only [mem_filter, mem_union]
        by_cases he : e ∈ R i
        · rw [(material g hk hz pl hi ((hr _ hi).1 he)).2.2 d hd2 hdD]
          simp [he, eq_comm]
        · simp [he]
      · apply disjoint_left.mpr
        intro e hL hR
        obtain ⟨he,hl⟩ := mem_filter.mp hL
        have hr' := (mem_filter.mp hR).2
        exact different hk pl hi ((hr _ hi).1 he) (hl.trans hr'.symm)
    rw [sum_congr rfl (g := fun i => a (2*i+1) + b (2*i+1))
      (fun i hi => eq _ (ho i (mem_range.mp hi))),
      sum_congr rfl (g := fun i => a (2*i+0) + b (2*i+0))
      (fun i hi => eq _ (ht i (mem_range.mp hi)))]
    simp only [add_zero]
    apply matchSum K a b _ _ (fun i hi => hb i hi d)
    · apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro e he heq
      obtain ⟨u,hu,hm,_,_⟩ := pieces ((hr 0 (by omega)).1 he)
      rw [heq] at hm
      exact (not_lt.mpr hdD) ((pl.bounds u hu 0 (by omega) d hm).2.mpr (Or.inl rfl))
    · apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro e he heq
      obtain ⟨u,hu,_,hm,_⟩ := pieces ((hr (2*K) le_rfl).1 he)
      rw [heq] at hm
      exact (not_lt.mpr hdD) ((pl.bounds u hu _ le_rfl d hm).2.mpr (Or.inr rfl))
  · rw [filter_union, filter_eq_self.mpr (fun x hx => (gp x hx).2),
      filter_eq_empty_iff.mpr (fun x hx => (good _ _ ho x hx).2), union_empty, hkG]
  · exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx => (good _ _ ht x hx).2)

section
variable {Y N K D m : ℕ} {X V d δ η : ℝ} {P : ℕ → ℕ → Band}

private theorem prices (g : Geo Y N D X V d δ) (hl : 10000 ≤ log Y) :
    (1/5)*(log Y)^3 ≤ rate X V d ∧ rate X V d ≤ (log Y)^3 := by
  have hy : (0:ℝ) < Y := lt_trans g.vp (cap g).1
  have hn : (Y:ℝ) ≤ N := by exact_mod_cast g.nz
  have hu : (N:ℝ) ≤ 2*Y := by exact_mod_cast (show N ≤ 2*Y by have := g.zn; omega)
  have hx : log Y - 1 ≤ log X := by
    have hh := log_le_log hy hn
    rw [g.half,log_mul (by norm_num) (cap g).2.2.ne'] at hh
    linarith [log_two_lt_d9]
  have hv : 3*log V = log N + 3*δ := by
    have ht := congrArg Real.log g.cube
    rw [log_pow,log_mul g.vp.ne' (exp_pos _).ne',log_exp] at ht
    norm_num at ht
    linarith
  have hv1 : log Y/3 ≤ log V := by linarith [g.pos,log_le_log hy hn]
  have hv2 : log V ≤ log Y/3+1 := by
    have hh := log_le_log (hy.trans_le hn) hu
    rw [log_mul (by norm_num) hy.ne'] at hh
    linarith [g.tiny,log_two_lt_d9]
  have dp : 0 < d := by linarith [g.gap,g.vp]
  have hd : 16/25*log Y ≤ log d := by
    have hi := log_mul g.vp.ne' dp.ne'
    rw [g.prod] at hi
    linarith
  have hp : 0 ≤ log Y := by linarith
  have hq : 0 ≤ log V := by linarith
  have hr : 0 ≤ log d := by linarith
  have hs : 0 ≤ log X := by linarith
  unfold rate
  constructor
  · have hA := mul_le_mul hv1 hd (by positivity) hq
    have hB := mul_le_mul hA (show 99/100*log Y ≤ log X by linarith) (by positivity)
      (by positivity)
    linarith only [hB,pow_nonneg hp 3]
  · have hA := mul_le_mul (log_le_log g.vp (cap g).1.le)
      (log_le_log dp (show d ≤ Y by linarith [(cap g).2.1])) hr hp
    have hB := mul_le_mul hA (log_le_log (cap g).2.2 (show X ≤ Y by linarith [g.half]))
      hs (by positivity)
    linarith only [hB]

private theorem pin (g : Geo Y N D X V d δ) (hh : 128 ≤ η*log Y)
    (hl : 10000 ≤ log Y) (he : η ≤ 1)
    {p q : ℕ} (h1 : p ∈ box Y (V*exp (-δ)) V)
    (h2 : q ∈ box Y (qbot D) (qtop D d δ)) (h3 : (N-p*q).Prime) :
    val N (p,q) ≤ (1+η)*rate X V d := by
  have hm : (p,q) ∈ stripe Y N D V d 0 δ δ := by
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨?_,h2⟩,h3⟩
    simpa [pside] using h1
  obtain ⟨rp,hw⟩ := logs g le_rfl g.pos le_rfl g.pos le_rfl
  obtain ⟨hw',hc⟩ := hw _ hm
  change |rate X V d - val N (p,q)| * log Y ≤ 64 * val N (p,q) at hc
  have h := mul_le_mul_of_nonneg_right (neg_le_abs (rate X V d - val N (p,q)))
    (show 0 ≤ log Y by linarith)
  apply le_of_mul_le_mul_right _ (show 0 < log Y-64 by linarith)
  linarith only [h,hc,mul_le_mul_of_nonneg_right hh rp.le,
    mul_le_mul_of_nonneg_right he rp.le]


private theorem inner_mem (g : Geo Y N D X V d δ) {p i : ℕ}
    (hp : p ∈ (inner V δ m i).pts Y) : p ∈ box Y (V*exp (-δ)) V := by
  obtain ⟨h1,h2,h3,h4⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨h1,h2,h3,h4.trans_le ?_⟩
  exact mul_le_of_le_one_right g.vp.le (exp_le_one_iff.mpr
    (neg_nonpos.mpr (by have := g.pos; unfold mesh; positivity)))

private theorem outer_mem (g : Geo Y N D X V d δ) {q i c : ℕ} (hi : i < m)
    (hc : c ≤ 1) (hq : q ∈ (outer d δ m i c).pts Y) (hb : D < q) :
    q ∈ box Y (qbot D) (qtop D d δ) := by
  obtain ⟨h1,h2,_,h4⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨h1,h2,?_,h4.trans_le (le_max_of_le_right ?_)⟩
  · unfold qbot
    exact_mod_cast (show D+1 ≤ q from hb)
  apply mul_le_mul_of_nonneg_left _ (by linarith [g.gap,g.vp] : 0 ≤ d)
  have hs : 2*(i:ℝ)+3+c ≤ 2*((m:ℝ)+2) := by exact_mod_cast (show 2*i+3+c ≤ 2*(m+2) by omega)
  have hx : 0 ≤ mesh δ m := by have := g.pos; unfold mesh; positivity
  have hδ : ((m:ℝ)+2)*mesh δ m = δ := mul_div_cancel₀ _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hs hx,hδ,add_one_le_exp δ]

private theorem tips (g : Geo Y N D X V d δ) (pl : Plan Y N K D m V d δ P)
    (hh : 128 ≤ η*log Y) (hl : 10000 ≤ log Y) (he : η ≤ 1)
    {i j : ℕ} (hi : i < m) (hj : j = 0 ∨ j = 2*K) :
    ∀ e ∈ rect Y N (P i j) (P i (j+1)), val N e ≤ (1+η)*rate X V d := by
  rintro ⟨p,q⟩ hx
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp h1
  change p ∈ (P i j).pts Y at ha
  change q ∈ (P i (j+1)).pts Y at hb
  change (N-p*q).Prime at h2
  rcases hj with rfl|rfl
  · have hd := (pl.bounds i hi 0 (by omega) p ha).2.mpr (Or.inl rfl)
    rw [(pl.first i hi).1] at ha
    rw [show 0+1=1 by rfl,(pl.first i hi).2] at hb
    rw [mul_comm] at h2
    have h := pin g hh hl he (inner_mem g hb) (outer_mem g hi (by decide : 0 ≤ 1) ha hd) h2
    simpa only [Wdg.val,mul_comm p q,mul_left_comm (log (p:ℝ)) (log (q:ℝ))] using h
  · have hd := (pl.bounds i hi _ le_rfl q hb).2.mpr (Or.inr rfl)
    rw [(pl.last i hi).2] at ha
    rw [(pl.last i hi).1] at hb
    exact pin g hh hl he (inner_mem g ha) (outer_mem g hi le_rfl hb hd) h2

end

namespace GeoBuild
variable {Y N K D m : ℕ} {X V d δ r : ℝ}

lemma ratio (hk : 100 ≤ K) (hδ : 0 < δ) (hs : δ*K ≤ 1/12) :
    ∃ r : ℝ, 3/2 ≤ r ∧ (1+2*δ)^2 ≤ r ∧ r*(1+2*δ)^3 ≤ 2*exp (-δ) ∧
      r^K*(1+2*δ)^3 = 2^(K-1) := by
  have hk' : (100:ℝ) ≤ K := by exact_mod_cast hk
  have ht : 1+2*δ ≤ 11/10 := by nlinarith
  have ht' : (1+2*δ)^3 ≤ 2 := (pow_le_pow_left₀ (by positivity) ht 3).trans (by norm_num)
  have hp : (2:ℝ)^K = 2^(K-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  let f := fun x : ℝ => x^K * (1+2*δ)^3
  have hf : Continuous f := by unfold f; fun_prop
  have hle : f (3/2) ≤ 2^(K-1) := by
    have h1 : (3/2:ℝ)^K*4 ≤ 2^K := by
      have hK : K = (K-5)+5 := (Nat.sub_add_cancel (by omega)).symm
      rw [hK, pow_add, pow_add, mul_assoc]
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
        (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left ht' (show 0 ≤ (3/2:ℝ)^K by positivity)
    unfold f
    linarith
  have hge : 2^(K-1) ≤ f 2 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le K 1)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num : (3/2:ℝ) ≤ 2)
    hf.continuousOn (show (2:ℝ)^(K-1) ∈ Set.Icc (f (3/2)) (f 2) from ⟨hle,hge⟩)
  change r^K*(1+2*δ)^3 = 2^(K-1) at he
  refine ⟨r,hr.1,(pow_le_pow_left₀ (by positivity) ht 2).trans
    ((by norm_num : (11/10:ℝ)^2 ≤ 3/2).trans hr.1),?_,he⟩
  have hrp : 0 < r := by linarith [hr.1]
  have hx : (1+2*δ)^3 ≤ exp (6*δ) := by
    rw [show 6*δ = ((3:ℕ):ℝ)*(2*δ) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (2*δ)]) _
  have hu : (1+2*δ)^3 * exp δ ≤ exp (7*δ) := by
    rw [show 7*δ = 6*δ+δ by ring, exp_add]
    exact mul_le_mul_of_nonneg_right hx (exp_pos _).le
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_assoc]
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by omega : K ≠ 0)).mp
  have h2 : (exp (7*δ))^K ≤ 2 := by
    rw [← exp_nat_mul, ← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
    linarith [Real.log_two_gt_d9]
  rw [mul_pow, hp, ← he]
  exact mul_le_mul (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))
    ((pow_le_pow_left₀ (by positivity) hu K).trans h2) (by positivity) (by positivity)

structure Setup (Y N K D m : ℕ) (X V d δ r : ℝ) : Prop where
  g : Wdg.Geo Y N D X V d δ
  hk : 100 ≤ K
  hm : 1 ≤ m
  pos : 0 < δ
  ht : 4 ≤ d*mesh δ m
  hr : 3/2 ≤ r
  hsq : (1+2*δ)^2 ≤ r
  upper : r*(1+2*δ)^3 ≤ 2*exp (-δ)
  hp : V*r^K*(1+2*δ)^3 = d

structure Frame (Y : ℕ) (V δ : ℝ) (A : Band) : Prop where
  min : V * exp (-δ) ≤ A.lo
  inc : A.lo < A.hi
  short : A.hi ≤ 2*A.lo
  top : A.hi ≤ Y

structure Interior (Y : ℕ) (V d δ r : ℝ) (m i a : ℕ) (c : ℝ) (A : Band) : Prop where
  frame : Frame Y V δ A
  cap : A.hi ≤ d
  low : V * exp (-δ) * r^a ≤ A.lo
  high : A.hi ≤ (1+2*δ)*c*V*r^a
  tag : a ≠ 0 → c*V*r^a ≤ A.lo
  zero : a = 0 → A.hi ≤ V
  len : (inner V δ m i).len*r^a ≤ A.len
  long : a ≠ 0 → 2*δ*V*r^a ≤ A.len

lemma flip {A B : Band} (h : Valid Y N A B) : Valid Y N B A :=
  ⟨h.b,h.a,h.byy,h.ay,h.bl,h.al,h.bu,h.au,h.byu,h.ayu,
    by rw [mul_comm B.lo]; exact h.ll, by rw [mul_comm B.hi]; exact h.uu⟩

variable (s : Setup Y N K D m X V d δ r)

include s in
lemma checkFrame {A B : Band} (ha : Frame Y V δ A) (hb : Frame Y V δ B)
    (hl : (N:ℝ)/4 ≤ A.lo*B.lo) (hu : A.hi*B.hi ≤ (N:ℝ)/2) :
    Valid Y N A B := by
  have hv := s.g.vp
  have h0 : V/2 ≤ V*exp (-δ) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith [(Wdg.ex s.g.pos s.g.tiny).2.2.1]) hv.le
  have h1 : 100 ≤ V*exp (-δ) := by
    by_contra! h
    have hn : (Y:ℝ) ≤ N := by exact_mod_cast s.g.nz
    have hy : 0 < (Y:ℝ) := (log_pos_iff (Nat.cast_nonneg _)).mp (by linarith [s.g.large] : 0 < log Y) |>.trans' zero_lt_one
    have h3 : (Y:ℝ) ≤ 10^6 := by
      rw [← s.g.cube] at hn
      exact hn.trans ((pow_le_pow_left₀ (by positivity) h.le 3).trans (by norm_num))
    have hlo := log_le_log hy h3
    rw [log_pow] at hlo
    norm_num at hlo
    linarith [s.g.large, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  have h4 := s.g.big.trans (pow_le_pow_left₀ (by positivity) h0 4)
  exact ⟨h1.trans ha.min,h1.trans hb.min,h4.trans (pow_le_pow_left₀ (by positivity) ha.min 4),
    h4.trans (pow_le_pow_left₀ (by positivity) hb.min 4),ha.inc,hb.inc,ha.short,hb.short,
    ha.top,hb.top,hl,hu⟩

include s in
lemma endpoint {i c : ℕ} (hi : i < m) (hc : c ≤ 1) :
    Valid Y N (outer d δ m i c) (inner V δ m i) ∧
    (D:ℝ) < (outer d δ m i c).lo ∧
    Frame Y V δ (inner V δ m i) ∧
    (inner V δ m i).hi ≤ V ∧
    (inner V δ m i).len ≤ δ*V := by
  have hv := s.g.vp
  have hd : 0 < d := by linarith [s.g.gap]
  have hδ := s.pos
  have hme : 0 < mesh δ m := by unfold mesh; positivity
  have hm : ((m:ℝ)+2)*mesh δ m = δ := by
    unfold mesh
    field_simp
  have hi' : (i:ℝ) < m := by exact_mod_cast hi
  have hc' : (c:ℝ) ≤ 1 := by exact_mod_cast hc
  let z := ((i:ℝ)+2)*mesh δ m
  have hz : 0 < z := by unfold z; positivity
  have hz' : z < δ := (mul_lt_mul_of_pos_right (add_lt_add_left hi' 2) hme).trans_eq hm
  have hI : (inner V δ m i).hi ≤ V :=
    mul_le_of_le_one_right hv.le (exp_le_one_iff.mpr (neg_nonpos.mpr hz.le))
  have hI' : 7/8*V ≤ (inner V δ m i).lo := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Wdg.ex s.g.pos s.g.tiny).2.2.1 hv.le
  have fi : Frame Y V δ (inner V δ m i) :=
    ⟨le_rfl, mul_lt_mul_of_pos_left (exp_lt_exp.mpr (neg_lt_neg hz')) hv,
      by linarith, hI.trans (Wdg.cap s.g).1.le⟩
  have ho : d+4 ≤ (outer d δ m i c).lo := by
    calc
      _ ≤ d*(1+mesh δ m) := by linarith [s.ht]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hd.le
        apply add_le_add_right
        nlinarith [mul_nonneg (Nat.cast_nonneg i) hme.le, mul_nonneg (Nat.cast_nonneg c) hme.le]
  have hu : (outer d δ m i c).hi ≤ d*(1+z) := by
    apply mul_le_mul_of_nonneg_left _ hd.le
    apply add_le_add_right
    unfold z
    linarith [mul_le_mul_of_nonneg_right hc' hme.le]
  have htop : (outer d δ m i c).hi ≤ 8/7*d := by
    apply hu.trans
    rw [mul_comm (8/7:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [s.g.tiny]) hd.le
  have fo : Frame Y V δ (outer d δ m i c) := by
    refine ⟨?_,?_,by linarith,htop.trans (Wdg.cap s.g).2.1.le⟩
    · exact (mul_le_of_le_one_right hv.le (Wdg.ex s.g.pos s.g.tiny).2.2.2).trans
        (by linarith [s.g.gap])
    · apply mul_lt_mul_of_pos_left _ hd
      apply add_lt_add_right
      linarith
  refine ⟨checkFrame s fo fi ?_ ?_,by linarith [s.g.high],fi,hI,?_⟩
  · rw [s.g.half, ← s.g.prod]
    have h := mul_le_mul (show d ≤ (outer d δ m i c).lo by linarith) hI'
      (by positivity) (by linarith)
    nlinarith
  · rw [s.g.half, ← s.g.prod]
    calc
      _ ≤ d*exp z * (V*exp (-z)) :=
        mul_le_mul_of_nonneg_right (hu.trans
          (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp z]) hd.le)) (by positivity)
      _ = _ := by rw [exp_neg]; field_simp
  · have hl : V*(1-δ) ≤ (inner V δ m i).lo :=
      mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-δ)]) hv.le
    unfold Band.len
    linarith

def mid (V δ r : ℝ) (m i a : ℕ) (c : ℝ) : Band :=
  if a = 0 then inner V δ m i else ⟨c*V*r^a,(1+2*δ)*c*V*r^a⟩

include s in
lemma midProps {i a : ℕ} {c : ℝ} (hi : i < m) (ha : a ≤ K)
    (hc : 1 ≤ c) (hc' : c ≤ 1+2*δ) :
    Interior Y V d δ r m i a c (mid V δ r m i a c) := by
  have hv := s.g.vp
  have hδ := s.pos
  have hr : 1 ≤ r := by linarith [s.hr]
  have hrp : 0 < r := by linarith
  have hc0 : 0 < c := by linarith
  have he := (Wdg.ex s.g.pos s.g.tiny).2.2.2
  obtain ⟨_,_,hf,hv',hl⟩ := endpoint s hi (le_refl 1)
  unfold mid
  split
  · rename_i h
    subst a
    refine ⟨hf,by linarith [s.g.gap],by simp [inner],?_,by simp,fun _ => hv',by simp,by simp⟩
    rw [pow_zero, mul_one]
    exact hv'.trans (le_mul_of_one_le_left hv.le
      (one_le_mul_of_one_le_of_one_le (by linarith) hc))
  · rename_i h
    let z := c*V*r^a
    have hz : 0 < z := by unfold z; positivity
    have hstep : V ≤ z :=
      (le_mul_of_one_le_left hv.le hc).trans (le_mul_of_one_le_right
        (by positivity) (one_le_pow₀ hr))
    have ht : (1+2*δ)*c*V*r^a ≤ d := by
      rw [← s.hp]
      calc
        _ = V*r^a*((1+2*δ)*c) := by ring
        _ ≤ V*r^K*(1+2*δ)^3 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr ha) hv.le) _
            (by positivity) (by positivity)
          calc
            _ ≤ (1+2*δ)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hc' (by positivity)
            _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
    have eq : (1+2*δ)*c*V*r^a = (1+2*δ)*z := by unfold z; ring
    have hlen : 2*δ*V*r^a ≤ (1+2*δ)*c*V*r^a - c*V*r^a := by
      calc
        _ ≤ 2*δ*c*V*r^a :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hc) hv.le)
            (by positivity)
        _ = _ := by ring
    refine ⟨⟨(mul_le_of_le_one_right hv.le he).trans hstep,?_,?_,?_⟩,ht,?_,le_rfl,
      fun _ => le_rfl,fun ha0 => False.elim (h ha0),?_,fun _ => hlen⟩
    · change z < (1+2*δ)*c*V*r^a
      rw [eq]
      exact lt_mul_of_one_lt_left hz (by linarith)
    · change (1+2*δ)*c*V*r^a ≤ 2*z
      rw [eq]
      exact mul_le_mul_of_nonneg_right (by linarith [s.g.tiny]) hz.le
    · exact ht.trans (by linarith [(Wdg.cap s.g).2.1,s.g.gap])
    · exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hv.le he).trans
        (le_mul_of_one_le_left hv.le hc)) (by positivity)
    · exact le_trans (mul_le_mul_of_nonneg_right (hl.trans
        (mul_le_mul_of_nonneg_right (by linarith : δ ≤ 2*δ) hv.le)) (by positivity)) hlen

include s in
lemma edgeLow {i a b : ℕ} {c e : ℝ} {A B : Band}
    (hA : Interior Y V d δ r m i a c A) (hB : Interior Y V d δ r m i b e B)
    (him : i < m) (h : K ≤ a+b+1) (he : 1 ≤ e) (hb : b ≠ 0) :
    (N:ℝ)/4 ≤ A.lo*B.lo ∧ 3*(m:ℝ)*area V d δ m i ≤ 2*A.len*B.len := by
  have hv := s.g.vp
  have hr : 1 ≤ r := by linarith [s.hr]
  have hrp : 0 < r := by linarith
  have hδ := s.pos
  have hd : 0 < d := by linarith [s.g.gap]
  have hme : 0 < mesh δ m := by unfold mesh; positivity
  have hms : (m:ℝ)*mesh δ m ≤ δ := by
    calc
      _ ≤ ((m:ℝ)+2)*mesh δ m := by gcongr; linarith
      _ = _ := by unfold mesh; field_simp
  have hbound : d ≤ 2*exp (-δ)*V*r^(a+b) := by
    calc
      _ = V*r^K*(1+2*δ)^3 := s.hp.symm
      _ ≤ V*r^(a+b+1)*(1+2*δ)^3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr h) hv.le) (by positivity)
      _ = r*(1+2*δ)^3*V*r^(a+b) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s.upper hv.le) (by positivity)
  constructor
  · rw [s.g.half, ← s.g.prod]
    calc
      _ ≤ 2 * (V*(2*exp (-δ)*V*r^(a+b)))/4 := by gcongr
      _ = V * exp (-δ) * r^a * (V*r^b) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul hA.low ((mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hv.le he) (by positivity)).trans (hB.tag hb))
          (by positivity) ((by positivity : 0 ≤ V*exp (-δ)*r^a).trans hA.low)
  · have hd' : d ≤ 2*V*r^(a+b) :=
      hbound.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
          (Wdg.ex s.g.pos s.g.tiny).2.2.2) hv.le) (by positivity))
    have hl : (outer d δ m i 0).len = d*mesh δ m/2 := by
      simp only [outer, Band.len, Nat.cast_zero]
      ring
    have hi : 0 ≤ (inner V δ m i).len :=
      sub_nonneg.mpr (endpoint s him (le_refl 1)).2.2.1.inc.le
    unfold area
    rw [hl]
    calc
      _ = 3/2 * ((m:ℝ)*mesh δ m) * (inner V δ m i).len * d := by ring
      _ ≤ 2 * δ * (inner V δ m i).len * (2*V*r^(a+b)) := by gcongr; norm_num
      _ = 2 * ((inner V δ m i).len*r^a) * (2*δ*V*r^b) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hA.len (by norm_num)) (hB.long hb)
        (by positivity) (mul_nonneg (by norm_num) (sub_nonneg.mpr hA.frame.inc.le))

include s in
lemma edge {i a b : ℕ} {c e : ℝ} {A B : Band}
    (hA : Interior Y V d δ r m i a c A) (hB : Interior Y V d δ r m i b e B)
    (him : i < m) (h : K ≤ a+b+1) (h' : a+b ≤ K) (hc : 1 ≤ c) (he : 1 ≤ e)
    (hce : c*e = 1+2*δ) :
    Valid Y N A B ∧ 3*(m:ℝ)*area V d δ m i ≤ 2*A.len*B.len := by
  have hv := s.g.vp
  have hr : 1 ≤ r := by linarith [s.hr]
  have hrp : 0 < r := by linarith
  have hc0 : 0 < c := by linarith
  have he0 : 0 < e := by linarith
  have hδ := s.pos
  have low : (N:ℝ)/4 ≤ A.lo*B.lo ∧ 3*(m:ℝ)*area V d δ m i ≤ 2*A.len*B.len := by
    by_cases hb : b = 0
    · have ha : a ≠ 0 := by have := s.hk; omega
      have H := edgeLow s hB hA him (by omega) hc ha
      rwa [mul_comm B.lo, mul_assoc 2, mul_comm B.len, ← mul_assoc 2] at H
    · exact edgeLow s hA hB him h he hb
  refine ⟨checkFrame s hA.frame hB.frame low.1 ?_,low.2⟩
  rw [s.g.half, ← s.g.prod]
  calc
    _ ≤ (1+2*δ)*c*V*r^a * ((1+2*δ)*e*V*r^b) :=
      mul_le_mul hA.high hB.high ((by positivity : 0 ≤ V*exp (-δ)).trans
        (hB.frame.min.trans hB.frame.inc.le)) (by positivity)
    _ = V * (V*r^(a+b)*((1+2*δ)^2*(c*e))) := by rw [pow_add]; ring
    _ = V * (V*r^(a+b)*(1+2*δ)^3) := by rw [hce]; ring
    _ ≤ V * (V*r^K*(1+2*δ)^3) := by gcongr
    _ = _ := by rw [s.hp]; ring

def key (K j : ℕ) := if j % 2 = 0 then K-j/2 else j/2
def tag (δ : ℝ) (j : ℕ) := if j % 2 = 0 then (1:ℝ) else 1+2*δ
def route (K m : ℕ) (V d δ r : ℝ) (i j : ℕ) : Band :=
  if j = 0 then outer d δ m i 0 else
  if j = 2*K+1 then outer d δ m i 1 else
  mid V δ r m i (key K j) (tag δ j)

lemma tagRange (hδ : 0 < δ) (j : ℕ) : 1 ≤ tag δ j ∧ tag δ j ≤ 1+2*δ := by
  unfold tag
  split <;> constructor <;> linarith

lemma rend (K m : ℕ) (V d δ r : ℝ) (i : ℕ) :
    route K m V d δ r i 0 = outer d δ m i 0 ∧
    route K m V d δ r i (2*K+1) = outer d δ m i 1 := by simp [route]

lemma ribs (hk : 100 ≤ K) (m : ℕ) (V d δ r : ℝ) (i : ℕ) :
    route K m V d δ r i 1 = inner V δ m i ∧
    route K m V d δ r i (2*K) = inner V δ m i := by
  have ht : key K (2*K) = 0 := by unfold key; split <;> omega
  have ho : key K 1 = 0 := by unfold key; split <;> omega
  simp [route,ht,ho,mid,show 2*K ≠ 0 by omega]

include s in
lemma rmid {i j : ℕ} (hi : i < m) (hj : 1 ≤ j) (hj' : j ≤ 2*K) :
    Interior Y V d δ r m i (key K j) (tag δ j) (route K m V d δ r i j) := by
  rw [route, ite_eq_right (by omega : j ≠ 0), ite_eq_right (by omega : j ≠ 2*K+1)]
  exact midProps s hi (by unfold key; split <;> omega) (tagRange s.pos j).1 (tagRange s.pos j).2

include s in
lemma inside {i j : ℕ} (hi : i < m) (hj : 1 ≤ j) (hj' : j < 2*K) :
    let A := route K m V d δ r i j
    let B := route K m V d δ r i (j+1)
    Valid Y N A B ∧ 3*(m:ℝ)*area V d δ m i ≤ 2*A.len*B.len := by
  refine edge s (rmid s hi hj hj'.le) (rmid s hi (by omega) hj') hi ?_ ?_
    (tagRange s.pos _).1 (tagRange s.pos _).1 ?_
  · unfold key
    split_ifs <;> omega
  · unfold key
    split_ifs <;> omega
  · unfold tag
    split_ifs <;> first | omega | ring

lemma pt {A : Band} {p : ℕ} (h : p ∈ A.pts Y) : A.lo ≤ (p:ℝ) ∧ (p:ℝ) < A.hi :=
  (Finset.mem_filter.mp h).2.2

include s in
lemma rankOrder {i k j l p : ℕ} (hi : i < m) (hk : k < m)
    (hj : 1 ≤ j) (hj' : j ≤ 2*K) (hl : 1 ≤ l) (hl' : l ≤ 2*K)
    (hp : p ∈ (route K m V d δ r i j).pts Y)
    (hq : p ∈ (route K m V d δ r k l).pts Y) : key K l ≤ key K j := by
  have ha := rmid s hi hj hj'
  have hb := rmid s hk hl hl'
  have hv := s.g.vp
  have hδ := s.pos
  have hr : 1 ≤ r := by linarith [s.hr]
  have hrp : 0 < r := by linarith
  by_contra! hn
  have hlt : (p:ℝ) < V*r^(key K l) := by
    calc
      _ < (1+2*δ)*tag δ j*V*r^(key K j) := (pt hp).2.trans_le ha.high
      _ ≤ (1+2*δ)*(1+2*δ)*V*r^(key K j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (tagRange hδ j).2 (by positivity)) hv.le) (by positivity)
      _ ≤ r*V*r^(key K j) := by
        rw [← sq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s.hsq hv.le) (by positivity)
      _ = V*r^(key K j+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hn) hv.le
  exact hlt.not_ge ((mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hv.le (tagRange hδ l).1) (by positivity)).trans
      ((hb.tag (by omega)).trans (pt hq).1))

include s in
lemma rankParity {i k j l p : ℕ} (hi : i < m) (hk : k < m)
    (hj : 1 ≤ j) (hj' : j ≤ 2*K) (hl : 1 ≤ l) (hl' : l ≤ 2*K)
    (hp : p ∈ (route K m V d δ r i j).pts Y)
    (hq : p ∈ (route K m V d δ r k l).pts Y)
    (he : key K j = key K l) (hz : key K j ≠ 0) (hj0 : j % 2 = 0) : l % 2 = 0 := by
  by_contra hne
  have ha := ((pt hp).2.trans_le (rmid s hi hj hj').high)
  have hb := ((rmid s hk hl hl').tag (he.symm ▸ hz : key K l ≠ 0)).trans (pt hq).1
  rw [tag,ite_eq_left hj0,mul_one,he] at ha
  rw [tag,ite_eq_right hne] at hb
  exact ha.not_ge hb

include s in
lemma apartMid {i k j l p : ℕ} (hi : i < m) (hk : k < m)
    (hj : 1 ≤ j) (hj' : j ≤ 2*K) (hl : 1 ≤ l) (hl' : l ≤ 2*K)
    (hp : p ∈ (route K m V d δ r i j).pts Y)
    (hq : p ∈ (route K m V d δ r k l).pts Y) :
    j = l ∨ (j = 1 ∧ l = 2*K) ∨ (j = 2*K ∧ l = 1) := by
  have he := le_antisymm (rankOrder s hk hi hl hl' hj hj' hq hp)
    (rankOrder s hi hk hj hj' hl hl' hp hq)
  by_cases hz : key K j = 0
  · unfold key at *
    split_ifs at * <;> omega
  have h1 := rankParity s hi hk hj hj' hl hl' hp hq he hz
  have h2 := rankParity s hk hi hl hl' hj hj' hq hp he.symm (by omega)
  left
  unfold key at he
  split_ifs at he <;> omega

include s in
lemma outerOrder {i k c e p : ℕ} (hp : p ∈ (outer d δ m i c).pts Y)
    (hq : p ∈ (outer d δ m k e).pts Y) :
    2*i+c ≤ 2*k+e := by
  have hd : 0 < d := by linarith [s.g.vp,s.g.gap]
  have hδ := s.pos
  have hme : 0 < mesh δ m := by unfold mesh; positivity
  have hle := (pt hp).1.trans_lt (pt hq).2
  simp only [outer] at hle
  have h := (mul_lt_mul_iff_right₀ hd).mp hle
  have h1 : 2*(i:ℝ)+2+c < 2*k+3+e :=
    (mul_lt_mul_iff_left₀ hme).mp (by linarith)
  have h2 : 2*i+2+c < 2*k+3+e := by exact_mod_cast h1
  omega

include s in
lemma bounds {i j p : ℕ} (hi : i < m) (hj : j ≤ 2*K+1)
    (hp : p ∈ (route K m V d δ r i j).pts Y) :
    V * exp (-δ) ≤ p ∧ (D < p ↔ j = 0 ∨ j = 2*K+1) := by
  by_cases hout : j = 0 ∨ j = 2*K+1
  · have hdp : (D:ℝ) < p := by
      rcases hout with rfl | rfl
      · rw [(rend K m V d δ r i).1] at hp
        exact (endpoint s hi (by decide : 0 ≤ 1)).2.1.trans_le (pt hp).1
      · rw [(rend K m V d δ r i).2] at hp
        exact (endpoint s hi (le_refl 1)).2.1.trans_le (pt hp).1
    have hv := mul_le_of_le_one_right s.g.vp.le (Wdg.ex s.g.pos s.g.tiny).2.2.2
    exact ⟨by linarith [s.g.vp,s.g.gap,s.g.low],
      iff_of_true (by exact_mod_cast hdp) hout⟩
  · have ha := rmid s hi (by omega : 1 ≤ j) (by omega)
    have hpd : (p:ℝ) < D := (pt hp).2.trans_le (ha.cap.trans s.g.low)
    have h : p < D := by exact_mod_cast hpd
    exact ⟨ha.frame.min.trans (pt hp).1, iff_of_false h.not_gt hout⟩

include s in
lemma apart {i k j l p : ℕ} (hi : i < m) (hk : k < m)
    (hj : j ≤ 2*K+1) (hl : l ≤ 2*K+1)
    (hp : p ∈ (route K m V d δ r i j).pts Y)
    (hq : p ∈ (route K m V d δ r k l).pts Y) :
    (j = l ∨ (j = 1 ∧ l = 2*K) ∨ (j = 2*K ∧ l = 1)) ∧
    (j = 0 ∨ j = 2*K+1 → i = k) := by
  have hj' := (bounds s hi hj hp).2
  have hl' := (bounds s hk hl hq).2
  by_cases h : D < p
  · suffices j = l ∧ i = k from ⟨Or.inl this.1, fun _ => this.2⟩
    rcases hj'.mp h with rfl | rfl <;> rcases hl'.mp h with rfl | rfl <;>
      simp only [(rend K m V d δ r i).1,(rend K m V d δ r i).2,
        (rend K m V d δ r k).1,(rend K m V d δ r k).2] at hp hq <;>
      have ha := outerOrder s hp hq <;> have hb := outerOrder s hq hp <;> omega
  · exact ⟨apartMid s hi hk (by omega) (by omega) (by omega) (by omega) hp hq,
      fun he => False.elim (h (hj'.mpr he))⟩

include s in
lemma plan : Plan Y N K D m V d δ (route K m V d δ r) := by
  refine ⟨fun i _ => ⟨(rend K m V d δ r i).1,(ribs s.hk m V d δ r i).1⟩,
    fun i _ => ⟨(rend K m V d δ r i).2,(ribs s.hk m V d δ r i).2⟩,?_,
    fun _ hi _ hj hj' => (inside s hi hj hj').2,
    fun _ hi _ hj _ hp => bounds s hi hj hp,
    fun _ hi _ hk _ hj _ hl _ hp hq => apart s hi hk hj hl hp hq⟩
  intro i hi j hj
  by_cases h0 : j = 0
  · subst j
    rw [(rend K m V d δ r i).1,(ribs s.hk m V d δ r i).1]
    exact (endpoint s hi (by decide : 0 ≤ 1)).1
  by_cases he : j = 2*K
  · subst j
    rw [(ribs s.hk m V d δ r i).2,(rend K m V d δ r i).2]
    exact flip (endpoint s hi (le_refl 1)).1
  exact (inside s hi (by omega : 1 ≤ j) (by omega)).1

end GeoBuild

theorem layout {Y N K D m : ℕ} {X V d δ : ℝ} (g : Wdg.Geo Y N D X V d δ)
    (hk : 100 ≤ K) (hd : d = 2^(K-1)*V) (hδ : 0 < δ) (hs : δ*K ≤ 1/12)
    (ht : 4 ≤ d*mesh δ m) (hm : 1 ≤ m) :
    ∃ P, Plan Y N K D m V d δ P := by
  obtain ⟨r,hr,hb,hu,hp⟩ := GeoBuild.ratio hk hδ hs
  have he : V*r^K*(1+2*δ)^3 = d := by rw [mul_assoc, hp, hd, mul_comm]
  have s : GeoBuild.Setup Y N K D m X V d δ r := ⟨g,hk,hm,hδ,ht,hr,hb,hu,he⟩
  exact ⟨_,GeoBuild.plan s⟩

theorem settle {B G : ℕ} {R S L η ε Y X δ : ℝ}
    (hL : 100000000 ≤ L) (hη : 0 < η) (hh : η ≤ 1/100) (hhη : 128 ≤ η*L)
    (hε : 20*η ≤ ε) (hy : L^12 ≤ Y) (hx : Y ≤ 2*X) (hx' : X ≤ Y)
    (hd : 1 ≤ 12*L^2*δ) (hd' : δ ≤ 1/L) (hs : 1 ≤ S) (hs' : S ≤ 20*L)
    (hr : (1/5)*L^3 ≤ R) (hr' : R ≤ L^3)
    (hb : (B:ℝ)*R ≤ (1/2+η)*S*X*δ^2) (hg : Y/(1000000*L^2) ≤ G) :
    ∃ t : ℕ, 0 < t ∧ t ≤ G ∧ (1-ε)*B ≤ 2*(t:ℝ) ∧
      (t:ℝ)*((1+η)*R) ≤ (1-3*η)*S*X*δ^2/4 := by
  have hL0 : 0 < L := by linarith only [hL]
  have hy0 := (pow_pos hL0 12).trans_le hy
  have hx0 : 0 < X := by linarith only [hy0,hx]
  have hr0 : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hs0 : 0 < S := by linarith only [hs]
  have hd0 : 0 < δ := by
    by_contra! h
    linarith only [hd,mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 12*L^2) h]
  let A := S*X*δ^2
  have hA : 0 < A := by unfold A; positivity
  have hbig : L^12 ≤ 288*L^4*A := by
    have h1 := one_le_pow₀ hd (n := 2)
    have h2 := mul_le_mul_of_nonneg_left h1 hx0.le
    have h3 := mul_le_mul_of_nonneg_right hs (show 0 ≤ L^4*X*δ^2 by positivity)
    unfold A
    linarith only [hy,hx,h2,h3]
  have hpay : R ≤ η*A := by
    apply le_of_mul_le_mul_left _ (show 0 < 288*L^4 by positivity)
    have h4 : 3 ≤ L^4 := le_trans (by norm_num : (3:ℝ) ≤ 3^4)
      (pow_le_pow_left₀ (by norm_num) (by linarith only [hL]) _)
    linarith only [mul_le_mul_of_nonneg_left hbig hη.le,
      mul_le_mul_of_nonneg_right hhη (show 0 ≤ L^11 by positivity),
      mul_le_mul_of_nonneg_right h4 (show 0 ≤ L^7 by positivity),
      mul_le_mul_of_nonneg_left hr' (show 0 ≤ L^4 by positivity),pow_pos hL0 7]
  let a := (1-20*η)*(B:ℝ)/2
  let t := max 1 ⌈a⌉₊
  have hf : 0 ≤ 1-20*η := by linarith only [hh]
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hf (Nat.cast_nonneg _)) (by norm_num)
  have ht : 0 < t := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hat : a ≤ t := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hta : (t:ℝ) ≤ a+1 := by
    rw [show t = max 1 ⌈a⌉₊ from rfl, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith only [ha]) (Nat.ceil_lt_add_one ha).le
  have low : (1-ε)*B ≤ 2*(t:ℝ) := by
    unfold a at hat
    linarith only [hat,mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (α:=ℝ) B)]
  have high : (t:ℝ)*((1+η)*R) ≤ (1-3*η)*A/4 := by
    have hb' : a*R ≤ (1-18*η)*A/4 := by
      have h1 := mul_le_mul_of_nonneg_left hb hf
      unfold a A
      linarith only [h1,mul_nonneg (sq_nonneg η) hA.le]
    have htr : (t:ℝ)*R ≤ (1-14*η)*A/4 := by
      linarith only [hb',mul_le_mul_of_nonneg_right hta hr0.le,hpay]
    linarith only [htr,mul_le_mul_of_nonneg_left htr hη.le,
      mul_nonneg (sq_nonneg η) hA.le,mul_pos hη hA]
  have cap : (t:ℝ) ≤ Y/(1000000*L^2) := by
    have upper : A * L ≤ 20*Y := by
      have hδ := (le_div_iff₀ hL0).mp hd'
      have hl2 := pow_le_pow_left₀ (mul_pos hd0 hL0).le hδ 2
      have h1 := mul_le_mul hs' hx' hx0.le (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ δ^2 * L by positivity)
      unfold A
      linarith only [h2,mul_le_mul_of_nonneg_left hl2 hy0.le]
    have htr : (t:ℝ)*L^3 ≤ 5*A/4 := by
      linarith only [high, mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) t),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (mul_pos hη hr0).le,mul_pos hη hA]
    have hlt : (25000000:ℝ) ≤ L^2 := le_trans (by norm_num : (25000000:ℝ) ≤ 100000000^2)
      (pow_le_pow_left₀ (by norm_num) hL _)
    apply (le_div_iff₀ (by positivity : 0 < 1000000*L^2)).mpr
    linarith only [upper,mul_le_mul_of_nonneg_right htr hL0.le,
      mul_le_mul_of_nonneg_left hlt (show 0 ≤ (t:ℝ)*L^2 by positivity)]
  refine ⟨t,ht,Nat.cast_le.mp (cap.trans hg),low,?_⟩
  unfold A at high
  linarith only [high]

theorem geomReady {Y N K m : ℕ} {η : ℝ} (hk : 100 ≤ K) (hy : Y = 8^K) (he : Even N)
    (hl : 100000000 ≤ log Y) (hlη : 128 ≤ η*log Y) (hm : (m:ℝ) ≤ log Y)
    (hs : (log Y ^ 11)^4 ≤ Y) (hlo : (Y:ℝ)*(1+1/(2*log Y)) ≤ N)
    (hhi : (N:ℝ) ≤ Y*(1+1/log Y)) :
    let X := N/2
    let D := (2^(K-1)*X-1).sqrt+1
    let d := Real.sqrt ((2:ℝ)^(K-1)*X)
    let V := (X:ℝ)/d
    let δ := Real.log ((N:ℝ)/Y)/6
    Geo Y N D X V d δ ∧ 20*N ≤ 21*Y ∧ (K:ℝ) ≤ log Y ∧ d = 2^(K-1)*V ∧
      0 < δ ∧ δ*K ≤ 1/12 ∧ δ ≤ η ∧ 4 ≤ d*mesh δ m ∧ 2*D < X ∧
      2^(K-1)*X ≤ D^2 ∧ D^2 < 2^K*X ∧ (D-1)^2 < 2^(K-1)*X := by
  intro X D d V δ
  have yp : 0 < Y := by rw [hy]; positivity
  have yr : (0:ℝ) < Y := Nat.cast_pos.mpr yp
  have lp : 0 < log Y := by linarith only [hl]
  have yn : Y ≤ N := by
    exact_mod_cast ((le_mul_of_one_le_right yr.le
      (show 1 ≤ 1 + 1/(2*log Y) by exact le_add_of_nonneg_right (by positivity))).trans hlo)
  have near : 20*N ≤ 21*Y := by
    have hq := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 20)
      (show 20 ≤ log Y by linarith only [hl])
    have hh := mul_le_mul_of_nonneg_left hq yr.le
    exact_mod_cast (show 20*(N:ℝ) ≤ 21*Y by linarith only [hhi,hh])
  have narrow : (Y:ℝ)*(1+1/(log Y)^2) ≤ N := by
    apply le_trans _ hlo
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (one_div_le_one_div_of_le (by positivity) (by nlinarith only [hl])) _) yr.le
  have g : Geo Y N D X V d δ :=
    Wdg.geometry (by omega : 4 ≤ K) hy le_rfl (by omega) yn (by omega)
      (by linarith only [hl]) he narrow
  have hK : 2*(K:ℝ) ≤ log Y := by
    have h8 : 2 ≤ log 8 := by
      rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_gt_d9]
    rw [hy,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,mul_comm 2]
    exact mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg _)
  have dp : 0 < d := by linarith only [g.gap,g.wide]
  have ds : d^2 = (2:ℝ)^(K-1)*X := Real.sq_sqrt (by positivity)
  have deq : d = 2^(K-1)*V := by
    apply mul_right_cancel₀ dp.ne'
    rw [← sq,ds,mul_assoc,g.prod]
  have hδ : 0 < δ := by
    by_contra! bad
    have ht := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 12*(log Y)^2) bad
    linarith only [ht,g.lower]
  have hu : δ * log Y ≤ 1/6 := by
    have hp : 0 < (N:ℝ)/Y := div_pos (Nat.cast_pos.mpr (yp.trans_le yn)) yr
    have hn : (N:ℝ)/Y ≤ 1+1/log Y := (div_le_iff₀ yr).mpr (by rw [mul_comm]; exact hhi)
    have hh : log ((N:ℝ)/Y) ≤ 1/log Y := by
      linarith only [Real.log_le_sub_one_of_pos hp,hn]
    have ht := (le_div_iff₀ lp).mp hh
    unfold δ
    linarith only [ht]
  refine ⟨g,near,by linarith only [hK,lp],deq,hδ,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hK hδ.le,hu]
  · exact le_of_mul_le_mul_right (by linarith only [hu,hlη]) lp
  · have hv : (log Y)^11 ≤ V/2 :=
      le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by linarith only [g.wide]) (hs.trans g.big)
    have hd : 96*(log Y)^3 ≤ d := by
      calc
        _ ≤ log Y*(log Y)^3 := mul_le_mul_of_nonneg_right (by linarith only [hl]) (by positivity)
        _ = (log Y)^4 := by ring
        _ ≤ (log Y)^11 := pow_le_pow_right₀ (by linarith only [hl]) (by decide)
        _ ≤ d := by linarith only [hv,g.gap,g.wide]
    rw [mesh,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hd hδ.le,
      mul_le_mul_of_nonneg_left g.lower lp.le,hm,hl]
  · have hprod := mul_le_mul_of_nonneg_right g.wide dp.le
    rw [g.prod] at hprod
    exact_mod_cast (show 2*(D:ℝ) < X by linarith only [g.high,hprod,g.wide,g.gap])
  · have h1 := pow_le_pow_left₀ dp.le g.low 2
    rw [ds] at h1
    exact_mod_cast h1
  · have hd : 100 ≤ d := by linarith only [g.wide,g.gap]
    have hh : (D:ℝ)^2 < 2*d^2 := by
      nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg D) g.high 2,hd]
    rw [ds,← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ K)] at hh
    exact_mod_cast hh
  · have hx : 0 < X := Nat.cast_pos (α := ℝ) |>.mp (g.prod ▸ (mul_pos g.vp dp))
    have hp : 0 < 2^(K-1)*X := by positivity
    unfold D
    rw [Nat.add_sub_cancel]
    exact (Nat.sqrt_le' _).trans_lt (by omega)

theorem cover {Y N D : ℕ} {X V d δ : ℝ} (g : Geo Y N D X V d δ) :
    (Lad.fine N).filter (fun x => ¬x.Prime ∧ D < x/x.minFac) = endpoint N D V δ := by
  unfold endpoint Lad.fine
  symm
  apply filter_true_of_mem
  intro x hx
  simp only [mem_filter] at hx
  have h : N < x.minFac^3 := hx.1.1.2.2
  have hp : 0 < (x.minFac:ℝ) := Nat.cast_pos.mpr (Nat.minFac_pos x)
  have hv : V*exp (-δ) ≤ x.minFac := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hp.le
    rw [g.cube]
    exact_mod_cast h.le
  rw [Real.log_le_iff_le_exp (div_pos g.vp hp),div_le_iff₀ hp,mul_comm (exp δ)]
  rwa [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hv

theorem taylor {δ : ℝ} (h : 0 ≤ δ) : δ + exp (-δ) - 1 ≤ δ^2/2 := by
  let F := fun x : ℝ => x^2/2 - (x + exp (-x) - 1)
  have hF : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · unfold F
      fun_prop
    · unfold F
      fun_prop
    · intro x _
      have hd := ((((hasDerivAt_id' x).pow 2).div_const 2).sub
        (((hasDerivAt_id' x).add (hasDerivAt_id' x).neg.exp).sub_const 1))
      rw [show deriv F x = _ from hd.deriv]
      norm_num
      linarith only [add_one_le_exp (-x)]
  have hf := hF (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
  simpa [F] using hf

private theorem rowCount (m : ℕ) :
    (∑ i ∈ range m, ((m:ℝ) - i)) = (m:ℝ)*(m+1)/2 := by
  have h : (∑ i ∈ range m, (i:ℝ)) = m*((m:ℝ)-1)/2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,h]
  ring

theorem charge {m : ℕ} {X V d δ η : ℝ} (hv : 0 < V) (hd : 0 < d) (hx : V*d = X)
    (hs : 0 < δ) (he : δ ≤ η) (he' : η ≤ 1/100) (hm : 4 ≤ η*m) :
    (1-2*η)*X*δ^2/4 ≤ ∑ i ∈ range m, area V d δ m i := by
  have hη := hs.trans_le he
  have hX : 0 < X := hx ▸ mul_pos hv hd
  have hp : 0 < mesh δ m := by unfold mesh; positivity
  have hmesh : δ = ((m:ℝ)+2)*mesh δ m := by
    unfold mesh
    rw [mul_div_cancel₀ _ (by positivity : (m:ℝ)+2 ≠ 0)]
  have bound (i : ℕ) (hi : i ∈ range m) :
      ((1-δ) * X * (mesh δ m)^2 / 2) * ((m:ℝ) - i) ≤ area V d δ m i := by
    have him : (i:ℝ) < m := Nat.cast_lt.mpr (mem_range.mp hi)
    have hh : δ - ((i:ℝ)+2)*mesh δ m = ((m:ℝ)-i)*mesh δ m := by
      linarith only [hmesh]
    have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (δ - ((i:ℝ)+2)*mesh δ m))
      (exp_pos (-δ)).le
    rw [← exp_add, show -δ + (δ - ((i:ℝ)+2)*mesh δ m) = -(((i:ℝ)+2)*mesh δ m) by ring] at ht
    rw [hh] at ht
    have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (-δ))
      (mul_pos (sub_pos.mpr him) hp).le
    have h₂ : (1-δ)*((m:ℝ)-i)*mesh δ m ≤
        exp (-(((i:ℝ)+2)*mesh δ m)) - exp (-δ) := by linarith only [ht,h₁]
    have ho : (outer d δ m i 0).len = d*mesh δ m/2 := by
      simp only [outer,Band.len,Nat.cast_zero]
      ring
    unfold area
    rw [ho,← hx]
    simp only [inner,Band.len]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hv.le)
      (show 0 ≤ d*mesh δ m/2 by positivity)]
  apply le_trans _ (sum_le_sum bound)
  rw [← mul_sum,rowCount]
  have ratio : (1-η)*((m:ℝ)+2)^2 ≤ (m:ℝ)*(m+1) := by
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ (m:ℝ)+1 by positivity),
      hη,Nat.cast_nonneg (α:=ℝ) m,hm]
  have low : (1-2*η) * ((m:ℝ)+2)^2 ≤ (1-δ)*(m:ℝ)*(m+1) := by
    have h₁ : 1-2*η ≤ (1-δ)*(1-η) := by linarith only [he,mul_pos hs hη]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ((m:ℝ)+2)),
      mul_le_mul_of_nonneg_left ratio (by linarith only [he,he'] : 0 ≤ 1-δ)]
  conv_lhs => rw [hmesh]
  linarith only [mul_le_mul_of_nonneg_right low (show 0 ≤ X * (mesh δ m)^2 by positivity)]

section
variable {Y N K D m : ℕ} {X V d δ η : ℝ} {P : ℕ → ℕ → Band}

private lemma partialScale {A B M L H R F y t s : ℝ} (ha : 0 ≤ A) (hm : 1 ≤ M)
    (ht : 0 ≤ t) (hc : t ≤ s) (hl : 0 ≤ L) (hh : 0 ≤ H) (hf : 0 ≤ F)
    (hb : 3*M*A ≤ 2*B) (hr : (1/5)*L^3 ≤ R)
    (h : H*B*y ≤ t*((3/10)*L^3)+F) : H*A*y ≤ s*R/M + F := by
  have hp : 0 < M := by linarith
  have hM : 0 ≤ s := ht.trans hc
  have hR : 0 ≤ R := le_trans (by positivity) hr
  by_cases hy : 0 ≤ y
  · have hb' := mul_le_mul_of_nonneg_right hb (mul_nonneg hh hy)
    rw [← sub_le_iff_le_add,le_div_iff₀ hp]
    linarith only [hb',h,mul_le_mul_of_nonneg_right hr ht,mul_le_mul_of_nonneg_right hc hR,
      mul_le_mul_of_nonneg_right hm hf,hf]
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hh ha) (le_of_not_ge hy))
    (by positivity)

private theorem face_area (pl : Plan Y N K D m V d δ P) {i j : ℕ}
    (hi : i < m) (hj : j = 0 ∨ j = 2*K) :
    area V d δ m i = (P i j).len * (P i (j+1)).len := by
  rcases hj with rfl|rfl
  · rw [(pl.first i hi).1,(pl.first i hi).2]
    exact mul_comm _ _
  · rw [(pl.last i hi).1,(pl.last i hi).2]
    simp only [area,Band.len,outer,Nat.cast_one,Nat.cast_zero]
    ring

private def flowZ (Y N m : ℕ) (V d δ : ℝ) (P : ℕ → ℕ → Band)
    (S : Set ℕ) (j : ℕ) :=
    ∑ i ∈ range m, sg N * area V d δ m i * density Y (P i j) S

private theorem cross (g : Geo Y N D X V d δ) (pl : Plan Y N K D m V d δ P)
    (hh : 128 ≤ η*log Y) (hl : 10000 ≤ log Y) (he : η ≤ 1)
    (hn : Nice Y N) (hm : 1 ≤ m) (hp : 0 < η)
    {j : ℕ} (hj : j ≤ 2*K) (S T : Set ℕ) :
    flowZ Y N m V d δ P S j - flowZ Y N m V d δ P T (j+1) ≤
    (bill (whole Y N m P j) S T:ℝ)*((1+η)*rate X V d) +
    m*(2*log Y*(Y/(log Y)^12)) := by
  let R := (1+η)*rate X V d
  let F := 2*log Y*(Y/(log Y)^12)
  let B : ℝ := bill (whole Y N m P j) S T
  unfold flowZ
  rw [← sum_sub_distrib]
  by_cases h : j = 0 ∨ j = 2*K
  · rw [← outerSum pl h S T,Nat.cast_sum,sum_mul]
    rw [← show (∑ _ ∈ range m, F) = m*(2*log Y*(Y/(log Y)^12)) by simp [F]]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    rw [← mul_sub,face_area pl hi' h]
    exact cell g hn (pl.valid i hi' j hj) S T (tips g pl hh hl he hi' h)
  have hM : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm' : (0:ℝ) < m := by linarith
  have hL : 0 ≤ log Y := by linarith
  have hr := (prices g hl).1
  have hr' : (1/5)*(log Y)^3 ≤ R := hr.trans (le_mul_of_one_le_left (by linarith [pow_nonneg hL 3]) (by linarith))
  have heq : (∑ _ ∈ range m, (B*R/m+F)) = B*R+m*F := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_add,mul_div_cancel₀ _ hm'.ne']
  refine le_trans ?_ heq.le
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have hh' := pl.valid i hi' j hj
  have hh0 := pl.valid i hi' 0 (by omega)
  have har : 0 ≤ area V d δ m i := by
    rw [face_area pl hi' (Or.inl rfl : 0 = 0 ∨ 0 = 2*K)]
    exact mul_nonneg (sub_nonneg.mpr hh0.al.le) (sub_nonneg.mpr hh0.bl.le)
  have ht : (toll Y N (P i j) (P i (j+1)) S T : ℝ) ≤ B := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro e he'
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,(mem_filter.mp he').1⟩,(mem_filter.mp he').2⟩
  rw [← mul_sub]
  exact partialScale har hM (Nat.cast_nonneg _) ht hL (zero_le_one.trans (tone g))
    (show 0 ≤ F by unfold F; positivity) (by rw [← mul_assoc 2]; exact pl.enough i hi' j (by omega) (by omega)) hr'
    (cell g hn hh' S T (weigh g hh'))
end

section
variable {Y N K D m : ℕ} {X V d δ η : ℝ} {P : ℕ → ℕ → Band}

private theorem deposit (g : Geo Y N D X V d δ) (pr : Kind Y)
    {A B : Band} (h : Valid Y N A B) :
    sg N * (A.len * B.len) ≤ sg N * (A.len * B.len) * density Y A Set.univ +
      sg N * (Y/(log Y)^12) := by
  have sa : 0 < A.len := sub_pos.mpr h.al
  have sb : 0 < B.len := sub_pos.mpr h.bl
  have ss := zero_le_one.trans (tone g)
  have ay : A.lo * B.len ≤ Y := by
    have aa : 0 ≤ A.lo := by linarith [h.a]
    have ab : A.lo*B.len ≤ A.hi*B.hi :=
      mul_le_mul h.al.le (show B.len ≤ B.hi by unfold Band.len; linarith [h.b]) sb.le
        (aa.trans h.al.le)
    have ne : (N:ℝ) ≤ 2*Y := by exact_mod_cast (show N ≤ 2*Y by have := g.zn; omega)
    linarith [h.uu]
  have ha := (abs_le.mp (pr _ _ h.a h.ay h.al.le h.au h.ayu)).1
  change -(A.lo/log Y^12) ≤ (∑ p ∈ A.pts Y, log p) - A.len at ha
  have hlog : 0 ≤ log Y := by linarith [g.large]
  have hy := div_le_div_of_nonneg_right ay (show 0 ≤ log Y^12 by positivity)
  have res : A.len * B.len ≤ B.len * (∑ p ∈ A.pts Y, log p) + Y/log Y^12 := by
    simp only [div_eq_mul_inv] at ha hy ⊢
    linarith only [hy,mul_le_mul_of_nonneg_right ha sb.le]
  rw [density]
  simp only [Set.mem_univ,filter_true]
  rw [show sg N * (A.len * B.len) * ((∑ p ∈ A.pts Y, log p) / A.len) =
      sg N * (B.len * (∑ p ∈ A.pts Y, log p)) by field_simp]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left res ss

private theorem depositSum (g : Geo Y N D X V d δ) (pr : Kind Y)
    (pl : Plan Y N K D m V d δ P) :
    sg N * (∑ i ∈ range m, area V d δ m i) ≤ flowZ Y N m V d δ P Set.univ 0 +
    m*(sg N * (Y/(log Y)^12)) := by
  unfold flowZ
  rw [mul_sum,← show (∑ _ ∈ range m, sg N * (Y/(log Y)^12)) =
    m*(sg N * (Y/(log Y)^12)) by simp,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [face_area pl hi' (Or.inl rfl : 0 = 0 ∨ 0 = 2*K)]
  exact deposit g pr (pl.valid i hi' _ (by omega))

end

private theorem spare {L S X Y m K η δ : ℝ}
    (hl : 10000 ≤ L) (hs : 1 ≤ S) (hy : 0 ≤ Y) (hx : Y ≤ 2*X)
    (hk : K ≤ L) (hm : m ≤ L) (hm' : 0 ≤ m) (hh : 128 ≤ η*L)
    (hd : 1 ≤ 12*L^2*δ) :
    m*(S*(Y/L^12)) + (2*K+1)*(m*(2*L*(Y/L^12))) ≤ η*S*X*δ^2/4 := by
  have lp : 1 ≤ L := by linarith
  have l0 : 0 < L := by linarith
  have X0 : 0 ≤ X := by linarith
  have S0 : 0 ≤ S := by linarith
  have a : 2*K+1 ≤ 3*L := by linarith
  have b : m*S + (2*K+1)*(m*(2*L)) ≤ 7*L^3*S := by
    have b1 := mul_le_mul a (mul_le_mul_of_nonneg_right hm (show 0 ≤ 2*L by positivity))
      (by positivity) (by positivity)
    have b2 := mul_le_mul_of_nonneg_right (hm.trans (show L ≤ L^3 by simpa using pow_le_pow_right₀ lp (by decide : 1 ≤ 3))) S0
    linarith only [b1,b2,mul_le_mul_of_nonneg_left hs (show 0 ≤ L^3 by positivity)]
  have d2 := pow_le_pow_left₀ zero_le_one hd 2
  have big : 10000*L^3 ≤ L^7 := by
    have hl4 : 10000 ≤ L^4 := hl.trans (by simpa using pow_le_pow_right₀ lp (by decide : 1 ≤ 4))
    linarith only [mul_le_mul_of_nonneg_right hl4 (show 0 ≤ L^3 by positivity)]
  have dd : 56 * L^3 ≤ η * δ^2 * L^12 := by
    have hu := mul_le_mul hh d2 (by norm_num) (by linarith)
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ L^7 by positivity),big,
      pow_nonneg l0.le 3]
  rw [show m*(S*(Y/L^12)) + (2*K+1)*(m*(2*L*(Y/L^12))) =
    (m*S + (2*K+1)*(m*(2*L)))*(Y/L^12) by ring]
  apply le_trans (mul_le_mul_of_nonneg_right b (show 0 ≤ Y/L^12 by positivity))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right dd (show 0 ≤ S*X by positivity),
    mul_le_mul_of_nonneg_left hx (show 0 ≤ L^3*S by positivity)]

private theorem fullCut {Y N K D m t : ℕ} {X V d δ η : ℝ} {P : ℕ → ℕ → Band}
    (g : Geo Y N D X V d δ) (pl : Plan Y N K D m V d δ P)
    (hl : 10000 ≤ log Y) (hh : 128 ≤ η*log Y) (he : η ≤ 1/100)
    (hδ : 0 < δ) (hd : δ ≤ η) (hn : Nice Y N) (pr : Kind Y)
    (hk : (K:ℝ) ≤ log Y) (hm : 1 ≤ m) (hm' : (m:ℝ) ≤ log Y) (hmη : 4 ≤ η*m)
    (ht : (t:ℝ)*((1+η)*rate X V d) ≤ (1-3*η)*sg N*X*δ^2/4)
    (U : ℕ → Set ℕ) (hu : U 0 = Set.univ) (hemp : U (2*K+1) = ∅) :
    t ≤ ∑ j ∈ range (2*K+1), bill (whole Y N m P j) (U j) (U (j+1)) := by
  let f (j : ℕ) := flowZ Y N m V d δ P (U j) j
  let C (j : ℕ) := bill (whole Y N m P j) (U j) (U (j+1))
  let R := (1+η)*rate X V d
  have hp := hδ.trans_le hd
  have hy : (Y:ℝ) ≤ 2*X := (Nat.cast_le.mpr g.nz : (Y:ℝ) ≤ N).trans_eq g.half
  have hsum : (∑ j ∈ range (2*K+1), (f j - f (j+1))) ≤
      ∑ j ∈ range (2*K+1), ((C j:ℝ)*R + m*(2*log Y*(Y/(log Y)^12))) :=
    sum_le_sum fun j hj => cross g pl hh hl (by linarith) hn hm hp
      (Nat.le_of_lt_succ (mem_range.mp hj)) _ _
  have hz : f (2*K+1) = 0 := by simp [f,hemp,flowZ,density]
  rw [sum_range_sub',hz,sub_zero,sum_add_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul] at hsum
  push_cast at hsum
  have hde := depositSum g pr pl
  rw [← hu] at hde
  have hcharge := charge g.vp (by linarith [g.vp,g.gap] : 0 < d) g.prod hδ hd he hmη
  have hE := spare hl (tone g) (Nat.cast_nonneg Y) hy hk hm' (Nat.cast_nonneg _) hh g.lower
  have hR : 0 < R := mul_pos (by linarith) (logs g g.pos le_rfl le_rfl g.pos le_rfl).1
  apply Nat.cast_le (α := ℝ) |>.mp
  change (t:ℝ) ≤ ((∑ j ∈ range (2*K+1), C j:ℕ):ℝ)
  rw [Nat.cast_sum]
  apply le_of_mul_le_mul_right _ hR
  change (t:ℝ)*R ≤ _ at ht
  change _ ≤ f 0 + _ at hde
  linarith only [ht,hsum,hde,hE,mul_le_mul_of_nonneg_left hcharge (zero_le_one.trans (tone g))]

private lemma sg_top {Y N : ℕ} (hy : 1024 ≤ Y) (hl : 100 ≤ log Y) (hn : Y ≤ N)
    (hu : N ≤ 2*Y) : sg N ≤ 20*log Y := by
  let F := (Icc 3 N).filter Nat.Prime
  let f (p : ℕ) := 1-1/((p:ℝ)-1)^2
  have hf (p : ℕ) (hp : p ∈ F) : 0 ≤ f p ∧ f p ≤ 1 := by
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    have h1 : 1 ≤ ((p:ℝ)-1)^2 := by nlinarith
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith)),sub_le_self _ (by positivity)⟩
  have he : sg N = 2 * (∏ p ∈ F, f p) * Ladder.sigma N := by
    rw [sg,prod_mul_distrib,← prod_filter,← mul_assoc,filter_filter]
    rfl
  have h := Ladder.sigma_bound hy hl hn hu
  rw [he]
  have hc := prod_le_one₀ (s := F) (f := f) (fun p hp => (hf _ hp).1) (fun p hp => (hf _ hp).2)
  linarith only [mul_le_mul_of_nonneg_right hc (zero_le_one.trans h.1),h.2]

private lemma primeRoom {Y N : ℕ} (hy : 1024 ≤ Y) (hl : 100000 ≤ log Y)
    (hn : Y ≤ N) (hu : 20*N ≤ 21*Y) (he : Even N) (hs : (log Y)^4 ≤ Y)
    (hh : N ∉ Ladder.holes (7*Y/8)) :
    (Y:ℝ)/(1000000*(log Y)^2) ≤ ((Lad.gold N).card:ℝ) := by
  apply Ladder.many_gold hy hl hn hu he hs
  by_contra! hw
  exact hh (mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (by omega),he,by omega,by omega⟩,hw⟩)

private lemma delta_hi {Y N : ℕ} (hy : 1024 ≤ Y) (hl : 100 ≤ log Y) (hn : Y ≤ N)
    (hu : (N:ℝ) ≤ Y*(1+1/log Y)) : log ((N:ℝ)/Y)/6 ≤ 1/log Y := by
  have y : (0:ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have p : (0:ℝ) < N := y.trans_le (Nat.cast_le.mpr hn)
  have h := (div_le_iff₀ y).mpr (hu.trans_eq (mul_comm _ _))
  linarith only [h,log_le_sub_one_of_pos (div_pos p y),one_div_pos.mpr (by linarith : 0 < log Y)]

private def winner (K N : ℕ) (ε : ℝ) :=
  let X := N/2
  let F := Lad.fine N
  ∃ D : ℕ, 2*D < X ∧ 2^(K-1)*X ≤ D^2 ∧ D^2 < 2^K*X ∧ (D-1)^2 < 2^(K-1)*X ∧
    ∃ (S T : Finset ℕ) (t : ℕ), S ⊆ F ∧ T ⊆ F ∧ Disjoint S T ∧
    (∀ d ∈ Icc 1 D, (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card) ∧
    0 < t ∧ (S.filter Nat.Prime).card = t ∧ (T.filter Nat.Prime).card = 0 ∧
    S.card = (K+1)*t ∧ T.card = S.card ∧
    (1-ε)*((F.filter fun x => ¬x.Prime ∧ D < x/x.minFac).card:ℝ) ≤ 2*(t:ℝ)

private theorem wins {Y K m : ℕ} {ε η : ℝ}
    (hk : 100 ≤ K) (hy : Y = 8^K) (hY : 1024 ≤ Y)
    (hl : 100000000 ≤ log Y) (hη : 0 < η) (hs : η ≤ 1/100) (hh : 128 ≤ η*log Y)
    (hε : 20*η ≤ ε) (hm : 1 ≤ m) (hm' : (m:ℝ) ≤ log Y) (hmη : 4 ≤ η*m)
    (hpow : (log Y ^ 11)^4 ≤ Y) (hp : Kind Y)
    (hc : ∀ {N D : ℕ} {X V d δ : ℝ}, Geo Y N D X V d δ → Nice Y N →
      |((endpoint N D V δ).card:ℝ)*log V*log d*log X-sg N*X*(δ+exp (-δ)-1)| ≤ η*sg N*X*δ^2)
    (N : ℕ) (he : Even N)
    (hlo : (Y:ℝ)*(1+1/(2*log Y)) ≤ N) (hhi : (N:ℝ) ≤ Y*(1+1/log Y))
    (hn : Nice Y N) (ht : N ∉ Ladder.holes (7*Y/8)) : winner K N ε := by
  let X := N/2
  let D := (2^(K-1)*X-1).sqrt+1
  let d := Real.sqrt ((2:ℝ)^(K-1)*X)
  let V := (X:ℝ)/d
  let δ := log ((N:ℝ)/Y)/6
  obtain ⟨g,hu,hkl,hd,hδ,hkδ,hηδ,hmδ,h1,h2,h3,h4⟩ :=
    geomReady hk hy he hl hh hm' hpow hlo hhi
  change Geo Y N D X V d δ at g
  obtain ⟨P,pl⟩ := layout g hk hd hδ hkδ hmδ hm
  have h10 : 10000 ≤ log Y := by linarith
  have hpow' (a : ℕ) (ha : a ≤ 44) : log Y ^ a ≤ Y := by
    rw [← pow_mul] at hpow
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ log Y) ha).trans hpow
  have hmG := primeRoom hY (by linarith) g.nz hu he (hpow' 4 (by decide)) ht
  have hyx := (Nat.cast_le.mpr g.nz : (Y:ℝ) ≤ N).trans_eq g.half
  have hxy : (X:ℝ) ≤ Y := by exact_mod_cast (show X ≤ Y by unfold X; omega)
  have hb : ((endpoint N D V δ).card:ℝ) * rate X V d ≤
      (1/2+η)*sg N*X*δ^2 := by
    have hc1 := (abs_le.mp (hc g hn)).2
    have hc2 := mul_le_mul_of_nonneg_left (taylor g.pos)
      (mul_nonneg (zero_le_one.trans (tone g)) (cap g).2.2.le)
    unfold rate
    linarith only [hc1,hc2]
  have hhδ := delta_hi hY (by linarith) g.nz hhi
  have hx := sg_top hY (by linarith) g.nz (by omega)
  obtain ⟨t,ht1,htg,htb,htw⟩ := settle hl hη hs hh hε (hpow' 12 (by decide)) hyx hxy g.lower hhδ
    (tone g) hx (prices g h10).1 (prices g h10).2 hb hmG
  have cut := fullCut g pl h10 hh hs hδ hηδ hn hp hkl hm hm' hmη htw
  obtain ⟨S,T,hS,hT,hst,heq,hsz,htz,hsg,htg'⟩ :=
    dispatch g (by omega) h1 pl htg cut
  refine ⟨D,h1,h2,h3,h4,S,T,t,hS,hT,hst,heq,ht1,hsg,htg',hsz,htz.trans hsz.symm,?_⟩
  rw [cover g]
  exact htb

private theorem endCost {Y L ε : ℝ} (hy : 0 ≤ Y) (hl : 1 ≤ L) (he : 2 ≤ ε*L) :
    Y/L^12 + Y/L^(1+1) ≤ ε*Y/L := by
  have hL : 0 < L := by linarith
  have h := div_le_div_of_nonneg_left hy (pow_pos hL 2)
    (pow_le_pow_right₀ hl (by decide : 2 ≤ 12))
  apply le_trans (add_le_add_left h (Y/L^(1+1)))
  rw [show (1:ℕ)+1=2 by rfl,← add_div,div_le_div_iff₀ (by positivity) hL]
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ Y*L by positivity)]

private theorem done : (open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ K : ℕ, k₀ ≤ K → 4 ≤ K →
let Y : ℕ := 8^K
let L := Real.log Y
let J := (Finset.Ico Y (2*Y)).filter fun (N : ℕ) =>
 Even N ∧ Y*(1+1/(2*L)) ≤ (N:ℝ) ∧ (N:ℝ) ≤ Y*(1+1/L)
let good := fun N : ℕ =>
 let X := N/2
 let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
 let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
 let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
 ∃ D : ℕ, 2*D < X ∧ 2^(K-1)*X ≤ D^2 ∧ D^2 < 2^K*X ∧ (D-1)^2 < 2^(K-1)*X ∧
 let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
 let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
  (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
 let B := (F.filter fun x => ¬x.Prime ∧ D < x/x.minFac).card
 ∃ (S T : Finset ℕ) (t : ℕ), S ⊆ F ∧ T ⊆ F ∧ Disjoint S T ∧
  same S T ∧ 0 < t ∧ G S = t ∧ G T = 0 ∧ S.card = (K+1)*t ∧ T.card = S.card ∧
 (1-ε)*B ≤ 2*(t:ℝ)
((@Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J).card:ℝ) ≤ ε*Y/L) := by
  intro ε hε
  let η := min (ε/20) (1/100)
  have hη : 0 < η := by unfold η; positivity
  have he : 20*η ≤ ε := by linarith only [show η ≤ ε/20 from min_le_left _ _]
  have hs : η ≤ 1/100 := min_le_right _ _
  obtain ⟨m,hm⟩ := exists_nat_gt (4/η)
  have hm1 : 1 ≤ m := by
    have h := (show (0:ℝ) < m from lt_trans (by positivity) hm)
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp h)
  have hmη : 4 ≤ η*m := by rw [mul_comm]; exact (div_lt_iff₀ hη).mp hm |>.le
  obtain ⟨ρ,hρ,cost⟩ := Wdg.cost η hη
  obtain ⟨y₀,dy⟩ := Conjectures.TriangleLogSaving.Dc04 12 (by decide)
  have yp := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (8:ℕ))
  have lg : Tendsto (fun K : ℕ => log ((8^K:ℕ):ℝ)) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp yp
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (100:ℕ)).and
    ((yp.eventually (eventually_ge_atTop (max y₀ 1024))).and
     ((lg.eventually (eventually_ge_atTop (max (max 100000000 (m:ℝ)) (128/η)))).and
      ((yp.eventually (Wdg.scales 11)).and ((yp.eventually Wdg.prime).and
       ((yp.eventually (Wdg.abundant ρ hρ)).and (yp.eventually (Ladder.exceptional 1))))))))
  refine ⟨k₀,?_⟩
  intro K hK _ Y L J good
  obtain ⟨hk,hy,hl,hsc,hp,ha,hex⟩ := hk₀ K hK
  obtain ⟨hy₀,hY⟩ := max_le_iff.mp hy
  change 1024 ≤ Y at hY
  change max (max 100000000 (m:ℝ)) (128/η) ≤ L at hl
  obtain ⟨hlm,hlη⟩ := max_le_iff.mp hl
  obtain ⟨hl',hm'⟩ := max_le_iff.mp hlm
  have hh : 128 ≤ η*L := by rw [mul_comm]; exact (div_le_iff₀ hη).mp hlη
  have hL : 0 < L := by linarith
  have hel : 2 ≤ ε*L := by linarith only [hh,mul_le_mul_of_nonneg_right he hL.le]
  let A := @Finset.filter ℕ (fun N => ¬Nice Y N) (fun _ => Classical.propDecidable _)
    ((Ico Y (2*Y)).filter Even)
  let B := Ladder.holes (7*Y/8)
  let bad := @Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J
  have ha' : (A.card:ℝ) ≤ (Y:ℝ)/L^12 := dy Y hy₀ hY
  have hb' : (B.card:ℝ) ≤ (Y:ℝ)/L^(1+1) := hex
  have sub : bad ⊆ A ∪ B := by
    intro N hN
    obtain ⟨hJ,hbad⟩ := (@Finset.mem_filter ℕ (fun N => ¬good N)
      (fun _ => Classical.propDecidable _) J N).mp hN
    obtain ⟨hi,hev,hlo,hhi⟩ := mem_filter.mp hJ
    rw [mem_union]
    by_contra! hne
    have nice : Nice Y N := by
      by_contra h
      exact hne.1 ((@Finset.mem_filter ℕ (fun N => ¬Nice Y N)
        (fun _ => Classical.propDecidable _) ((Ico Y (2*Y)).filter Even) N).mpr
          ⟨mem_filter.mpr ⟨hi,hev⟩,h⟩)
    apply hbad
    apply wins hk (rfl : Y = 8^K) hY hl' hη hs hh he hm1 hm' hmη hsc.2 hp _ N hev hlo hhi nice hne.2
    intro N D X V d δ g hn
    exact cost g (ha.2 g hn) _ g.pos le_rfl
  have hcard : (bad.card:ℝ) ≤ (A.card:ℝ) + (B.card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_union_le A B)
  exact (hcard.trans (add_le_add ha' hb')).trans
    (endCost (Nat.cast_nonneg Y) (by linarith) hel)

end Zt
end

theorem Conjectures.TriangleLogSaving.Db12 : (open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ K : ℕ, k₀ ≤ K → 4 ≤ K →
let Y : ℕ := 8^K
let L := Real.log Y
let J := (Finset.Ico Y (2*Y)).filter fun (N : ℕ) =>
 Even N ∧ Y*(1+1/(2*L)) ≤ (N:ℝ) ∧ (N:ℝ) ≤ Y*(1+1/L)
let good := fun N : ℕ =>
 let X := N/2
 let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
 let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
 let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
 ∃ D : ℕ, 2*D < X ∧ 2^(K-1)*X ≤ D^2 ∧ D^2 < 2^K*X ∧ (D-1)^2 < 2^(K-1)*X ∧
 let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
 let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
  (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
 let B := (F.filter fun x => ¬x.Prime ∧ D < x/x.minFac).card
 ∃ (S T : Finset ℕ) (t : ℕ), S ⊆ F ∧ T ⊆ F ∧ Disjoint S T ∧
  same S T ∧ 0 < t ∧ G S = t ∧ G T = 0 ∧ S.card = (K+1)*t ∧ T.card = S.card ∧
 (1-ε)*B ≤ 2*(t:ℝ)
((@Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J).card:ℝ) ≤ ε*Y/L) := by
  exact Zt.done
