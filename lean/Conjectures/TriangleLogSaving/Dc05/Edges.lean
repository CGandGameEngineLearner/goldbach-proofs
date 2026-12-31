import Conjectures.TriangleLogSaving.Dc05.Bounds

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Wdg

open scoped Topology

variable {Z N D : ℕ} {X V d δ : ℝ}

private def tile (Z N D : ℕ) (V d a b : ℝ) :=
  (stripe Z N D V d a b b).filter fun e => 2*(e.1*e.2) < N

private theorem within (g : Geo Z N D X V d δ) {a b : ℝ}
    (hab : a ≤ b) :
    stripe Z N D V d a b a ⊆ tile Z N D V d a b := by
  rintro ⟨p,q⟩ h
  change (p,q) ∈ pair _ _ _ _ _ _ at h
  obtain ⟨hpair,hpr⟩ := mem_filter.mp h
  obtain ⟨hp,hq⟩ := mem_product.mp hpair
  obtain ⟨hq',hqp,hq1,hq2⟩ := mem_filter.mp hq
  have hd : 0 ≤ d := by linarith [g.vp,g.gap]
  have hq3 : (q:ℝ) < d*exp a := (lt_max_iff.mp hq2).resolve_left hq1.not_gt
  have hq4 := hq3.trans_le (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hab) hd)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp,
    mem_filter.mpr ⟨hq',hqp,hq1,lt_max_iff.mpr (Or.inr hq4)⟩⟩,hpr⟩,?_⟩
  have hh := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (mem_filter.mp hp).2.2.2.le hq3
    (Nat.cast_nonneg _) (mul_pos g.vp (exp_pos _))
  change (p:ℝ)*q < (V * exp (-a)) * (d*exp a) at hh
  rw [mul_mul_mul_comm,← exp_add,neg_add_cancel,exp_zero,mul_one,g.prod] at hh
  exact_mod_cast (show (2:ℝ)*(p*q) < N by linarith [g.half])


private theorem logSide (g : Geo Z N D X V d δ) {p : ℕ} (hp : 0 < p) (a : ℝ) :
    log (V/p) ≤ a ↔ pside V a ≤ p := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  rw [Real.log_le_iff_le_exp (div_pos g.vp hp'), div_le_iff₀ hp', pside, exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm (exp a)]

private theorem ep {x : ℕ} {t : ℝ} :
    x ∈ endpoint N D V t ↔
    1 ≤ x ∧ x ≤ N ∧ N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧
    (¬∃ r : ℕ, r^2 = x) ∧ ¬x.Prime ∧ D < x/x.minFac ∧ log (V/x.minFac) ≤ t := by
  simp only [endpoint, mem_filter, mem_Icc, and_assoc]

private theorem edgeMin {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q) :
    (p*q).minFac = p := by
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)) ?_
  have hn : p*q ≠ 1 := by nlinarith [hp.two_le,hq.two_le]
  refine (Nat.le_minFac.mpr ?_).resolve_left hn
  intro r hr hd
  rcases hr.dvd_mul.mp hd with h1|h1
  · exact ((Nat.dvd_prime hp).mp h1 |>.resolve_left hr.ne_one).symm.le
  · exact lt.le.trans ((Nat.dvd_prime hq).mp h1 |>.resolve_left hr.ne_one).symm.le

theorem initCount (g : Geo Z N D X V d δ) : endpoint N D V 0 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx,_,_,hu,_,_,_,_,hq,h⟩ := ep.mp hx
  have h1 := (logSide g (Nat.minFac_pos x) 0).mp h
  simp only [pside, neg_zero, exp_zero, mul_one] at h1
  have h2 : d ≤ (↑(x/x.minFac):ℝ) := g.low.trans (by exact_mod_cast hq.le)
  have he := mul_le_mul h1 h2 (by linarith [g.vp,g.gap]) (Nat.cast_nonneg _)
  rw [g.prod, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.minFac_dvd x)] at he
  linarith [g.half, show (2:ℝ)*x < N by exact_mod_cast hu]

private theorem edgeF (g : Geo Z N D X V d δ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ δ) {p q : ℕ}
    (h : (p,q) ∈ tile Z N D V d a b) :
    p*q ∈ endpoint N D V b \ endpoint N D V a ∧ (p*q).minFac = p := by
  obtain ⟨h,hu⟩ := mem_filter.mp h
  obtain ⟨h,hpr⟩ := mem_filter.mp h
  obtain ⟨hp,hq⟩ := mem_product.mp h
  obtain ⟨_,hp,hl,ht⟩ := mem_filter.mp hp
  obtain ⟨_,hq,hq1,_⟩ := mem_filter.mp hq
  change 2*(p*q) < N at hu
  have fr := framed g ha hab hb ha (hab.trans hb)
  have lt : p < q := by exact_mod_cast (show (p:ℝ) < q by linarith [fr.2.2.1,fr.2.2.2.1,g.gap,g.vp])
  have hm := edgeMin hp hq lt
  have hn := pcube g hp ((framed g (ha.trans hab) hb le_rfl ha (hab.trans hb)).2.1.trans hl)
  have hd : D < q := by unfold qbot at hq1; exact_mod_cast (show D+1 ≤ (q:ℝ) from hq1)
  have hlow : N ≤ 4*(p*q) := by
    have he := mul_le_mul (fr.1.trans hl) (fr.2.2.2.1.trans hq1)
      (by linarith [g.gap,g.vp]) (Nat.cast_nonneg _)
    exact_mod_cast (show (N:ℝ) ≤ 4*(p*q) by nlinarith [g.half,g.prod,g.vp,g.gap])
  refine ⟨mem_sdiff.mpr ⟨?_,?_⟩,hm⟩
  · rw [ep,hm,Nat.mul_div_cancel_left _ hp.pos]
    refine ⟨Nat.mul_pos hp.pos hq.pos,by omega,hlow,hu,hpr,hn,?_,
      Nat.not_prime_mul hp.ne_one hq.ne_one,hd,(logSide g hp.pos b).mpr hl⟩
    rintro ⟨r,hr⟩
    have hdiv := hp.dvd_of_dvd_pow (show p ∣ r^2 by rw [hr]; exact dvd_mul_right _ _)
    obtain ⟨s,rfl⟩ := hdiv
    rw [mul_pow,pow_two p,mul_assoc] at hr
    have hq' := Nat.eq_of_mul_eq_mul_left hp.pos hr
    exact lt.ne ((Nat.dvd_prime hq).mp ⟨_,hq'.symm⟩ |>.resolve_left hp.ne_one)
  · intro h'
    have hlog := (ep.mp h').2.2.2.2.2.2.2.2.2
    rw [hm] at hlog
    exact ht.not_ge ((logSide g hp.pos a).mp hlog)

private theorem edgeR (g : Geo Z N D X V d δ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ δ) {x : ℕ}
    (h : x ∈ endpoint N D V b \ endpoint N D V a) :
    (x.minFac,x/x.minFac) ∈ tile Z N D V d a b := by
  obtain ⟨h,hh⟩ := mem_sdiff.mp h
  obtain ⟨hx,hn,hl,hu,hr,hc,hs,hp,hd,hb'⟩ := ep.mp h
  have ha' : a < log (V/x.minFac) :=
    lt_of_not_ge fun ht => hh (ep.mpr ⟨hx,hn,hl,hu,hr,hc,hs,hp,hd,ht⟩)
  have hmin := Nat.minFac_pos x
  have hp' := Nat.minFac_prime (show x ≠ 1 by rintro rfl; simp at hc; omega)
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hq : (x/x.minFac).Prime := by
    by_contra hnp
    have hi := Nat.minFac_le_of_dvd (Nat.minFac_prime (show x/x.minFac ≠ 1 by
      intro h1
      rw [h1,mul_one] at he
      exact hp (he ▸ hp' : x.Prime))).two_le
      ((Nat.minFac_dvd (x/x.minFac)).trans (show x/x.minFac ∣ x from ⟨_, by rw [mul_comm]; exact he.symm⟩))
    have hj := Nat.minFac_sq_le_self (show 0 < x/x.minFac by omega) hnp
    have hk := Nat.mul_le_mul_left x.minFac ((Nat.pow_le_pow_left hi 2).trans hj)
    rw [he,← pow_succ'] at hk
    exact hc.not_ge (hk.trans hn)
  have hpl := (logSide g hmin b).mp hb'
  have hpu : (x.minFac:ℝ) < pside V a := lt_of_not_ge (fun ht => ha'.not_ge ((logSide g hmin a).mpr ht))
  have hqu : (↑(x/x.minFac):ℝ) < qtop D d b := by
    apply lt_max_iff.mpr
    right
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ pside V b from (mul_pos g.vp (exp_pos _)).le)
    refine (mul_le_mul_of_nonneg_right hpl (Nat.cast_nonneg _)).trans_lt ?_
    rw [← Nat.cast_mul, he, pside, mul_mul_mul_comm,← exp_add,neg_add_cancel,exp_zero,mul_one,g.prod]
    linarith [g.half,show (2:ℝ)*x < N by exact_mod_cast hu]
  have fr := framed g ha hab hb (ha.trans hab) hb
  have cc := cap g
  have hpz : x.minFac ≤ Z := by exact_mod_cast (hpu.trans_le fr.2.2.1 |>.trans cc.1).le
  have hqz : x/x.minFac ≤ Z := by exact_mod_cast (hqu.trans_le fr.2.2.2.2.2.2 |>.trans cc.2.1).le
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.two_le,hpz⟩,hp',hpl,hpu⟩,
     mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,hqz⟩,hq,?_,hqu⟩⟩,?_⟩,?_⟩
  · unfold qbot
    exact_mod_cast (show D+1 ≤ x/x.minFac from hd)
  · simpa only [he] using hr
  · simpa only [he] using hu

theorem edges (g : Geo Z N D X V d δ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ δ) :
    let e := fun t => ((endpoint N D V t).card:ℝ)
    ((stripe Z N D V d a b a).card:ℝ) ≤ e b - e a ∧
    e b - e a ≤ (stripe Z N D V d a b b).card := by
  have sub : endpoint N D V a ⊆ endpoint N D V b := by
    intro x hx
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := ep.mp hx
    exact ep.mpr ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10.trans hab⟩
  have eq : (tile Z N D V d a b).card = (endpoint N D V b \ endpoint N D V a).card := by
    refine card_bij (fun pq _ => pq.1*pq.2) ?_ ?_ ?_
    · rintro ⟨p,q⟩ h
      exact (edgeF g ha hab hb h).1
    · rintro ⟨p,q⟩ h ⟨r,s⟩ h' he
      change p*q = r*s at he
      have hp := (edgeF g ha hab hb h).2
      rw [he,(edgeF g ha hab hb h').2] at hp
      subst r
      have hl := (edgeF g ha hab hb h).2
      have hpos : 0 < p := hl ▸ Nat.minFac_pos (p*q)
      rw [Nat.eq_of_mul_eq_mul_left hpos he]
    · intro x h
      exact ⟨_,edgeR g ha hab hb h,Nat.mul_div_cancel' (Nat.minFac_dvd x)⟩
  rw [card_sdiff_of_subset sub] at eq
  dsimp only
  rw [← Nat.cast_sub (card_le_card sub),← eq]
  constructor
  · exact_mod_cast card_le_card (within g hab)
  · exact_mod_cast card_le_card (filter_subset _ (stripe Z N D V d a b b))

end Wdg
