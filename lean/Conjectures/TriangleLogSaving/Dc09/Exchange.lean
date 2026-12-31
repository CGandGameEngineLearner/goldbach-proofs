import Conjectures.TriangleLogSaving.Dc09.Unambig
import Conjectures.TriangleLogSaving.Dc09.Factor

-- Adapted from our earlier DC07 Exchange and verified DA09 Product and Exchange.
noncomputable section
namespace Dike
open Finset Real Filter Wdg Lanes
open scoped Classical Topology
variable {K Z N D : ℕ} {X V d δ u : ℝ}

private theorem supportCell (g : Region K Z N D X V d δ u) {i x p : ℕ} {b : Bool}
    (hi : i ≤ 2*K+1) (hx : x < K^2) (hl : i = 1 → x < edgeN K δ)
    (hr : i = 2*K → K^2 ≤ x+edgeN K δ) (hp : InCell K Z V d u i x b p) :
    p.Prime ∧ N < p^3 ∧ (D < p ↔ i = 0 ∨ i = 2*K+1) := by
  obtain ⟨hpr,ha,hb,hc,hd⟩ := inside g hx hp
  have hk := g.k
  have ht : 0 < pitch K := div_pos (log_pos (by norm_num)) (by positivity)
  have hE : (edgeN K δ:ℝ)*pitch K ≤ δ := by
    rw [← le_div_iff₀ ht]
    refine le_trans ?_ (Nat.floor_le (div_nonneg g.pos ht.le))
    exact_mod_cast Nat.sub_le ⌊δ/pitch K⌋₊ 1
  refine ⟨hpr, supportH g hi hpr.pos ha hb ?_ ?_⟩
  · intro h
    have h1 : (x:ℝ)+1 ≤ edgeN K δ := by exact_mod_cast (hl h : x+1 ≤ _)
    exact hd.trans_le ((mul_le_mul_of_nonneg_right h1 ht.le).trans hE)
  · intro h
    have h1 : (K:ℝ)^2 ≤ x+(edgeN K δ:ℝ) := by exact_mod_cast hr h
    have h2 : (K:ℝ)^2*pitch K = H := by unfold pitch; field_simp
    linarith [mul_le_mul_of_nonneg_right h1 ht.le]

private theorem edgeFacts (g : Region K Z N D X V d δ u) {i : ℕ} (hi : i ≤ 2*K)
    {e : ℕ × ℕ} (he : e ∈ arcs K Z N V d δ u i) :
    e.1.Prime ∧ e.2.Prime ∧ (N-e.1*e.2).Prime ∧ e.1 ≠ e.2 ∧
    N < e.1^3 ∧ N < e.2^3 ∧ N ≤ 4*(e.1*e.2) ∧ 2*(e.1*e.2) < N ∧
    (i = 0 → D < e.1) ∧ (i = 2*K → D < e.2) := by
  obtain ⟨⟨⟨x,y⟩,b⟩,hc,hb⟩ := mem_biUnion.mp he
  have hne := block_ne g hi hc hb
  obtain ⟨hxy,hy,h0,h1,h2,h3⟩ := (mem_filter.mp (mem_product.mp hc).1).2.1
  change x < y at hxy
  change y < K^2 at hy
  obtain ⟨hm,hpr⟩ := mem_filter.mp hb
  obtain ⟨hp,hq⟩ := mem_product.mp hm
  change InCell K Z V d u i x b e.1 at hp
  change InCell K Z V d u (i+1) y (peer K i x y b) e.2 at hq
  have hx := hxy.trans hy
  obtain ⟨pp,pc,pd⟩ := supportCell g (by omega) hx h1 h3 hp
  obtain ⟨pq,qc,qd⟩ := supportCell g (by omega) hy (fun h => h0 (by omega)) h2 hq
  obtain ⟨_,ha,_,_,hp'⟩ := inside g hx hp
  obtain ⟨_,_,hb',hq',_⟩ := inside g hy hq
  have hk := g.k
  have ht : 0 < pitch K := div_pos (log_pos (by norm_num)) (by positivity)
  have hw : 0 < 1/(K:ℝ)^4 := by positivity
  have hxy' : (x:ℝ)+1 ≤ y := by exact_mod_cast (hxy : x+1 ≤ y)
  have hgap := hp'.trans_le (mul_le_mul_of_nonneg_right hxy' ht.le)
  have eq := at_prod g i (height V d i e.1) (height V d (i+1) e.2)
  rw [heq g.toSite _ pp.pos, heq g.toSite _ pq.pos] at eq
  have hxp := g.posX
  have half := g.half
  have hl : 1 < exp (height V d (i+1) e.2-height V d i e.1) :=
      one_lt_exp_iff.mpr (by linarith)
  have hu : exp (height V d (i+1) e.2-height V d i e.1) < 2 :=
      (lt_log_iff_exp_lt (by norm_num)).mp (show height V d (i+1) e.2-height V d i e.1 < H by linarith)
  unfold wt at eq
  refine ⟨pp,pq,hpr,hne,pc,qc,?_,?_,fun h => pd.mpr (.inl h),fun h => qd.mpr (.inr (by omega))⟩
    <;> split at eq
  · rw [← neg_sub, exp_neg] at eq
    have h := one_div_lt_one_div_of_lt (by positivity) hu
    rw [one_div, one_div] at h
    exact_mod_cast (show (N:ℝ) ≤ 4*(e.1*(e.2:ℝ)) by nlinarith)
  · exact_mod_cast (show (N:ℝ) ≤ 4*(e.1*(e.2:ℝ)) by nlinarith)
  · rw [← neg_sub, exp_neg] at eq
    have h := inv_lt_one_of_one_lt₀ hl
    exact_mod_cast (show 2*(e.1*(e.2:ℝ)) < N by nlinarith)
  · exact_mod_cast (show 2*(e.1*(e.2:ℝ)) < N by nlinarith)

private theorem factorEq {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (ha : a.Prime)
    (hd : a ∣ p*q) : a = p ∨ a = q :=
  (ha.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq ha hp).mp
    (Nat.prime_dvd_prime_iff_eq ha hq).mp

private theorem material (g : Region K Z N D X V d δ u)
    {i : ℕ} (hi : i ≤ 2*K) {e : ℕ × ℕ} (he : e ∈ arcs K Z N V d δ u i) :
    e.1*e.2 ∈ fine N ∧ ¬ (e.1*e.2).Prime ∧ ∀ d : ℕ, 2 ≤ d → d ≤ D →
    (d ∣ e.1*e.2 ↔ d = e.1 ∨ d = e.2) := by
  obtain ⟨hp,hq,hpr,hneq,pc,qc,h1,h2,_⟩ := edgeFacts g hi he
  have hpq := Nat.mul_pos hp.pos hq.pos
  have hne : e.1*e.2 ≠ 1 := by
    have := Nat.mul_le_mul hp.two_le hq.two_le
    omega
  refine ⟨?_,Nat.not_prime_mul hp.ne_one hq.ne_one,?_⟩
  · simp only [fine, mem_filter, mem_Icc]
    refine ⟨⟨⟨⟨by omega,by omega⟩,h1,h2⟩,hpr,?_⟩,?_⟩
    · rcases factorEq hp hq (Nat.minFac_prime hne) (Nat.minFac_dvd _) with hm|hm
      · rw [hm]
        exact pc
      · rw [hm]
        exact qc
    · rintro ⟨a,hh⟩
      obtain ⟨b,hb'⟩ := hp.dvd_of_dvd_pow (show e.1 ∣ a^2 by rw [hh]; exact dvd_mul_right _ _)
      have eq : e.2 = e.1*b^2 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← hh,hb']; ring)
      exact hneq ((Nat.prime_dvd_prime_iff_eq hp hq).mp ⟨_,eq⟩)
  · intro d hd hD
    have small := g.lowD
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

private theorem unique (g : Region K Z N D X V d δ u)
    {i j : ℕ} (hi : i ≤ 2*K) (hj : j ≤ 2*K) {e f : ℕ × ℕ}
    (he : e ∈ arcs K Z N V d δ u i) (hf : f ∈ arcs K Z N V d δ u j) (hx : e.1*e.2 = f.1*f.2) : i = j ∧ e = f := by
  obtain ⟨c,hc,hp⟩ := mem_biUnion.mp he
  obtain ⟨a,ha,hq⟩ := mem_biUnion.mp hf
  obtain ⟨hij,_,hl,hr⟩ := block_unique g hi hj hc ha hp hq hx
  exact ⟨hij, Prod.ext hl hr⟩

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

theorem exchange (g : Region K Z N D X V d δ u) {k : ℕ} (hk : 0 < k) (hg : k ≤ (gold N).card)
    (R : ℕ → Finset (ℕ × ℕ)) (hr : ∀ i ≤ 2*K, R i ⊆ arcs K Z N V d δ u i ∧ (R i).card = k)
    (hf : ∀ i < 2*K, ∀ p : ℕ, ((R i).filter fun e => e.2 = p).card =
        ((R (i+1)).filter fun e => e.1 = p).card) : hit N K D k := by
  obtain ⟨G,hG,hkG⟩ := exists_subset_card_eq hg
  let F (c m : ℕ) := (range m).biUnion fun i => (R (2*i+c)).image fun e => e.1*e.2
  have inj (c m : ℕ) (hm : ∀ i < m, 2*i+c ≤ 2*K) (q : ℕ → Prop) [DecidablePred q] :
      ((F c m).filter q).card =
        ∑ i ∈ range m, ((R (2*i+c)).filter fun e => q (e.1*e.2)).card := by
    apply tally R (fun i => 2*i+c) m
    intro i hi j hj e he a ha hx
    obtain ⟨hij,hea⟩ := unique g (hm i hi) (hm j hj)
      ((hr _ (hm i hi)).1 he) ((hr _ (hm j hj)).1 ha) hx
    exact ⟨by omega,hea⟩
  have size (c m : ℕ) (hm : ∀ i < m, 2*i+c ≤ 2*K) : (F c m).card = m*k := by
    have H := inj c m hm (fun _ => True)
    simp only [filter_true] at H
    rw [H, sum_congr rfl (g := fun _ => k) (fun i hi => (hr _ (hm i (mem_range.mp hi))).2)]
    simp
  have good (c m : ℕ) (hm : ∀ i < m, 2*i+c ≤ 2*K) (x : ℕ) (hx : x ∈ F c m) :
      x ∈ fine N ∧ ¬ x.Prime := by
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx'
    have H := material g (hm i (mem_range.mp hi)) ((hr _ (hm i (mem_range.mp hi))).1 he)
    exact ⟨H.1,H.2.1⟩
  have ho : ∀ i < K, 2*i+1 ≤ 2*K := by omega
  have ht : ∀ i < K+1, 2*i+0 ≤ 2*K := by omega
  have gp (x : ℕ) (hx : x ∈ G) := mem_filter.mp (show x ∈ (fine N).filter Nat.Prime from hG hx)
  have dis : Disjoint G (F 1 K) := disjoint_left.mpr fun x hx hy =>
    (good _ _ ho x hy).2 (gp x hx).2
  have cs : (G ∪ F 1 K).card = (K+1)*k := by
    rw [card_union_of_disjoint dis, hkG, size _ _ ho]; ring
  have ct := size _ _ ht
  refine ⟨G ∪ F 1 K, F 0 (K+1), union_subset (fun x hx => (gp x hx).1)
    (fun x hx => (good _ _ ho x hx).1), fun x hx => (good _ _ ht x hx).1,
    ?_, ?_, hk, ?_, ?_, cs, ct.trans cs.symm⟩
  · apply disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hx with hg | hs
    · exact (good _ _ ht x hy).2 (gp x hg).2
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hs
    obtain ⟨j,hj,hy'⟩ := mem_biUnion.mp hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx'
    obtain ⟨a,ha,heq⟩ := mem_image.mp hy'
    have hij := (unique g (ht j (mem_range.mp hj)) (ho i (mem_range.mp hi))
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
      have := g.lowD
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
        · rw [(material g hi ((hr _ hi).1 he)).2.2 d hd2 hdD]
          simp [he, eq_comm]
        · simp [he]
      · apply disjoint_left.mpr
        intro e hL hR
        obtain ⟨he,hl⟩ := mem_filter.mp hL
        have hr' := (mem_filter.mp hR).2
        exact (edgeFacts g hi ((hr _ hi).1 he)).2.2.2.1 (hl.trans hr'.symm)
    rw [sum_congr rfl (g := fun i => a (2*i+1) + b (2*i+1))
      (fun i hi => eq _ (ho i (mem_range.mp hi))),
      sum_congr rfl (g := fun i => a (2*i+0) + b (2*i+0))
      (fun i hi => eq _ (ht i (mem_range.mp hi)))]
    simp only [add_zero]
    apply matchSum K a b _ _ (fun i hi => hf i hi d)
    · apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro e he heq
      have h := (edgeFacts g (i := 0) (by omega) ((hr 0 (by omega)).1 he)).2.2.2.2.2.2.2.2.1 rfl
      omega
    · apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro e he heq
      have h := (edgeFacts g le_rfl ((hr (2*K) le_rfl).1 he)).2.2.2.2.2.2.2.2.2 rfl
      omega
  · rw [filter_union, filter_eq_self.mpr (fun x hx => (gp x hx).2),
      filter_eq_empty_iff.mpr (fun x hx => (good _ _ ho x hx).2), union_empty, hkG]
  · exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx => (good _ _ ht x hx).2)

end Dike
