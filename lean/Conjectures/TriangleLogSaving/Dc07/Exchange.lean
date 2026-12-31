import Conjectures.TriangleLogSaving.Dc07.Grid

-- Adapted from our verified DA09 Product and Exchange for unions of lanes.
open Finset
open scoped Classical
noncomputable section
namespace Lanes

open Wdg
variable {K Z N D : ℕ} {X V d δ : ℝ}

private theorem edgeLayer {i : ℕ} {e : ℕ × ℕ} (he : e ∈ net K Z N V δ i) :
    ∃ j < K, e.1 ∈ layer K Z V δ j i ∧ e.2 ∈ layer K Z V δ j (i+1) ∧ (N-e.1*e.2).Prime := by
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp he
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp h).1
  exact ⟨j,mem_range.mp hj,ha,hb,(mem_filter.mp h).2⟩

private theorem factorEq {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (ha : a.Prime)
    (hd : a ∣ p*q) : a = p ∨ a = q :=
  (ha.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq ha hp).mp
    (Nat.prime_dvd_prime_iff_eq ha hq).mp

private theorem bandEq (g : Grid K Z N D X V d δ) {l r i j a b : ℕ}
    (hl : l < K) (hr : r < K) (hi : i ≤ 2*K+1) (hj : j ≤ 2*K+1)
    (ha : a ∈ layer K Z V δ l i) (hb : b ∈ layer K Z V δ r j) (he : a = b) : i = j :=
  (g.apart l hl i hi r hr j hj b (he ▸ ha) hb).1

private theorem material (g : Grid K Z N D X V d δ)
    {i : ℕ} (hi : i ≤ 2*K) {e : ℕ × ℕ} (he : e ∈ net K Z N V δ i) :
    e.1*e.2 ∈ fine N ∧ ¬ (e.1*e.2).Prime ∧ ∀ d : ℕ, 2 ≤ d → d ≤ D →
    (d ∣ e.1*e.2 ↔ d = e.1 ∨ d = e.2) := by
  obtain ⟨l,hlane,ha,hb,hpr⟩ := edgeLayer he
  obtain ⟨hp,pl,pu⟩ := (mem_filter.mp ha).2
  obtain ⟨hq,ql,qu⟩ := (mem_filter.mp hb).2
  obtain ⟨hl,hu⟩ := g.rect l hlane i hi
  have half := g.half
  obtain ⟨⟨pa,_,_⟩,pc,_⟩ := g.sizes l hlane i (by omega)
  obtain ⟨⟨qa,_,_⟩,qc,_⟩ := g.sizes l hlane (i+1) (by omega)
  have h1 : N ≤ 4*(e.1*e.2) := by
    have H := mul_le_mul pl ql (by linarith) (by positivity)
    exact_mod_cast (show (N:ℝ) ≤ 4*(e.1*(e.2:ℝ)) by linarith)
  have h2 : 2*(e.1*e.2) < N := by
    have H : (e.1:ℝ) * e.2 < ((1+wide K i δ)*pos K V δ l i)*((1+wide K (i+1) δ)*pos K V δ l (i+1)) := by
      have hpos : 0 < (e.2:ℝ) := by exact_mod_cast hq.pos
      have hpos' : 0 < (1+wide K i δ)*pos K V δ l i := by linarith
      gcongr
    exact_mod_cast (show 2*(e.1*(e.2:ℝ)) < N by linarith)
  have hpq := Nat.mul_pos hp.pos hq.pos
  have hne : e.1*e.2 ≠ 1 := by
    have := Nat.mul_le_mul hp.two_le hq.two_le
    omega
  refine ⟨?_,Nat.not_prime_mul hp.ne_one hq.ne_one,?_⟩
  · simp only [fine, mem_filter, mem_Icc]
    refine ⟨⟨⟨⟨by omega,by omega⟩,h1,h2⟩,hpr,?_⟩,?_⟩
    · rcases factorEq hp hq (Nat.minFac_prime hne) (Nat.minFac_dvd _) with hm|hm
      · rw [hm]
        exact_mod_cast pc.trans_le (pow_le_pow_left₀ (by linarith) pl 3)
      · rw [hm]
        exact_mod_cast qc.trans_le (pow_le_pow_left₀ (by linarith) ql 3)
    · rintro ⟨a,hh⟩
      obtain ⟨b,hb'⟩ := hp.dvd_of_dvd_pow (show e.1 ∣ a^2 by rw [hh]; exact dvd_mul_right _ _)
      have eq : e.2 = e.1*b^2 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← hh,hb']; ring)
      have := bandEq g hlane hlane (by omega) (by omega) ha hb
        ((Nat.prime_dvd_prime_iff_eq hp hq).mp ⟨_,eq⟩)
      omega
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

private theorem unique (g : Grid K Z N D X V d δ)
    {i j : ℕ} (hi : i ≤ 2*K) (hj : j ≤ 2*K) {e f : ℕ × ℕ}
    (he : e ∈ net K Z N V δ i) (hf : f ∈ net K Z N V δ j) (hx : e.1*e.2 = f.1*f.2) : i = j ∧ e = f := by
  obtain ⟨l,hlane,ha,hb,hpr⟩ := edgeLayer he
  obtain ⟨r,hrane,hc,hd,_⟩ := edgeLayer hf
  have hp := (mem_filter.mp ha).2.1
  rcases factorEq (mem_filter.mp hc).2.1 (mem_filter.mp hd).2.1 hp
      (by rw [← hx]; exact dvd_mul_right _ _) with h|h
  · exact ⟨bandEq g hlane hrane (by omega) (by omega) ha hc h,
      Prod.ext h (Nat.eq_of_mul_eq_mul_left hp.pos (by rwa [← h] at hx))⟩
  · have h' : e.2 = f.1 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hx,h,mul_comm])
    have := bandEq g hlane hrane (by omega) (by omega) ha hd h
    have := bandEq g hlane hrane (by omega) (by omega) hb hc h'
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

theorem exchange (g : Grid K Z N D X V d δ)
    (k : ℕ) (hp : 0 < k) (hk : k ≤ (gold N).card) (R : ℕ → Finset (ℕ × ℕ))
    (hr : ∀ i ≤ 2*K, R i ⊆ net K Z N V δ i ∧ (R i).card = k)
    (hb : ∀ i < 2*K, ∀ p : ℕ, ((R i).filter fun e => e.2 = p).card =
        ((R (i+1)).filter fun e => e.1 = p).card) :
    hit N K D k := by
  obtain ⟨G,hG,hkG⟩ := exists_subset_card_eq hk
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
    ?_, ?_, hp, ?_, ?_, cs, ct.trans cs.symm⟩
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
        obtain ⟨j,hj,hp,hq,_⟩ := edgeLayer ((hr _ hi).1 he)
        rw [hl] at hp
        rw [hr'] at hq
        have := (g.apart j hj i (by omega) j hj (i+1) (by omega) d hp hq).1
        omega
    rw [sum_congr rfl (g := fun i => a (2*i+1) + b (2*i+1))
      (fun i hi => eq _ (ho i (mem_range.mp hi))),
      sum_congr rfl (g := fun i => a (2*i+0) + b (2*i+0))
      (fun i hi => eq _ (ht i (mem_range.mp hi)))]
    simp only [add_zero]
    apply matchSum K a b _ _ (fun i hi => hb i hi d)
    · apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro e he heq
      obtain ⟨j,hj,hm,_,_⟩ := edgeLayer ((hr 0 (by omega)).1 he)
      rw [heq] at hm
      exact (not_lt.mpr hdD) ((g.bands j hj 0 (by omega) d hm).mpr (Or.inl rfl))
    · apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro e he heq
      obtain ⟨j,hj,_,hm,_⟩ := edgeLayer ((hr (2*K) le_rfl).1 he)
      rw [heq] at hm
      exact (not_lt.mpr hdD) ((g.bands j hj _ le_rfl d hm).mpr (Or.inr rfl))
  · rw [filter_union, filter_eq_self.mpr (fun x hx => (gp x hx).2),
      filter_eq_empty_iff.mpr (fun x hx => (good _ _ ho x hx).2), union_empty, hkG]
  · exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx => (good _ _ ht x hx).2)

end Lanes
