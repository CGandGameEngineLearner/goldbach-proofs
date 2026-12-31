import Conjectures.TriangleLogSaving.Da09.Product

open Finset
open scoped Classical
noncomputable section
namespace Lad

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

theorem exchange {Y N K D : ℕ} {h : ℝ} {P : ℕ → ℝ} (g : Chain Y N K D h P)
    (k : ℕ) (hk : k ≤ (gold N).card) (R : ℕ → Finset (ℕ × ℕ))
    (hr : ∀ i ≤ 2*K, R i ⊆ net Y N h P i ∧ (R i).card = k)
    (hb : ∀ i < 2*K, ∀ p : ℕ, ((R i).filter fun e => e.2 = p).card =
        ((R (i+1)).filter fun e => e.1 = p).card) :
    ∃ S T : Finset ℕ, S ⊆ fine N ∧ T ⊆ fine N ∧ Disjoint S T ∧
      (∀ d ∈ Finset.Icc 1 D, (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card) ∧
      S.card = (K+1)*k ∧ T.card = (K+1)*k ∧ (S.filter Nat.Prime).card = k ∧ (T.filter Nat.Prime).card = 0 := by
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
    ?_, ?_, cs, ct, ?_, ?_⟩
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
      have := g.low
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
        obtain ⟨hp,hq⟩ := arc_mem ((hr _ hi).1 he)
        rw [hl] at hp
        rw [hr'] at hq
        exact disjoint_left.mp (g.apart i (by omega) (i+1) (by omega) (by omega)) hp hq
    rw [sum_congr rfl (g := fun i => a (2*i+1) + b (2*i+1))
      (fun i hi => eq _ (ho i (mem_range.mp hi))),
      sum_congr rfl (g := fun i => a (2*i+0) + b (2*i+0))
      (fun i hi => eq _ (ht i (mem_range.mp hi)))]
    simp only [add_zero]
    apply matchSum K a b _ _ (fun i hi => hb i hi d)
    · apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro e he heq
      have hm := (arc_mem ((hr 0 (by omega)).1 he)).1
      rw [heq] at hm
      exact (not_lt.mpr hdD) ((g.bands 0 (by omega) d hm).mpr (Or.inl rfl))
    · apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro e he heq
      have hm := (arc_mem ((hr (2*K) le_rfl).1 he)).2
      rw [heq] at hm
      exact (not_lt.mpr hdD) ((g.bands _ le_rfl d hm).mpr (Or.inr rfl))
  · rw [filter_union, filter_eq_self.mpr (fun x hx => (gp x hx).2),
      filter_eq_empty_iff.mpr (fun x hx => (good _ _ ho x hx).2), union_empty, hkG]
  · exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx => (good _ _ ht x hx).2)

end Lad
