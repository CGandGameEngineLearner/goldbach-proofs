import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.BlockLaws

noncomputable section
open Finset
open scoped Classical
namespace BH01

private def ufTerm (B : Blocks) (j n : ℕ) : ℝ :=
  1 - (((cell B j).filter (fun p => p ∣ n)).card:ℝ) / S B j

private theorem ufTerm_off (B : Blocks) (j n : ℕ) (hn : n ≠ 0)
    (hd : Disjoint n.primeFactors (cell B j)) : ufTerm B j n = 1 := by
  have he : (cell B j).filter (fun p => p ∣ n) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro p hp
    obtain ⟨hc,hdv⟩ := mem_filter.mp hp
    exact disjoint_left.mp hd (Nat.mem_primeFactors.mpr ⟨(mem_cell.mp hc).2,hdv,hn⟩) hc
  simp [ufTerm,he]

private theorem uf_enlarge (B : Blocks) (n h : ℕ) (hn : n ≠ 0) (hle : n ≤ h) :
    corr B n = q n * ∏ j ∈ range (h+1), ufTerm B j n := by
  unfold corr
  congr 1
  change (∏ j ∈ range (n+1), ufTerm B j n) = _
  refine prod_subset (range_mono (Nat.succ_le_succ hle)) ?_
  intro j _ hj
  refine ufTerm_off B j n hn (disjoint_left.mpr ?_)
  intro p hp hc
  have hjp : j ≤ p := (B.mono.id_le j).trans (mem_cell.mp hc).1.1
  exact hj (mem_range.mpr (Nat.lt_succ_of_le (hjp.trans (Nat.le_of_mem_primeFactors hp))))

theorem corr_head (B : Blocks) (n : ℕ) (hn : n ≠ 0)
    (hs : ∀ p ∈ n.primeFactors, p < B.y 0) : corr B n = q n := by
  rw [uf_enlarge B n n hn le_rfl]
  have h : ∀ j ∈ range (n+1), ufTerm B j n = 1 := by
    intro j _
    refine ufTerm_off B j n hn (disjoint_left.mpr ?_)
    intro p hp hc
    exact (hs p hp).not_ge ((B.mono.monotone (Nat.zero_le j)).trans (mem_cell.mp hc).1.1)
  rw [prod_eq_one h, mul_one]

theorem corr_cell (B : Blocks) (j n : ℕ) (hn : n ≠ 0)
    (hs : n.primeFactors ⊆ cell B j) :
    corr B n = q n * (1 - (n.primeFactors.card:ℝ) / S B j) := by
  have he : (cell B j).filter (fun p => p ∣ n) = n.primeFactors := by
    ext p
    exact ⟨fun hp => Nat.mem_primeFactors.mpr
      ⟨(mem_cell.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2,hn⟩,
      fun hp => mem_filter.mpr ⟨hs hp,(Nat.mem_primeFactors.mp hp).2.1⟩⟩
  rw [uf_enlarge B n (max n j) hn (le_max_left _ _)]
  rw [prod_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le (le_max_right n j)))]
  · rw [ufTerm, he]
  · intro i _ hi
    exact ufTerm_off B i n hn (Disjoint.mono_left hs (cell_disjoint B (Ne.symm hi)))

private theorem ufTerm_mul_left (B : Blocks) (j a b : ℕ) (ha : a ≠ 0)
    (hd : Disjoint a.primeFactors (cell B j)) : ufTerm B j (a*b) = ufTerm B j b := by
  have he : (cell B j).filter (fun p => p ∣ a*b) = (cell B j).filter (fun p => p ∣ b) := by
    ext p
    rw [mem_filter, mem_filter]
    refine and_congr_right fun hp => ?_
    have hpa : ¬ p ∣ a := fun h => disjoint_left.mp hd
      (Nat.mem_primeFactors.mpr ⟨(mem_cell.mp hp).2,h,ha⟩) hp
    exact ((mem_cell.mp hp).2.dvd_mul).trans (or_iff_right hpa)
  rw [ufTerm, ufTerm, he]

theorem corr_mul_sep (B : Blocks) (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : ∀ j, Disjoint a.primeFactors (cell B j) ∨ Disjoint b.primeFactors (cell B j)) :
    corr B (a*b) = corr B a * corr B b := by
  rw [uf_enlarge B (a*b) (a*b) (mul_ne_zero ha hb) le_rfl,
      uf_enlarge B a (a*b) ha (Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hb)),
      uf_enlarge B b (a*b) hb (Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero ha))]
  have hq : q (a*b) = q a * q b := by
    rw [q,q,q,Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  have hm (j : ℕ) : ufTerm B j (a*b) = ufTerm B j a * ufTerm B j b := by
    rcases hs j with h|h
    · rw [ufTerm_mul_left B j a b ha h, ufTerm_off B j a ha h, one_mul]
    · rw [mul_comm a b, ufTerm_mul_left B j b a hb h, ufTerm_off B j b hb h, mul_one]
  simp_rw [hm]
  rw [prod_mul_distrib,hq]
  ring

theorem uf_part {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, p ^ n.factorization p) ≠ 0 ∧
    (∏ p ∈ s, p ^ n.factorization p).primeFactors ⊆ s := by
  constructor
  · exact prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs hp)).ne_zero
  · intro p hp
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨r,hr,hpr⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hd
    have he := (Nat.prime_dvd_prime_iff_eq hprime
      (Nat.prime_of_mem_primeFactors (hs hr))).mp (hprime.dvd_of_dvd_pow hpr)
    rwa [he]

theorem corr_split (B : Blocks) (j n : ℕ) (hn : n ≠ 0) :
    ∃ a b : ℕ, n = a*b ∧ a.primeFactors ⊆ cell B j ∧
      Disjoint b.primeFactors (cell B j) ∧ corr B n = corr B a * corr B b := by
  let s := n.primeFactors.filter (fun p => p ∈ cell B j)
  let t := n.primeFactors.filter (fun p => p ∉ cell B j)
  let a := ∏ p ∈ s, p ^ n.factorization p
  let b := ∏ p ∈ t, p ^ n.factorization p
  have ha : a ≠ 0 ∧ a.primeFactors ⊆ s := uf_part (filter_subset _ _)
  have hb : b ≠ 0 ∧ b.primeFactors ⊆ t := uf_part (filter_subset _ _)
  have he : n = a*b := by
    refine (Nat.prod_primeFactors_pow_factorization hn).trans ?_
    exact (prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ∈ cell B j)
      (fun p => p ^ n.factorization p)).symm
  have hsa : a.primeFactors ⊆ cell B j := fun _ h => (mem_filter.mp (ha.2 h)).2
  have hsb : Disjoint b.primeFactors (cell B j) :=
    disjoint_left.mpr fun _ h => (mem_filter.mp (hb.2 h)).2
  refine ⟨a,b,he,hsa,hsb,?_⟩
  rw [he]
  refine corr_mul_sep B a b ha.1 hb.1 ?_
  intro i
  by_cases hi : i = j
  · exact Or.inr (hi.symm ▸ hsb)
  exact Or.inl (Disjoint.mono_left hsa (cell_disjoint B (Ne.symm hi)))

theorem corr_split_unique (B : Blocks) (j n a b c d : ℕ) (hn : n ≠ 0)
    (hab : n=a*b) (hcd : n=c*d) (ha : a.primeFactors ⊆ cell B j)
    (hb : Disjoint b.primeFactors (cell B j)) (hc : c.primeFactors ⊆ cell B j)
    (hd : Disjoint d.primeFactors (cell B j)) : a=c ∧ b=d := by
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (show a*b ≠ 0 by rwa [← hab])
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (show a*b ≠ 0 by rwa [← hab])
  have hc0 : c ≠ 0 := left_ne_zero_of_mul (show c*d ≠ 0 by rwa [← hcd])
  have hd0 : d ≠ 0 := right_ne_zero_of_mul (show c*d ≠ 0 by rwa [← hcd])
  have had := (Nat.disjoint_primeFactors ha0 hd0).mp (Disjoint.mono_left ha hd.symm)
  have hcb := (Nat.disjoint_primeFactors hc0 hb0).mp (Disjoint.mono_left hc hb.symm)
  have h₁ : a ∣ c := had.dvd_of_dvd_mul_right (by rw [← hcd,hab]; exact dvd_mul_right _ _)
  have h₂ : c ∣ a := hcb.dvd_of_dvd_mul_right (by rw [← hab,hcd]; exact dvd_mul_right _ _)
  have he := Nat.dvd_antisymm h₁ h₂
  exact ⟨he,mul_left_cancel₀ ha0 (by rw [← hab,he,← hcd])⟩

end BH01
end
