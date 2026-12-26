import Mathlib

open Finset

namespace CollatzIC

private def U (n : ℕ) (s : Finset ℕ) (i : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun j => (i + j) % n ∈ s)

private def FF (n : ℕ) (s : Finset ℕ) (i : ℕ) : ℕ :=
  (U n s i).sum (fun x => 2 ^ x * 3 ^ ((U n s i).filter (fun j => x < j)).card)

private lemma U_zero (n : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range n) : U n s 0 = s := by
  ext j
  simp only [U, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h
    have hlt : j < n := h.1
    have h2 : (0 + j) % n ∈ s := h.2
    simpa [Nat.mod_eq_of_lt hlt] using h2
  · intro hj
    have hlt : j < n := Finset.mem_range.mp (hs hj)
    refine ⟨hlt, ?_⟩
    rw [zero_add, Nat.mod_eq_of_lt hlt]
    exact hj

private lemma card_filter_lt_union_left (A B : Finset ℕ) (hAB : ∀ x ∈ A, ∀ y ∈ B, x < y)
    {x : ℕ} (hx : x ∈ A) :
    ((A ∪ B).filter (fun j => x < j)).card = (A.filter (fun j => x < j)).card + B.card := by
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hyA hyB
    have := hAB y hyA y hyB
    omega
  have hset : (A ∪ B).filter (fun j => x < j) = (A.filter (fun j => x < j)) ∪ B := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hyA | hyB, hlt⟩
      · exact Or.inl ⟨hyA, hlt⟩
      · exact Or.inr hyB
    · rintro (⟨hyA, hlt⟩ | hyB)
      · exact ⟨Or.inl hyA, hlt⟩
      · exact ⟨Or.inr hyB, hAB x hx y hyB⟩
  rw [hset, Finset.card_union_of_disjoint]
  · exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj

private lemma filter_lt_union_right (A B : Finset ℕ) (hAB : ∀ x ∈ A, ∀ y ∈ B, x < y)
    {x : ℕ} (hx : x ∈ B) :
    (A ∪ B).filter (fun j => x < j) = B.filter (fun j => x < j) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hyA | hyB, hlt⟩
    · exfalso; have := hAB y hyA x hx; omega
    · exact ⟨hyB, hlt⟩
  · rintro ⟨hyB, hlt⟩; exact ⟨Or.inr hyB, hlt⟩

private lemma FF_union (n : ℕ) (A B : Finset ℕ) (hAB : ∀ x ∈ A, ∀ y ∈ B, x < y)
    (hsub : A ∪ B ⊆ Finset.range n) :
    FF n (A ∪ B) 0 =
      3 ^ B.card * (A.sum (fun x => 2 ^ x * 3 ^ ((A.filter (fun j => x < j)).card)))
      + B.sum (fun x => 2 ^ x * 3 ^ ((B.filter (fun j => x < j)).card)) := by
  have hAsub : A ⊆ Finset.range n := Finset.Subset.trans (Finset.subset_union_left) hsub
  have hBsub : B ⊆ Finset.range n := Finset.Subset.trans (Finset.subset_union_right) hsub
  have hU : U n (A ∪ B) 0 = A ∪ B := U_zero n _ hsub
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hyA hyB
    have := hAB y hyA y hyB
    omega
  rw [FF, hU, Finset.sum_union hdisj]
  have h1 : (∑ x ∈ A, 2 ^ x * 3 ^ #((A ∪ B).filter (fun j => x < j))) =
      3 ^ B.card * ∑ x ∈ A, 2 ^ x * 3 ^ #(A.filter (fun j => x < j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [card_filter_lt_union_left A B hAB hx, pow_add]
    ring
  have h2 : (∑ x ∈ B, 2 ^ x * 3 ^ #((A ∪ B).filter (fun j => x < j))) =
      ∑ x ∈ B, 2 ^ x * 3 ^ #(B.filter (fun j => x < j)) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [filter_lt_union_right A B hAB hx]
  rw [h1, h2]

end CollatzIC

namespace CollatzIC

private def AF (u : Finset ℕ) : ℕ :=
  u.sum (fun x => 2 ^ x * 3 ^ ((u.filter (fun j => x < j)).card))

private def sh (u : Finset ℕ) : Finset ℕ := u.image (fun x => x - 1)

private lemma sh_succ (u : Finset ℕ) (h0 : 0 ∉ u) : (sh u).image (fun y => y + 1) = u := by
  ext x
  simp only [sh, Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    have hz0 : z ≠ 0 := fun h => h0 (h ▸ hz)
    have : z - 1 + 1 = z := by omega
    rw [this]; exact hz
  · intro hx
    refine ⟨x - 1, ⟨x, hx, rfl⟩, ?_⟩
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
    omega

private lemma card_sh_eq (u : Finset ℕ) (h0 : 0 ∉ u) : (sh u).card = u.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb h
  have ha' : a ∈ u := Finset.mem_coe.mp ha
  have hb' : b ∈ u := Finset.mem_coe.mp hb
  have ha0 : a ≠ 0 := fun hh => h0 (hh ▸ ha')
  have hb0 : b ≠ 0 := fun hh => h0 (hh ▸ hb')
  change a - 1 = b - 1 at h
  omega

private lemma AF_shift (u : Finset ℕ) (h0 : 0 ∉ u) : AF u = 2 * AF (sh u) := by
  have hcard : ∀ y ∈ sh u, (u.filter (fun j => y + 1 < j)).card =
      ((sh u).filter (fun j' => y < j')).card := by
    intro y hy
    have hset : u.filter (fun j => y + 1 < j) =
        ((sh u).filter (fun j' => y < j')).image (fun j' => j' + 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, sh]
      constructor
      · intro ⟨hx, hlt⟩
        refine ⟨x - 1, ⟨?_, ?_⟩, ?_⟩
        · exact ⟨x, hx, rfl⟩
        · omega
        · omega
      · rintro ⟨j', ⟨⟨z, hz, rfl⟩, hlt⟩, rfl⟩
        have hz0 : 0 < z := by
          by_contra hcon
          have hzz : z = 0 := by omega
          exact h0 (hzz ▸ hz)
        have hz1 : z - 1 + 1 = z := by omega
        refine ⟨?_, by omega⟩
        rw [hz1]; exact hz
    rw [hset, Finset.card_image_of_injective _ (fun a b h => by omega)]
  calc AF u = ∑ x ∈ (sh u).image (fun y => y + 1), 2 ^ x * 3 ^ ((u.filter (fun j => x < j)).card) := by
        rw [sh_succ u h0]
        rfl
    _ = ∑ y ∈ sh u, 2 ^ (y + 1) * 3 ^ ((u.filter (fun j => y + 1 < j)).card) := by
        rw [Finset.sum_image (fun a _ b _ h => by omega)]
    _ = ∑ y ∈ sh u, 2 ^ (y + 1) * 3 ^ (((sh u).filter (fun j' => y < j')).card) := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [hcard y hy]
    _ = 2 * AF (sh u) := by
        unfold AF
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y hy
        rw [pow_succ]; ring

private lemma AF_insert_zero (u : Finset ℕ) (h0 : 0 ∈ u) :
    AF u = 3 ^ (u.card - 1) + AF (u.erase 0) := by
  have hins : u = insert 0 (u.erase 0) := (Finset.insert_erase h0).symm
  have hnot : 0 ∉ u.erase 0 := Finset.notMem_erase 0 u
  have hcard0 : (u.filter (fun j => 0 < j)).card = (u.erase 0).card := by
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hj, hpos⟩; exact ⟨fun h => by subst h; omega, hj⟩
    · rintro ⟨hj0, hj⟩; exact ⟨hj, by omega⟩
  have hcardu : (u.erase 0).card = u.card - 1 := by
    have hc : u.card = (u.erase 0).card + 1 := by
      conv_lhs => rw [hins]
      rw [Finset.card_insert_of_notMem hnot]
    omega
  calc AF u = AF (insert 0 (u.erase 0)) := by rw [← hins]
    _ = 2 ^ 0 * 3 ^ ((insert 0 (u.erase 0)).filter (fun j => 0 < j)).card
        + ∑ x ∈ u.erase 0, 2 ^ x * 3 ^ ((insert 0 (u.erase 0)).filter (fun j => x < j)).card := by
        rw [AF, Finset.sum_insert hnot]
    _ = 3 ^ (u.card - 1) + AF (u.erase 0) := by
        have hf0 : (insert 0 (u.erase 0)).filter (fun j => 0 < j) = u.filter (fun j => 0 < j) := by rw [← hins]
        rw [hf0, hcard0, hcardu]
        simp only [pow_zero, one_mul]
        congr 1
        change ∑ x ∈ u.erase 0, 2 ^ x * 3 ^ ((insert 0 (u.erase 0)).filter (fun j => x < j)).card
          = ∑ x ∈ u.erase 0, 2 ^ x * 3 ^ ((u.erase 0).filter (fun j => x < j)).card
        apply Finset.sum_congr rfl
        intro x hx
        have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
        have hfilt : (insert 0 (u.erase 0)).filter (fun j => x < j) = (u.erase 0).filter (fun j => x < j) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨h0j | ⟨hj0, hj⟩, hlt⟩
            · subst h0j; omega
            · exact ⟨⟨hj0, hj⟩, hlt⟩
          · rintro ⟨hj, hlt⟩; exact ⟨Or.inr hj, hlt⟩
        rw [hfilt]

private lemma AF_erase_max (u : Finset ℕ) (M : ℕ) (hM : M ∈ u)
    (hmax : ∀ x ∈ u, x ≠ M → x < M) :
    AF u = 3 * AF (u.erase M) + 2 ^ M := by
  have hins : u = insert M (u.erase M) := (Finset.insert_erase hM).symm
  have hnot : M ∉ u.erase M := Finset.notMem_erase M u
  have hempty : u.filter (fun j => M < j) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [Finset.mem_filter] at hj
    have hne : j ≠ M := by omega
    have := hmax j hj.1 hne
    omega
  calc AF u = ∑ x ∈ insert M (u.erase M), 2 ^ x * 3 ^ ((u.filter (fun j => x < j)).card) := by
        rw [AF, ← hins]
    _ = 2 ^ M * 3 ^ ((u.filter (fun j => M < j)).card)
        + ∑ x ∈ u.erase M, 2 ^ x * 3 ^ ((u.filter (fun j => x < j)).card) := by
        rw [Finset.sum_insert hnot]
    _ = 2 ^ M + ∑ x ∈ u.erase M, 2 ^ x * 3 ^ ((u.filter (fun j => x < j)).card) := by
        rw [hempty, Finset.card_empty, pow_zero, mul_one]
    _ = 2 ^ M + 3 * AF (u.erase M) := by
        congr 1
        change ∑ x ∈ u.erase M, 2 ^ x * 3 ^ ((u.filter (fun j => x < j)).card)
          = 3 * ∑ x ∈ u.erase M, 2 ^ x * 3 ^ (((u.erase M).filter (fun j => x < j)).card)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        have hxlt : x < M := hmax x (Finset.mem_of_mem_erase hx) (Finset.mem_erase.mp hx).1
        have hfilt : u.filter (fun j => x < j) = insert M ((u.erase M).filter (fun j => x < j)) := by
          conv_lhs => rw [hins]
          rw [Finset.filter_insert]
          simp [hxlt]
        rw [hfilt]
        have hnotmem : M ∉ (u.erase M).filter (fun j => x < j) := by
          simp only [Finset.mem_filter, Finset.mem_erase]
          tauto
        rw [Finset.card_insert_of_notMem hnotmem, pow_succ]
        ring
  rw [Nat.add_comm]

private lemma AF_empty : AF ∅ = 0 := by simp [AF]

private lemma pow3_2_step (c : ℕ) : 3 ^ (c + 1) - 2 ^ (c + 1) = 3 * (3 ^ c - 2 ^ c) + 2 ^ c := by
  have h3 : 3 ^ (c + 1) = 3 * 3 ^ c := by rw [pow_succ]; ring
  have h2 : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [pow_succ]; ring
  have hle : 2 ^ c ≤ 3 ^ c := Nat.pow_le_pow_left (by norm_num) c
  have h32 : 3 * (3 ^ c - 2 ^ c) = 3 * 3 ^ c - 3 * 2 ^ c := by rw [Nat.mul_sub]
  omega

private lemma AF_bounds : ∀ l (u : Finset ℕ), u ⊆ Finset.range l →
    3 ^ u.card - 2 ^ u.card ≤ AF u ∧ AF u ≤ 2 ^ (l - u.card) * (3 ^ u.card - 2 ^ u.card) := by
  intro l
  induction l with
  | zero =>
    intro u hu
    have hu0 : u = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have := hu hx
      simp at this
    subst hu0
    simp [AF_empty]
  | succ l ih =>
    intro u hu
    by_cases hl : l ∈ u
    · have hpos : 0 < u.card := Finset.card_pos.mpr ⟨l, hl⟩
      obtain ⟨c, hc⟩ : ∃ c, u.card = c + 1 := ⟨u.card - 1, by omega⟩
      have hsub' : u.erase l ⊆ Finset.range l := by
        intro x hx
        have hx' := hu (Finset.mem_of_mem_erase hx)
        simp only [Finset.mem_range] at hx' ⊢
        have hne : x ≠ l := (Finset.mem_erase.mp hx).1
        omega
      have hmax : ∀ x ∈ u, x ≠ l → x < l := by
        intro x hx hne
        have := hu hx
        simp only [Finset.mem_range] at this
        omega
      have hcard : (u.erase l).card = c := by
        rw [Finset.card_erase_of_mem hl, hc, Nat.add_sub_cancel]
      have hrec := AF_erase_max u l hl hmax
      have ⟨hlo, hhi⟩ := ih (u.erase l) hsub'
      rw [hcard] at hlo hhi
      have hcle : c ≤ l := by
        have := Finset.card_le_card hsub'
        rw [Finset.card_range, hcard] at this
        exact this
      have hpow2 : 2 ^ c ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hcle
      constructor
      · rw [hrec, hc, pow3_2_step c]
        have := Nat.mul_le_mul_left 3 hlo
        omega
      · rw [hrec, hc]
        have hmul : 2 ^ (l - c) * 2 ^ c = 2 ^ l := by
          rw [← pow_add, Nat.sub_add_cancel hcle]
        calc 3 * AF (u.erase l) + 2 ^ l
            ≤ 3 * (2 ^ (l - c) * (3 ^ c - 2 ^ c)) + 2 ^ l := by
              have := Nat.mul_le_mul_left 3 hhi
              omega
          _ = 2 ^ (l - c) * (3 * (3 ^ c - 2 ^ c)) + 2 ^ l := by ring
          _ = 2 ^ (l - c) * (3 * (3 ^ c - 2 ^ c)) + 2 ^ (l - c) * 2 ^ c := by rw [hmul]
          _ = 2 ^ (l - c) * (3 * (3 ^ c - 2 ^ c) + 2 ^ c) := by
              rw [Nat.mul_add]
          _ = 2 ^ (l - c) * (3 ^ (c + 1) - 2 ^ (c + 1)) := by rw [pow3_2_step c]
          _ = 2 ^ (l + 1 - (c + 1)) * (3 ^ (c + 1) - 2 ^ (c + 1)) := by
              congr 2
              omega
    · have hsub : u ⊆ Finset.range l := by
        intro x hx
        have hx' := hu hx
        simp only [Finset.mem_range] at hx' ⊢
        have hne : x ≠ l := fun h => hl (h ▸ hx)
        omega
      have ⟨hlo, hhi⟩ := ih u hsub
      constructor
      · exact hlo
      · calc AF u ≤ 2 ^ (l - u.card) * (3 ^ u.card - 2 ^ u.card) := hhi
          _ ≤ 2 ^ (l + 1 - u.card) * (3 ^ u.card - 2 ^ u.card) := by
              apply Nat.mul_le_mul_right
              apply Nat.pow_le_pow_right (by norm_num)
              omega

private lemma three_pow_mod_two (c : ℕ) : 3 ^ c % 2 = 1 := by
  induction c with
  | zero => norm_num
  | succ c ih =>
    rw [pow_succ, Nat.mul_mod, ih]

private lemma AF_parity (u : Finset ℕ) : (AF u % 2 = 1) ↔ (0 ∈ u) := by
  by_cases h0 : 0 ∈ u
  · have hpos : 0 < u.card := Finset.card_pos.mpr ⟨0, h0⟩
    have hsh := AF_shift (u.erase 0) (Finset.notMem_erase 0 u)
    have h1 : AF u = 3 ^ (u.card - 1) + 2 * AF (sh (u.erase 0)) := by
      rw [AF_insert_zero u h0, hsh]
    rw [h1]
    simp only [h0, iff_true]
    have h3 := three_pow_mod_two (u.card - 1)
    omega
  · have h1 : AF u = 2 * AF (sh u) := AF_shift u h0
    rw [h1]
    simp only [h0, iff_false]
    omega

private lemma sh_subset_range (u : Finset ℕ) (l : ℕ) (hu : u ⊆ Finset.range (l + 1)) (h0 : 0 ∉ u) :
    sh u ⊆ Finset.range l := by
  intro x hx
  simp only [sh, Finset.mem_image] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hz' := hu hz
  simp only [Finset.mem_range] at hz' ⊢
  have hz0 : z ≠ 0 := fun h => h0 (h ▸ hz)
  omega

private lemma sh_erase_subset_range (u : Finset ℕ) (l : ℕ) (hu : u ⊆ Finset.range (l + 1)) :
    sh (u.erase 0) ⊆ Finset.range l := by
  apply sh_subset_range _ l
  · intro x hx
    exact hu (Finset.mem_of_mem_erase hx)
  · exact Finset.notMem_erase 0 u

private lemma AF_inj : ∀ l (u u' : Finset ℕ), u ⊆ Finset.range l → u' ⊆ Finset.range l →
    u.card = u'.card → AF u = AF u' → u = u' := by
  intro l
  induction l with
  | zero =>
    intro u u' hu hu' hc h
    have h1 : u = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have := hu hx
      simp at this
    have h2 : u' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have := hu' hx
      simp at this
    rw [h1, h2]
  | succ l ih =>
    intro u u' hu hu' hc h
    have hpar : 0 ∈ u ↔ 0 ∈ u' := by
      rw [← AF_parity u, ← AF_parity u', h]
    by_cases h0 : 0 ∈ u
    · have h0' : 0 ∈ u' := hpar.mp h0
      have hpos : 0 < u.card := Finset.card_pos.mpr ⟨0, h0⟩
      have hu1 : AF u = 3 ^ (u.card - 1) + 2 * AF (sh (u.erase 0)) := by
        rw [AF_insert_zero u h0, AF_shift (u.erase 0) (Finset.notMem_erase 0 u)]
      have hu1' : AF u' = 3 ^ (u'.card - 1) + 2 * AF (sh (u'.erase 0)) := by
        rw [AF_insert_zero u' h0', AF_shift (u'.erase 0) (Finset.notMem_erase 0 u')]
      have hce : (sh (u.erase 0)).card = (sh (u'.erase 0)).card := by
        rw [card_sh_eq _ (Finset.notMem_erase 0 u), card_sh_eq _ (Finset.notMem_erase 0 u'),
          Finset.card_erase_of_mem h0, Finset.card_erase_of_mem h0', hc]
      have heq : AF (sh (u.erase 0)) = AF (sh (u'.erase 0)) := by
        rw [hu1, hu1', hc] at h
        omega
      have hset : sh (u.erase 0) = sh (u'.erase 0) :=
        ih _ _ (sh_erase_subset_range u l hu) (sh_erase_subset_range u' l hu') hce heq
      have hs1 : (sh (u.erase 0)).image (fun y => y + 1) = u.erase 0 :=
        sh_succ (u.erase 0) (Finset.notMem_erase 0 u)
      have hs2 : (sh (u'.erase 0)).image (fun y => y + 1) = u'.erase 0 :=
        sh_succ (u'.erase 0) (Finset.notMem_erase 0 u')
      have herase : u.erase 0 = u'.erase 0 := by rw [← hs1, hset, hs2]
      rw [← Finset.insert_erase h0, ← Finset.insert_erase h0', herase]
    · have h0' : 0 ∉ u' := fun hh => h0 (hpar.mpr hh)
      have hu1 : AF u = 2 * AF (sh u) := AF_shift u h0
      have hu1' : AF u' = 2 * AF (sh u') := AF_shift u' h0'
      have hce : (sh u).card = (sh u').card := by
        rw [card_sh_eq u h0, card_sh_eq u' h0', hc]
      have heq : AF (sh u) = AF (sh u') := by
        rw [hu1, hu1'] at h
        omega
      have hset : sh u = sh u' :=
        ih _ _ (sh_subset_range u l hu h0) (sh_subset_range u' l hu' h0') hce heq
      rw [← sh_succ u h0, ← sh_succ u' h0', hset]

private lemma comb_core (n : ℕ) (w : ℕ → ℝ) (hw : ∀ i < n, 0 < w i)
    (s : ℝ) (hAs : ∑ i ∈ Finset.range n, Real.sqrt (w i) ≤ s) :
    (n : ℝ)^3 ≤ s^2 * ∑ i ∈ Finset.range n, (w i)⁻¹ := by
  by_cases hn : n = 0
  · subst hn
    simp
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  set t : ℕ → ℝ := fun i => Real.sqrt (w i) with ht
  have htpos : ∀ i < n, 0 < t i := fun i hi => Real.sqrt_pos.mpr (hw i hi)
  have ht2 : ∀ i < n, t i ^ 2 = w i := fun i hi => Real.sq_sqrt (le_of_lt (hw i hi))
  set u : ℕ → ℝ := fun i => Real.sqrt (t i) with hu
  have hupos : ∀ i < n, 0 < u i := fun i hi => Real.sqrt_pos.mpr (htpos i hi)
  have hu2 : ∀ i < n, u i ^ 2 = t i := fun i hi => Real.sq_sqrt (le_of_lt (htpos i hi))
  set A : ℝ := ∑ i ∈ Finset.range n, t i with hA
  set B : ℝ := ∑ i ∈ Finset.range n, (t i)⁻¹ with hB
  set C : ℝ := ∑ i ∈ Finset.range n, (w i)⁻¹ with hC
  have hcs1 : (n : ℝ)^2 ≤ A * B := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun i => u i) (fun i => (u i)⁻¹)
    have h1 : ∑ i ∈ Finset.range n, u i * (u i)⁻¹ = (n : ℝ) := by
      trans ∑ i ∈ Finset.range n, (1 : ℝ)
      · apply Finset.sum_congr rfl
        intro i hi
        rw [mul_inv_cancel₀ (ne_of_gt (hupos i (Finset.mem_range.mp hi)))]
      · simp
    have h2 : ∑ i ∈ Finset.range n, u i ^ 2 = A := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hu2 i (Finset.mem_range.mp hi)
    have h3 : ∑ i ∈ Finset.range n, ((u i)⁻¹) ^ 2 = B := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [inv_pow, hu2 i hi']
    rw [h1, h2, h3] at h
    exact h
  have hcs2 : B^2 ≤ (n:ℝ) * C := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i => (t i)⁻¹)
    have hcard : (((Finset.range n).card : ℕ) : ℝ) = (n:ℝ) := by simp
    rw [hcard] at h
    have h2 : ∑ i ∈ Finset.range n, ((t i)⁻¹) ^ 2 = C := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [inv_pow, ht2 i hi']
    rwa [h2] at h
  have hAn : 0 ≤ A := Finset.sum_nonneg (fun i hi => le_of_lt (htpos i (Finset.mem_range.mp hi)))
  have hCn : 0 ≤ C := Finset.sum_nonneg (fun i hi => by
    have h1 := hw i (Finset.mem_range.mp hi)
    positivity)
  have h1 : (n:ℝ)^4 ≤ A ^ 2 * B ^ 2 := by
    have hp : ((n:ℝ)^2)^2 ≤ (A*B)^2 := pow_le_pow_left₀ (by positivity) hcs1 2
    calc (n:ℝ)^4 = ((n:ℝ)^2)^2 := by ring
      _ ≤ (A*B)^2 := hp
      _ = A ^ 2 * B ^ 2 := by ring
  have h2 : A ^ 2 * B ^ 2 ≤ A ^ 2 * ((n:ℝ) * C) :=
    mul_le_mul_of_nonneg_left hcs2 (sq_nonneg A)
  have h3 : A ^ 2 ≤ s ^ 2 := by nlinarith [hAs, hAn]
  have h4 : A ^ 2 * ((n:ℝ) * C) ≤ s ^ 2 * ((n:ℝ) * C) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have h5 : (n:ℝ)^4 ≤ (n:ℝ) * (s^2 * C) := by
    have h6 : (n:ℝ)^4 ≤ s ^ 2 * ((n:ℝ) * C) := le_trans h1 (le_trans h2 h4)
    nlinarith [h6]
  have h6 : (n:ℝ) * (n:ℝ)^3 ≤ (n:ℝ) * (s^2 * C) := by
    calc (n:ℝ) * (n:ℝ)^3 = (n:ℝ)^4 := by ring
      _ ≤ (n:ℝ) * (s^2 * C) := h5
  exact le_of_mul_le_mul_left h6 hnpos

private lemma sqrt_mul_le_half (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x * y) ≤ (x + y) / 2 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg (x - y)]

private lemma comb_general (V : Finset ℕ) (g : ℕ → ℕ) (d L : ℕ)
    (hg : ∀ v ∈ V, 1 ≤ g v)
    (hgap : ∀ v ∈ V, ∀ v' ∈ V, v < v' → d ≤ (v' - v) * g v * g v')
    (hspan : ∀ v ∈ V, ∀ v' ∈ V, v < v' → v' - v ≤ L) :
    d * (V.card - 1)^3 ≤ L * ((∑ v ∈ V, g v) - 1)^2 ∧
    (∀ q : ℕ, (∀ v ∈ V, g v ≤ q) → d * (V.card - 1) ≤ L * q^2) := by
  classical
  set m := V.card with hm
  by_cases hm2 : m ≤ 1
  · have h0 : m - 1 = 0 := Nat.sub_eq_zero_of_le hm2
    constructor
    · simp [h0]
    · intro q _; simp [h0]
  · have hmge : 2 ≤ m := by omega
    set n := m - 1 with hn_def
    have hn1 : 1 ≤ n := by omega
    have hnlt : n < m := by omega
    let e : Fin m ↪o ℕ := V.orderEmbOfFin (by omega : V.card = m)
    let a : ℕ → ℕ := fun i => if h : i < m then e ⟨i, h⟩ else 0
    have ha_mem : ∀ i, i < m → a i ∈ V := by
      intro i hi
      simp only [a, dif_pos hi]
      have := Finset.orderEmbOfFin_mem V (by omega : V.card = m) ⟨i, hi⟩
      simpa [e] using this
    have ha_mono : ∀ i j, i < j → j < m → a i < a j := by
      intro i j hij hj
      have hi : i < m := lt_trans hij hj
      simp only [a, dif_pos hi, dif_pos hj]
      exact e.strictMono (by simp [hij])
    have ha_inj : ∀ i j, i < m → j < m → a i = a j → i = j := by
      intro i j hi hj h
      simp only [a, dif_pos hi, dif_pos hj] at h
      have := e.injective h
      exact congrArg Fin.val this
    have ha_le : ∀ i j, i ≤ j → j < m → a i ≤ a j := by
      intro i j hij hj
      rcases lt_or_eq_of_le hij with h | h
      · exact le_of_lt (ha_mono i j h hj)
      · subst h; exact le_rfl
    have hspan' : a n - a 0 ≤ L := by
      have h1 : a 0 < a n := ha_mono 0 n (by omega) (by omega)
      have := hspan (a 0) (ha_mem 0 (by omega)) (a n) (ha_mem n (by omega)) h1
      exact this
    have htele : ∀ k ≤ n, ∑ i ∈ Finset.range k, (a (i+1) - a i) = a k - a 0 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        have h1 : a 0 ≤ a k := ha_le 0 k (by omega) (by omega)
        have h2 : a k ≤ a (k+1) := ha_le k (k+1) (Nat.le_succ k) (by omega)
        omega
    have hgap_i : ∀ i < n, d ≤ (a (i+1) - a i) * g (a i) * g (a (i+1)) := by
      intro i hi
      have h1 : a i < a (i+1) := ha_mono i (i+1) (by omega) (by omega)
      exact hgap (a i) (ha_mem i (by omega)) (a (i+1)) (ha_mem (i+1) (by omega)) h1
    have himg : (Finset.range m).image a = V := by
      ext v
      constructor
      · intro hv
        rw [Finset.mem_image] at hv
        obtain ⟨i, hi, rfl⟩ := hv
        exact ha_mem i (Finset.mem_range.mp hi)
      · intro hv
        rw [Finset.mem_image]
        have hmem : v ∈ Set.range e := by
          have hrange := Finset.range_orderEmbOfFin V (by omega : V.card = m)
          rw [hrange]
          exact hv
        obtain ⟨j, hj⟩ := hmem
        refine ⟨j.val, Finset.mem_range.mpr j.isLt, ?_⟩
        simp only [a, dif_pos j.isLt]
        exact hj
    have hsumV : ∑ i ∈ Finset.range m, g (a i) = ∑ v ∈ V, g v := by
      rw [← himg, Finset.sum_image]
      intro i hi j hj hij
      exact ha_inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    set S : ℕ := ∑ v ∈ V, g v with hS
    set SR : ℝ := ∑ i ∈ Finset.range m, (g (a i) : ℝ) with hSR
    have hSR_eq : SR = (S : ℝ) := by
      rw [hSR, ← hsumV]
      push_cast
      rfl
    have hQge : ∀ i < m, (1:ℝ) ≤ (g (a i) : ℝ) := by
      intro i hi
      have := hg (a i) (ha_mem i hi)
      exact_mod_cast this
    have hQpos : ∀ i < m, (0:ℝ) < (g (a i) : ℝ) := fun i hi => lt_of_lt_of_le zero_lt_one (hQge i hi)
    have hSm : m ≤ S := by
      have h1 : ∑ i ∈ Finset.range m, (1:ℕ) ≤ ∑ i ∈ Finset.range m, g (a i) := by
        apply Finset.sum_le_sum
        intro i hi
        exact hg (a i) (ha_mem i (Finset.mem_range.mp hi))
      rw [hsumV] at h1
      simpa using h1
    have hSge1 : 1 ≤ S := by omega
    have hamgm : ∑ i ∈ Finset.range n, Real.sqrt ((g (a i) : ℝ) * (g (a (i+1)) : ℝ)) ≤ SR - 1 := by
      have hstep : ∀ i ∈ Finset.range n,
          Real.sqrt ((g (a i) : ℝ) * (g (a (i+1)) : ℝ)) ≤ ((g (a i) : ℝ) + (g (a (i+1)) : ℝ)) / 2 := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        apply sqrt_mul_le_half
        · exact le_of_lt (hQpos i (by omega))
        · exact le_of_lt (hQpos (i+1) (by omega))
      have h1 := Finset.sum_le_sum hstep
      have hlow : ∑ i ∈ Finset.range n, ((g (a i) : ℝ) + (g (a (i+1)) : ℝ)) / 2
          = SR - ((g (a 0) : ℝ) + (g (a n) : ℝ)) / 2 := by
        have hsum1 : ∑ i ∈ Finset.range n, (g (a i) : ℝ) = SR - (g (a n) : ℝ) := by
          have hs := Finset.sum_range_succ (fun i => (g (a i) : ℝ)) n
          rw [show n + 1 = m by omega] at hs
          linarith [hs, hSR]
        have hsum2 : ∑ i ∈ Finset.range n, (g (a (i+1)) : ℝ) = SR - (g (a 0) : ℝ) := by
          have hs := Finset.sum_range_succ' (fun i => (g (a i) : ℝ)) n
          rw [show n + 1 = m by omega] at hs
          linarith [hs, hSR]
        rw [← Finset.sum_div, Finset.sum_add_distrib, hsum1, hsum2]
        ring
      rw [hlow] at h1
      have hQ0 : (1:ℝ) ≤ (g (a 0) : ℝ) := hQge 0 (by omega)
      have hQn : (1:ℝ) ≤ (g (a n) : ℝ) := hQge n (by omega)
      linarith
    have hcore := comb_core n (fun i => (g (a i) : ℝ) * (g (a (i+1)) : ℝ))
      (fun i hi => mul_pos (hQpos i (by omega)) (hQpos (i+1) (by omega))) (SR - 1) hamgm
    have hsum_inv : (d:ℝ) * ∑ i ∈ Finset.range n, (((g (a i) : ℝ) * (g (a (i+1)) : ℝ))⁻¹) ≤ (L:ℝ) := by
      have hstep : ∀ i ∈ Finset.range n,
          (d:ℝ) * (((g (a i) : ℝ) * (g (a (i+1)) : ℝ))⁻¹) ≤ ((a (i+1) - a i : ℕ) : ℝ) := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hgapi := hgap_i i hi'
        have hcast : (d:ℝ) ≤ ((a (i+1) - a i : ℕ) : ℝ) * (g (a i) : ℝ) * (g (a (i+1)) : ℝ) := by
          exact_mod_cast hgapi
        have hpos : (0:ℝ) < (g (a i) : ℝ) * (g (a (i+1)) : ℝ) :=
          mul_pos (hQpos i (by omega)) (hQpos (i+1) (by omega))
        rw [mul_inv_le_iff₀ hpos]
        linarith [hcast]
      calc (d:ℝ) * ∑ i ∈ Finset.range n, (((g (a i) : ℝ) * (g (a (i+1)) : ℝ))⁻¹)
          = ∑ i ∈ Finset.range n, (d:ℝ) * (((g (a i) : ℝ) * (g (a (i+1)) : ℝ))⁻¹) := by
              rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ Finset.range n, ((a (i+1) - a i : ℕ) : ℝ) := Finset.sum_le_sum hstep
        _ = ((∑ i ∈ Finset.range n, (a (i+1) - a i) : ℕ) : ℝ) := by push_cast; rfl
        _ = ((a n - a 0 : ℕ) : ℝ) := by rw [htele n le_rfl]
        _ ≤ (L:ℝ) := by exact_mod_cast hspan'
    have hmain : (d:ℝ) * (n:ℝ)^3 ≤ (L:ℝ) * ((SR - 1)^2) := by
      have hdnn : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
      calc (d:ℝ) * (n:ℝ)^3
          ≤ (d:ℝ) * ((SR - 1)^2 * ∑ i ∈ Finset.range n, (((g (a i) : ℝ) * (g (a (i+1)) : ℝ))⁻¹)) := by
              apply mul_le_mul_of_nonneg_left hcore hdnn
        _ = (SR - 1)^2 * ((d:ℝ) * ∑ i ∈ Finset.range n, (((g (a i) : ℝ) * (g (a (i+1)) : ℝ))⁻¹)) := by ring
        _ ≤ (SR - 1)^2 * (L:ℝ) := by
              apply mul_le_mul_of_nonneg_left hsum_inv (sq_nonneg _)
        _ = (L:ℝ) * ((SR - 1)^2) := by ring
    have hSR1 : (SR - 1) = ((S - 1 : ℕ) : ℝ) := by
      rw [hSR_eq]
      have : ((S : ℝ)) - 1 = ((S - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hSge1]; norm_num
      linarith
    constructor
    · have hcast : ((d * (m - 1)^3 : ℕ) : ℝ) ≤ ((L * (S - 1)^2 : ℕ) : ℝ) := by
        push_cast
        rw [← hSR1]
        exact hmain
      exact_mod_cast hcast
    · intro q hq
      have hqg : ∀ i < m, g (a i) ≤ q := fun i hi => hq (a i) (ha_mem i hi)
      have hstep : ∀ i ∈ Finset.range n, d ≤ (a (i+1) - a i) * q * q := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have h1 := hgap_i i hi'
        have h2 : g (a i) ≤ q := hqg i (by omega)
        have h3 : g (a (i+1)) ≤ q := hqg (i+1) (by omega)
        have hm1 : (a (i+1) - a i) * g (a i) * g (a (i+1)) ≤ (a (i+1) - a i) * q * q := by
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul_left _ h2
          · exact h3
        omega
      have hsum_le : ∑ i ∈ Finset.range n, d ≤ ∑ i ∈ Finset.range n, (a (i+1) - a i) * q * q :=
        Finset.sum_le_sum hstep
      have hLHS : ∑ i ∈ Finset.range n, d = d * n := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
      have hRHS : ∑ i ∈ Finset.range n, (a (i+1) - a i) * q * q
          = (a n - a 0) * q * q := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, htele n le_rfl]
      rw [hLHS, hRHS] at hsum_le
      calc d * (m - 1) = d * n := by rw [hn_def]
        _ ≤ (a n - a 0) * q * q := hsum_le
        _ ≤ L * q * q := by
            apply Nat.mul_le_mul_right
            apply Nat.mul_le_mul_right
            exact hspan'
        _ = L * q^2 := by ring

private lemma gap_lemma (d k C a a' : ℕ) (hd : 0 < d) (h3 : Nat.Coprime d 3) (haa : a < a') :
    d ≤ (a' - a) * (d / Nat.gcd d (3 ^ k * a + C)) * (d / Nat.gcd d (3 ^ k * a' + C)) := by
  set h := Nat.gcd d (3 ^ k * a + C) with hh
  set h' := Nat.gcd d (3 ^ k * a' + C) with hh'
  have hdvd : h ∣ d := Nat.gcd_dvd_left _ _
  have hdvd' : h' ∣ d := Nat.gcd_dvd_left _ _
  set Q := d / h with hQ
  set Q' := d / h' with hQ'
  have hQh : Q * h = d := Nat.div_mul_cancel hdvd
  have hQ'h' : Q' * h' = d := Nat.div_mul_cancel hdvd'
  have hgpos : 0 < h := Nat.gcd_pos_of_pos_left (3 ^ k * a + C) hd
  have hgpos' : 0 < h' := Nat.gcd_pos_of_pos_left (3 ^ k * a' + C) hd
  have hQpos : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h0 | hpos
    · rw [h0, zero_mul] at hQh; omega
    · exact hpos
  have hQ'pos : 0 < Q' := by
    rcases Nat.eq_zero_or_pos Q' with h0 | hpos
    · rw [h0, zero_mul] at hQ'h'; omega
    · exact hpos
  set g := Nat.gcd h h' with hg
  have gdvd_h : g ∣ h := Nat.gcd_dvd_left _ _
  have gdvd_h' : g ∣ h' := Nat.gcd_dvd_right _ _
  have gdvd_d : g ∣ d := dvd_trans gdvd_h hdvd
  have gcop : Nat.Coprime g 3 := Nat.Coprime.coprime_dvd_left gdvd_d h3
  have gdvd_f : g ∣ 3 ^ k * a + C := dvd_trans gdvd_h (Nat.gcd_dvd_right _ _)
  have gdvd_f' : g ∣ 3 ^ k * a' + C := dvd_trans gdvd_h' (Nat.gcd_dvd_right _ _)
  have hsplit : 3 ^ k * a' + C = (3 ^ k * a + C) + 3 ^ k * (a' - a) := by
    have h1 : a' = a + (a' - a) := (Nat.add_sub_cancel' (le_of_lt haa)).symm
    conv_lhs => rw [h1]
    rw [Nat.mul_add]
    ring
  have gdvd : g ∣ 3 ^ k * (a' - a) := by
    have hsum : g ∣ (3 ^ k * a + C) + 3 ^ k * (a' - a) := by
      rw [← hsplit]; exact gdvd_f'
    exact (Nat.dvd_add_iff_right (k := g) (m := 3 ^ k * a + C) (n := 3 ^ k * (a' - a)) gdvd_f).mpr hsum
  have gcopk : Nat.Coprime g (3 ^ k) := gcop.pow_right k
  have gdvd_aa : g ∣ (a' - a) := by
    rw [Nat.mul_comm] at gdvd
    exact gcopk.dvd_of_dvd_mul_right gdvd
  have g_le : g ≤ a' - a := Nat.le_of_dvd (Nat.sub_pos_of_lt haa) gdvd_aa
  by_cases hcase : a' - a < d
  · have hlcm_dvd : h.lcm h' ∣ d := Nat.lcm_dvd hdvd hdvd'
    have hlcm_le : h.lcm h' ≤ d := Nat.le_of_dvd hd hlcm_dvd
    have hhh : h * h' = g * h.lcm h' := by
      have := Nat.gcd_mul_lcm h h'
      rw [← hg] at this
      exact this.symm
    have hhh_le : h * h' ≤ g * d := by
      rw [hhh]
      exact Nat.mul_le_mul_left g hlcm_le
    have key : (a' - a) * Q * Q' * (h * h') = (a' - a) * d * d := by
      calc (a' - a) * Q * Q' * (h * h') = (a' - a) * (Q * h) * (Q' * h') := by ring
        _ = (a' - a) * d * d := by rw [hQh, hQ'h']
    have key2 : d * (h * h') ≤ (a' - a) * d * d := by
      calc d * (h * h') = (h * h') * d := by ring
        _ ≤ (g * d) * d := Nat.mul_le_mul_right d hhh_le
        _ = d * (g * d) := by ring
        _ ≤ d * ((a' - a) * d) := by
            apply Nat.mul_le_mul_left
            exact Nat.mul_le_mul_right d g_le
        _ = (a' - a) * d * d := by ring
    have hfin : (a' - a) * Q * Q' * (h * h') ≥ d * (h * h') := by
      rw [key]; exact key2
    exact Nat.le_of_mul_le_mul_right hfin (Nat.mul_pos hgpos hgpos')
  · have hda : d ≤ a' - a := by omega
    calc d = d * 1 := (Nat.mul_one d).symm
      _ ≤ (a' - a) * (Q * Q') := Nat.mul_le_mul hda (by nlinarith)
      _ = (a' - a) * Q * Q' := by ring


private lemma div_gcd_pos (d x : ℕ) (hd : 0 < d) : 0 < d / Nat.gcd d x := by
  have h1 : d / Nat.gcd d x * Nat.gcd d x = d := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  rcases Nat.eq_zero_or_pos (d / Nat.gcd d x) with h | h
  · rw [h, zero_mul] at h1; omega
  · exact h

end CollatzIC

theorem Conjectures.Collatz.IntegerCompletionCount : (by
  classical
  exact (let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; let R : ℕ → Finset ℕ → Finset ℕ := fun n s => (Finset.range n).image (F n s); ∀ (n l w : ℕ) (t : Finset ℕ) (H : Finset (Finset ℕ)), l ≤ n → w ≤ l → t ⊆ Finset.range n → (∀ i ∈ t, l ≤ i) → 0 < w+t.card → 3^(w+t.card) < 2^n → (∀ u ∈ H, u ⊆ Finset.range l ∧ u.card = w) → let d : ℕ := 2^n - 3^(w+t.card); let Q : Finset ℕ → ℕ := fun u => d / Nat.gcd d (F n (u ∪ t) 0); let L : ℕ := (3^w - 2^w) * (2^(l-w) - 1); let m := H.card; d * (m - 1)^3 ≤ L * (H.sum Q - 1)^2 ∧ (∀ q : ℕ, (∀ u ∈ H, Q u ≤ q) → d * (m - 1) ≤ L * q^2))) := by
  classical
  dsimp only
  intro n l w t H hln hwl ht_sub ht_ge hwpos hlt hH
  set k := t.card with hk
  set d := 2 ^ n - 3 ^ (w + k) with hd_def
  set L := (3 ^ w - 2 ^ w) * (2 ^ (l - w) - 1) with hL_def
  set C := CollatzIC.AF t with hC_def
  have hd_pos : 0 < d := by
    rw [hd_def]; omega
  have h3n : ¬ (3 ∣ 2 ^ n) := by
    intro h
    have h2 := (Nat.prime_three).dvd_of_dvd_pow h
    norm_num at h2
  have h3d : ¬ (3 ∣ d) := by
    intro h
    apply h3n
    have h3pow : 3 ∣ 3 ^ (w + k) := dvd_pow_self 3 (by omega)
    have hsum := Nat.dvd_add h h3pow
    have heq : d + 3 ^ (w + k) = 2 ^ n := by
      rw [hd_def]; omega
    rwa [heq] at hsum
  have hcop : Nat.Coprime d 3 := by
    rw [Nat.coprime_comm]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr h3d
  have hF : ∀ u ∈ H, CollatzIC.FF n (u ∪ t) 0 = 3 ^ k * CollatzIC.AF u + C := by
    intro u hu
    obtain ⟨husub, hcard⟩ := hH u hu
    have hAB : ∀ x ∈ u, ∀ y ∈ t, x < y := by
      intro x hx y hy
      have hx' := Finset.mem_range.mp (husub hx)
      have hy' := ht_ge y hy
      omega
    have hsub : u ∪ t ⊆ Finset.range n := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (husub h)) hln)
      · exact ht_sub h
    have h := CollatzIC.FF_union n u t hAB hsub
    rw [← hk] at h
    show CollatzIC.FF n (u ∪ t) 0 = 3 ^ k * CollatzIC.AF u + C
    rw [hC_def]
    exact h
  have hAFb : ∀ u ∈ H, 3 ^ w - 2 ^ w ≤ CollatzIC.AF u ∧ CollatzIC.AF u ≤ 2 ^ (l - w) * (3 ^ w - 2 ^ w) := by
    intro u hu
    obtain ⟨husub, hcard⟩ := hH u hu
    have h := CollatzIC.AF_bounds l u husub
    rw [hcard] at h
    exact h
  have hAFi : ∀ u ∈ H, ∀ u' ∈ H, CollatzIC.AF u = CollatzIC.AF u' → u = u' := by
    intro u hu u' hu' heq
    obtain ⟨husub, hcard⟩ := hH u hu
    obtain ⟨hu'sub, hcard'⟩ := hH u' hu'
    exact CollatzIC.AF_inj l u u' husub hu'sub (by rw [hcard, hcard']) heq
  have hinj_on : Set.InjOn CollatzIC.AF ↑H := by
    intro u hu u' hu' heq
    exact hAFi u (Finset.mem_coe.mp hu) u' (Finset.mem_coe.mp hu') heq
  set V := H.image CollatzIC.AF with hV
  have hVcard : V.card = H.card := by
    rw [hV]
    exact Finset.card_image_of_injOn hinj_on
  set g : ℕ → ℕ := fun v => d / Nat.gcd d (3 ^ k * v + C) with hg_def
  have hg_eq : ∀ u ∈ H, g (CollatzIC.AF u) = d / Nat.gcd d (CollatzIC.FF n (u ∪ t) 0) := by
    intro u hu
    simp only [hg_def]
    rw [hF u hu]
  have hsum_g : ∑ v ∈ V, g v = ∑ u ∈ H, d / Nat.gcd d (CollatzIC.FF n (u ∪ t) 0) := by
    rw [hV]
    rw [Finset.sum_image hinj_on]
    apply Finset.sum_congr rfl
    intro u hu
    exact hg_eq u hu
  have hgap_g : ∀ v ∈ V, ∀ v' ∈ V, v < v' → d ≤ (v' - v) * g v * g v' := by
    intro v hv v' hv' hlt
    rw [hV] at hv hv'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hv'
    have h1 : g (CollatzIC.AF u) = d / Nat.gcd d (3 ^ k * CollatzIC.AF u + C) := by
      simp only [hg_def]
    have h2 : g (CollatzIC.AF u') = d / Nat.gcd d (3 ^ k * CollatzIC.AF u' + C) := by
      simp only [hg_def]
    rw [h1, h2]
    exact CollatzIC.gap_lemma d k C (CollatzIC.AF u) (CollatzIC.AF u') hd_pos hcop hlt
  have hspan_g : ∀ v ∈ V, ∀ v' ∈ V, v < v' → v' - v ≤ L := by
    intro v hv v' hv' hlt
    rw [hV] at hv hv'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hv'
    have hb := hAFb u hu
    have hb' := hAFb u' hu'
    rw [hL_def]
    have hmul : (3 ^ w - 2 ^ w) * (2 ^ (l - w) - 1)
        = 2 ^ (l - w) * (3 ^ w - 2 ^ w) - (3 ^ w - 2 ^ w) := by
      rw [Nat.mul_comm, Nat.sub_mul, one_mul]
    rw [hmul]
    omega
  have hg1 : ∀ v ∈ V, 1 ≤ g v := by
    intro v hv
    simp only [hg_def]
    have := CollatzIC.div_gcd_pos d (3 ^ k * v + C) hd_pos
    omega
  have hcomb := CollatzIC.comb_general V g d L hg1 hgap_g hspan_g
  have hsum1 : ∑ v ∈ V, g v = ∑ u ∈ H, d / Nat.gcd d (CollatzIC.FF n (u ∪ t) 0) := hsum_g
  constructor
  · have h1 := hcomb.1
    rw [hVcard, hsum_g] at h1
    exact h1
  · intro q hq
    have hq' : ∀ v ∈ V, g v ≤ q := by
      intro v hv
      rw [hV] at hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      rw [hg_eq u hu]
      exact hq u hu
    have h2 := hcomb.2 q hq'
    rwa [hVcard] at h2
