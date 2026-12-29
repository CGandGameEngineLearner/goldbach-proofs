import Mathlib



namespace KLNNec

abbrev G := Fin 2 → ZMod 2

lemma sum_pair_eq_zero_iff {ι : Type} (s : Finset ι) (f : ι → ℤ) (q : ι → G) :
    (∑ i ∈ s, (f i, q i)) = 0 ↔ (∑ i ∈ s, f i = 0 ∧ ∑ i ∈ s, q i = 0) := by
  rw [Prod.ext_iff]
  simp [Prod.fst_sum, Prod.snd_sum]

lemma G_add_self (g : G) : g + g = 0 := by
  revert g
  decide

lemma G_add_eq_zero_iff (g h : G) : g + h = 0 ↔ g = h := by
  constructor
  · intro hgh
    calc g = g + (h + h) := by rw [G_add_self h, add_zero]
      _ = (g + h) + h := by ac_rfl
      _ = h := by rw [hgh, zero_add]
  · intro hgh
    rw [hgh, G_add_self]

lemma G_add_ne_zero (g h : G) (hg : g ≠ h) : g + h ≠ 0 := by
  intro h0
  exact hg ((G_add_eq_zero_iff g h).1 h0)

lemma G_eq_add_of_add_eq (a b c : G) (h : a + b = c) : b = c + a := by
  calc b = 0 + b := by rw [zero_add]
    _ = (a + a) + b := by rw [G_add_self a]
    _ = (a + b) + a := by ac_rfl
    _ = c + a := by rw [h]

lemma G_eq_add_of_add_eq' (a b c : G) (h : a + b = c) : a = c + b := by
  calc a = a + 0 := by rw [add_zero]
    _ = a + (b + b) := by rw [G_add_self b]
    _ = (a + b) + b := by ac_rfl
    _ = c + b := by rw [h]

-- finite facts over G

lemma G_pair_sum_of_three (D : Finset G) (hD : 3 ≤ D.card) (x : G) (hx : x ≠ 0) :
    ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ a + b = x := by
  revert D x
  decide

lemma G_pair_sum_distinct (x : G) (hx : x ≠ 0) :
    ∃ a b : G, a ≠ b ∧ a + b = x := by
  revert x
  decide

lemma G_nsmul_parity (n : ℕ) (u : G) :
    n • u = if n % 2 = 0 then (0 : G) else u := by
  have h2 : (2 : ℕ) • u = 0 := by
    rw [two_nsmul]
    exact G_add_self u
  have hmod : n • u = (n % 2) • u := nsmul_eq_mod_nsmul (n := 2) n h2
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [h]
    simp
  · rw [h]
    simp

lemma G_nsmul_zmod2 (a : ZMod 2) (n : ℕ) :
    n • a = if n % 2 = 0 then 0 else a := by
  have h2 : (2 : ℕ) • a = 0 := by
    rw [two_nsmul]
    fin_cases a <;> decide
  have hmod : n • a = (n % 2) • a := nsmul_eq_mod_nsmul (n := 2) n h2
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [h]
    simp
  · rw [h]
    simp

-- subset-sum set A_k

def Asum {α : Type} [DecidableEq α] (P : Finset α) (r : α → G) (k : ℕ) : Finset G :=
  (P.powersetCard k).image (fun T => ∑ i ∈ T, r i)

lemma mem_Asum {α : Type} [DecidableEq α] {P : Finset α} {r : α → G} {k : ℕ} {x : G} :
    x ∈ Asum P r k ↔ ∃ T ⊆ P, T.card = k ∧ (∑ i ∈ T, r i) = x := by
  simp only [Asum, Finset.mem_image, Finset.mem_powersetCard]
  constructor
  · rintro ⟨T, ⟨hTP, hcard⟩, hsum⟩
    exact ⟨T, hTP, hcard, hsum⟩
  · rintro ⟨T, hTP, hcard, hsum⟩
    exact ⟨T, ⟨hTP, hcard⟩, hsum⟩

lemma Asum_zero {α : Type} [DecidableEq α] (P : Finset α) (r : α → G) :
    Asum P r 0 = {0} := by
  ext x
  rw [mem_Asum]
  constructor
  · rintro ⟨T, hTP, hcard, hsum⟩
    have hT0 : T = ∅ := Finset.card_eq_zero.mp hcard
    subst hT0
    simp only [Finset.sum_empty] at hsum
    simp [hsum]
  · intro hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    refine ⟨∅, Finset.empty_subset P, by simp, by simp⟩

lemma Asum_one {α : Type} [DecidableEq α] (P : Finset α) (r : α → G) :
    Asum P r 1 = P.image r := by
  ext x
  rw [mem_Asum]
  constructor
  · rintro ⟨T, hTP, hcard, hsum⟩
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [Finset.sum_singleton] at hsum
    exact Finset.mem_image.mpr ⟨i, hTP (by simp), hsum⟩
  · intro hx
    obtain ⟨i, hiP, hri⟩ := Finset.mem_image.mp hx
    refine ⟨{i}, ?_, by simp, ?_⟩
    · simpa using hiP
    · simp [hri]

lemma Asum_mono {α : Type} [DecidableEq α] {P Q : Finset α} (hPQ : P ⊆ Q)
    (r : α → G) (k : ℕ) : Asum P r k ⊆ Asum Q r k := by
  intro x hx
  rw [mem_Asum] at hx ⊢
  obtain ⟨T, hTP, hcard, hsum⟩ := hx
  exact ⟨T, hTP.trans hPQ, hcard, hsum⟩

-- repeated value lemma

lemma exists_repeat_of_card_lt_image {α : Type} [DecidableEq α]
    (P : Finset α) (r : α → G) (h : (P.image r).card < P.card) :
    ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ r i = r j := by
  by_contra hcon
  push Not at hcon
  have hinj : Set.InjOn r (P : Set α) := by
    intro i hi j hj hij
    by_contra hij'
    exact hcon i hi j hj hij' hij
  have hcard : (P.image r).card = P.card := Finset.card_image_of_injOn hinj
  omega

lemma image_erase_eq_image {α : Type} [DecidableEq α]
    (P : Finset α) (r : α → G) {i j : α}
    (hi : i ∈ P) (hj : j ∈ P) (hij : i ≠ j) (hri : r i = r j) :
    (P.erase i).image r = P.image r := by
  apply Finset.Subset.antisymm
  · exact Finset.image_subset_image (Finset.erase_subset i P)
  · intro x hx
    obtain ⟨k, hkP, hrk⟩ := Finset.mem_image.mp hx
    by_cases hki : k = i
    · subst hki
      refine Finset.mem_image.mpr ⟨j, ?_, ?_⟩
      · exact Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      · rw [← hri, hrk]
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hki, hkP⟩, hrk⟩

lemma Asum_two_eq_univ_of_repeat {α : Type} [DecidableEq α]
    (P : Finset α) (r : α → G)
    (hsupp : 3 ≤ (P.image r).card)
    (hrep : ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ r i = r j) :
    Asum P r 2 = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  rw [mem_Asum]
  by_cases hx0 : x = 0
  · subst hx0
    obtain ⟨i, hiP, j, hjP, hij, hrij⟩ := hrep
    refine ⟨{i, j}, ?_, by simp [hij], ?_⟩
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    · rw [Finset.sum_pair hij, hrij, G_add_self]
  · obtain ⟨a, haD, b, hbD, hab, habx⟩ := G_pair_sum_of_three (P.image r) hsupp x hx0
    obtain ⟨i, hiP, hri⟩ := Finset.mem_image.mp haD
    obtain ⟨j, hjP, hrj⟩ := Finset.mem_image.mp hbD
    have hij : i ≠ j := by
      intro h
      subst h
      exact hab (hri.symm.trans hrj)
    refine ⟨{i, j}, ?_, by simp [hij], ?_⟩
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    · rw [Finset.sum_pair hij, hri, hrj, habx]

lemma Asum_two_eq_erase_zero_of_inj {α : Type} [DecidableEq α]
    (P : Finset α) (r : α → G)
    (hcard : 3 ≤ P.card) (hinj : Set.InjOn r (P : Set α)) :
    Asum P r 2 = Finset.univ.erase 0 := by
  ext x
  rw [Finset.mem_erase, mem_Asum]
  constructor
  · rintro ⟨T, hTP, hcardT, hsum⟩
    constructor
    · intro hx0
      subst hx0
      obtain ⟨i, j, hij, hTij⟩ := Finset.card_eq_two.mp hcardT
      subst hTij
      have hiP : i ∈ P := hTP (by simp)
      have hjP : j ∈ P := hTP (by simp)
      rw [Finset.sum_pair hij] at hsum
      have hrij : r i = r j := (G_add_eq_zero_iff (r i) (r j)).1 (by simpa using hsum)
      exact hij (hinj hiP hjP hrij)
    · exact Finset.mem_univ x
  · rintro ⟨hx0, hxuniv⟩
    have himg : (P.image r).card = P.card := Finset.card_image_of_injOn hinj
    have hD : 3 ≤ (P.image r).card := by omega
    obtain ⟨a, haD, b, hbD, hab, habx⟩ := G_pair_sum_of_three (P.image r) hD x hx0
    obtain ⟨i, hiP, hri⟩ := Finset.mem_image.mp haD
    obtain ⟨j, hjP, hrj⟩ := Finset.mem_image.mp hbD
    have hij : i ≠ j := by
      intro h
      subst h
      exact hab (hri.symm.trans hrj)
    refine ⟨{i, j}, ?_, by simp [hij], ?_⟩
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    · rw [Finset.sum_pair hij, hri, hrj, habx]

lemma Asum_compl {α : Type} [DecidableEq α]
    (P : Finset α) (r : α → G) {k : ℕ} (hk : k ≤ P.card) :
    Asum P r (P.card - k) = (Asum P r k).image (fun y => (∑ i ∈ P, r i) + y) := by
  ext x
  rw [mem_Asum, Finset.mem_image]
  constructor
  · rintro ⟨T, hTP, hcardT, hsumT⟩
    let U := P \ T
    have hUcard : U.card = k := by
      have h1 : U.card = P.card - T.card := Finset.card_sdiff_of_subset hTP
      omega
    have hUT : U ⊆ P := Finset.sdiff_subset
    have hPsum : (∑ i ∈ U, r i) + (∑ i ∈ T, r i) = ∑ i ∈ P, r i :=
      Finset.sum_sdiff hTP
    have hTrel : (∑ i ∈ T, r i) = (∑ i ∈ P, r i) + (∑ i ∈ U, r i) :=
      G_eq_add_of_add_eq (∑ i ∈ U, r i) (∑ i ∈ T, r i) (∑ i ∈ P, r i) hPsum
    refine ⟨∑ i ∈ U, r i, ?_, ?_⟩
    · exact (mem_Asum).2 ⟨U, hUT, hUcard, rfl⟩
    · rw [← hTrel, hsumT]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨U, hUP, hUcard, hsumU⟩ := (mem_Asum).1 hy
    let T := P \ U
    have hTcard : T.card = P.card - k := by
      have h1 : T.card = P.card - U.card := Finset.card_sdiff_of_subset hUP
      omega
    have hTP : T ⊆ P := Finset.sdiff_subset
    have hPsum : (∑ i ∈ T, r i) + (∑ i ∈ U, r i) = ∑ i ∈ P, r i :=
      Finset.sum_sdiff hUP
    have hTrel : (∑ i ∈ T, r i) = (∑ i ∈ P, r i) + (∑ i ∈ U, r i) :=
      G_eq_add_of_add_eq (∑ i ∈ U, r i) (∑ i ∈ T, r i) (∑ i ∈ P, r i)
        (by simpa [add_comm] using hPsum)
    refine ⟨T, hTP, hTcard, ?_⟩
    rw [hTrel, hsumU]


lemma G_sum_zero_or {α : Type} [DecidableEq α]
    (T : Finset α) (e : α → G) (δ : G)
    (h : ∀ i ∈ T, e i = 0 ∨ e i = δ) :
    (∑ i ∈ T, e i = 0) ∨ (∑ i ∈ T, e i = δ) := by
  induction T using Finset.induction_on with
  | empty =>
      left
      simp
  | insert a T ha ih =>
      have haT : e a = 0 ∨ e a = δ := h a (by simp)
      have hT : ∀ i ∈ T, e i = 0 ∨ e i = δ := by
        intro i hi
        exact h i (by simp [hi])
      have hpre := ih hT
      rw [Finset.sum_insert ha]
      rcases haT with h0 | hd
      · rcases hpre with h0' | hd'
        · left
          simp [h0, h0']
        · right
          simp [h0, hd']
      · rcases hpre with h0' | hd'
        · right
          simp [hd, h0']
        · left
          simp [hd, hd', G_add_self]

lemma Asum_support_singleton {α : Type} [DecidableEq α]
    (P : Finset α) (r : α → G) (u : G) (k : ℕ)
    (hsup : ∀ i ∈ P, r i = u) (hk : k ≤ P.card) :
    Asum P r k = { (if k % 2 = 0 then (0 : G) else u) } := by
  ext x
  rw [mem_Asum, Finset.mem_singleton]
  constructor
  · rintro ⟨T, hTP, hcard, hsum⟩
    have hsum' : ∑ i ∈ T, r i = T.card • u := by
      calc ∑ i ∈ T, r i = ∑ i ∈ T, u := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hsup i (hTP hi)
        _ = T.card • u := Finset.sum_const u
    rw [← hsum, hsum', ← hcard, G_nsmul_parity]
  · intro hx
    obtain ⟨T, hTP, hcard⟩ := Finset.exists_subset_card_eq (s := P) (n := k) hk
    refine ⟨T, hTP, hcard, ?_⟩
    have hsum' : ∑ i ∈ T, r i = T.card • u := by
      calc ∑ i ∈ T, r i = ∑ i ∈ T, u := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hsup i (hTP hi)
        _ = T.card • u := Finset.sum_const u
    rw [hsum', hcard, G_nsmul_parity, hx]

lemma Asum_support_two {α : Type} [DecidableEq α]
    (P : Finset α) (r : α → G) {u v : G} (hne : u ≠ v)
    (huv : ∀ i ∈ P, r i = u ∨ r i = v)
    (hu_mem : u ∈ P.image r) (hv_mem : v ∈ P.image r)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ P.card - 1) :
    Asum P r k =
      { (if k % 2 = 0 then (0 : G) else u),
        (if k % 2 = 0 then (0 : G) else u) + (u + v) } := by
  let C : G := if k % 2 = 0 then (0 : G) else u
  let δ : G := u + v
  have hmem_pair : ∀ T ⊆ P, T.card = k →
      (∑ i ∈ T, r i = C) ∨ (∑ i ∈ T, r i = C + δ) := by
    intro T hTP hcardT
    let e : α → G := fun i => r i + u
    have hTsum : ∑ i ∈ T, r i = (∑ i ∈ T, e i) + T.card • u := by
      have hpoint : ∀ i ∈ T, r i = u + e i := by
        intro i hi
        dsimp [e]
        calc r i = (r i + u) + u := by rw [add_assoc, G_add_self u, add_zero]
          _ = u + (r i + u) := by ac_rfl
      calc ∑ i ∈ T, r i = ∑ i ∈ T, (u + e i) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hpoint i hi
        _ = (∑ i ∈ T, u) + ∑ i ∈ T, e i := Finset.sum_add_distrib
        _ = (∑ i ∈ T, e i) + T.card • u := by
              rw [Finset.sum_const]
              exact add_comm _ _
    have hev : ∀ i ∈ T, e i = 0 ∨ e i = δ := by
      intro i hi
      rcases huv i (hTP hi) with h | h
      · left
        dsimp [e]
        rw [h, G_add_self]
      · right
        dsimp [e, δ]
        rw [h, add_comm]
    have hesum := G_sum_zero_or T e δ hev
    have hcardu : T.card • u = C := by
      rw [hcardT]
      dsimp [C]
      rw [G_nsmul_parity]
    rw [hTsum, hcardu]
    rcases hesum with h0 | hd
    · left
      rw [h0, zero_add]
    · right
      rw [hd, add_comm]
  have hboth : C ∈ Asum P r k ∧ C + δ ∈ Asum P r k := by
    have hT0ex : ∃ T0 ⊆ P, T0.card = k :=
      Finset.exists_subset_card_eq (s := P) (n := k) (by omega)
    obtain ⟨T0, hT0P, hT0card⟩ := hT0ex
    have hcross : ∃ i ∈ T0, ∃ j ∈ P, j ∉ T0 ∧ r i ≠ r j := by
      by_contra hcon
      push Not at hcon
      have hT0ne : T0.Nonempty := by
        rw [← Finset.card_pos]
        omega
      have hcompne : (P \ T0).Nonempty := by
        rw [← Finset.card_pos]
        have hc : (P \ T0).card = P.card - k := by
          rw [Finset.card_sdiff_of_subset hT0P, hT0card]
        omega
      obtain ⟨i0, hi0⟩ := hT0ne
      obtain ⟨j0, hj0⟩ := hcompne
      have hj0P : j0 ∈ P := (Finset.mem_sdiff.mp hj0).1
      have hj0not : j0 ∉ T0 := (Finset.mem_sdiff.mp hj0).2
      have hval : ∀ x ∈ P, r x = r i0 := by
        intro x hxP
        by_cases hxT : x ∈ T0
        · have h1 : r i0 = r j0 := hcon i0 hi0 j0 hj0P hj0not
          have h2 : r x = r j0 := hcon x hxT j0 hj0P hj0not
          rw [h2, ← h1]
        · exact (hcon i0 hi0 x hxP hxT).symm
      obtain ⟨a, haP, rha⟩ := Finset.mem_image.mp hu_mem
      obtain ⟨b, hbP, rhb⟩ := Finset.mem_image.mp hv_mem
      have hua : r i0 = u := by
        calc r i0 = r a := (hval a haP).symm
          _ = u := rha
      have hib : r i0 = v := by
        calc r i0 = r b := (hval b hbP).symm
          _ = v := rhb
      exact hne (hua.symm.trans hib)
    obtain ⟨i, hiT0, j, hjP, hjnot, hrij⟩ := hcross
    have hiP : i ∈ P := hT0P hiT0
    have hj_not_erase : j ∉ T0.erase i := by
      rw [Finset.mem_erase]
      intro h
      exact hjnot h.2
    let T1 := insert j (T0.erase i)
    have hT1sub : T1 ⊆ P := by
      intro x hx
      simp only [T1, Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | ⟨hxi, hxT⟩
      · exact hjP
      · exact hT0P hxT
    have hT1card : T1.card = k := by
      have h1 : (T0.erase i).card = T0.card - 1 := Finset.card_erase_of_mem hiT0
      dsimp [T1]
      rw [Finset.card_insert_of_notMem hj_not_erase, h1, hT0card]
      omega
    have hT0sum : r i + ∑ x ∈ T0.erase i, r x = ∑ x ∈ T0, r x :=
      Finset.add_sum_erase T0 r hiT0
    have hT1sum : ∑ x ∈ T1, r x = r j + ∑ x ∈ T0.erase i, r x := by
      dsimp [T1]
      rw [Finset.sum_insert hj_not_erase]
    have hδij : r i + r j = δ := by
      rcases huv i hiP with hi | hi <;> rcases huv j hjP with hj | hj
      · rw [hi, hj] at hrij
        exact absurd rfl hrij
      · rw [hi, hj]
      · rw [hi, hj]
        exact add_comm v u
      · rw [hi, hj] at hrij
        exact absurd rfl hrij
    have hrel : ∑ x ∈ T1, r x = (∑ x ∈ T0, r x) + δ := by
      rw [hT1sum]
      calc r j + ∑ x ∈ T0.erase i, r x
          = 0 + (r j + ∑ x ∈ T0.erase i, r x) := by rw [zero_add]
        _ = (r i + r i) + (r j + ∑ x ∈ T0.erase i, r x) := by rw [G_add_self (r i)]
        _ = (r i + r j) + (r i + ∑ x ∈ T0.erase i, r x) := by ac_rfl
        _ = δ + (∑ x ∈ T0, r x) := by rw [hδij, hT0sum]
        _ = (∑ x ∈ T0, r x) + δ := by rw [add_comm]
    have hT0mem := hmem_pair T0 hT0P hT0card
    constructor
    · rcases hT0mem with h | h
      · exact (mem_Asum).2 ⟨T0, hT0P, hT0card, h⟩
      · refine (mem_Asum).2 ⟨T1, hT1sub, hT1card, ?_⟩
        rw [hrel, h]
        calc C + δ + δ = C + (δ + δ) := by rw [add_assoc]
          _ = C := by rw [G_add_self δ, add_zero]
    · rcases hT0mem with h | h
      · refine (mem_Asum).2 ⟨T1, hT1sub, hT1card, ?_⟩
        rw [hrel, h]
      · exact (mem_Asum).2 ⟨T0, hT0P, hT0card, h⟩
  ext x
  rw [mem_Asum, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨T, hTP, hcardT, hsum⟩
    have h := hmem_pair T hTP hcardT
    rw [← hsum]
    exact h
  · intro hx
    dsimp [C, δ] at hboth hx
    rcases hx with rfl | rfl
    · exact (mem_Asum).1 hboth.1
    · exact (mem_Asum).1 hboth.2


lemma image_card_le_four {α : Type} [DecidableEq α] (P : Finset α) (r : α → G) :
    (P.image r).card ≤ 4 := by
  have hG : (Finset.univ : Finset G).card = 4 := by decide
  calc (P.image r).card ≤ (Finset.univ : Finset G).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = 4 := hG

lemma G_image_univ_add (S : G) :
    (Finset.univ : Finset G).image (fun y => S + y) = Finset.univ := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro _
    trivial
  · intro _
    refine ⟨S + x, ?_⟩
    calc S + (S + x) = (S + S) + x := by rw [add_assoc]
      _ = x := by rw [G_add_self S, zero_add]

lemma Asum_eq_univ_of_card_ge_five_aux {α : Type} [DecidableEq α] :
    ∀ M : ℕ, 5 ≤ M → ∀ (P : Finset α) (r : α → G) (k : ℕ),
      P.card = M → 3 ≤ (P.image r).card →
      2 ≤ k → k ≤ M - 2 → Asum P r k = Finset.univ := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro hM P r k hPcard hsupp hk2 hkM
    have hrep : ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ r i = r j := by
      apply exists_repeat_of_card_lt_image
      have himg := image_card_le_four P r
      omega
    have hA2 : Asum P r 2 = Finset.univ :=
      Asum_two_eq_univ_of_repeat P r hsupp hrep
    by_cases htop : k = M - 2
    · have hcomp := Asum_compl (P := P) (r := r) (k := 2) (by omega)
      have hPk : P.card - 2 = k := by omega
      rw [hPk, hA2, G_image_univ_add] at hcomp
      exact hcomp
    · have hk3 : k ≤ M - 3 := by omega
      by_cases hM5 : M = 5
      · have hk_eq2 : k = 2 := by omega
        rw [hk_eq2]
        exact hA2
      · have hM6 : 6 ≤ M := by omega
        obtain ⟨i, hiP, j, hjP, hij, hrij⟩ := hrep
        let P' := P.erase i
        have hP'card : P'.card = M - 1 := by
          dsimp [P']
          rw [Finset.card_erase_of_mem hiP, hPcard]
        have hP'img : P'.image r = P.image r := image_erase_eq_image P r hiP hjP hij hrij
        have hsupp' : 3 ≤ (P'.image r).card := by rw [hP'img]; exact hsupp
        have h5' : 5 ≤ M - 1 := by omega
        have hk' : k ≤ (M - 1) - 2 := by omega
        have huniv' : Asum P' r k = Finset.univ :=
          ih (M - 1) (by omega) h5' P' r k hP'card hsupp' hk2 hk'
        have hsub : Asum P' r k ⊆ Asum P r k :=
          Asum_mono (Finset.erase_subset i P) r k
        apply Finset.eq_univ_of_forall
        intro x
        have hx : x ∈ (Finset.univ : Finset G) := Finset.mem_univ x
        rw [← huniv'] at hx
        exact hsub hx

lemma Asum_eq_univ_of_card_ge_five {α : Type} [DecidableEq α]
    (P : Finset α) (r : α → G) (k : ℕ)
    (hM : 5 ≤ P.card) (hsupp : 3 ≤ (P.image r).card)
    (hk2 : 2 ≤ k) (hkM : k ≤ P.card - 2) :
    Asum P r k = Finset.univ :=
  Asum_eq_univ_of_card_ge_five_aux P.card hM P r k rfl hsupp hk2 hkM


def orth (δ : G) : G :=
  if δ 0 = 0 then (fun i : Fin 2 => if i = 0 then (1 : ZMod 2) else 0)
  else if δ 1 = 0 then (fun i : Fin 2 => if i = 0 then (0 : ZMod 2) else 1)
  else (fun _ : Fin 2 => (1 : ZMod 2))

def dotG (c x : G) : ZMod 2 := c 0 * x 0 + c 1 * x 1

def linHom (δ : G) : G →+ ZMod 2 where
  toFun := fun x => dotG (orth δ) x
  map_zero' := by simp [dotG]
  map_add' := by
    intro x y
    dsimp [dotG]
    ring

lemma orth_dot_self (δ : G) (hδ : δ ≠ 0) : dotG (orth δ) δ = 0 := by
  revert δ
  decide

lemma orth_dot_eq_zero_iff (δ x : G) (hδ : δ ≠ 0) :
    dotG (orth δ) x = 0 ↔ x = 0 ∨ x = δ := by
  revert δ x
  decide

lemma linHom_apply (δ x : G) : linHom δ x = dotG (orth δ) x := rfl

lemma linHom_delta (δ : G) (hδ : δ ≠ 0) : linHom δ δ = 0 :=
  orth_dot_self δ hδ

lemma linHom_eq_zero_iff (δ x : G) (hδ : δ ≠ 0) :
    linHom δ x = 0 ↔ x = 0 ∨ x = δ :=
  orth_dot_eq_zero_iff δ x hδ

lemma linHom_eq_zero_or_one (δ x : G) :
    linHom δ x = 0 ∨ linHom δ x = 1 := by
  revert δ x
  decide

lemma linHom_val_add_one (δ x : G) (h : linHom δ x ≠ 0) :
    linHom δ x = 1 := by
  rcases linHom_eq_zero_or_one δ x with h0 | h1
  · exact absurd h0 h
  · exact h1

lemma linHom_congr_args (δ x y : G) : linHom δ (x + y) = linHom δ x + linHom δ y :=
  (linHom δ).map_add x y


lemma exists_assign_finset {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (N : Finset β) (k : β → ℕ)
    (hN : N.Nonempty) (hk : ∑ b ∈ N, k b = A.card) :
    ∃ assign : α → β, (∀ a ∈ A, assign a ∈ N) ∧
      ∀ b ∈ N, (A.filter (fun a => assign a = b)).card = k b := by
  induction A using Finset.induction_on generalizing k with
  | empty =>
      have hzero : ∀ b ∈ N, k b = 0 := by
        intro b hb
        have hsum0 : ∑ x ∈ N, k x = 0 := by simpa using hk
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).1 hsum0 b hb
      refine ⟨fun _ => hN.choose, ?_, ?_⟩
      · intro a ha
        simp at ha
      · intro b hb
        simp [hzero b hb]
  | insert a A' ha ih =>
      have hex : ∃ b ∈ N, 0 < k b := by
        by_contra hcon
        push Not at hcon
        have hzero : ∀ b ∈ N, k b = 0 := by
          intro b hb
          exact Nat.le_zero.mp (hcon b hb)
        have hsum0 : ∑ b ∈ N, k b = 0 := Finset.sum_eq_zero hzero
        have hcard : (insert a A').card = A'.card + 1 := Finset.card_insert_of_notMem ha
        rw [hk, hcard] at hsum0
        omega
      obtain ⟨b0, hb0N, hb0pos⟩ := hex
      let k' : β → ℕ := fun b => if b = b0 then k b0 - 1 else k b
      have hk' : ∑ b ∈ N, k' b = A'.card := by
        have hsumN : ∑ b ∈ N, k b = A'.card + 1 := by
          rw [hk, Finset.card_insert_of_notMem ha]
        have h1 : k b0 + ∑ b ∈ N.erase b0, k b = A'.card + 1 := by
          rw [← hsumN]
          exact Finset.add_sum_erase N k hb0N
        have h2 : k' b0 + ∑ b ∈ N.erase b0, k' b = ∑ b ∈ N, k' b :=
          Finset.add_sum_erase N k' hb0N
        have hk'b0 : k' b0 = k b0 - 1 := by simp [k']
        have hrest : ∑ b ∈ N.erase b0, k' b = ∑ b ∈ N.erase b0, k b := by
          apply Finset.sum_congr rfl
          intro b hb
          have hbne : b ≠ b0 := (Finset.mem_erase.mp hb).1
          simp [k', hbne]
        omega
      obtain ⟨assign', hmem', hcount'⟩ := ih k' hk'
      let assign : α → β := fun x => if x = a then b0 else assign' x
      refine ⟨assign, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxA'
        · simp [assign, hb0N]
        · have hxa : x ≠ a := by
            intro h
            subst h
            exact ha hxA'
          simp [assign, hxa, hmem' x hxA']
      · intro b hbN
        have hfilt_conv : ∀ c : β, A'.filter (fun x => assign x = c) =
            A'.filter (fun x => assign' x = c) := by
          intro c
          apply Finset.filter_congr
          intro x hx
          have hxa : x ≠ a := by
            intro h; subst h; exact ha hx
          simp [assign, hxa]
        rw [Finset.filter_insert]
        have hpa : assign a = b0 := by simp [assign]
        by_cases hbb : b = b0
        · rw [hbb]
          rw [if_pos hpa]
          rw [hfilt_conv b0]
          have hnot : a ∉ A'.filter (fun x => assign' x = b0) := by
            intro h
            exact ha (Finset.mem_filter.mp h).1
          rw [Finset.card_insert_of_notMem hnot]
          have hc := hcount' b0 hb0N
          have hkb0 : k' b0 = k b0 - 1 := by simp [k']
          rw [hkb0] at hc
          omega
        · have hpa' : ¬(assign a = b) := by
            intro h
            apply hbb
            rw [← h, hpa]
          rw [if_neg hpa']
          rw [hfilt_conv b]
          have hc := hcount' b hbN
          have hkb : k' b = k b := by simp [k', hbb]
          rw [hkb] at hc
          exact hc

lemma exists_bounded_assign {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (N : Finset β) (cap : β → ℕ)
    (hN : N.Nonempty) (hle : A.card ≤ ∑ b ∈ N, cap b) :
    ∃ assign : α → β, (∀ a ∈ A, assign a ∈ N) ∧
      ∀ b ∈ N, (A.filter (fun a => assign a = b)).card ≤ cap b := by
  induction A using Finset.induction_on generalizing cap with
  | empty =>
      refine ⟨fun _ => hN.choose, ?_, ?_⟩
      · intro a ha; simp at ha
      · intro b hb; simp
  | insert a A' ha ih =>
      have hex : ∃ b ∈ N, 0 < cap b := by
        by_contra hcon
        push Not at hcon
        have hzero : ∀ b ∈ N, cap b = 0 := by
          intro b hb
          exact Nat.le_zero.mp (hcon b hb)
        have hsum0 : ∑ b ∈ N, cap b = 0 := Finset.sum_eq_zero hzero
        have hcard : (insert a A').card = A'.card + 1 := Finset.card_insert_of_notMem ha
        omega
      obtain ⟨b0, hb0N, hb0pos⟩ := hex
      let cap' : β → ℕ := fun b => if b = b0 then cap b0 - 1 else cap b
      have hle' : A'.card ≤ ∑ b ∈ N, cap' b := by
        have hsum : (insert a A').card = A'.card + 1 := Finset.card_insert_of_notMem ha
        have h1 : cap b0 + ∑ b ∈ N.erase b0, cap b = ∑ b ∈ N, cap b :=
          Finset.add_sum_erase N cap hb0N
        have h2 : cap' b0 + ∑ b ∈ N.erase b0, cap' b = ∑ b ∈ N, cap' b :=
          Finset.add_sum_erase N cap' hb0N
        have hcap'b0 : cap' b0 = cap b0 - 1 := by simp [cap']
        have hrest : ∑ b ∈ N.erase b0, cap' b = ∑ b ∈ N.erase b0, cap b := by
          apply Finset.sum_congr rfl
          intro b hb
          have hbne : b ≠ b0 := (Finset.mem_erase.mp hb).1
          simp [cap', hbne]
        rw [hsum] at hle
        omega
      obtain ⟨assign', hmem', hcount'⟩ := ih cap' hle'
      let assign : α → β := fun x => if x = a then b0 else assign' x
      refine ⟨assign, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxA'
        · simp [assign, hb0N]
        · have hxa : x ≠ a := by
            intro h; subst h; exact ha hxA'
          simp [assign, hxa, hmem' x hxA']
      · intro b hbN
        have hfilt_conv : ∀ c : β, A'.filter (fun x => assign x = c) =
            A'.filter (fun x => assign' x = c) := by
          intro c
          apply Finset.filter_congr
          intro x hx
          have hxa : x ≠ a := by
            intro h; subst h; exact ha hx
          simp [assign, hxa]
        rw [Finset.filter_insert]
        have hpa : assign a = b0 := by simp [assign]
        by_cases hbb : b = b0
        · rw [hbb]
          rw [if_pos hpa]
          rw [hfilt_conv b0]
          have hnot : a ∉ A'.filter (fun x => assign' x = b0) := by
            intro h
            exact ha (Finset.mem_filter.mp h).1
          rw [Finset.card_insert_of_notMem hnot]
          have hc := hcount' b0 hb0N
          have hkb0 : cap' b0 = cap b0 - 1 := by simp [cap']
          rw [hkb0] at hc
          omega
        · have hpa' : ¬(assign a = b) := by
            intro h
            apply hbb
            rw [← h, hpa]
          rw [if_neg hpa']
          rw [hfilt_conv b]
          have hc := hcount' b hbN
          have hkb : cap' b = cap b := by simp [cap', hbb]
          rw [hkb] at hc
          exact hc

lemma card_eq_sum_fiberwise_of_mapsTo {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (N : Finset β) (assign : α → β)
    (hmem : ∀ a ∈ A, assign a ∈ N) :
    A.card = ∑ b ∈ N, (A.filter (fun a => assign a = b)).card := by
  have H : (A : Set α).MapsTo assign (N : Set β) := by
    intro a ha
    exact hmem a ha
  exact Finset.card_eq_sum_card_fiberwise H


lemma exists_map_to_fin4 {β : Type} [DecidableEq β]
    (N : Finset β) (hN : 4 ≤ N.card) :
    ∃ h : β → Fin 4, ∀ j : Fin 4, ∃ x ∈ N, h x = j := by
  let e := Finset.equivFin N
  let h : β → Fin 4 := fun x =>
    if hx : x ∈ N then
      if hlt : (e ⟨x, hx⟩).val < 4 then ⟨(e ⟨x, hx⟩).val, hlt⟩ else 0
    else 0
  refine ⟨h, ?_⟩
  intro j
  have hjcard : j.val < N.card := by omega
  let y : {x // x ∈ N} := e.symm ⟨j.val, hjcard⟩
  refine ⟨y.val, y.property, ?_⟩
  dsimp [h]
  rw [dif_pos y.property]
  have hyval : (e ⟨y.val, y.property⟩).val = j.val := by
    have hy : (⟨y.val, y.property⟩ : {x // x ∈ N}) = y := rfl
    rw [hy]
    simp [y]
  have hlt : (e ⟨y.val, y.property⟩).val < 4 := by
    rw [hyval]
    exact j.isLt
  rw [dif_pos hlt]
  exact Fin.ext hyval

lemma make_color_from_assignment {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℤ) (N : Finset ι) (rep : ι → ι)
    (hNs : N ⊆ s)
    (hrep_mem : ∀ i ∈ s, rep i ∈ N)
    (hrep_neg : ∀ j ∈ N, rep j = j)
    (hgrp : ∀ j ∈ N, ∑ i ∈ s.filter (fun i => rep i = j), f i = 0)
    (hN4 : 4 ≤ N.card) :
    ∃ c : ι → Fin 4,
      (∀ j, (s.filter (fun i => c i = j)).Nonempty) ∧
      (∀ j, ∑ i ∈ s.filter (fun i => c i = j), f i = 0) := by
  obtain ⟨h, hsurj⟩ := exists_map_to_fin4 N hN4
  refine ⟨fun i => h (rep i), ?_, ?_⟩
  · intro j
    obtain ⟨x, hxN, hxj⟩ := hsurj j
    refine ⟨x, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨hNs hxN, ?_⟩
    dsimp
    rw [hrep_neg x hxN, hxj]
  · intro j
    let B : Finset ι := N.filter (fun x => h x = j)
    have hfilter_eq : s.filter (fun i => h (rep i) = j) =
        B.biUnion (fun x => s.filter (fun i => rep i = x)) := by
      ext i
      constructor
      · intro hi
        rw [Finset.mem_filter] at hi
        have hrepN : rep i ∈ N := hrep_mem i hi.1
        rw [Finset.mem_biUnion]
        refine ⟨rep i, ?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨hrepN, hi.2⟩
        · rw [Finset.mem_filter]
          exact ⟨hi.1, rfl⟩
      · intro hi
        rw [Finset.mem_biUnion] at hi
        obtain ⟨x, hx, hix⟩ := hi
        rw [Finset.mem_filter] at hx hix
        rw [Finset.mem_filter]
        refine ⟨hix.1, ?_⟩
        rw [hix.2, hx.2]
    have hdisj : Set.PairwiseDisjoint (↑B)
        (fun x => s.filter (fun i => rep i = x)) := by
      intro x hx y hy hxy
      change Disjoint (s.filter (fun i => rep i = x))
        (s.filter (fun i => rep i = y))
      rw [Finset.disjoint_left]
      intro i hix hiy
      rw [Finset.mem_filter] at hix hiy
      exact hxy (hix.2.symm.trans hiy.2)
    rw [hfilter_eq, Finset.sum_biUnion hdisj]
    apply Finset.sum_eq_zero
    intro x hx
    exact hgrp x (Finset.mem_filter.mp hx).1


lemma case_le_color {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℤ) (N O P : Finset ι)
    (hs_eq : s = N ∪ (O ∪ P))
    (hNf : ∀ i ∈ N, f i < 0) (hOf : ∀ i ∈ O, f i = 1)
    (hPf : ∀ i ∈ P, f i = 2)
    (hN4 : 4 ≤ N.card)
    (hsum : ∑ i ∈ s, f i = 0)
    (ho_le : (∑ i ∈ N, (-f i) % 2) ≤ (O.card : ℤ)) :
    ∃ c : ι → Fin 4,
      (∀ j, (s.filter (fun i => c i = j)).Nonempty) ∧
      (∀ j, ∑ i ∈ s.filter (fun i => c i = j), f i = 0) := by
  have hNs : N ⊆ s := by
    intro i hi; rw [hs_eq]; simp [hi]
  have hOs : O ⊆ s := by
    intro i hi; rw [hs_eq]; simp [hi]
  have hPs : P ⊆ s := by
    intro i hi; rw [hs_eq]; simp [hi]
  have hdisjNO : Disjoint N O := by
    rw [Finset.disjoint_left]
    intro i hiN hiO
    have h1 := hNf i hiN
    have h2 := hOf i hiO
    omega
  have hdisjNP : Disjoint N P := by
    rw [Finset.disjoint_left]
    intro i hiN hiP
    have h1 := hNf i hiN
    have h2 := hPf i hiP
    omega
  have hdisjOP : Disjoint O P := by
    rw [Finset.disjoint_left]
    intro i hiO hiP
    have h1 := hOf i hiO
    have h2 := hPf i hiP
    omega
  have hdisjNOP : Disjoint N (O ∪ P) := by
    rw [Finset.disjoint_left]
    intro i hiN hiOP
    rw [Finset.mem_union] at hiOP
    rcases hiOP with hiO | hiP
    · exact Finset.disjoint_left.mp hdisjNO hiN hiO
    · exact Finset.disjoint_left.mp hdisjNP hiN hiP
  have hsumO : ∑ i ∈ O, f i = (O.card : ℤ) := by
    calc ∑ i ∈ O, f i = ∑ i ∈ O, (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hOf i hi
      _ = (O.card : ℤ) := by simp
  have hsumP : ∑ i ∈ P, f i = 2 * (P.card : ℤ) := by
    calc ∑ i ∈ P, f i = ∑ i ∈ P, (2 : ℤ) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hPf i hi
      _ = (P.card : ℤ) * 2 := by simp
      _ = 2 * (P.card : ℤ) := by ring
  have hsum_split : ∑ i ∈ s, f i = ∑ i ∈ N, f i + (∑ i ∈ O, f i + ∑ i ∈ P, f i) := by
    rw [hs_eq, Finset.sum_union hdisjNOP, Finset.sum_union hdisjOP]
  have htotal : ∑ i ∈ N, f i + ((O.card : ℤ) + 2 * (P.card : ℤ)) = 0 := by
    calc ∑ i ∈ N, f i + ((O.card : ℤ) + 2 * (P.card : ℤ))
        = ∑ i ∈ N, f i + (∑ i ∈ O, f i + ∑ i ∈ P, f i) := by
            rw [hsumO, hsumP]
      _ = ∑ i ∈ s, f i := hsum_split.symm
      _ = 0 := hsum
  have hsumA : ∑ i ∈ N, (-f i) = (O.card : ℤ) + 2 * (P.card : ℤ) := by
    rw [Finset.sum_neg_distrib]
    omega
  let a : ι → ℤ := fun i => -f i
  let bi : ι → ℤ := fun i => a i % 2
  let b : ι → ℕ := fun i => (bi i).toNat
  let cap : ι → ℕ := fun i => (a i / 2).toNat
  let oNat : ℕ := ∑ i ∈ N, b i
  have hb_cast : ∀ i ∈ N, (b i : ℤ) = bi i := by
    intro i hi
    dsimp [b, bi]
    exact Int.toNat_of_nonneg (Int.emod_nonneg (a i) (by norm_num))
  have hcap_cast : ∀ i ∈ N, (cap i : ℤ) = a i / 2 := by
    intro i hi
    have ha_pos : 0 ≤ a i := by
      dsimp [a]
      have := hNf i hi
      omega
    dsimp [cap]
    exact Int.toNat_of_nonneg (Int.ediv_nonneg ha_pos (by norm_num))
  have ha_eq : ∀ i ∈ N, a i = 2 * (cap i : ℤ) + (b i : ℤ) := by
    intro i hi
    have h1 : 2 * (a i / 2) + a i % 2 = a i := Int.mul_ediv_add_emod (a i) 2
    rw [hcap_cast i hi, hb_cast i hi]
    exact h1.symm
  have hsum_b : ∑ i ∈ N, (b i : ℤ) = (oNat : ℤ) := by
    dsimp [oNat]
    rw [Nat.cast_sum]
  have ho_eq : (∑ i ∈ N, bi i) = (oNat : ℤ) := by
    rw [← hsum_b]
    apply Finset.sum_congr rfl
    intro i hi
    exact (hb_cast i hi).symm
  have ho_le' : (∑ i ∈ N, bi i) ≤ (O.card : ℤ) := by
    simpa [bi, a] using ho_le
  rw [ho_eq] at ho_le'
  have hoNat : oNat ≤ O.card := by exact_mod_cast ho_le'
  have hsum_a_int : ∑ i ∈ N, a i = 2 * (∑ i ∈ N, (cap i : ℤ)) + (oNat : ℤ) := by
    calc ∑ i ∈ N, a i = ∑ i ∈ N, (2 * (cap i : ℤ) + (b i : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact ha_eq i hi
      _ = ∑ i ∈ N, 2 * (cap i : ℤ) + ∑ i ∈ N, (b i : ℤ) := Finset.sum_add_distrib
      _ = 2 * (∑ i ∈ N, (cap i : ℤ)) + ∑ i ∈ N, (b i : ℤ) := by
            rw [Finset.mul_sum]
      _ = 2 * (∑ i ∈ N, (cap i : ℤ)) + (oNat : ℤ) := by rw [hsum_b]
  have hsum_a : ∑ i ∈ N, a i = (O.card : ℤ) + 2 * (P.card : ℤ) := by
    simpa [a] using hsumA
  have hEqInt : ((O.card + 2 * P.card : ℕ) : ℤ) =
      ((2 * (∑ i ∈ N, cap i) + oNat : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_sum]
    omega
  have hEqNat : O.card + 2 * P.card = 2 * (∑ i ∈ N, cap i) + oNat := by
    exact_mod_cast hEqInt
  have hcap_ge_P : P.card ≤ ∑ i ∈ N, cap i := by omega
  let eNat : ℕ := ∑ i ∈ N, cap i - P.card
  have he_le_C : eNat ≤ ∑ i ∈ N, cap i := by
    dsimp [eNat]; exact Nat.sub_le _ _
  have hZrem_twice : 2 * eNat = O.card - oNat := by
    dsimp [eNat]; omega
  -- choose oNat ones for odd negatives
  obtain ⟨Oodd, hOodd_sub, hOodd_card⟩ :=
    Finset.exists_subset_card_eq (s := O) (n := oNat) hoNat
  have hNne : N.Nonempty := by
    rw [← Finset.card_pos]
    omega
  have hsum_b_eq : ∑ i ∈ N, b i = Oodd.card := by
    rw [hOodd_card]
  obtain ⟨assignOdd, hOdd_mem, hOdd_count⟩ :=
    exists_assign_finset Oodd N b hNne hsum_b_eq
  let Orem := O \ Oodd
  have hOrem_sub : Orem ⊆ O := Finset.sdiff_subset
  have hOrem_card : Orem.card = 2 * eNat := by
    have h1 : Orem.card = O.card - Oodd.card := Finset.card_sdiff_of_subset hOodd_sub
    rw [hOodd_card] at h1
    omega
  -- assign pairs of remaining ones using bounded assignment of eNat units
  let units := (Finset.univ : Finset (Fin eNat))
  have hunits_card : units.card = eNat := by
    dsimp [units]
    simp
  obtain ⟨assignUnit, hUnit_mem, hUnit_bound⟩ :=
    exists_bounded_assign units N cap hNne (by
      rw [hunits_card]
      exact he_le_C)
  let u : ι → ℕ := fun i => (units.filter (fun t => assignUnit t = i)).card
  have hu_le : ∀ i ∈ N, u i ≤ cap i := by
    intro i hi
    exact hUnit_bound i hi
  have hsum_u : ∑ i ∈ N, u i = eNat := by
    have hcard := card_eq_sum_fiberwise_of_mapsTo units N assignUnit hUnit_mem
    rw [hunits_card] at hcard
    exact hcard.symm
  have hsum_pair : ∑ i ∈ N, 2 * u i = Orem.card := by
    have h1 : ∑ i ∈ N, 2 * u i = 2 * ∑ i ∈ N, u i := by
      rw [Finset.mul_sum]
    rw [h1, hsum_u, hOrem_card]
  obtain ⟨assignPair, hPair_mem, hPair_count⟩ :=
    exists_assign_finset Orem N (fun i => 2 * u i) hNne hsum_pair
  let v : ι → ℕ := fun i => cap i - u i
  have hsum_v : ∑ i ∈ N, v i = P.card := by
    have h1 : ∑ i ∈ N, v i = (∑ i ∈ N, cap i) - ∑ i ∈ N, u i := by
      dsimp [v]
      exact Finset.sum_tsub_distrib N (f := cap) (g := u) hu_le
    rw [h1, hsum_u]
    dsimp [eNat]
    omega
  obtain ⟨assignTwo, hTwo_mem, hTwo_count⟩ :=
    exists_assign_finset P N v hNne hsum_v
  -- define the representative map
  let rep : ι → ι := fun i =>
    if hiN : i ∈ N then i
    else if hiO1 : i ∈ Oodd then assignOdd i
    else if hiO2 : i ∈ Orem then assignPair i
    else if hiP : i ∈ P then assignTwo i
    else i
  have hrep_mem : ∀ i ∈ s, rep i ∈ N := by
    intro i hi
    rw [hs_eq] at hi
    simp only [Finset.mem_union] at hi
    rcases hi with hiN | hiO | hiP
    · have hrep : rep i = i := by simp [rep, hiN]
      rw [hrep]; exact hiN
    · have hniN : i ∉ N := fun h => Finset.disjoint_left.mp hdisjNO h hiO
      by_cases hO1 : i ∈ Oodd
      · have hrep : rep i = assignOdd i := by simp [rep, hniN, hO1]
        rw [hrep]
        exact hOdd_mem i hO1
      · have hO2 : i ∈ Orem := by
          rw [show Orem = O \ Oodd from rfl, Finset.mem_sdiff]
          exact ⟨hiO, hO1⟩
        have hrep : rep i = assignPair i := by simp [rep, hniN, hO1, hO2]
        rw [hrep]
        exact hPair_mem i hO2
    · have hniN : i ∉ N := fun h => Finset.disjoint_left.mp hdisjNP h hiP
      have hniO : i ∉ O := fun h => Finset.disjoint_left.mp hdisjOP h hiP
      have hniO1 : i ∉ Oodd := fun h => hniO (hOodd_sub h)
      have hniO2 : i ∉ Orem := fun h => hniO (hOrem_sub h)
      have hrep : rep i = assignTwo i := by simp [rep, hniN, hniO1, hniO2, hiP]
      rw [hrep]
      exact hTwo_mem i hiP
  have hrep_neg : ∀ j ∈ N, rep j = j := by
    intro j hj
    simp [rep, hj]
  have hgrp : ∀ j ∈ N, ∑ i ∈ s.filter (fun i => rep i = j), f i = 0 := by
    intro j hjN
    let G1 : Finset ι := {j}
    let G2 : Finset ι := Oodd.filter (fun i => assignOdd i = j)
    let G3 : Finset ι := Orem.filter (fun i => assignPair i = j)
    let G4 : Finset ι := P.filter (fun i => assignTwo i = j)
    have hG2O : G2 ⊆ O := fun i hi => hOodd_sub (Finset.mem_filter.mp hi).1
    have hG3O : G3 ⊆ O := fun i hi => hOrem_sub (Finset.mem_filter.mp hi).1
    have hG4P : G4 ⊆ P := fun i hi => (Finset.mem_filter.mp hi).1
    have hG2Oodd : G2 ⊆ Oodd := fun i hi => (Finset.mem_filter.mp hi).1
    have hG3Orem : G3 ⊆ Orem := fun i hi => (Finset.mem_filter.mp hi).1
    have hNnotO : ∀ i ∈ N, i ∉ O := fun i hiN hiO =>
      Finset.disjoint_left.mp hdisjNO hiN hiO
    have hNnotP : ∀ i ∈ N, i ∉ P := fun i hiN hiP =>
      Finset.disjoint_left.mp hdisjNP hiN hiP
    have hOnotP : ∀ i ∈ O, i ∉ P := fun i hiO hiP =>
      Finset.disjoint_left.mp hdisjOP hiO hiP
    have hOoddNotOrem : ∀ i ∈ Oodd, i ∉ Orem := by
      intro i hi1 hi2
      exact (Finset.mem_sdiff.mp hi2).2 hi1
    -- disjointness of the four pieces
    have hd12 : Disjoint G1 G2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_singleton] at hi1
      subst hi1
      exact hNnotO i hjN (hG2O hi2)
    have hd13 : Disjoint G1 G3 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_singleton] at hi1
      subst hi1
      exact hNnotO i hjN (hG3O hi2)
    have hd14 : Disjoint G1 G4 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_singleton] at hi1
      subst hi1
      exact hNnotP i hjN (hG4P hi2)
    have hd23 : Disjoint G2 G3 := by
      rw [Finset.disjoint_left]
      intro i hi2 hi3
      exact hOoddNotOrem i (hG2Oodd hi2) (hG3Orem hi3)
    have hd24 : Disjoint G2 G4 := by
      rw [Finset.disjoint_left]
      intro i hi2 hi4
      exact hOnotP i (hG2O hi2) (hG4P hi4)
    have hd34 : Disjoint G3 G4 := by
      rw [Finset.disjoint_left]
      intro i hi3 hi4
      exact hOnotP i (hG3O hi3) (hG4P hi4)
    -- the filter is the union of these four
    have hfilter_eq : s.filter (fun i => rep i = j) =
        ((G1 ∪ G2) ∪ G3) ∪ G4 := by
      ext i
      constructor
      · intro hi
        rw [Finset.mem_filter] at hi
        obtain ⟨hiS, hrepij⟩ := hi
        rw [hs_eq] at hiS
        simp only [Finset.mem_union] at hiS
        rcases hiS with hiN | hiO | hiP
        · have hrepi : rep i = i := by simp [rep, hiN]
          rw [hrepi] at hrepij
          have hij : i = j := hrepij
          rw [hij]
          simp [G1]
        · have hniN : i ∉ N := fun h => Finset.disjoint_left.mp hdisjNO h hiO
          by_cases hO1 : i ∈ Oodd
          · have hrepi : rep i = assignOdd i := by simp [rep, hniN, hO1]
            rw [hrepi] at hrepij
            simp only [Finset.mem_union]
            left; left; right
            rw [Finset.mem_filter]
            exact ⟨hO1, hrepij⟩
          · have hO2 : i ∈ Orem := by
              rw [show Orem = O \ Oodd from rfl, Finset.mem_sdiff]
              exact ⟨hiO, hO1⟩
            have hrepi : rep i = assignPair i := by simp [rep, hniN, hO1, hO2]
            rw [hrepi] at hrepij
            simp only [Finset.mem_union]
            left; right
            rw [Finset.mem_filter]
            exact ⟨hO2, hrepij⟩
        · have hniN : i ∉ N := fun h => Finset.disjoint_left.mp hdisjNP h hiP
          have hniO : i ∉ O := fun h => Finset.disjoint_left.mp hdisjOP h hiP
          have hniO1 : i ∉ Oodd := fun h => hniO (hOodd_sub h)
          have hniO2 : i ∉ Orem := fun h => hniO (hOrem_sub h)
          have hrepi : rep i = assignTwo i := by simp [rep, hniN, hniO1, hniO2, hiP]
          rw [hrepi] at hrepij
          simp only [Finset.mem_union]
          right
          rw [Finset.mem_filter]
          exact ⟨hiP, hrepij⟩
      · intro hi
        simp only [Finset.mem_union] at hi
        rcases hi with ((hi1 | hi2) | hi3) | hi4
        · rw [Finset.mem_singleton] at hi1
          rw [hi1, Finset.mem_filter]
          exact ⟨hNs hjN, hrep_neg j hjN⟩
        · rw [Finset.mem_filter] at hi2
          obtain ⟨hiOodd, hij⟩ := hi2
          have hiO : i ∈ O := hOodd_sub hiOodd
          have hniN : i ∉ N := fun h => Finset.disjoint_left.mp hdisjNO h hiO
          rw [Finset.mem_filter]
          refine ⟨hOs hiO, ?_⟩
          simp [rep, hniN, hiOodd, hij]
        · rw [Finset.mem_filter] at hi3
          obtain ⟨hiOrem, hij⟩ := hi3
          have hiO : i ∈ O := hOrem_sub hiOrem
          have hniN : i ∉ N := fun h => Finset.disjoint_left.mp hdisjNO h hiO
          have hiNotOodd : i ∉ Oodd := (Finset.mem_sdiff.mp hiOrem).2
          rw [Finset.mem_filter]
          refine ⟨hOs hiO, ?_⟩
          simp [rep, hniN, hiNotOodd, hiOrem, hij]
        · rw [Finset.mem_filter] at hi4
          obtain ⟨hiP, hij⟩ := hi4
          have hniN : i ∉ N := fun h => Finset.disjoint_left.mp hdisjNP h hiP
          have hniO : i ∉ O := fun h => Finset.disjoint_left.mp hdisjOP h hiP
          have hniO1 : i ∉ Oodd := fun h => hniO (hOodd_sub h)
          have hniO2 : i ∉ Orem := fun h => hniO (hOrem_sub h)
          rw [Finset.mem_filter]
          refine ⟨hPs hiP, ?_⟩
          simp [rep, hniN, hniO1, hniO2, hiP, hij]
    -- compute sums of the four pieces
    have hsumG1 : ∑ i ∈ G1, f i = -a j := by
      dsimp [G1, a]
      simp
    have hsumG2 : ∑ i ∈ G2, f i = (b j : ℤ) := by
      have hcount : G2.card = b j := by
        dsimp [G2]
        exact hOdd_count j hjN
      calc ∑ i ∈ G2, f i = ∑ i ∈ G2, (1 : ℤ) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hOf i (hG2O hi)
        _ = (G2.card : ℤ) := by simp
        _ = (b j : ℤ) := by rw [hcount]
    have hsumG3 : ∑ i ∈ G3, f i = (2 * u j : ℤ) := by
      have hcount : G3.card = 2 * u j := by
        dsimp [G3]
        exact hPair_count j hjN
      calc ∑ i ∈ G3, f i = ∑ i ∈ G3, (1 : ℤ) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hOf i (hG3O hi)
        _ = (G3.card : ℤ) := by simp
        _ = ((2 * u j : ℕ) : ℤ) := by rw [hcount]
        _ = 2 * (u j : ℤ) := by push_cast; ring
    have hsumG4 : ∑ i ∈ G4, f i = 2 * (v j : ℤ) := by
      have hcount : G4.card = v j := by
        dsimp [G4]
        exact hTwo_count j hjN
      calc ∑ i ∈ G4, f i = ∑ i ∈ G4, (2 : ℤ) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hPf i (hG4P hi)
        _ = (G4.card : ℤ) * 2 := by simp
        _ = 2 * (v j : ℤ) := by rw [hcount]; ring
    -- merge sums
    have hdH12_3 : Disjoint (G1 ∪ G2) G3 := by
      rw [Finset.disjoint_left]
      intro i hi hi3
      rw [Finset.mem_union] at hi
      rcases hi with hi1 | hi2
      · exact Finset.disjoint_left.mp hd13 hi1 hi3
      · exact Finset.disjoint_left.mp hd23 hi2 hi3
    have hdH123_4 : Disjoint ((G1 ∪ G2) ∪ G3) G4 := by
      rw [Finset.disjoint_left]
      intro i hi hi4
      rw [Finset.mem_union] at hi
      rcases hi with hi12 | hi3
      · rw [Finset.mem_union] at hi12
        rcases hi12 with hi1 | hi2
        · exact Finset.disjoint_left.mp hd14 hi1 hi4
        · exact Finset.disjoint_left.mp hd24 hi2 hi4
      · exact Finset.disjoint_left.mp hd34 hi3 hi4
    have hmerge :
        ∑ i ∈ s.filter (fun i => rep i = j), f i =
          ((∑ i ∈ G1, f i + ∑ i ∈ G2, f i) + ∑ i ∈ G3, f i) + ∑ i ∈ G4, f i := by
      rw [hfilter_eq, Finset.sum_union hdH123_4, Finset.sum_union hdH12_3,
        Finset.sum_union hd12]
    rw [hmerge, hsumG1, hsumG2, hsumG3, hsumG4]
    have hv_cast : (v j : ℤ) = (cap j : ℤ) - (u j : ℤ) := by
      have huj : u j ≤ cap j := hu_le j hjN
      dsimp [v]
      exact Nat.cast_sub huj
    have hcapj : a j = 2 * (cap j : ℤ) + (b j : ℤ) := ha_eq j hjN
    rw [hv_cast]
    ring_nf
    omega
  obtain ⟨c, hcne, hcsum⟩ := make_color_from_assignment s f N rep hNs hrep_mem hrep_neg hgrp hN4
  exact ⟨c, hcne, hcsum⟩

lemma exists_pairing {α : Type} [DecidableEq α] :
    ∀ (d : ℕ) (A : Finset α), A.card = 2 * d →
      ∃ (reps : Finset α) (gid : α → α),
        reps ⊆ A ∧ reps.card = d ∧
        (∀ i ∈ A, gid i ∈ reps) ∧
        (∀ r ∈ reps, gid r = r) ∧
        (∀ r ∈ reps, (A.filter (fun i => gid i = r)).card = 2) := by
  intro d
  induction d with
  | zero =>
      intro A hA
      have hAempty : A = ∅ := Finset.card_eq_zero.mp (by omega)
      refine ⟨∅, fun x => x, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · intro i hi; rw [hAempty] at hi; simp at hi
      · intro r hr; simp at hr
      · intro r hr; simp at hr
  | succ d ih =>
      intro A hA
      have hApos : A.Nonempty := by
        rw [← Finset.card_pos]; omega
      obtain ⟨a, haA⟩ := hApos
      have hAer_card : (A.erase a).card = 2 * d + 1 := by
        rw [Finset.card_erase_of_mem haA, hA]
        omega
      have hAer_pos : (A.erase a).Nonempty := by
        rw [← Finset.card_pos]; omega
      obtain ⟨b, hbAer⟩ := hAer_pos
      have hbA : b ∈ A := Finset.mem_of_mem_erase hbAer
      have hba : b ≠ a := (Finset.mem_erase.mp hbAer).1
      have hab : a ≠ b := hba.symm
      let A' := (A.erase a).erase b
      have hA'card : A'.card = 2 * d := by
        dsimp [A']
        rw [Finset.card_erase_of_mem hbAer, hAer_card]
        omega
      have hA'sub : A' ⊆ A := by
        intro x hx
        dsimp [A'] at hx
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      have ha_notA' : a ∉ A' := by
        dsimp [A']
        simp
      have hb_notA' : b ∉ A' := by
        dsimp [A']
        simp
      obtain ⟨reps', gid', hreps'sub, hreps'card, hgid'mem, hgid'fix, hgid'fiber⟩ :=
        ih A' hA'card
      let reps : Finset α := insert a reps'
      let gid : α → α := fun x => if x = b then a else if x = a then a else gid' x
      have ha_not_reps' : a ∉ reps' := fun h => ha_notA' (hreps'sub h)
      have hreps_sub : reps ⊆ A := by
        intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact haA
        · exact hA'sub (hreps'sub hx)
      have hreps_card : reps.card = d + 1 := by
        dsimp [reps]
        rw [Finset.card_insert_of_notMem ha_not_reps', hreps'card]
      have hgid_a : gid a = a := by simp [gid, hab]
      have hgid_b : gid b = a := by simp [gid]
      have hgid'_eq : ∀ x ∈ A', gid x = gid' x := by
        intro x hx
        have hxa : x ≠ a := by intro h; subst h; exact ha_notA' hx
        have hxb : x ≠ b := by intro h; subst h; exact hb_notA' hx
        simp [gid, hxa, hxb]
      refine ⟨reps, gid, hreps_sub, hreps_card, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hia : i = a
        · subst hia
          rw [hgid_a]
          simp [reps]
        · by_cases hib : i = b
          · subst hib
            rw [hgid_b]
            simp [reps]
          · have hiA' : i ∈ A' := by
              dsimp [A']
              rw [Finset.mem_erase, Finset.mem_erase]
              exact ⟨hib, hia, hi⟩
            rw [hgid'_eq i hiA']
            simp only [reps, Finset.mem_insert]
            right
            exact hgid'mem i hiA'
      · intro r hr
        rw [Finset.mem_insert] at hr
        rcases hr with hr_eq | hr'
        · rw [hr_eq]
          exact hgid_a
        · have hrA' : r ∈ A' := hreps'sub hr'
          have hra : r ≠ a := by
            intro h
            rw [h] at hr'
            exact ha_notA' (hreps'sub hr')
          have hrb : r ≠ b := by
            intro h
            rw [h] at hr'
            exact hb_notA' (hreps'sub hr')
          rw [hgid'_eq r hrA']
          exact hgid'fix r hr'
      · intro r hr
        rw [Finset.mem_insert] at hr
        rcases hr with hr_eq | hr'
        · rw [hr_eq]
          have hfilter : A.filter (fun i => gid i = a) = {a, b} := by
            ext i
            rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hiA, hig⟩
              by_cases hia : i = a
              · exact Or.inl hia
              · by_cases hib : i = b
                · exact Or.inr hib
                · exfalso
                  have hiA' : i ∈ A' := by
                    dsimp [A']
                    rw [Finset.mem_erase, Finset.mem_erase]
                    exact ⟨hib, hia, hiA⟩
                  have hig' : gid' i = a := by
                    rw [← hgid'_eq i hiA']
                    exact hig
                  have hmem' := hgid'mem i hiA'
                  rw [hig'] at hmem'
                  exact ha_not_reps' hmem'
            · rintro (rfl | rfl)
              · exact ⟨haA, hgid_a⟩
              · exact ⟨hbA, hgid_b⟩
          rw [hfilter]
          rw [Finset.card_pair hab]
        · have hra : r ≠ a := by
            intro h; subst h
            exact ha_not_reps' hr'
          have hfilter : A.filter (fun i => gid i = r) =
              A'.filter (fun i => gid' i = r) := by
            ext i
            rw [Finset.mem_filter, Finset.mem_filter]
            constructor
            · rintro ⟨hiA, hig⟩
              have hia : i ≠ a := by
                intro h
                have higa : gid a = r := by
                  rw [← h]
                  exact hig
                rw [hgid_a] at higa
                exact hra higa.symm
              have hib : i ≠ b := by
                intro h
                have higb : gid b = r := by
                  rw [← h]
                  exact hig
                rw [hgid_b] at higb
                exact hra higb.symm
              have hiA' : i ∈ A' := by
                dsimp [A']
                rw [Finset.mem_erase, Finset.mem_erase]
                exact ⟨hib, hia, hiA⟩
              exact ⟨hiA', by rw [← hgid'_eq i hiA']; exact hig⟩
            · rintro ⟨hiA', hig'⟩
              exact ⟨hA'sub hiA', by rw [hgid'_eq i hiA']; exact hig'⟩
          rw [hfilter]
          exact hgid'fiber r hr'


lemma case_gt_color {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℤ) (N O P : Finset ι)
    (hs_eq : s = N ∪ (O ∪ P))
    (hNf : ∀ i ∈ N, f i < 0) (hOf : ∀ i ∈ O, f i = 1)
    (hPf : ∀ i ∈ P, f i = 2)
    (hsum : ∑ i ∈ s, f i = 0)
    (ho_gt : (O.card : ℤ) < ∑ i ∈ N, (-f i) % 2)
    (hG4 : 4 ≤ N.card - (P.card - (∑ i ∈ N, (-f i) / 2).toNat)) :
    ∃ c : ι → Fin 4,
      (∀ j, (s.filter (fun i => c i = j)).Nonempty) ∧
      (∀ j, ∑ i ∈ s.filter (fun i => c i = j), f i = 0) := by
  have hNs : N ⊆ s := by
    intro i hi; rw [hs_eq]; simp [hi]
  have hOs : O ⊆ s := by
    intro i hi; rw [hs_eq]; simp [hi]
  have hPs : P ⊆ s := by
    intro i hi; rw [hs_eq]; simp [hi]
  have hdisjNO : Disjoint N O := by
    rw [Finset.disjoint_left]
    intro i hiN hiO
    have h1 := hNf i hiN
    have h2 := hOf i hiO
    omega
  have hdisjNP : Disjoint N P := by
    rw [Finset.disjoint_left]
    intro i hiN hiP
    have h1 := hNf i hiN
    have h2 := hPf i hiP
    omega
  have hdisjOP : Disjoint O P := by
    rw [Finset.disjoint_left]
    intro i hiO hiP
    have h1 := hOf i hiO
    have h2 := hPf i hiP
    omega
  have hdisjNOP : Disjoint N (O ∪ P) := by
    rw [Finset.disjoint_left]
    intro i hiN hiOP
    rw [Finset.mem_union] at hiOP
    rcases hiOP with hiO | hiP
    · exact Finset.disjoint_left.mp hdisjNO hiN hiO
    · exact Finset.disjoint_left.mp hdisjNP hiN hiP
  have hsumO : ∑ i ∈ O, f i = (O.card : ℤ) := by
    calc ∑ i ∈ O, f i = ∑ i ∈ O, (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hOf i hi
      _ = (O.card : ℤ) := by simp
  have hsumP : ∑ i ∈ P, f i = 2 * (P.card : ℤ) := by
    calc ∑ i ∈ P, f i = ∑ i ∈ P, (2 : ℤ) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hPf i hi
      _ = (P.card : ℤ) * 2 := by simp
      _ = 2 * (P.card : ℤ) := by ring
  have hsum_split : ∑ i ∈ s, f i = ∑ i ∈ N, f i + (∑ i ∈ O, f i + ∑ i ∈ P, f i) := by
    rw [hs_eq, Finset.sum_union hdisjNOP, Finset.sum_union hdisjOP]
  have htotal : ∑ i ∈ N, f i + ((O.card : ℤ) + 2 * (P.card : ℤ)) = 0 := by
    calc ∑ i ∈ N, f i + ((O.card : ℤ) + 2 * (P.card : ℤ))
        = ∑ i ∈ N, f i + (∑ i ∈ O, f i + ∑ i ∈ P, f i) := by
            rw [hsumO, hsumP]
      _ = ∑ i ∈ s, f i := hsum_split.symm
      _ = 0 := hsum
  have hsumA : ∑ i ∈ N, (-f i) = (O.card : ℤ) + 2 * (P.card : ℤ) := by
    rw [Finset.sum_neg_distrib]
    omega
  let a : ι → ℤ := fun i => -f i
  let bi : ι → ℤ := fun i => a i % 2
  let b : ι → ℕ := fun i => (bi i).toNat
  let cap : ι → ℕ := fun i => (a i / 2).toNat
  let oNat : ℕ := ∑ i ∈ N, b i
  have hb_cast : ∀ i ∈ N, (b i : ℤ) = bi i := by
    intro i hi
    dsimp [b, bi]
    exact Int.toNat_of_nonneg (Int.emod_nonneg (a i) (by norm_num))
  have hcap_cast : ∀ i ∈ N, (cap i : ℤ) = a i / 2 := by
    intro i hi
    have ha_pos : 0 ≤ a i := by
      dsimp [a]
      have := hNf i hi
      omega
    dsimp [cap]
    exact Int.toNat_of_nonneg (Int.ediv_nonneg ha_pos (by norm_num))
  have ha_eq : ∀ i ∈ N, a i = 2 * (cap i : ℤ) + (b i : ℤ) := by
    intro i hi
    have h1 : 2 * (a i / 2) + a i % 2 = a i := Int.mul_ediv_add_emod (a i) 2
    rw [hcap_cast i hi, hb_cast i hi]
    exact h1.symm
  have hb01 : ∀ i ∈ N, b i = 0 ∨ b i = 1 := by
    intro i hi
    have hcast := hb_cast i hi
    have hmod := Int.emod_two_eq_zero_or_one (a i)
    rcases hmod with h0 | h1
    · left
      have : (b i : ℤ) = 0 := by
        rw [hcast]
        simpa [bi] using h0
      exact_mod_cast this
    · right
      have : (b i : ℤ) = 1 := by
        rw [hcast]
        simpa [bi] using h1
      exact_mod_cast this
  have hsum_b : ∑ i ∈ N, (b i : ℤ) = (oNat : ℤ) := by
    dsimp [oNat]
    rw [Nat.cast_sum]
  have ho_eq : (∑ i ∈ N, bi i) = (oNat : ℤ) := by
    rw [← hsum_b]
    apply Finset.sum_congr rfl
    intro i hi
    exact (hb_cast i hi).symm
  have ho_gt' : (O.card : ℤ) < (oNat : ℤ) := by
    have hgt' : (∑ i ∈ N, bi i) > (O.card : ℤ) := by
      simpa [bi, a] using ho_gt
    rw [ho_eq] at hgt'
    exact hgt'
  have hoNat_gt : O.card < oNat := by exact_mod_cast ho_gt'
  have hsum_a_int : ∑ i ∈ N, a i = 2 * (∑ i ∈ N, (cap i : ℤ)) + (oNat : ℤ) := by
    calc ∑ i ∈ N, a i = ∑ i ∈ N, (2 * (cap i : ℤ) + (b i : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact ha_eq i hi
      _ = ∑ i ∈ N, 2 * (cap i : ℤ) + ∑ i ∈ N, (b i : ℤ) := Finset.sum_add_distrib
      _ = 2 * (∑ i ∈ N, (cap i : ℤ)) + ∑ i ∈ N, (b i : ℤ) := by
            rw [Finset.mul_sum]
      _ = 2 * (∑ i ∈ N, (cap i : ℤ)) + (oNat : ℤ) := by rw [hsum_b]
  have hsum_a : ∑ i ∈ N, a i = (O.card : ℤ) + 2 * (P.card : ℤ) := by
    simpa [a] using hsumA
  have hEqInt : ((O.card + 2 * P.card : ℕ) : ℤ) =
      ((2 * (∑ i ∈ N, cap i) + oNat : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_sum]
    omega
  have hEqNat : O.card + 2 * P.card = 2 * (∑ i ∈ N, cap i) + oNat := by
    exact_mod_cast hEqInt
  have hC_le_P : ∑ i ∈ N, cap i ≤ P.card := by omega
  let d : ℕ := P.card - ∑ i ∈ N, cap i
  have h2d : oNat = O.card + 2 * d := by
    dsimp [d]
    omega
  have hd_pos : 1 ≤ d := by
    dsimp [d]
    omega
  let OddNeg : Finset ι := N.filter (fun i => b i = 1)
  let EvenNeg : Finset ι := N.filter (fun i => b i = 0)
  have hOdd_card : OddNeg.card = oNat := by
    dsimp [OddNeg]
    rw [Finset.card_filter]
    dsimp [oNat]
    apply Finset.sum_congr rfl
    intro i hi
    rcases hb01 i hi with h0 | h1
    · simp [h0]
    · simp [h1]
  have hEven_eq_sdiff : EvenNeg = N \ OddNeg := by
    ext i
    rw [Finset.mem_sdiff]
    constructor
    · intro hiE
      have hiN : i ∈ N := (Finset.mem_filter.mp hiE).1
      have hb0 : b i = 0 := (Finset.mem_filter.mp hiE).2
      refine ⟨hiN, ?_⟩
      intro hiOdd
      have hb1 : b i = 1 := (Finset.mem_filter.mp hiOdd).2
      omega
    · intro hi
      have hiN : i ∈ N := hi.1
      have hiNotOdd : i ∉ OddNeg := hi.2
      have hb0 : b i = 0 := by
        rcases hb01 i hiN with h0 | h1
        · exact h0
        · exfalso
          exact hiNotOdd (Finset.mem_filter.mpr ⟨hiN, h1⟩)
      exact Finset.mem_filter.mpr ⟨hiN, hb0⟩
  have hOdd_sub_N : OddNeg ⊆ N := Finset.filter_subset _ _
  have hEven_card : EvenNeg.card = N.card - oNat := by
    rw [hEven_eq_sdiff, Finset.card_sdiff_of_subset hOdd_sub_N, hOdd_card]
  have hOdd_le_N : oNat ≤ N.card := by
    rw [← hOdd_card]
    exact Finset.card_le_card hOdd_sub_N
  obtain ⟨Xodd, hXodd_sub, hXodd_card⟩ :=
    Finset.exists_subset_card_eq (s := OddNeg) (n := O.card) (by omega)
  have hXodd_N : Xodd ⊆ N := hXodd_sub.trans hOdd_sub_N
  let OremNeg : Finset ι := OddNeg \ Xodd
  have hOrem_sub : OremNeg ⊆ OddNeg := Finset.sdiff_subset
  have hOrem_N : OremNeg ⊆ N := hOrem_sub.trans hOdd_sub_N
  have hOrem_card : OremNeg.card = 2 * d := by
    have h1 : OremNeg.card = OddNeg.card - Xodd.card :=
      Finset.card_sdiff_of_subset hXodd_sub
    rw [hOdd_card, hXodd_card] at h1
    omega
  obtain ⟨reps, gid, hreps_sub, hreps_card, hGid_mem, hGid_fix, hGid_fiber⟩ :=
    exists_pairing d OremNeg hOrem_card
  have hreps_N : reps ⊆ N := hreps_sub.trans hOrem_N
  have hreps_Odd : reps ⊆ OddNeg := hreps_sub.trans hOrem_sub
  have hreps_notX : Disjoint reps Xodd := by
    rw [Finset.disjoint_left]
    intro i hiR hiX
    have hiOrem : i ∈ OremNeg := hreps_sub hiR
    have : i ∉ Xodd := (Finset.mem_sdiff.mp hiOrem).2
    exact this hiX
  have hEven_disj_Odd : Disjoint EvenNeg OddNeg := by
    rw [Finset.disjoint_left]
    intro i hiE hiO
    have h0 : b i = 0 := (Finset.mem_filter.mp hiE).2
    have h1 : b i = 1 := (Finset.mem_filter.mp hiO).2
    omega
  have hEven_disj_X : Disjoint EvenNeg Xodd :=
    Disjoint.mono_right hXodd_sub hEven_disj_Odd
  have hEven_disj_reps : Disjoint EvenNeg reps :=
    Disjoint.mono_right hreps_Odd hEven_disj_Odd
  let gmap : ι → ι := fun i =>
    if hiX : i ∈ Xodd then i
    else if hiR : i ∈ OremNeg then gid i
    else i
  let Gids : Finset ι := (Xodd ∪ reps) ∪ EvenNeg
  have hGids_sub : Gids ⊆ N := by
    intro i hi
    dsimp [Gids] at hi
    simp only [Finset.mem_union] at hi
    rcases hi with (hiX | hiR) | hiE
    · exact hXodd_N hiX
    · exact hreps_N hiR
    · exact (Finset.mem_filter.mp hiE).1
  have hXreps_disj : Disjoint Xodd reps := hreps_notX.symm
  have hUnion_disj_Even : Disjoint (Xodd ∪ reps) EvenNeg := by
    rw [Finset.disjoint_left]
    intro i hi hiE
    rw [Finset.mem_union] at hi
    rcases hi with hiX | hiR
    · exact Finset.disjoint_left.mp hEven_disj_X hiE hiX
    · exact Finset.disjoint_left.mp hEven_disj_reps hiE hiR
  have hGids_card : Gids.card = N.card - d := by
    dsimp [Gids]
    rw [Finset.card_union_of_disjoint hUnion_disj_Even,
      Finset.card_union_of_disjoint hXreps_disj, hXodd_card, hreps_card, hEven_card]
    omega
  have hC_toNat : (∑ i ∈ N, (-f i) / 2).toNat = ∑ i ∈ N, cap i := by
    have hsum_nonneg : 0 ≤ ∑ i ∈ N, (-f i) / 2 := by
      apply Finset.sum_nonneg
      intro i hi
      have hf := hNf i hi
      exact Int.ediv_nonneg (by omega) (by norm_num)
    have hL : (((∑ i ∈ N, (-f i) / 2).toNat : ℕ) : ℤ) = ∑ i ∈ N, (-f i) / 2 :=
      Int.toNat_of_nonneg hsum_nonneg
    have hR : (((∑ i ∈ N, cap i : ℕ)) : ℤ) = ∑ i ∈ N, (-f i) / 2 := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hc := hcap_cast i hi
      dsimp [a] at hc
      exact hc
    have : (((∑ i ∈ N, (-f i) / 2).toNat : ℕ) : ℤ) = (((∑ i ∈ N, cap i : ℕ)) : ℤ) :=
      hL.trans hR.symm
    exact_mod_cast this
  have hG4' : 4 ≤ N.card - d := by
    rw [hC_toNat] at hG4
    simpa [d] using hG4
  have hGids_card_ge : 4 ≤ Gids.card := by
    rw [hGids_card]
    exact hG4'
  have hGids_le_N : Gids.card ≤ N.card := Finset.card_le_card hGids_sub
  have hN4' : 4 ≤ N.card := by omega
  have hNne : N.Nonempty := by
    rw [← Finset.card_pos]; omega
  have hGidsne : Gids.Nonempty := by
    rw [← Finset.card_pos]; omega
  -- assign all positive ones to Xodd, one each
  let kOne : ι → ℕ := fun i => if i ∈ Xodd then 1 else 0
  have hsum_kOne : ∑ i ∈ N, kOne i = O.card := by
    have h1 : ∑ i ∈ N, kOne i = (N.filter (fun i => i ∈ Xodd)).card := by
      dsimp [kOne]
      rw [← Finset.card_filter (fun i => i ∈ Xodd) N]
    have hfilt : N.filter (fun i => i ∈ Xodd) = Xodd := by
      ext i
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨_, hiX⟩; exact hiX
      · intro hiX; exact ⟨hXodd_N hiX, hiX⟩
    rw [h1, hfilt, hXodd_card]
  obtain ⟨assignOne, hOne_mem, hOne_count⟩ :=
    exists_assign_finset O N kOne hNne hsum_kOne
  have hOne_X : ∀ i ∈ O, assignOne i ∈ Xodd := by
    intro i hiO
    have hxN : assignOne i ∈ N := hOne_mem i hiO
    have hpos : 0 < (O.filter (fun a => assignOne a = assignOne i)).card :=
      Finset.card_pos.mpr ⟨i, by rw [Finset.mem_filter]; exact ⟨hiO, rfl⟩⟩
    have hc := hOne_count (assignOne i) hxN
    by_contra hxnot
    have hk0 : kOne (assignOne i) = 0 := by
      dsimp [kOne]
      simp [hxnot]
    rw [hk0] at hc
    omega
  have hGmap_mem : ∀ i ∈ N, gmap i ∈ Gids := by
    intro i hiN
    by_cases hiX : i ∈ Xodd
    · have : gmap i = i := by simp [gmap, hiX]
      rw [this]
      dsimp [Gids]
      simp only [Finset.mem_union]
      exact Or.inl (Or.inl hiX)
    · by_cases hiR : i ∈ OremNeg
      · have : gmap i = gid i := by simp [gmap, hiX, hiR]
        rw [this]
        have hmem := hGid_mem i hiR
        dsimp [Gids]
        simp only [Finset.mem_union]
        exact Or.inl (Or.inr hmem)
      · have hiNotOdd : i ∉ OddNeg := by
          intro hiO
          by_contra hXnot
          have hiR' : i ∈ OremNeg := by
            dsimp [OremNeg]
            rw [Finset.mem_sdiff]
            exact ⟨hiO, hiX⟩
          exact hiR hiR'
        have hbi0 : b i = 0 := by
          rcases hb01 i hiN with h0 | h1
          · exact h0
          · exact absurd (Finset.mem_filter.mpr ⟨hiN, h1⟩) hiNotOdd
        have hiEven : i ∈ EvenNeg := Finset.mem_filter.mpr ⟨hiN, hbi0⟩
        have : gmap i = i := by simp [gmap, hiX, hiR]
        rw [this]
        dsimp [Gids]
        simp only [Finset.mem_union]
        exact Or.inr hiEven
  have hreps_Gids : reps ⊆ Gids := by
    intro i hi
    dsimp [Gids]
    simp only [Finset.mem_union]
    exact Or.inl (Or.inr hi)
  have hXodd_Gids : Xodd ⊆ Gids := by
    intro i hi
    dsimp [Gids]
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl hi)
  have hEven_Gids : EvenNeg ⊆ Gids := by
    intro i hi
    dsimp [Gids]
    simp only [Finset.mem_union]
    exact Or.inr hi
  have hGmap_fix : ∀ j ∈ Gids, gmap j = j := by
    intro j hj
    dsimp [Gids] at hj
    simp only [Finset.mem_union] at hj
    rcases hj with (hjX | hjR) | hjE
    · simp [gmap, hjX]
    · have hjOrem : j ∈ OremNeg := hreps_sub hjR
      have hjNotX : j ∉ Xodd := (Finset.mem_sdiff.mp hjOrem).2
      simpa [gmap, hjNotX, hjOrem] using hGid_fix j hjR
    · have hjNotOdd : j ∉ OddNeg := fun h =>
        Finset.disjoint_left.mp hEven_disj_Odd hjE h
      have hjNotX : j ∉ Xodd := fun h => hjNotOdd (hXodd_sub h)
      have hjNotOrem : j ∉ OremNeg := fun h => hjNotOdd (hOrem_sub h)
      simp [gmap, hjNotX, hjNotOrem]
  -- assign twos to group ids
  let twoNeed : ι → ℕ := fun g =>
    (∑ i ∈ N.filter (fun i => gmap i = g), cap i) + (if g ∈ reps then 1 else 0)
  have hsum_twoNeed : ∑ g ∈ Gids, twoNeed g = P.card := by
    have hfib := Finset.sum_fiberwise_of_maps_to hGmap_mem cap
    have hsum_two : ∑ g ∈ Gids, twoNeed g =
        (∑ g ∈ Gids, ∑ i ∈ N.filter (fun i => gmap i = g), cap i) +
        ∑ g ∈ Gids, (if g ∈ reps then (1 : ℕ) else 0) := by
      dsimp [twoNeed]
      rw [Finset.sum_add_distrib]
    have hsum_ind : ∑ g ∈ Gids, (if g ∈ reps then (1 : ℕ) else 0) = d := by
      have h1 : ∑ g ∈ Gids, (if g ∈ reps then (1 : ℕ) else 0) =
          (Gids.filter (fun g => g ∈ reps)).card := by
        rw [← Finset.card_filter (fun g => g ∈ reps) Gids]
      have hfilt : Gids.filter (fun g => g ∈ reps) = reps := by
        ext g
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨_, hg⟩; exact hg
        · intro hg; exact ⟨hreps_Gids hg, hg⟩
      rw [h1, hfilt, hreps_card]
    rw [hsum_two, hfib, hsum_ind]
    dsimp [d]
    omega
  obtain ⟨assignTwo, hTwo_mem, hTwo_count⟩ :=
    exists_assign_finset P Gids twoNeed hGidsne hsum_twoNeed
  let rep : ι → ι := fun i =>
    if hiN : i ∈ N then gmap i
    else if hiO : i ∈ O then assignOne i
    else if hiP : i ∈ P then assignTwo i
    else i
  have hrep_mem : ∀ i ∈ s, rep i ∈ Gids := by
    intro i hi
    rw [hs_eq] at hi
    simp only [Finset.mem_union] at hi
    rcases hi with hiN | hiO | hiP
    · have hrep : rep i = gmap i := by simp [rep, hiN]
      rw [hrep]; exact hGmap_mem i hiN
    · have hiNotN : i ∉ N := fun h => Finset.disjoint_left.mp hdisjNO h hiO
      have hrep : rep i = assignOne i := by simp [rep, hiNotN, hiO]
      rw [hrep]
      exact hXodd_Gids (hOne_X i hiO)
    · have hiNotN : i ∉ N := fun h => Finset.disjoint_left.mp hdisjNP h hiP
      have hiNotO : i ∉ O := fun h => Finset.disjoint_left.mp hdisjOP h hiP
      have hrep : rep i = assignTwo i := by simp [rep, hiNotN, hiNotO, hiP]
      rw [hrep]; exact hTwo_mem i hiP
  have hrep_neg : ∀ j ∈ Gids, rep j = j := by
    intro j hj
    have hjN : j ∈ N := hGids_sub hj
    have hrep : rep j = gmap j := by simp [rep, hjN]
    rw [hrep, hGmap_fix j hj]
  have hgrp : ∀ j ∈ Gids, ∑ i ∈ s.filter (fun i => rep i = j), f i = 0 := by
    intro j hjG
    have hjN : j ∈ N := hGids_sub hjG
    let Fn : Finset ι := N.filter (fun i => gmap i = j)
    let Fo : Finset ι := O.filter (fun i => assignOne i = j)
    let Fp : Finset ι := P.filter (fun i => assignTwo i = j)
    have hFnN : Fn ⊆ N := fun i hi => (Finset.mem_filter.mp hi).1
    have hFoO : Fo ⊆ O := fun i hi => (Finset.mem_filter.mp hi).1
    have hFpP : Fp ⊆ P := fun i hi => (Finset.mem_filter.mp hi).1
    have hdNFo : Disjoint Fn Fo := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact Finset.disjoint_left.mp hdisjNO (hFnN hi1) (hFoO hi2)
    have hdNFp : Disjoint Fn Fp := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact Finset.disjoint_left.mp hdisjNP (hFnN hi1) (hFpP hi2)
    have hdFoFp : Disjoint Fo Fp := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact Finset.disjoint_left.mp hdisjOP (hFoO hi1) (hFpP hi2)
    have hfilter_eq : s.filter (fun i => rep i = j) = (Fn ∪ Fo) ∪ Fp := by
      ext i
      constructor
      · intro hi
        rw [Finset.mem_filter] at hi
        obtain ⟨hiS, hrepij⟩ := hi
        rw [hs_eq] at hiS
        simp only [Finset.mem_union] at hiS
        rcases hiS with hiN | hiO | hiP
        · have hrepi : rep i = gmap i := by simp [rep, hiN]
          rw [hrepi] at hrepij
          simp only [Finset.mem_union]
          left; left
          rw [Finset.mem_filter]
          exact ⟨hiN, hrepij⟩
        · have hiNotN : i ∉ N := fun h => Finset.disjoint_left.mp hdisjNO h hiO
          have hrepi : rep i = assignOne i := by simp [rep, hiNotN, hiO]
          rw [hrepi] at hrepij
          simp only [Finset.mem_union]
          left; right
          rw [Finset.mem_filter]
          exact ⟨hiO, hrepij⟩
        · have hiNotN : i ∉ N := fun h => Finset.disjoint_left.mp hdisjNP h hiP
          have hiNotO : i ∉ O := fun h => Finset.disjoint_left.mp hdisjOP h hiP
          have hrepi : rep i = assignTwo i := by simp [rep, hiNotN, hiNotO, hiP]
          rw [hrepi] at hrepij
          simp only [Finset.mem_union]
          right
          rw [Finset.mem_filter]
          exact ⟨hiP, hrepij⟩
      · intro hi
        simp only [Finset.mem_union] at hi
        rcases hi with (hi1 | hi2) | hi3
        · rw [Finset.mem_filter] at hi1
          obtain ⟨hiN, hij⟩ := hi1
          rw [Finset.mem_filter]
          refine ⟨hNs hiN, ?_⟩
          simp [rep, hiN, hij]
        · rw [Finset.mem_filter] at hi2
          obtain ⟨hiO, hij⟩ := hi2
          have hiNotN : i ∉ N := fun h => Finset.disjoint_left.mp hdisjNO h hiO
          rw [Finset.mem_filter]
          refine ⟨hOs hiO, ?_⟩
          simp [rep, hiNotN, hiO, hij]
        · rw [Finset.mem_filter] at hi3
          obtain ⟨hiP, hij⟩ := hi3
          have hiNotN : i ∉ N := fun h => Finset.disjoint_left.mp hdisjNP h hiP
          have hiNotO : i ∉ O := fun h => Finset.disjoint_left.mp hdisjOP h hiP
          rw [Finset.mem_filter]
          refine ⟨hPs hiP, ?_⟩
          simp [rep, hiNotN, hiNotO, hiP, hij]
    have hdUnionP : Disjoint (Fn ∪ Fo) Fp := by
      rw [Finset.disjoint_left]
      intro i hi hi3
      rw [Finset.mem_union] at hi
      rcases hi with hi1 | hi2
      · exact Finset.disjoint_left.mp hdNFp hi1 hi3
      · exact Finset.disjoint_left.mp hdFoFp hi2 hi3
    have hsumFn_f : ∑ i ∈ Fn, f i =
        - (2 * (∑ i ∈ Fn, (cap i : ℤ)) + ∑ i ∈ Fn, (b i : ℤ)) := by
      have hpoint : ∀ i ∈ Fn, f i = -(2 * (cap i : ℤ) + (b i : ℤ)) := by
        intro i hi
        have hiN := hFnN hi
        have hae := ha_eq i hiN
        dsimp [a] at hae
        omega
      calc ∑ i ∈ Fn, f i = ∑ i ∈ Fn, -(2 * (cap i : ℤ) + (b i : ℤ)) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hpoint i hi
        _ = - (∑ i ∈ Fn, (2 * (cap i : ℤ) + (b i : ℤ))) := by
              rw [Finset.sum_neg_distrib]
        _ = - (∑ i ∈ Fn, 2 * (cap i : ℤ) + ∑ i ∈ Fn, (b i : ℤ)) := by
              rw [Finset.sum_add_distrib]
        _ = - (2 * (∑ i ∈ Fn, (cap i : ℤ)) + ∑ i ∈ Fn, (b i : ℤ)) := by
              rw [Finset.mul_sum]
    have hsumFo_f : ∑ i ∈ Fo, f i = (kOne j : ℤ) := by
      calc ∑ i ∈ Fo, f i = ∑ i ∈ Fo, (1 : ℤ) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hOf i (hFoO hi)
        _ = (Fo.card : ℤ) := by simp
        _ = (kOne j : ℤ) := by rw [hOne_count j hjN]
    have hsumFp_f : ∑ i ∈ Fp, f i = 2 * (twoNeed j : ℤ) := by
      have hcount : Fp.card = twoNeed j := by
        dsimp [Fp]
        exact hTwo_count j hjG
      calc ∑ i ∈ Fp, f i = ∑ i ∈ Fp, (2 : ℤ) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hPf i (hFpP hi)
        _ = (Fp.card : ℤ) * 2 := by simp
        _ = 2 * (twoNeed j : ℤ) := by rw [hcount]; ring
    have hsumall : ∑ i ∈ s.filter (fun i => rep i = j), f i =
        ((∑ i ∈ Fn, f i + ∑ i ∈ Fo, f i) + ∑ i ∈ Fp, f i) := by
      rw [hfilter_eq, Finset.sum_union hdUnionP, Finset.sum_union hdNFo]
    rw [hsumall, hsumFn_f, hsumFo_f, hsumFp_f]
    by_cases hjR : j ∈ reps
    · -- pair group
      have hFn_eq : Fn = OremNeg.filter (fun i => gid i = j) := by
        ext i
        rw [Finset.mem_filter, Finset.mem_filter]
        constructor
        · rintro ⟨hiN, hig⟩
          have hiNotX : i ∉ Xodd := by
            intro hiX
            have hg : gmap i = i := by simp [gmap, hiX]
            have hij : i = j := by rw [← hg, hig]
            have hjX : j ∈ Xodd := by
              rw [← hij]
              exact hiX
            exact Finset.disjoint_left.mp hreps_notX hjR hjX
          by_cases hiR : i ∈ OremNeg
          · have hg : gmap i = gid i := by
              simp [gmap, hiNotX, hiR]
            exact ⟨hiR, by rw [hg] at hig; exact hig⟩
          · have hg : gmap i = i := by simp [gmap, hiNotX, hiR]
            have hij : i = j := by rw [← hg, hig]
            exfalso
            exact hiR (by rw [hij]; exact hreps_sub hjR)
        · rintro ⟨hiR, hig⟩
          have hiN : i ∈ N := hOrem_N hiR
          have hiNotX : i ∉ Xodd := (Finset.mem_sdiff.mp hiR).2
          have hg : gmap i = gid i := by
            simp [gmap, hiNotX, hiR]
          exact ⟨hiN, by rw [hg]; exact hig⟩
      have hFn_b : ∑ i ∈ Fn, (b i : ℤ) = 2 := by
        calc ∑ i ∈ Fn, (b i : ℤ) = ∑ i ∈ Fn, (1 : ℤ) := by
              apply Finset.sum_congr rfl
              intro i hi
              have hiOrem : i ∈ OremNeg := (Finset.mem_filter.mp (hFn_eq ▸ hi)).1
              have hiOdd : i ∈ OddNeg := hOrem_sub hiOrem
              have hb1 : b i = 1 := (Finset.mem_filter.mp hiOdd).2
              exact_mod_cast hb1
          _ = (Fn.card : ℤ) := by simp
          _ = 2 := by
              have hcard : Fn.card = 2 := by
                rw [hFn_eq]
                exact hGid_fiber j hjR
              exact_mod_cast hcard
      have htwoEq : twoNeed j = (∑ i ∈ Fn, cap i) + 1 := by
        dsimp [twoNeed, Fn]
        simp [hjR]
      have hFn_cap : ∑ i ∈ Fn, (cap i : ℤ) = (twoNeed j : ℤ) - 1 := by
        have hcast : ∑ i ∈ Fn, (cap i : ℤ) = ((∑ i ∈ Fn, cap i : ℕ) : ℤ) := by
          rw [Nat.cast_sum]
        rw [hcast, htwoEq]
        push_cast
        ring
      have hFo_zero : (kOne j : ℤ) = 0 := by
        have hjNotX : j ∉ Xodd := by
          intro h; exact Finset.disjoint_left.mp hreps_notX hjR h
        have hk0 : kOne j = 0 := by dsimp [kOne]; simp [hjNotX]
        rw [hk0]
        norm_num
      rw [hFn_b, hFn_cap, hFo_zero]
      omega
    · -- single / even group
      have hjX_or_E : j ∈ Xodd ∨ j ∈ EvenNeg := by
        dsimp [Gids] at hjG
        simp only [Finset.mem_union] at hjG
        rcases hjG with (hjX | hjRep) | hjE
        · exact Or.inl hjX
        · exact absurd hjRep hjR
        · exact Or.inr hjE
      have hFn_eq : Fn = {j} := by
        ext i
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hiN, hig⟩
          by_cases hiX : i ∈ Xodd
          · have hg : gmap i = i := by simp [gmap, hiX]
            rw [hg] at hig
            exact hig
          · by_cases hiR : i ∈ OremNeg
            · have hg : gmap i = gid i := by
                simp [gmap, hiX, hiR]
              rw [hg] at hig
              have hjmem : j ∈ reps := by
                rw [← hig]
                exact hGid_mem i hiR
              exact absurd hjmem hjR
            · have hg : gmap i = i := by simp [gmap, hiX, hiR]
              rw [hg] at hig
              exact hig
        · intro hij
          rw [hij]
          exact ⟨hjN, hGmap_fix j hjG⟩
      have hFn_cap : ∑ i ∈ Fn, (cap i : ℤ) = (cap j : ℤ) := by
        rw [hFn_eq]
        simp
      have hFn_bval : ∑ i ∈ Fn, (b i : ℤ) = (b j : ℤ) := by
        rw [hFn_eq]
        simp
      have htwoEq : twoNeed j = cap j := by
        dsimp [twoNeed]
        rw [if_neg hjR]
        -- filter N gmap=j equals Fn
        have : N.filter (fun i => gmap i = j) = Fn := rfl
        rw [this, hFn_eq]
        simp
      have hOne_val : (kOne j : ℤ) = (b j : ℤ) := by
        rcases hjX_or_E with hjX | hjE
        · have hb1 : b j = 1 := (Finset.mem_filter.mp (hXodd_sub hjX)).2
          have hk1 : kOne j = 1 := by dsimp [kOne]; simp [hjX]
          rw [hk1, hb1]
        · have hb0 : b j = 0 := (Finset.mem_filter.mp hjE).2
          have hjNotX : j ∉ Xodd := fun h =>
            Finset.disjoint_left.mp hEven_disj_X hjE h
          have hk0 : kOne j = 0 := by dsimp [kOne]; simp [hjNotX]
          rw [hk0, hb0]
      rw [hFn_bval, hFn_cap, hOne_val, htwoEq]
      omega
  obtain ⟨c, hcne, hcsum⟩ :=
    make_color_from_assignment s f Gids rep (hGids_sub.trans hNs) hrep_mem hrep_neg hgrp hGids_card_ge
  exact ⟨c, hcne, hcsum⟩

lemma filter_neg_one_two_eq {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ s, f i ≠ 0) (hle : ∀ i ∈ s, f i ≤ 2) :
    s = s.filter (fun i => f i < 0) ∪
      (s.filter (fun i => f i = 1) ∪ s.filter (fun i => f i = 2)) := by
  ext i
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hi
    have hne := hnz i hi
    have hle' := hle i hi
    by_cases hlt : f i < 0
    · exact Or.inl ⟨hi, hlt⟩
    · by_cases h1 : f i = 1
      · exact Or.inr (Or.inl ⟨hi, h1⟩)
      · have h2 : f i = 2 := by omega
        exact Or.inr (Or.inr ⟨hi, h2⟩)
  · rintro (⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi

lemma partition_lemma {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ s, f i ≠ 0) (hle : ∀ i ∈ s, f i ≤ 2)
    (hsum : ∑ i ∈ s, f i = 0)
    (hn4 : 4 ≤ (s.filter (fun i => f i < 0)).card)
    (hm4 : 4 ≤ (s.filter (fun i => 0 < f i)).card)
    (hnot4 : ¬ ((s.filter (fun i => f i < 0)).card = 4 ∧
      (((s.filter (fun i => f i = 1)).card : ℤ) + 2 ≤
        ∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2)))
    (hnot5 : ¬ ((s.filter (fun i => f i < 0)).card = 5 ∧
      ((s.filter (fun i => f i = 1)).card : ℤ) = 0 ∧
        ∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2 = 4)) :
    (∃ c : ι → Fin 4,
      (∀ j, (s.filter (fun i => c i = j)).Nonempty) ∧
      (∀ j, ∑ i ∈ s.filter (fun i => c i = j), f i = 0)) ∨
    ((s.filter (fun i => f i < 0)).card = 5 ∧
      ((s.filter (fun i => f i = 1)).card : ℤ) = 1 ∧
        ∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2 = 5) ∨
    ((s.filter (fun i => f i < 0)).card = 6 ∧
      ((s.filter (fun i => f i = 1)).card : ℤ) = 0 ∧
        ∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2 = 6) := by
  let N : Finset ι := s.filter (fun i => f i < 0)
  let O : Finset ι := s.filter (fun i => f i = 1)
  let P : Finset ι := s.filter (fun i => f i = 2)
  have hs_eq : s = N ∪ (O ∪ P) := by
    dsimp [N, O, P]
    exact filter_neg_one_two_eq s f hnz hle
  have hNf : ∀ i ∈ N, f i < 0 := fun i hi => (Finset.mem_filter.mp hi).2
  have hOf : ∀ i ∈ O, f i = 1 := fun i hi => (Finset.mem_filter.mp hi).2
  have hPf : ∀ i ∈ P, f i = 2 := fun i hi => (Finset.mem_filter.mp hi).2
  have hN4 : 4 ≤ N.card := by simpa [N] using hn4
  have hdisjOP : Disjoint O P := by
    rw [Finset.disjoint_left]
    intro i hiO hiP
    have h1 := hOf i hiO
    have h2 := hPf i hiP
    omega
  have hPos_eq : s.filter (fun i => 0 < f i) = O ∪ P := by
    ext i
    dsimp [O, P]
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hiS, hpos⟩
      have hne := hnz i hiS
      have hle' := hle i hiS
      by_cases h1 : f i = 1
      · exact Or.inl ⟨hiS, h1⟩
      · right
        exact ⟨hiS, by omega⟩
    · rintro (⟨hiS, h1⟩ | ⟨hiS, h2⟩)
      · exact ⟨hiS, by omega⟩
      · exact ⟨hiS, by omega⟩
  have hm_eq : (s.filter (fun i => 0 < f i)).card = O.card + P.card := by
    rw [hPos_eq, Finset.card_union_of_disjoint hdisjOP]
  have hm4' : 4 ≤ O.card + P.card := by simpa [hm_eq] using hm4
  by_cases hle_x : (∑ i ∈ N, (-f i) % 2) ≤ (O.card : ℤ)
  · refine Or.inl ?_
    exact case_le_color s f N O P hs_eq hNf hOf hPf hN4 hsum (by simpa [N, O] using hle_x)
  · have ho_gt : (O.card : ℤ) < ∑ i ∈ N, (-f i) % 2 := lt_of_not_ge hle_x
    have hNs : N ⊆ s := by
      intro i hi; rw [hs_eq]; simp [hi]
    have hOs : O ⊆ s := by
      intro i hi; rw [hs_eq]; simp [hi]
    have hPs : P ⊆ s := by
      intro i hi; rw [hs_eq]; simp [hi]
    have hdisjNO : Disjoint N O := by
      rw [Finset.disjoint_left]
      intro i hiN hiO
      have h1 := hNf i hiN
      have h2 := hOf i hiO
      omega
    have hdisjNP : Disjoint N P := by
      rw [Finset.disjoint_left]
      intro i hiN hiP
      have h1 := hNf i hiN
      have h2 := hPf i hiP
      omega
    have hdisjNOP : Disjoint N (O ∪ P) := by
      rw [Finset.disjoint_left]
      intro i hiN hiOP
      rw [Finset.mem_union] at hiOP
      rcases hiOP with hiO | hiP
      · exact Finset.disjoint_left.mp hdisjNO hiN hiO
      · exact Finset.disjoint_left.mp hdisjNP hiN hiP
    have hsumO : ∑ i ∈ O, f i = (O.card : ℤ) := by
      calc ∑ i ∈ O, f i = ∑ i ∈ O, (1 : ℤ) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hOf i hi
        _ = (O.card : ℤ) := by simp
    have hsumP : ∑ i ∈ P, f i = 2 * (P.card : ℤ) := by
      calc ∑ i ∈ P, f i = ∑ i ∈ P, (2 : ℤ) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hPf i hi
        _ = (P.card : ℤ) * 2 := by simp
        _ = 2 * (P.card : ℤ) := by ring
    have hsum_split : ∑ i ∈ s, f i = ∑ i ∈ N, f i + (∑ i ∈ O, f i + ∑ i ∈ P, f i) := by
      rw [hs_eq, Finset.sum_union hdisjNOP, Finset.sum_union hdisjOP]
    have htotal : ∑ i ∈ N, f i + ((O.card : ℤ) + 2 * (P.card : ℤ)) = 0 := by
      calc ∑ i ∈ N, f i + ((O.card : ℤ) + 2 * (P.card : ℤ))
          = ∑ i ∈ N, f i + (∑ i ∈ O, f i + ∑ i ∈ P, f i) := by
              rw [hsumO, hsumP]
        _ = ∑ i ∈ s, f i := hsum_split.symm
        _ = 0 := hsum
    have hsumA : ∑ i ∈ N, (-f i) = (O.card : ℤ) + 2 * (P.card : ℤ) := by
      rw [Finset.sum_neg_distrib]
      omega
    let a : ι → ℤ := fun i => -f i
    let bi : ι → ℤ := fun i => a i % 2
    let b : ι → ℕ := fun i => (bi i).toNat
    let cap : ι → ℕ := fun i => (a i / 2).toNat
    let oNat : ℕ := ∑ i ∈ N, b i
    have hb_cast : ∀ i ∈ N, (b i : ℤ) = bi i := by
      intro i hi
      dsimp [b, bi]
      exact Int.toNat_of_nonneg (Int.emod_nonneg (a i) (by norm_num))
    have hcap_cast : ∀ i ∈ N, (cap i : ℤ) = a i / 2 := by
      intro i hi
      have ha_pos : 0 ≤ a i := by
        dsimp [a]
        have := hNf i hi
        omega
      dsimp [cap]
      exact Int.toNat_of_nonneg (Int.ediv_nonneg ha_pos (by norm_num))
    have ha_eq : ∀ i ∈ N, a i = 2 * (cap i : ℤ) + (b i : ℤ) := by
      intro i hi
      have h1 : 2 * (a i / 2) + a i % 2 = a i := Int.mul_ediv_add_emod (a i) 2
      rw [hcap_cast i hi, hb_cast i hi]
      exact h1.symm
    have hb01 : ∀ i ∈ N, b i = 0 ∨ b i = 1 := by
      intro i hi
      have hcast := hb_cast i hi
      have hmod := Int.emod_two_eq_zero_or_one (a i)
      rcases hmod with h0 | h1
      · left
        have : (b i : ℤ) = 0 := by
          rw [hcast]
          simpa [bi] using h0
        exact_mod_cast this
      · right
        have : (b i : ℤ) = 1 := by
          rw [hcast]
          simpa [bi] using h1
        exact_mod_cast this
    have hsum_b : ∑ i ∈ N, (b i : ℤ) = (oNat : ℤ) := by
      dsimp [oNat]
      rw [Nat.cast_sum]
    have ho_eq : (∑ i ∈ N, bi i) = (oNat : ℤ) := by
      rw [← hsum_b]
      apply Finset.sum_congr rfl
      intro i hi
      exact (hb_cast i hi).symm
    have ho_gt' : (O.card : ℤ) < (oNat : ℤ) := by
      have hgt' : (∑ i ∈ N, bi i) > (O.card : ℤ) := by
        simpa [bi, a] using ho_gt
      rw [ho_eq] at hgt'
      exact hgt'
    have hoNat_gt : O.card < oNat := by exact_mod_cast ho_gt'
    have hsum_a_int : ∑ i ∈ N, a i = 2 * (∑ i ∈ N, (cap i : ℤ)) + (oNat : ℤ) := by
      calc ∑ i ∈ N, a i = ∑ i ∈ N, (2 * (cap i : ℤ) + (b i : ℤ)) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact ha_eq i hi
        _ = ∑ i ∈ N, 2 * (cap i : ℤ) + ∑ i ∈ N, (b i : ℤ) := Finset.sum_add_distrib
        _ = 2 * (∑ i ∈ N, (cap i : ℤ)) + ∑ i ∈ N, (b i : ℤ) := by
              rw [Finset.mul_sum]
        _ = 2 * (∑ i ∈ N, (cap i : ℤ)) + (oNat : ℤ) := by rw [hsum_b]
    have hsum_a : ∑ i ∈ N, a i = (O.card : ℤ) + 2 * (P.card : ℤ) := by
      simpa [a] using hsumA
    have hEqInt : ((O.card + 2 * P.card : ℕ) : ℤ) =
        ((2 * (∑ i ∈ N, cap i) + oNat : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_sum]
      omega
    have hEqNat : O.card + 2 * P.card = 2 * (∑ i ∈ N, cap i) + oNat := by
      exact_mod_cast hEqInt
    have hC_le_P : ∑ i ∈ N, cap i ≤ P.card := by omega
    let d : ℕ := P.card - ∑ i ∈ N, cap i
    have h2d : oNat = O.card + 2 * d := by
      dsimp [d]
      omega
    have hd_pos : 1 ≤ d := by
      dsimp [d]
      omega
    have hC_toNat : (∑ i ∈ N, (-f i) / 2).toNat = ∑ i ∈ N, cap i := by
      have hsum_nonneg : 0 ≤ ∑ i ∈ N, (-f i) / 2 := by
        apply Finset.sum_nonneg
        intro i hi
        have hf := hNf i hi
        exact Int.ediv_nonneg (by omega) (by norm_num)
      have hL : (((∑ i ∈ N, (-f i) / 2).toNat : ℕ) : ℤ) = ∑ i ∈ N, (-f i) / 2 :=
        Int.toNat_of_nonneg hsum_nonneg
      have hR : (((∑ i ∈ N, cap i : ℕ)) : ℤ) = ∑ i ∈ N, (-f i) / 2 := by
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hc := hcap_cast i hi
        dsimp [a] at hc
        exact hc
      have : (((∑ i ∈ N, (-f i) / 2).toNat : ℕ) : ℤ) = (((∑ i ∈ N, cap i : ℕ)) : ℤ) :=
        hL.trans hR.symm
      exact_mod_cast this
    have hsum_o : (∑ i ∈ N, (-f i) % 2) = (oNat : ℤ) := by
      rw [← ho_eq]
    by_cases hG4 : 4 ≤ N.card - d
    · refine Or.inl ?_
      have hG4sig : 4 ≤ N.card - (P.card - (∑ i ∈ N, (-f i) / 2).toNat) := by
        rw [hC_toNat]
        simpa [d] using hG4
      exact case_gt_color s f N O P hs_eq hNf hOf hPf hsum ho_gt hG4sig
    · -- exceptional cases
      have hG_lt : N.card - d < 4 := by omega
      have hdle : N.card - 3 ≤ d := by omega
      have hb_le_one : ∀ i ∈ N, b i ≤ 1 := by
        intro i hi
        rcases hb01 i hi with h0 | h1 <;> omega
      have hoNat_le_N : oNat ≤ N.card := by
        calc oNat = ∑ i ∈ N, b i := rfl
          _ ≤ ∑ i ∈ N, (1 : ℕ) := by
                apply Finset.sum_le_sum
                intro i hi
                exact hb_le_one i hi
          _ = N.card := by simp
      have hOPlusN : O.card + N.card ≤ 6 := by omega
      have hn_cases : N.card = 4 ∨ N.card = 5 ∨ N.card = 6 := by omega
      rcases hn_cases with hn4c | hn5c | hn6c
      · exfalso
        have hx2o : (O.card : ℤ) + 2 ≤ ∑ i ∈ N, (-f i) % 2 := by
          rw [hsum_o, h2d]
          push_cast
          omega
        exact hnot4 ⟨by simpa [N] using hn4c, by simpa [N, O] using hx2o⟩
      · by_cases hO0 : O.card = 0
        · exfalso
          have hx0 : (O.card : ℤ) = 0 := by rw [hO0]; simp
          have ho4 : (∑ i ∈ N, (-f i) % 2) = 4 := by
            rw [hsum_o, h2d, hO0]
            omega
          exact hnot5 ⟨by simpa [N] using hn5c, by simpa [O] using hx0,
            by simpa [N] using ho4⟩
        · have hO1 : O.card = 1 := by omega
          refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
          · simpa [N] using hn5c
          · have : (O.card : ℤ) = 1 := by rw [hO1]; simp
            simpa [O] using this
          · rw [hsum_o, h2d, hO1]
            omega
      · have hO0 : O.card = 0 := by omega
        refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
        · simpa [N] using hn6c
        · have hx0 : (O.card : ℤ) = 0 := by rw [hO0]; simp
          simpa [O] using hx0
        · rw [hsum_o, h2d, hO0]
          omega

lemma G_zero_subset_fin4 (g : Fin 4 → G) (hsum : ∑ j : Fin 4, g j = 0) :
    ∃ U : Finset (Fin 4), U.Nonempty ∧ U ≠ Finset.univ ∧
      (∑ j ∈ U, g j = 0) := by
  by_cases hzero : ∃ j : Fin 4, g j = 0
  · obtain ⟨j, hj⟩ := hzero
    refine ⟨{j}, by simp, ?_, by simp [hj]⟩
    intro h
    have hc := congrArg Finset.card h
    simp at hc
  · push Not at hzero
    have hcard3 : Fintype.card {x : G // x ≠ 0} = 3 := by decide
    let f : Fin 4 → {x : G // x ≠ 0} := fun j => ⟨g j, hzero j⟩
    have hnotinj : ¬ Function.Injective f := by
      intro hinj
      have hle := Fintype.card_le_of_injective f hinj
      have h4 : Fintype.card (Fin 4) = 4 := by simp
      omega
    have hex : ∃ i : Fin 4, ∃ j : Fin 4, i ≠ j ∧ g i = g j := by
      by_contra hcon
      push Not at hcon
      apply hnotinj
      intro i j hij
      by_contra hijne
      exact False.elim (hcon i j hijne (congrArg Subtype.val hij))
    obtain ⟨i, j, hij, hgij⟩ := hex
    refine ⟨{i, j}, by simp, ?_, ?_⟩
    · intro h
      have hc := congrArg Finset.card h
      simp [hij] at hc
    · rw [Finset.sum_pair hij, hgij, G_add_self]

lemma sum_filter_color_mem {ι M : Type} [DecidableEq ι] [AddCommMonoid M]
    (s : Finset ι) (c : ι → Fin 4) (U : Finset (Fin 4)) (h : ι → M) :
    ∑ i ∈ s.filter (fun i => c i ∈ U), h i =
      ∑ j ∈ U, ∑ i ∈ s.filter (fun i => c i = j), h i := by
  have heq : s.filter (fun i => c i ∈ U) =
      U.biUnion (fun j => s.filter (fun i => c i = j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hiS, hiU⟩
      exact ⟨c i, hiU, hiS, rfl⟩
    · rintro ⟨j, hjU, hiS, hij⟩
      exact ⟨hiS, by rw [hij]; exact hjU⟩
  have hdisj : Set.PairwiseDisjoint (↑U)
      (fun j => s.filter (fun i => c i = j)) := by
    intro x hx y hy hxy
    change Disjoint (s.filter (fun i => c i = x)) (s.filter (fun i => c i = y))
    rw [Finset.disjoint_left]
    intro i hix hiy
    rw [Finset.mem_filter] at hix hiy
    exact hxy (hix.2.symm.trans hiy.2)
  rw [heq, Finset.sum_biUnion hdisj]

lemma four_block_contra {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℤ) (q : ι → G)
    (hgood : (∑ i ∈ s, (f i, q i)) = 0 ∧
      ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (f i, q i)) = 0 → t = s)
    (c : ι → Fin 4)
    (hne4 : ∀ j, (s.filter (fun i => c i = j)).Nonempty)
    (hf4 : ∀ j, ∑ i ∈ s.filter (fun i => c i = j), f i = 0) : False := by
  have hqsum : ∑ i ∈ s, q i = 0 :=
    ((sum_pair_eq_zero_iff s f q).1 hgood.1).2
  let blk : Fin 4 → Finset ι := fun j => s.filter (fun i => c i = j)
  let g : Fin 4 → G := fun j => ∑ i ∈ blk j, q i
  have hsumg : ∑ j : Fin 4, g j = 0 := by
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := s) (t := (Finset.univ : Finset (Fin 4))) (g := c)
      (fun i hi => Finset.mem_univ (c i)) q
    calc ∑ j : Fin 4, g j
        = ∑ j ∈ (Finset.univ : Finset (Fin 4)), ∑ i ∈ s.filter (fun i => c i = j), q i := by
            simp [g, blk]
      _ = ∑ i ∈ s, q i := hfiber
      _ = 0 := hqsum
  obtain ⟨U, hUne, hUproper, hUsum⟩ := G_zero_subset_fin4 g hsumg
  have hex_notU : ∃ j : Fin 4, j ∉ U := by
    by_contra hcon
    push Not at hcon
    exact hUproper (Finset.eq_univ_of_forall hcon)
  obtain ⟨j0, hj0notU⟩ := hex_notU
  obtain ⟨x0, hx0blk⟩ := hne4 j0
  have hx0s : x0 ∈ s := (Finset.mem_filter.mp hx0blk).1
  have hx0c : c x0 = j0 := (Finset.mem_filter.mp hx0blk).2
  let t : Finset ι := s.filter (fun i => c i ∈ U)
  have ht_sub : t ⊆ s := Finset.filter_subset _ _
  have ht_ne : t.Nonempty := by
    obtain ⟨j, hjU⟩ := hUne
    obtain ⟨x, hxblk⟩ := hne4 j
    have hxblk' := Finset.mem_filter.mp hxblk
    refine ⟨x, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨hxblk'.1, by rw [hxblk'.2]; exact hjU⟩
  have ht_proper : t ≠ s := by
    intro ht
    have hx0t : x0 ∈ t := by rw [ht]; exact hx0s
    rw [Finset.mem_filter] at hx0t
    exact hj0notU (by rw [← hx0c]; exact hx0t.2)
  have htf : ∑ i ∈ t, f i = 0 := by
    dsimp [t]
    rw [sum_filter_color_mem s c U f]
    apply Finset.sum_eq_zero
    intro j hj
    exact hf4 j
  have htq : ∑ i ∈ t, q i = 0 := by
    dsimp [t]
    rw [sum_filter_color_mem s c U q]
    exact hUsum
  have htpair : (∑ i ∈ t, (f i, q i)) = 0 :=
    (sum_pair_eq_zero_iff t f q).2 ⟨htf, htq⟩
  exact ht_proper (hgood.2 t ht_sub ht_ne htpair)

lemma G_support_card_le_two (u : G) (hu : u ≠ 0) (S : Finset G)
    (hno : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ≠ u) : S.card ≤ 2 := by
  revert u S
  decide

lemma no_pair_sum_u_contra {α : Type} [DecidableEq α]
    (N : Finset α) (hNcard : N.card = 6) (r : α → G) (u : G) (hu : u ≠ 0)
    (hno : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → r i + r j ≠ u)
    (hsum : ∑ i ∈ N, r i = u) : False := by
  let S := N.image r
  have hSno : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ≠ u := by
    intro x hx y hy hxy
    obtain ⟨i, hiN, hri⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hjN, hrj⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := by
      intro h; apply hxy; rw [← hri, ← hrj, h]
    have h := hno i hiN j hjN hij
    rwa [hri, hrj] at h
  have hSle : S.card ≤ 2 := G_support_card_le_two u hu S hSno
  have hNne : N.Nonempty := by
    rw [← Finset.card_pos]; omega
  have hSpos : 0 < S.card := by
    obtain ⟨i, hi⟩ := hNne
    exact Finset.card_pos.mpr ⟨r i, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
  have hScases : S.card = 1 ∨ S.card = 2 := by omega
  rcases hScases with hS1 | hS2
  · obtain ⟨x, hSx⟩ := Finset.card_eq_one.mp hS1
    have hall : ∀ i ∈ N, r i = x := by
      intro i hi
      have hmem : r i ∈ S := Finset.mem_image.mpr ⟨i, hi, rfl⟩
      rw [hSx] at hmem
      exact Finset.mem_singleton.mp hmem
    have hsum0 : ∑ i ∈ N, r i = 0 := by
      calc ∑ i ∈ N, r i = ∑ i ∈ N, x := Finset.sum_congr rfl hall
        _ = N.card • x := Finset.sum_const x
        _ = 6 • x := by rw [hNcard]
        _ = 0 := by
            rw [G_nsmul_parity]
            norm_num
    rw [hsum0] at hsum
    exact hu hsum.symm
  · obtain ⟨x, y, hxy, hSxy⟩ := Finset.card_eq_two.mp hS2
    let A : Finset α := N.filter (fun i => r i = x)
    let B : Finset α := N.filter (fun i => r i = y)
    have hN_eq : N = A ∪ B := by
      ext i
      simp only [A, B, Finset.mem_filter, Finset.mem_union]
      constructor
      · intro hiN
        have hmem : r i ∈ S := Finset.mem_image.mpr ⟨i, hiN, rfl⟩
        rw [hSxy] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hx | hy
        · exact Or.inl ⟨hiN, hx⟩
        · exact Or.inr ⟨hiN, hy⟩
      · rintro (⟨hiN, _⟩ | ⟨hiN, _⟩) <;> exact hiN
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      have hx : r i = x := (Finset.mem_filter.mp hiA).2
      have hy : r i = y := (Finset.mem_filter.mp hiB).2
      exact hxy (hx.symm.trans hy)
    have hcardAB : A.card + B.card = 6 := by
      have hc := congrArg Finset.card hN_eq
      rw [hNcard, Finset.card_union_of_disjoint hdisjAB] at hc
      exact hc.symm
    have hsumAB : ∑ i ∈ N, r i = A.card • x + B.card • y := by
      rw [hN_eq, Finset.sum_union hdisjAB]
      have hA : ∑ i ∈ A, r i = A.card • x := by
        calc ∑ i ∈ A, r i = ∑ i ∈ A, x := by
              apply Finset.sum_congr rfl
              intro i hi
              exact (Finset.mem_filter.mp hi).2
          _ = A.card • x := Finset.sum_const x
      have hB : ∑ i ∈ B, r i = B.card • y := by
        calc ∑ i ∈ B, r i = ∑ i ∈ B, y := by
              apply Finset.sum_congr rfl
              intro i hi
              exact (Finset.mem_filter.mp hi).2
          _ = B.card • y := Finset.sum_const y
      rw [hA, hB]
    have hApar : A.card % 2 = B.card % 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one A.card with hA0 | hA1
    · have hB0 : B.card % 2 = 0 := by omega
      have hAx : A.card • x = 0 := by rw [G_nsmul_parity, hA0]; simp
      have hBy : B.card • y = 0 := by rw [G_nsmul_parity, hB0]; simp
      have hsum0 : ∑ i ∈ N, r i = 0 := by rw [hsumAB, hAx, hBy, add_zero]
      rw [hsum0] at hsum
      exact hu hsum.symm
    · have hB1 : B.card % 2 = 1 := by omega
      have hAx : A.card • x = x := by rw [G_nsmul_parity, hA1]; simp
      have hBy : B.card • y = y := by rw [G_nsmul_parity, hB1]; simp
      have hsumxy : ∑ i ∈ N, r i = x + y := by rw [hsumAB, hAx, hBy]
      rw [hsumxy] at hsum
      have hxS : x ∈ S := by rw [hSxy]; simp
      have hyS : y ∈ S := by rw [hSxy]; simp
      exact hSno x hxS y hyS hxy hsum

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

lemma zmod2_eq_one_add_of_add_eq_one (a b : ZMod 2) (h : a + b = 1) :
    a = 1 + b := by
  calc a = a + 0 := by rw [add_zero]
    _ = a + (b + b) := by rw [zmod2_add_self b]
    _ = (a + b) + b := by ac_rfl
    _ = 1 + b := by rw [h]
lemma zmod2_nsmul_eq_mul (n : ℕ) (a : ZMod 2) : n • a = (n : ZMod 2) * a :=
  nsmul_eq_mul n a

lemma S2_pair_bound {α : Type} [DecidableEq α]
    (N : Finset α) (hNcard : N.card = 6) (M : ℕ) (hM : 4 ≤ M)
    (sval : α → ℕ) (hsum_sM : ∑ i ∈ N, sval i = M - 3) :
    ∀ i ∈ N, ∀ j ∈ N, i ≠ j → sval i + sval j + 1 ≤ M - 2 := by
  intro i hiN j hjN hij
  have hpair_le : sval i + sval j ≤ ∑ x ∈ N, sval x := by
    have hsub : ({i, j} : Finset α) ⊆ N := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc sval i + sval j = ∑ x ∈ {i, j}, sval x := by
            rw [Finset.sum_pair hij]
      _ ≤ ∑ x ∈ N, sval x := Finset.sum_le_sum_of_subset hsub
  omega

lemma S2_reduce_supp_le_two {α β : Type} [DecidableEq α] [DecidableEq β]
    (N : Finset α) (hNcard : N.card = 6) (rn : α → G)
    (T : Finset β) (rt : β → G) (hTcard : 4 ≤ T.card)
    (sval : α → ℕ) (hsum_s : ∑ i ∈ N, sval i = T.card - 3)
    (hpair : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      rn i + rn j ∉ Asum T rt (sval i + sval j + 1)) :
    (T.image rt).card ≤ 2 := by
  let M := T.card
  have hM : 4 ≤ M := hTcard
  have hsum_sM : ∑ i ∈ N, sval i = M - 3 := hsum_s
  let supp := T.image rt
  have hsupp_le4 : supp.card ≤ 4 := image_card_le_four T rt
  have hpair_bound := S2_pair_bound N hNcard M hM sval hsum_sM
  change supp.card ≤ 2
  by_contra hnot
  have hsupp3 : 3 ≤ supp.card := by omega
  by_cases hM4 : M = 4
  · have hsum1 : ∑ i ∈ N, sval i = 1 := by omega
    let Z : Finset α := N.filter (fun i => sval i = 0)
    have hZsub : Z ⊆ N := Finset.filter_subset _ _
    have hZ_card : 5 ≤ Z.card := by
      have h1 : (N \ Z).card ≤ ∑ i ∈ N \ Z, sval i := by
        calc (N \ Z).card = ∑ i ∈ N \ Z, (1 : ℕ) := by simp
          _ ≤ ∑ i ∈ N \ Z, sval i := by
              apply Finset.sum_le_sum
              intro i hi
              have hiN := (Finset.mem_sdiff.mp hi).1
              have hnotZ := (Finset.mem_sdiff.mp hi).2
              have hne : sval i ≠ 0 := by
                intro h0
                apply hnotZ
                rw [Finset.mem_filter]
                exact ⟨hiN, h0⟩
              omega
      have h2 : ∑ i ∈ N \ Z, sval i ≤ ∑ i ∈ N, sval i :=
        Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
      have hcarddiff : (N \ Z).card = N.card - Z.card :=
        Finset.card_sdiff_of_subset hZsub
      omega
    obtain ⟨T0, hT0sub, hT0card⟩ :=
      Finset.exists_subset_card_eq (s := Z) (n := 2) (by omega)
    obtain ⟨i0, j0, hij0, hT0eq⟩ := Finset.card_eq_two.mp hT0card
    have hi0Z : i0 ∈ Z := hT0sub (by rw [hT0eq]; simp)
    have hj0Z : j0 ∈ Z := hT0sub (by rw [hT0eq]; simp)
    have hi0N : i0 ∈ N := (Finset.mem_filter.mp hi0Z).1
    have hj0N : j0 ∈ N := (Finset.mem_filter.mp hj0Z).1
    have hs_i0 : sval i0 = 0 := (Finset.mem_filter.mp hi0Z).2
    have hs_j0 : sval j0 = 0 := (Finset.mem_filter.mp hj0Z).2
    have hk1pair : sval i0 + sval j0 + 1 = 1 := by omega
    have hpos_exists : ∃ c ∈ N, sval c = 1 := by
      have hsum_ne : ∑ i ∈ N, sval i ≠ 0 := by omega
      obtain ⟨c, hcN, hcne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have hcle : sval c ≤ 1 := by
        have := Finset.single_le_sum (s := N) (f := sval)
          (fun i hi => Nat.zero_le (sval i)) hcN
        omega
      exact ⟨c, hcN, by omega⟩
    obtain ⟨c, hcN, hc1⟩ := hpos_exists
    have hc_notZ : c ∉ Z := by
      intro hcZ
      have hc0 := (Finset.mem_filter.mp hcZ).2
      omega
    obtain ⟨d, hdZ⟩ : Z.Nonempty := by
      rw [← Finset.card_pos]; omega
    have hdN : d ∈ N := (Finset.mem_filter.mp hdZ).1
    have hd0 : sval d = 0 := (Finset.mem_filter.mp hdZ).2
    have hcd : c ≠ d := by
      intro hcd; apply hc_notZ; rwa [hcd]
    have hk2pair : sval c + sval d + 1 = 2 := by omega
    have hsupp_cases : supp.card = 3 ∨ supp.card = 4 := by omega
    rcases hsupp_cases with hsupp3c | hsupp4c
    · have hrep : ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ rt i = rt j := by
        apply exists_repeat_of_card_lt_image
        have hcard_lt : (T.image rt).card < T.card := by
          have h1 : (T.image rt).card = 3 := by simpa [supp] using hsupp3c
          have h2 : T.card = 4 := by simpa [M] using hM4
          omega
        exact hcard_lt
      have hsupp3' : 3 ≤ (T.image rt).card := by
        have h1 : (T.image rt).card = 3 := by simpa [supp] using hsupp3c
        omega
      have hA2 : Asum T rt 2 = Finset.univ :=
        Asum_two_eq_univ_of_repeat T rt hsupp3' hrep
      have hnot := hpair c hcN d hdN hcd
      rw [hk2pair, hA2] at hnot
      exact hnot (Finset.mem_univ _)
    · have hA1 : Asum T rt 1 = Finset.univ := by
        rw [Asum_one]
        apply Finset.eq_univ_of_card
        have hcardG : Fintype.card G = 4 := by decide
        calc (T.image rt).card = supp.card := rfl
          _ = 4 := hsupp4c
          _ = Fintype.card G := hcardG.symm
      have hnot := hpair i0 hi0N j0 hj0N hij0
      rw [hk1pair, hA1] at hnot
      exact hnot (Finset.mem_univ _)
  · have hM5 : 5 ≤ M := by omega
    have hsum_ne : ∑ i ∈ N, sval i ≠ 0 := by omega
    obtain ⟨i, hiN, hsi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hNer_pos : 0 < (N.erase i).card := by
      rw [Finset.card_erase_of_mem hiN, hNcard]; omega
    obtain ⟨j, hjEr⟩ := Finset.card_pos.mp hNer_pos
    have hjN : j ∈ N := Finset.mem_of_mem_erase hjEr
    have hji : j ≠ i := (Finset.mem_erase.mp hjEr).1
    have hij : i ≠ j := hji.symm
    have hsi_pos : 0 < sval i := Nat.pos_of_ne_zero hsi_ne
    have hk2 : 2 ≤ sval i + sval j + 1 := by omega
    have hkM : sval i + sval j + 1 ≤ M - 2 := hpair_bound i hiN j hjN hij
    have hA := Asum_eq_univ_of_card_ge_five T rt (sval i + sval j + 1)
      (by simpa [M] using hM5) (by simpa [supp] using hsupp3) hk2 hkM
    have hnot := hpair i hiN j hjN hij
    rw [hA] at hnot
    exact hnot (Finset.mem_univ _)

lemma S2_singleton_contra {α β : Type} [DecidableEq α] [DecidableEq β]
    (N : Finset α) (hNcard : N.card = 6) (rn : α → G)
    (T : Finset β) (rt : β → G) (hTcard : 4 ≤ T.card)
    (sval : α → ℕ) (hsum_s : ∑ i ∈ N, sval i = T.card - 3)
    (hqsum : (∑ i ∈ N, rn i) + (∑ j ∈ T, rt j) = 0)
    (hpair : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      rn i + rn j ∉ Asum T rt (sval i + sval j + 1))
    (hsupp1 : (T.image rt).card = 1) : False := by
  let M := T.card
  have hM : 4 ≤ M := hTcard
  have hsum_sM : ∑ i ∈ N, sval i = M - 3 := hsum_s
  have hpair_bound := S2_pair_bound N hNcard M hM sval hsum_sM
  let supp := T.image rt
  obtain ⟨u, hsuppu⟩ := Finset.card_eq_one.mp hsupp1
  have hsup_rt : ∀ j ∈ T, rt j = u := by
    intro j hj
    have hmem : rt j ∈ supp := Finset.mem_image.mpr ⟨j, hj, rfl⟩
    have hmem' : rt j ∈ T.image rt := Finset.mem_image.mpr ⟨j, hj, rfl⟩
    rw [hsuppu] at hmem'
    exact Finset.mem_singleton.mp hmem'
  by_cases hu0 : u = 0
  · have hno0 : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → rn i + rn j ≠ 0 := by
      intro i hiN j hjN hij
      have hk1 : 1 ≤ sval i + sval j + 1 := by omega
      have hkM1 : sval i + sval j + 1 ≤ T.card := by
        have := hpair_bound i hiN j hjN hij
        omega
      have hAs : Asum T rt (sval i + sval j + 1) = {0} := by
        have h := Asum_support_singleton T rt u (sval i + sval j + 1) hsup_rt hkM1
        rw [h]
        simp [hu0]
      have hnot := hpair i hiN j hjN hij
      rw [hAs] at hnot
      simpa using hnot
    have hinj : Set.InjOn rn (N : Set α) := by
      intro i hi j hj hij
      by_contra hne
      exact hno0 i hi j hj hne (by rw [hij, G_add_self])
    have hcardimg : (N.image rn).card = N.card := Finset.card_image_of_injOn hinj
    have hle4 : (N.image rn).card ≤ 4 := image_card_le_four N rn
    omega
  · have hu_ne : u ≠ 0 := hu0
    let p : α → ℕ := fun i => sval i % 2
    let shift : α → G := fun i => if p i = 1 then u else 0
    let r' : α → G := fun i => rn i + shift i
    have hp01 : ∀ i ∈ N, p i = 0 ∨ p i = 1 := by
      intro i hi
      exact Nat.mod_two_eq_zero_or_one (sval i)
    have hk_odd_of_eq : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → p i = p j →
        rn i + rn j ≠ u := by
      intro i hiN j hjN hij hpij
      have hk1 : 1 ≤ sval i + sval j + 1 := by omega
      have hkM : sval i + sval j + 1 ≤ T.card := by
        have := hpair_bound i hiN j hjN hij
        omega
      have hkpar : (sval i + sval j + 1) % 2 = 1 := by
        dsimp [p] at hpij
        omega
      have hnot := hpair i hiN j hjN hij
      rw [Asum_support_singleton T rt u (sval i + sval j + 1) hsup_rt hkM] at hnot
      simpa [hkpar] using hnot
    have hk_even_of_ne : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → p i ≠ p j →
        rn i + rn j ≠ 0 := by
      intro i hiN j hjN hij hpij
      have hk1 : 1 ≤ sval i + sval j + 1 := by omega
      have hkM : sval i + sval j + 1 ≤ T.card := by
        have := hpair_bound i hiN j hjN hij
        omega
      have hkpar : (sval i + sval j + 1) % 2 = 0 := by
        dsimp [p] at hpij
        rcases hp01 i hiN with hi0 | hi1 <;> rcases hp01 j hjN with hj0 | hj1
        · exact absurd (hi0.trans hj0.symm) hpij
        · omega
        · omega
        · exact absurd (hi1.trans hj1.symm) hpij
      have hnot := hpair i hiN j hjN hij
      rw [Asum_support_singleton T rt u (sval i + sval j + 1) hsup_rt hkM] at hnot
      simpa [hkpar] using hnot
    have hno_r' : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → r' i + r' j ≠ u := by
      intro i hiN j hjN hij
      by_cases hpij : p i = p j
      · have hshift_eq : shift i = shift j := by dsimp [shift]; rw [hpij]
        have hr'eq : r' i + r' j = rn i + rn j := by
          dsimp [r']
          rw [hshift_eq]
          calc (rn i + shift j) + (rn j + shift j)
              = (rn i + rn j) + (shift j + shift j) := by ac_rfl
            _ = rn i + rn j := by rw [G_add_self, add_zero]
        intro hsumu
        apply hk_odd_of_eq i hiN j hjN hij hpij
        rw [← hr'eq]; exact hsumu
      · have hshiftsum : shift i + shift j = u := by
          rcases hp01 i hiN with hi0 | hi1 <;> rcases hp01 j hjN with hj0 | hj1
          · exact absurd (by rw [hi0,hj0]) hpij
          · dsimp [shift]; simp [hi0, hj1]
          · dsimp [shift]; simp [hi1, hj0, add_comm]
          · exact absurd (by rw [hi1,hj1]) hpij
        have hr'eq : r' i + r' j = (rn i + rn j) + u := by
          dsimp [r']
          calc (rn i + shift i) + (rn j + shift j)
              = (rn i + rn j) + (shift i + shift j) := by ac_rfl
            _ = (rn i + rn j) + u := by rw [hshiftsum]
        intro hsumu
        have hrn0 : rn i + rn j = 0 := by
          have h1 : (rn i + rn j) + u = u := by rw [← hr'eq]; exact hsumu
          have h2 := G_eq_add_of_add_eq' (rn i + rn j) u u h1
          rwa [G_add_self] at h2
        exact hk_even_of_ne i hiN j hjN hij hpij hrn0
    have hsum_rn : ∑ i ∈ N, rn i = ∑ j ∈ T, rt j :=
      (G_add_eq_zero_iff _ _).1 hqsum
    have hsum_rt : ∑ j ∈ T, rt j = M • u := by
      calc ∑ j ∈ T, rt j = ∑ j ∈ T, u := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hsup_rt j hj
        _ = T.card • u := Finset.sum_const u
        _ = M • u := rfl
    have hshift_eq : ∀ i ∈ N, shift i = p i • u := by
      intro i hiN
      rcases hp01 i hiN with h0 | h1
      · dsimp [shift]; simp [h0]
      · dsimp [shift]; simp [h1]
    have hsum_shift : ∑ i ∈ N, shift i = (∑ i ∈ N, p i) • u := by
      calc ∑ i ∈ N, shift i = ∑ i ∈ N, p i • u := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hshift_eq i hi
        _ = (∑ i ∈ N, p i) • u := by
            rw [Finset.sum_smul]
    have hpar_sum_p : (∑ i ∈ N, p i) % 2 = (M - 3) % 2 := by
      have hmod := Nat.ModEq.sum (s := N) (f := fun i => sval i) (g := p) (n := 2)
        (fun i hi => by
          dsimp [p]
          rw [Nat.ModEq]
          simp [Nat.mod_mod])
      have hmod' : (∑ i ∈ N, sval i) % 2 = (∑ i ∈ N, p i) % 2 := hmod
      have hsum_eq : (∑ i ∈ N, sval i) % 2 = (M - 3) % 2 := by rw [hsum_sM]
      omega
    have hsum_r' : ∑ i ∈ N, r' i = u := by
      have h1 : ∑ i ∈ N, r' i = (∑ i ∈ N, rn i) + ∑ i ∈ N, shift i := by
        dsimp [r']
        rw [Finset.sum_add_distrib]
      rw [h1, hsum_rn, hsum_rt, hsum_shift]
      rw [G_nsmul_parity M u, G_nsmul_parity (∑ i ∈ N, p i) u]
      have hMpar := Nat.mod_two_eq_zero_or_one M
      rcases hMpar with hM0 | hM1
      · have hM3 : (M - 3) % 2 = 1 := by omega
        rw [hM0, hpar_sum_p, hM3]
        simp
      · have hM3 : (M - 3) % 2 = 0 := by omega
        rw [hM1, hpar_sum_p, hM3]
        simp
    exact no_pair_sum_u_contra N hNcard r' u hu_ne hno_r' hsum_r'

lemma S2_two_contra {α β : Type} [DecidableEq α] [DecidableEq β]
    (N : Finset α) (hNcard : N.card = 6) (rn : α → G)
    (T : Finset β) (rt : β → G) (hTcard : 4 ≤ T.card)
    (sval : α → ℕ) (hsum_s : ∑ i ∈ N, sval i = T.card - 3)
    (hqsum : (∑ i ∈ N, rn i) + (∑ j ∈ T, rt j) = 0)
    (hpair : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      rn i + rn j ∉ Asum T rt (sval i + sval j + 1))
    (hsupp2 : (T.image rt).card = 2) : False := by
  let M := T.card
  have hM : 4 ≤ M := hTcard
  have hsum_sM : ∑ i ∈ N, sval i = M - 3 := hsum_s
  have hpair_bound := S2_pair_bound N hNcard M hM sval hsum_sM
  let supp := T.image rt
  obtain ⟨u, v, hne, hsuppuv⟩ := Finset.card_eq_two.mp hsupp2
  have hu_mem : u ∈ T.image rt := by rw [hsuppuv]; simp
  have hv_mem : v ∈ T.image rt := by rw [hsuppuv]; simp
  have huv : ∀ j ∈ T, rt j = u ∨ rt j = v := by
    intro j hj
    have hmem : rt j ∈ T.image rt := Finset.mem_image.mpr ⟨j, hj, rfl⟩
    rw [hsuppuv] at hmem
    simpa using hmem
  let δ : G := u + v
  have hδne : δ ≠ 0 := by
    dsimp [δ]
    exact G_add_ne_zero u v hne
  let ℓ : G →+ ZMod 2 := linHom δ
  have hℓdelta : ℓ δ = 0 := by
    dsimp [ℓ]
    exact linHom_delta δ hδne
  have hℓv : ℓ v = ℓ u := by
    have hv_eq : v = u + δ := by
      dsimp [δ]
      calc v = (u + u) + v := by rw [G_add_self u, zero_add]
        _ = u + (u + v) := by ac_rfl
    calc ℓ v = ℓ (u + δ) := by rw [hv_eq]
      _ = ℓ u + ℓ δ := ℓ.map_add u δ
      _ = ℓ u := by rw [hℓdelta, add_zero]
  have hℓ_sum_rt : ℓ (∑ j ∈ T, rt j) = (M : ZMod 2) * ℓ u := by
    calc ℓ (∑ j ∈ T, rt j) = ∑ j ∈ T, ℓ (rt j) := map_sum ℓ rt T
      _ = ∑ j ∈ T, ℓ u := by
          apply Finset.sum_congr rfl
          intro j hj
          rcases huv j hj with h | h
          · rw [h]
          · rw [h, hℓv]
      _ = T.card • ℓ u := Finset.sum_const (ℓ u)
      _ = M • ℓ u := rfl
      _ = (M : ZMod 2) * ℓ u := zmod2_nsmul_eq_mul M (ℓ u)
  obtain ⟨reps, gid, hreps_sub, hreps_card, hGid_mem, hGid_fix, hGid_fiber⟩ :=
    exists_pairing 3 N (by omega)
  have hreps_card3 : reps.card = 3 := by simpa using hreps_card
  let xr : α → G := fun r => ∑ i ∈ N.filter (fun i => gid i = r), rn i
  let kr : α → ℕ := fun r => (∑ i ∈ N.filter (fun i => gid i = r), sval i) + 1
  have hpairlin : ∀ r ∈ reps, ℓ (xr r) =
      1 + (if kr r % 2 = 0 then (0 : ZMod 2) else ℓ u) := by
    intro r hr
    have hfiber_card : (N.filter (fun i => gid i = r)).card = 2 :=
      hGid_fiber r hr
    obtain ⟨i, j, hij, hfib_eq⟩ := Finset.card_eq_two.mp hfiber_card
    have hi_fib : i ∈ N.filter (fun i => gid i = r) := by
      rw [hfib_eq]; simp
    have hj_fib : j ∈ N.filter (fun i => gid i = r) := by
      rw [hfib_eq]; simp
    have hiN' : i ∈ N := (Finset.mem_filter.mp hi_fib).1
    have hjN' : j ∈ N := (Finset.mem_filter.mp hj_fib).1
    have hxr_eq : xr r = rn i + rn j := by
      dsimp [xr]
      rw [hfib_eq, Finset.sum_pair hij]
    have hkr_eq : kr r = sval i + sval j + 1 := by
      dsimp [kr]
      rw [hfib_eq, Finset.sum_pair hij]
    have hk1 : 1 ≤ kr r := by rw [hkr_eq]; omega
    have hkM1 : kr r ≤ T.card - 1 := by
      have hb := hpair_bound i hiN' j hjN' hij
      rw [hkr_eq]
      omega
    have hAs := Asum_support_two T rt hne huv hu_mem hv_mem hk1 hkM1
    have hnot := hpair i hiN' j hjN' hij
    rw [← hxr_eq, ← hkr_eq] at hnot
    rw [hAs] at hnot
    have hxC : xr r ≠ (if kr r % 2 = 0 then (0 : G) else u) := by
      intro h
      apply hnot
      rw [h]
      simp
    have hxCd : xr r ≠ (if kr r % 2 = 0 then (0 : G) else u) + δ := by
      intro h
      apply hnot
      rw [h]
      simp [δ]
    rcases Nat.mod_two_eq_zero_or_one (kr r) with hk0 | hk1mod
    · have hC0 : (if kr r % 2 = 0 then (0 : G) else u) = 0 := by simp [hk0]
      have hCδ : (if kr r % 2 = 0 then (0 : G) else u) + δ = δ := by
        rw [hC0, zero_add]
      have hℓx_ne : ℓ (xr r) ≠ 0 := by
        intro h0
        have hker := (linHom_eq_zero_iff δ (xr r) hδne).1 h0
        rcases hker with hzero | hdelta
        · exact hxC (hzero.trans hC0.symm)
        · exact hxCd (hdelta.trans hCδ.symm)
      have hℓx1 : ℓ (xr r) = 1 := linHom_val_add_one δ (xr r) hℓx_ne
      rw [hℓx1]
      simp [hk0]
    · have hC1 : (if kr r % 2 = 0 then (0 : G) else u) = u := by simp [hk1mod]
      have hCδ : (if kr r % 2 = 0 then (0 : G) else u) + δ = v := by
        rw [hC1]
        dsimp [δ]
        calc u + (u + v) = (u + u) + v := by rw [add_assoc]
          _ = v := by rw [G_add_self, zero_add]
      have hxru_ne0 : xr r + u ≠ 0 := by
        intro h0
        have hxu := (G_add_eq_zero_iff (xr r) u).1 h0
        exact hxC (hxu.trans hC1.symm)
      have hxru_ned : xr r + u ≠ δ := by
        intro hd
        have hxu := G_eq_add_of_add_eq' (xr r) u δ hd
        have hxu' : xr r = v := by
          dsimp [δ] at hxu
          calc xr r = (u + v) + u := hxu
            _ = (u + u) + v := by ac_rfl
            _ = v := by rw [G_add_self, zero_add]
        exact hxCd (hxu'.trans hCδ.symm)
      have hℓxru_ne0 : ℓ (xr r + u) ≠ 0 := by
        intro h0
        have hker := (linHom_eq_zero_iff δ (xr r + u) hδne).1 h0
        rcases hker with hzero | hdelta
        · exact hxru_ne0 hzero
        · exact hxru_ned hdelta
      have hℓxru1 : ℓ (xr r + u) = 1 :=
        linHom_val_add_one δ (xr r + u) hℓxru_ne0
      have hsum1 : ℓ (xr r) + ℓ u = 1 := by
        rw [← ℓ.map_add, hℓxru1]
      have hℓxu : ℓ (xr r) = 1 + ℓ u :=
        zmod2_eq_one_add_of_add_eq_one (ℓ (xr r)) (ℓ u) hsum1
      rw [hℓxu]
      simp [hk1mod]
  have hsum_rn : ∑ i ∈ N, rn i = ∑ j ∈ T, rt j :=
    (G_add_eq_zero_iff _ _).1 hqsum
  have hsum_left : ∑ r ∈ reps, ℓ (xr r) = ℓ (∑ j ∈ T, rt j) := by
    calc ∑ r ∈ reps, ℓ (xr r)
        = ∑ r ∈ reps, ℓ (∑ i ∈ N.filter (fun i => gid i = r), rn i) := rfl
      _ = ℓ (∑ r ∈ reps, ∑ i ∈ N.filter (fun i => gid i = r), rn i) := by
            rw [map_sum]
      _ = ℓ (∑ i ∈ N, rn i) := by
            rw [Finset.sum_fiberwise_of_maps_to hGid_mem rn]
      _ = ℓ (∑ j ∈ T, rt j) := by rw [hsum_rn]
  have hsum_kr : ∑ r ∈ reps, kr r = M := by
    calc ∑ r ∈ reps, kr r
        = ∑ r ∈ reps, ((∑ i ∈ N.filter (fun i => gid i = r), sval i) + 1) := rfl
      _ = (∑ r ∈ reps, ∑ i ∈ N.filter (fun i => gid i = r), sval i) +
          ∑ r ∈ reps, (1 : ℕ) := Finset.sum_add_distrib
      _ = (∑ i ∈ N, sval i) + reps.card := by
            rw [Finset.sum_fiberwise_of_maps_to hGid_mem sval]
            simp
      _ = (M - 3) + 3 := by rw [hsum_sM, hreps_card3]
      _ = M := by omega
  have hcond_each : ∀ r : α,
      (if kr r % 2 = 0 then (0 : ZMod 2) else ℓ u) = (kr r : ZMod 2) * ℓ u := by
    intro r
    rcases Nat.mod_two_eq_zero_or_one (kr r) with h0 | h1
    · have hcast : (kr r : ZMod 2) = 0 := by
        rw [← ZMod.natCast_mod (kr r) 2]
        simp [h0]
      simp [h0, hcast]
    · have hcast : (kr r : ZMod 2) = 1 := by
        rw [← ZMod.natCast_mod (kr r) 2]
        simp [h1]
      simp [h1, hcast]
  have hsum_cond : ∑ r ∈ reps,
      (if kr r % 2 = 0 then (0 : ZMod 2) else ℓ u) = (M : ZMod 2) * ℓ u := by
    calc ∑ r ∈ reps, (if kr r % 2 = 0 then (0 : ZMod 2) else ℓ u)
        = ∑ r ∈ reps, ((kr r : ZMod 2) * ℓ u) := by
            apply Finset.sum_congr rfl
            intro r hr
            exact hcond_each r
      _ = (∑ r ∈ reps, (kr r : ZMod 2)) * ℓ u := by
            rw [Finset.sum_mul]
      _ = (((∑ r ∈ reps, kr r : ℕ)) : ZMod 2) * ℓ u := by
            rw [Nat.cast_sum]
      _ = (M : ZMod 2) * ℓ u := by rw [hsum_kr]
  have hsum_ones : ∑ r ∈ reps, (1 : ZMod 2) = 1 := by
    rw [Finset.sum_const, hreps_card3]
    have h3 : (3 : ZMod 2) = 1 := by decide
    rw [zmod2_nsmul_eq_mul]
    change (3 : ZMod 2) * (1 : ZMod 2) = 1
    rw [h3]
    simp
  have hsum_right : ∑ r ∈ reps,
      (1 + (if kr r % 2 = 0 then (0 : ZMod 2) else ℓ u)) =
      1 + (M : ZMod 2) * ℓ u := by
    rw [Finset.sum_add_distrib, hsum_cond, hsum_ones]
  have hEq : ℓ (∑ j ∈ T, rt j) = 1 + (M : ZMod 2) * ℓ u := by
    calc ℓ (∑ j ∈ T, rt j) = ∑ r ∈ reps, ℓ (xr r) := hsum_left.symm
      _ = ∑ r ∈ reps, (1 + (if kr r % 2 = 0 then (0 : ZMod 2) else ℓ u)) := by
            apply Finset.sum_congr rfl
            intro r hr
            exact hpairlin r hr
      _ = 1 + (M : ZMod 2) * ℓ u := hsum_right
  have hcontra : (M : ZMod 2) * ℓ u = 1 + (M : ZMod 2) * ℓ u :=
    hℓ_sum_rt.symm.trans hEq
  have h01 : (0 : ZMod 2) = 1 := by
    have h := congrArg (fun z => z + (M : ZMod 2) * ℓ u) hcontra
    calc (0 : ZMod 2) = (M : ZMod 2) * ℓ u + (M : ZMod 2) * ℓ u :=
          (zmod2_add_self ((M : ZMod 2) * ℓ u)).symm
      _ = (1 + (M : ZMod 2) * ℓ u) + (M : ZMod 2) * ℓ u := h
      _ = 1 := by rw [add_assoc, zmod2_add_self, add_zero]
  have hne01 : (0 : ZMod 2) ≠ 1 := by decide
  exact hne01 h01

lemma S2_impossible {α β : Type} [DecidableEq α] [DecidableEq β]
    (N : Finset α) (hNcard : N.card = 6) (rn : α → G)
    (T : Finset β) (rt : β → G) (hTcard : 4 ≤ T.card)
    (sval : α → ℕ) (hsum_s : ∑ i ∈ N, sval i = T.card - 3)
    (hqsum : (∑ i ∈ N, rn i) + (∑ j ∈ T, rt j) = 0)
    (hpair : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      rn i + rn j ∉ Asum T rt (sval i + sval j + 1)) : False := by
  have hle2 := S2_reduce_supp_le_two N hNcard rn T rt hTcard sval hsum_s hpair
  have hTne : T.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨j0, hj0⟩ := hTne
  have hpos : 0 < (T.image rt).card :=
    Finset.card_pos.mpr ⟨rt j0, Finset.mem_image.mpr ⟨j0, hj0, rfl⟩⟩
  have hcases : (T.image rt).card = 1 ∨ (T.image rt).card = 2 := by omega
  rcases hcases with h1 | h2
  · exact S2_singleton_contra N hNcard rn T rt hTcard sval hsum_s hqsum hpair h1
  · exact S2_two_contra N hNcard rn T rt hTcard sval hsum_s hqsum hpair h2


lemma G_three_set_eq_erase_zero (D : Finset G)
    (hcard : D.card = 3) (h0 : (0 : G) ∉ D) :
    D = Finset.univ.erase 0 := by
  revert D
  decide

lemma S1_supp_ge_three_contra {α β : Type} [DecidableEq α] [DecidableEq β]
    (N : Finset α) (hNcard : N.card = 5) (rn : α → G)
    (T : Finset β) (rt : β → G) (hTcard : 3 ≤ T.card) (z : G)
    (tval : α → ℕ) (hsum_t : ∑ i ∈ N, tval i = T.card - 2)
    (hsingle : ∀ i ∈ N, z + rn i ∉ Asum T rt (tval i))
    (hpair : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      rn i + rn j ∉ Asum T rt (tval i + tval j + 1))
    (hsupp3 : 3 ≤ (T.image rt).card) : False := by
  let M := T.card
  have hM : 3 ≤ M := hTcard
  have hsum_tM : ∑ i ∈ N, tval i = M - 2 := hsum_t
  have hsupp_le4 : (T.image rt).card ≤ 4 := image_card_le_four T rt
  have ht_le : ∀ i ∈ N, tval i ≤ M - 2 := by
    intro i hi
    have := Finset.single_le_sum (s := N) (f := tval)
      (fun j hj => Nat.zero_le (tval j)) hi
    omega
  have hM_cases : M = 3 ∨ M = 4 ∨ 5 ≤ M := by omega
  rcases hM_cases with hM3 | hM4 | hM5
  · -- M = 3
    have hTcard3 : T.card = 3 := by simpa [M] using hM3
    have hsum1 : ∑ i ∈ N, tval i = 1 := by omega
    have himg_le : (T.image rt).card ≤ T.card := Finset.card_image_le
    have hcard_img3 : (T.image rt).card = T.card := by omega
    have hsupp_eq3 : (T.image rt).card = 3 := by omega
    have hinj3 : Set.InjOn rt (T : Set β) := Finset.card_image_iff.mp hcard_img3
    have hA1 : Asum T rt 1 = T.image rt := Asum_one T rt
    have hA2 : Asum T rt 2 = Finset.univ.erase 0 :=
      Asum_two_eq_erase_zero_of_inj T rt (by omega) hinj3
    have ht_le1' : ∀ i ∈ N, tval i ≤ 1 := by
      intro i hi
      have hle := ht_le i hi
      have hM2 : M - 2 = 1 := by omega
      omega
    have hex_h : ∃ h ∈ N, tval h = 1 := by
      have hsum_ne : ∑ i ∈ N, tval i ≠ 0 := by omega
      obtain ⟨h, hhN, hhne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have hle := ht_le1' h hhN
      exact ⟨h, hhN, by omega⟩
    obtain ⟨h, hhN, hh1⟩ := hex_h
    have hzero_others : ∀ i ∈ N, i ≠ h → tval i = 0 := by
      intro i hiN hih
      have hsum_er : ∑ x ∈ N.erase h, tval x = 0 := by
        have h1 := Finset.add_sum_erase N tval hhN
        rw [hsum1, hh1] at h1
        omega
      have hiEr : i ∈ N.erase h := Finset.mem_erase.mpr ⟨hih, hiN⟩
      have hle := Finset.single_le_sum (s := N.erase h) (f := tval)
        (fun x hx => Nat.zero_le (tval x)) hiEr
      omega
    -- get two distinct zeros i,j != h
    have hEr_card : (N.erase h).card = 4 := by
      rw [Finset.card_erase_of_mem hhN, hNcard]
    have hEr_two : 2 ≤ (N.erase h).card := by omega
    obtain ⟨S2, hS2sub, hS2card⟩ :=
      Finset.exists_subset_card_eq (s := N.erase h) (n := 2) hEr_two
    obtain ⟨i0, j0, hij0, hS2eq⟩ := Finset.card_eq_two.mp hS2card
    have hi0Er : i0 ∈ N.erase h := hS2sub (by rw [hS2eq]; simp)
    have hj0Er : j0 ∈ N.erase h := hS2sub (by rw [hS2eq]; simp)
    have hi0N : i0 ∈ N := Finset.mem_of_mem_erase hi0Er
    have hj0N : j0 ∈ N := Finset.mem_of_mem_erase hj0Er
    have hi0h : i0 ≠ h := (Finset.mem_erase.mp hi0Er).1
    have hj0h : j0 ≠ h := (Finset.mem_erase.mp hj0Er).1
    have hi0t : tval i0 = 0 := hzero_others i0 hi0N hi0h
    have hj0t : tval j0 = 0 := hzero_others j0 hj0N hj0h
    have hrel_eq : ∀ i ∈ N, i ≠ h → rn i = rn h := by
      intro i hiN hih
      have hti := hzero_others i hiN hih
      have hk2 : tval h + tval i + 1 = 2 := by omega
      have hnot := hpair h hhN i hiN hih.symm
      rw [hk2, hA2] at hnot
      have hsum0 : rn h + rn i = 0 := by
        by_contra hne
        apply hnot
        rw [Finset.mem_erase]
        exact ⟨hne, Finset.mem_univ _⟩
      exact ((G_add_eq_zero_iff (rn h) (rn i)).1 hsum0).symm
    have h0notD : (0 : G) ∉ T.image rt := by
      intro h0D
      have hsum0 : rn i0 + rn j0 = 0 := by
        rw [hrel_eq i0 hi0N hi0h, hrel_eq j0 hj0N hj0h, G_add_self]
      have hij : i0 ≠ j0 := hij0
      have hk1 : tval i0 + tval j0 + 1 = 1 := by omega
      have hnot := hpair i0 hi0N j0 hj0N hij
      rw [hk1, hA1, hsum0] at hnot
      exact hnot h0D
    have hD_card : (T.image rt).card = 3 := hsupp_eq3
    have hD_eq : T.image rt = Finset.univ.erase 0 := by
      apply G_three_set_eq_erase_zero
      · exact hD_card
      · exact h0notD
    have hsingle_h := hsingle h hhN
    rw [hh1, hA1, hD_eq] at hsingle_h
    have hzh0 : z + rn h = 0 := by
      by_contra hne
      apply hsingle_h
      rw [Finset.mem_erase]
      exact ⟨hne, Finset.mem_univ _⟩
    have hsingle_i0 := hsingle i0 hi0N
    rw [hi0t, Asum_zero] at hsingle_i0
    have hzi0 : z + rn i0 = 0 := by
      rw [hrel_eq i0 hi0N hi0h, hzh0]
    exact hsingle_i0 (by simp [hzi0])
  · have hTcard4 : T.card = 4 := by simpa [M] using hM4
    have hsum2 : ∑ i ∈ N, tval i = 2 := by omega
    have hsupp_cases : (T.image rt).card = 3 ∨ (T.image rt).card = 4 := by omega
    rcases hsupp_cases with hsc3 | hsc4
    · have hrep : ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ rt i = rt j := by
        apply exists_repeat_of_card_lt_image
        omega
      have hA2 : Asum T rt 2 = Finset.univ := by
        apply Asum_two_eq_univ_of_repeat T rt
        · omega
        · exact hrep
      have ht_le2 : ∀ i ∈ N, tval i ≤ 2 := by
        intro i hi; have := ht_le i hi; omega
      have hno2 : ∀ i ∈ N, tval i ≠ 2 := by
        intro i hi h2
        have hnot := hsingle i hi
        rw [h2, hA2] at hnot
        exact hnot (Finset.mem_univ _)
      have ht_le1 : ∀ i ∈ N, tval i ≤ 1 := by
        intro i hi
        have h1 := ht_le2 i hi
        have h2 := hno2 i hi
        omega
      have hex1 : ∃ i ∈ N, tval i = 1 := by
        have hsum_ne : ∑ i ∈ N, tval i ≠ 0 := by omega
        obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        have hle := ht_le1 i hi
        exact ⟨i, hi, by omega⟩
      obtain ⟨i, hiN, hi1⟩ := hex1
      have hex0 : ∃ j ∈ N, j ≠ i ∧ tval j = 0 := by
        have hNer_card : (N.erase i).card = 4 := by
          rw [Finset.card_erase_of_mem hiN, hNcard]
        have hsum_er : ∑ j ∈ N.erase i, tval j = 1 := by
          have h1 := Finset.add_sum_erase N tval hiN
          rw [hsum2, hi1] at h1
          omega
        have hexEr : ∃ j ∈ N.erase i, tval j = 0 := by
          by_contra hcon
          push Not at hcon
          have hge : ∀ j ∈ N.erase i, 1 ≤ tval j := by
            intro j hj
            have := hcon j hj
            omega
          have hcard_le : (N.erase i).card ≤ ∑ j ∈ N.erase i, tval j := by
            calc (N.erase i).card = ∑ j ∈ N.erase i, (1 : ℕ) := by simp
              _ ≤ ∑ j ∈ N.erase i, tval j := Finset.sum_le_sum hge
          omega
        obtain ⟨j, hjEr, hj0⟩ := hexEr
        have hjN : j ∈ N := Finset.mem_of_mem_erase hjEr
        have hji : j ≠ i := (Finset.mem_erase.mp hjEr).1
        exact ⟨j, hjN, hji, hj0⟩
      obtain ⟨j, hjN, hji, hj0⟩ := hex0
      have hij : i ≠ j := hji.symm
      have hk : tval i + tval j + 1 = 2 := by omega
      have hnot := hpair i hiN j hjN hij
      rw [hk, hA2] at hnot
      exact hnot (Finset.mem_univ _)
    · have hcard_img : (T.image rt).card = T.card := by omega
      have hinj : Set.InjOn rt (T : Set β) := Finset.card_image_iff.mp hcard_img
      have hA1 : Asum T rt 1 = Finset.univ := by
        rw [Asum_one]
        apply Finset.eq_univ_of_card
        have hcardG : Fintype.card G = 4 := by decide
        omega
      have hA3 : Asum T rt 3 = Finset.univ := by
        have hcomp := Asum_compl (P := T) (r := rt) (k := 1) (by omega)
        have h31 : T.card - 1 = 3 := by omega
        rw [h31, hA1, G_image_univ_add] at hcomp
        exact hcomp
      have ht_le2 : ∀ i ∈ N, tval i ≤ 2 := by
        intro i hi; have := ht_le i hi; omega
      have hno1 : ∀ i ∈ N, tval i ≠ 1 := by
        intro i hi h1
        have hnot := hsingle i hi
        rw [h1, hA1] at hnot
        exact hnot (Finset.mem_univ _)
      have hex2 : ∃ i ∈ N, tval i = 2 := by
        have hsum_ne : ∑ i ∈ N, tval i ≠ 0 := by omega
        obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        have hle := ht_le2 i hi
        have h1 := hno1 i hi
        exact ⟨i, hi, by omega⟩
      obtain ⟨i, hiN, hi2⟩ := hex2
      have hex0 : ∃ j ∈ N, j ≠ i ∧ tval j = 0 := by
        have hNer_ne : (N.erase i).Nonempty := by
          rw [← Finset.card_pos]
          rw [Finset.card_erase_of_mem hiN, hNcard]; omega
        obtain ⟨j, hjEr⟩ := hNer_ne
        have hjN : j ∈ N := Finset.mem_of_mem_erase hjEr
        have hji : j ≠ i := (Finset.mem_erase.mp hjEr).1
        have hle := ht_le2 j hjN
        have h1 := hno1 j hjN
        have hsum_er : ∑ x ∈ N.erase i, tval x = 0 := by
          have h1' := Finset.add_sum_erase N tval hiN
          rw [hsum2, hi2] at h1'
          omega
        have hle_sum : tval j ≤ ∑ x ∈ N.erase i, tval x :=
          Finset.single_le_sum (s := N.erase i) (f := tval)
            (fun x hx => Nat.zero_le (tval x)) hjEr
        exact ⟨j, hjN, hji, by omega⟩
      obtain ⟨j, hjN, hji, hj0⟩ := hex0
      have hij : i ≠ j := hji.symm
      have hk : tval i + tval j + 1 = 3 := by omega
      have hnot := hpair i hiN j hjN hij
      rw [hk, hA3] at hnot
      exact hnot (Finset.mem_univ _)
  · have hno2 : ∀ i ∈ N, tval i ≠ 2 := by
      intro i hi h2
      have hle := ht_le i hi
      have hnot := hsingle i hi
      have hA := Asum_eq_univ_of_card_ge_five T rt (tval i)
        (by simpa [M] using hM5) (by simpa using hsupp3) (by omega) (by omega)
      rw [hA] at hnot
      exact hnot (Finset.mem_univ _)
    have hno_ge2 : ∀ i ∈ N, ¬ (2 ≤ tval i) := by
      intro i hi hge
      have hle := ht_le i hi
      have hnot := hsingle i hi
      have hA := Asum_eq_univ_of_card_ge_five T rt (tval i)
        (by simpa [M] using hM5) (by simpa using hsupp3) hge (by omega)
      rw [hA] at hnot
      exact hnot (Finset.mem_univ _)
    have ht_le1 : ∀ i ∈ N, tval i ≤ 1 := by
      intro i hi
      have hnot2 := hno_ge2 i hi
      omega
    have hsum_ne : ∑ i ∈ N, tval i ≠ 0 := by omega
    obtain ⟨i, hiN, hti_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hti1 : tval i = 1 := by
      have hle := ht_le1 i hiN
      omega
    have hNer_ne : (N.erase i).Nonempty := by
      rw [← Finset.card_pos]
      rw [Finset.card_erase_of_mem hiN, hNcard]; omega
    obtain ⟨j, hjEr⟩ := hNer_ne
    have hjN : j ∈ N := Finset.mem_of_mem_erase hjEr
    have hji : j ≠ i := (Finset.mem_erase.mp hjEr).1
    have hij : i ≠ j := hji.symm
    have hk2 : 2 ≤ tval i + tval j + 1 := by omega
    have hkM : tval i + tval j + 1 ≤ M - 2 := by
      have htj := ht_le1 j hjN
      omega
    have hA := Asum_eq_univ_of_card_ge_five T rt (tval i + tval j + 1)
      (by simpa [M] using hM5) (by simpa using hsupp3) hk2 hkM
    have hnot := hpair i hiN j hjN hij
    rw [hA] at hnot
    exact hnot (Finset.mem_univ _)

lemma S1_pair_bound {α : Type} [DecidableEq α]
    (N : Finset α) (hNcard : N.card = 5) (M : ℕ) (hM : 3 ≤ M)
    (tval : α → ℕ) (hsum_tM : ∑ i ∈ N, tval i = M - 2) :
    ∀ i ∈ N, ∀ j ∈ N, i ≠ j → tval i + tval j + 1 ≤ M - 1 := by
  intro i hiN j hjN hij
  have hpair_le : tval i + tval j ≤ ∑ x ∈ N, tval x := by
    have hsub : ({i, j} : Finset α) ⊆ N := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc tval i + tval j = ∑ x ∈ {i, j}, tval x := by
            rw [Finset.sum_pair hij]
      _ ≤ ∑ x ∈ N, tval x := Finset.sum_le_sum_of_subset hsub
  omega

lemma five_sum_ne_z_of_no_pair {α : Type} [DecidableEq α]
    (N : Finset α) (hNcard : N.card = 5) (r : α → G) (u : G) (hu : u ≠ 0)
    (z : G) (hno : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → r i + r j ≠ u)
    (hz : ∀ i ∈ N, z + r i ≠ 0)
    (hsum : ∑ i ∈ N, r i = z) : False := by
  let S := N.image r
  have hSno : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ≠ u := by
    intro x hx y hy hxy
    obtain ⟨i, hiN, hri⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hjN, hrj⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := by
      intro h; apply hxy; rw [← hri, ← hrj, h]
    have h := hno i hiN j hjN hij
    rwa [hri, hrj] at h
  have hSle : S.card ≤ 2 := G_support_card_le_two u hu S hSno
  have hNne : N.Nonempty := by rw [← Finset.card_pos]; omega
  have hSpos : 0 < S.card := by
    obtain ⟨i, hi⟩ := hNne
    exact Finset.card_pos.mpr ⟨r i, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
  have hz_notS : z ∉ S := by
    intro hzS
    obtain ⟨i, hiN, hri⟩ := Finset.mem_image.mp hzS
    have h := hz i hiN
    rw [hri, G_add_self] at h
    exact h rfl
  have hScases : S.card = 1 ∨ S.card = 2 := by omega
  rcases hScases with hS1 | hS2
  · obtain ⟨x, hSx⟩ := Finset.card_eq_one.mp hS1
    have hall : ∀ i ∈ N, r i = x := by
      intro i hi
      have hmem : r i ∈ S := Finset.mem_image.mpr ⟨i, hi, rfl⟩
      rw [hSx] at hmem
      exact Finset.mem_singleton.mp hmem
    have hsumx : ∑ i ∈ N, r i = x := by
      calc ∑ i ∈ N, r i = ∑ i ∈ N, x := Finset.sum_congr rfl hall
        _ = N.card • x := Finset.sum_const x
        _ = 5 • x := by rw [hNcard]
        _ = x := by
            rw [G_nsmul_parity]
            norm_num
    have hxS : x ∈ S := by rw [hSx]; simp
    rw [hsumx] at hsum
    exact hz_notS (hsum.symm ▸ hxS)
  · obtain ⟨x, y, hxy, hSxy⟩ := Finset.card_eq_two.mp hS2
    let A : Finset α := N.filter (fun i => r i = x)
    let B : Finset α := N.filter (fun i => r i = y)
    have hN_eq : N = A ∪ B := by
      ext i
      simp only [A, B, Finset.mem_filter, Finset.mem_union]
      constructor
      · intro hiN
        have hmem : r i ∈ S := Finset.mem_image.mpr ⟨i, hiN, rfl⟩
        rw [hSxy] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hx | hy
        · exact Or.inl ⟨hiN, hx⟩
        · exact Or.inr ⟨hiN, hy⟩
      · rintro (⟨hiN, _⟩ | ⟨hiN, _⟩) <;> exact hiN
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      have hx : r i = x := (Finset.mem_filter.mp hiA).2
      have hy : r i = y := (Finset.mem_filter.mp hiB).2
      exact hxy (hx.symm.trans hy)
    have hcardAB : A.card + B.card = 5 := by
      have hc := congrArg Finset.card hN_eq
      rw [hNcard, Finset.card_union_of_disjoint hdisjAB] at hc
      exact hc.symm
    have hsumAB : ∑ i ∈ N, r i = A.card • x + B.card • y := by
      rw [hN_eq, Finset.sum_union hdisjAB]
      have hA : ∑ i ∈ A, r i = A.card • x := by
        calc ∑ i ∈ A, r i = ∑ i ∈ A, x := by
              apply Finset.sum_congr rfl
              intro i hi
              exact (Finset.mem_filter.mp hi).2
          _ = A.card • x := Finset.sum_const x
      have hB : ∑ i ∈ B, r i = B.card • y := by
        calc ∑ i ∈ B, r i = ∑ i ∈ B, y := by
              apply Finset.sum_congr rfl
              intro i hi
              exact (Finset.mem_filter.mp hi).2
          _ = B.card • y := Finset.sum_const y
      rw [hA, hB]
    have hxS : x ∈ S := by rw [hSxy]; simp
    have hyS : y ∈ S := by rw [hSxy]; simp
    rcases Nat.mod_two_eq_zero_or_one A.card with hA0 | hA1
    · rcases Nat.mod_two_eq_zero_or_one B.card with hB0 | hB1
      · omega
      · have hAx : A.card • x = 0 := by rw [G_nsmul_parity, hA0]; simp
        have hBy : B.card • y = y := by rw [G_nsmul_parity, hB1]; simp
        have hsumy : ∑ i ∈ N, r i = y := by rw [hsumAB, hAx, hBy, zero_add]
        rw [hsumy] at hsum
        exact hz_notS (hsum.symm ▸ hyS)
    · rcases Nat.mod_two_eq_zero_or_one B.card with hB0 | hB1
      · have hAx : A.card • x = x := by rw [G_nsmul_parity, hA1]; simp
        have hBy : B.card • y = 0 := by rw [G_nsmul_parity, hB0]; simp
        have hsumx : ∑ i ∈ N, r i = x := by rw [hsumAB, hAx, hBy, add_zero]
        rw [hsumx] at hsum
        exact hz_notS (hsum.symm ▸ hxS)
      · omega

lemma S1_singleton_contra {α β : Type} [DecidableEq α] [DecidableEq β]
    (N : Finset α) (hNcard : N.card = 5) (rn : α → G)
    (T : Finset β) (rt : β → G) (hTcard : 3 ≤ T.card) (z : G)
    (tval : α → ℕ) (hsum_t : ∑ i ∈ N, tval i = T.card - 2)
    (hqsum : z + (∑ i ∈ N, rn i) + (∑ j ∈ T, rt j) = 0)
    (hsingle : ∀ i ∈ N, z + rn i ∉ Asum T rt (tval i))
    (hpair : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      rn i + rn j ∉ Asum T rt (tval i + tval j + 1))
    (hsupp1 : (T.image rt).card = 1) : False := by
  let M := T.card
  have hM : 3 ≤ M := hTcard
  have hsum_tM : ∑ i ∈ N, tval i = M - 2 := hsum_t
  have hpair_bound := S1_pair_bound N hNcard M hM tval hsum_tM
  let supp := T.image rt
  obtain ⟨u, hsuppu⟩ := Finset.card_eq_one.mp hsupp1
  have hsup_rt : ∀ j ∈ T, rt j = u := by
    intro j hj
    have hmem' : rt j ∈ T.image rt := Finset.mem_image.mpr ⟨j, hj, rfl⟩
    rw [hsuppu] at hmem'
    exact Finset.mem_singleton.mp hmem'
  by_cases hu0 : u = 0
  · have hno0 : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → rn i + rn j ≠ 0 := by
      intro i hiN j hjN hij
      have hkM : tval i + tval j + 1 ≤ T.card := by
        have := hpair_bound i hiN j hjN hij
        omega
      have hAs : Asum T rt (tval i + tval j + 1) = {0} := by
        have h := Asum_support_singleton T rt u (tval i + tval j + 1) hsup_rt hkM
        rw [h]
        simp [hu0]
      have hnot := hpair i hiN j hjN hij
      rw [hAs] at hnot
      simpa using hnot
    have hinj : Set.InjOn rn (N : Set α) := by
      intro i hi j hj hij
      by_contra hne
      exact hno0 i hi j hj hne (by rw [hij, G_add_self])
    have hcardimg : (N.image rn).card = N.card := Finset.card_image_of_injOn hinj
    have hle4 : (N.image rn).card ≤ 4 := image_card_le_four N rn
    omega
  · have hu_ne : u ≠ 0 := hu0
    let p : α → ℕ := fun i => tval i % 2
    let shift : α → G := fun i => if p i = 1 then u else 0
    let r' : α → G := fun i => rn i + shift i
    have hp01 : ∀ i ∈ N, p i = 0 ∨ p i = 1 := by
      intro i hi
      exact Nat.mod_two_eq_zero_or_one (tval i)
    have hk_odd_of_eq : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → p i = p j →
        rn i + rn j ≠ u := by
      intro i hiN j hjN hij hpij
      have hkM : tval i + tval j + 1 ≤ T.card := by
        have := hpair_bound i hiN j hjN hij
        omega
      have hkpar : (tval i + tval j + 1) % 2 = 1 := by
        dsimp [p] at hpij
        omega
      have hnot := hpair i hiN j hjN hij
      rw [Asum_support_singleton T rt u (tval i + tval j + 1) hsup_rt hkM] at hnot
      simpa [hkpar] using hnot
    have hk_even_of_ne : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → p i ≠ p j →
        rn i + rn j ≠ 0 := by
      intro i hiN j hjN hij hpij
      have hkM : tval i + tval j + 1 ≤ T.card := by
        have := hpair_bound i hiN j hjN hij
        omega
      have hkpar : (tval i + tval j + 1) % 2 = 0 := by
        dsimp [p] at hpij
        rcases hp01 i hiN with hi0 | hi1 <;> rcases hp01 j hjN with hj0 | hj1
        · exact absurd (hi0.trans hj0.symm) hpij
        · omega
        · omega
        · exact absurd (hi1.trans hj1.symm) hpij
      have hnot := hpair i hiN j hjN hij
      rw [Asum_support_singleton T rt u (tval i + tval j + 1) hsup_rt hkM] at hnot
      simpa [hkpar] using hnot
    have hno_r' : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → r' i + r' j ≠ u := by
      intro i hiN j hjN hij
      by_cases hpij : p i = p j
      · have hshift_eq : shift i = shift j := by dsimp [shift]; rw [hpij]
        have hr'eq : r' i + r' j = rn i + rn j := by
          dsimp [r']
          rw [hshift_eq]
          calc (rn i + shift j) + (rn j + shift j)
              = (rn i + rn j) + (shift j + shift j) := by ac_rfl
            _ = rn i + rn j := by rw [G_add_self, add_zero]
        intro hsumu
        apply hk_odd_of_eq i hiN j hjN hij hpij
        rw [← hr'eq]; exact hsumu
      · have hshiftsum : shift i + shift j = u := by
          rcases hp01 i hiN with hi0 | hi1 <;> rcases hp01 j hjN with hj0 | hj1
          · exact absurd (hi0.trans hj0.symm) hpij
          · dsimp [shift]; simp [hi0, hj1]
          · dsimp [shift]; simp [hi1, hj0, add_comm]
          · exact absurd (hi1.trans hj1.symm) hpij
        have hr'eq : r' i + r' j = (rn i + rn j) + u := by
          dsimp [r']
          calc (rn i + shift i) + (rn j + shift j)
              = (rn i + rn j) + (shift i + shift j) := by ac_rfl
            _ = (rn i + rn j) + u := by rw [hshiftsum]
        intro hsumu
        have hrn0 : rn i + rn j = 0 := by
          have h1 : (rn i + rn j) + u = u := by rw [← hr'eq]; exact hsumu
          have h2 := G_eq_add_of_add_eq' (rn i + rn j) u u h1
          rwa [G_add_self] at h2
        exact hk_even_of_ne i hiN j hjN hij hpij hrn0
    have hz_r' : ∀ i ∈ N, z + r' i ≠ 0 := by
      intro i hiN
      dsimp [r', shift]
      by_cases hp1 : p i = 1
      · simp only [if_pos hp1]
        have hti_par : tval i % 2 = 1 := hp1
        have hti_le : tval i ≤ M - 2 := by
          have := Finset.single_le_sum (s := N) (f := tval)
            (fun j hj => Nat.zero_le (tval j)) hiN
          omega
        have hkM : tval i ≤ T.card := by omega
        have hAs := Asum_support_singleton T rt u (tval i) hsup_rt hkM
        have hnot := hsingle i hiN
        rw [hAs] at hnot
        intro hzero
        have hzero' : (z + rn i) + u = 0 := by
          calc (z + rn i) + u = z + (rn i + u) := by ac_rfl
            _ = 0 := hzero
        have hzn : z + rn i = u := by
          calc z + rn i = (z + rn i) + 0 := by rw [add_zero]
            _ = (z + rn i) + (u + u) := by rw [G_add_self u]
            _ = ((z + rn i) + u) + u := by ac_rfl
            _ = u := by rw [hzero', zero_add]
        apply hnot
        simp [hti_par, hzn]
      · have hp0 : p i = 0 := by
          rcases hp01 i hiN with h0 | h1
          · exact h0
          · exact absurd h1 hp1
        simp only [if_neg hp1, add_zero]
        have hti_par : tval i % 2 = 0 := hp0
        have hti_le : tval i ≤ M - 2 := by
          have := Finset.single_le_sum (s := N) (f := tval)
            (fun j hj => Nat.zero_le (tval j)) hiN
          omega
        have hkM : tval i ≤ T.card := by omega
        have hAs := Asum_support_singleton T rt u (tval i) hsup_rt hkM
        have hnot := hsingle i hiN
        rw [hAs] at hnot
        simpa [hti_par] using hnot
    have hz_rn : z + (∑ i ∈ N, rn i) = ∑ j ∈ T, rt j :=
      (G_add_eq_zero_iff _ _).1 hqsum
    have hsum_rt : ∑ j ∈ T, rt j = M • u := by
      calc ∑ j ∈ T, rt j = ∑ j ∈ T, u := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hsup_rt j hj
        _ = T.card • u := Finset.sum_const u
        _ = M • u := rfl
    have hshift_eq : ∀ i ∈ N, shift i = p i • u := by
      intro i hiN
      rcases hp01 i hiN with h0 | h1
      · dsimp [shift]; simp [h0]
      · dsimp [shift]; simp [h1]
    have hsum_shift : ∑ i ∈ N, shift i = (∑ i ∈ N, p i) • u := by
      calc ∑ i ∈ N, shift i = ∑ i ∈ N, p i • u := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hshift_eq i hi
        _ = (∑ i ∈ N, p i) • u := by rw [Finset.sum_smul]
    have hpar_sum_p : (∑ i ∈ N, p i) % 2 = (M - 2) % 2 := by
      have hmod := Nat.ModEq.sum (s := N) (f := fun i => tval i) (g := p) (n := 2)
        (fun i hi => by
          dsimp [p]
          rw [Nat.ModEq]
          simp [Nat.mod_mod])
      have hmod' : (∑ i ∈ N, tval i) % 2 = (∑ i ∈ N, p i) % 2 := hmod
      have hsum_eq : (∑ i ∈ N, tval i) % 2 = (M - 2) % 2 := by rw [hsum_tM]
      omega
    have hsum_r' : ∑ i ∈ N, r' i = z := by
      have h1 : ∑ i ∈ N, r' i = (∑ i ∈ N, rn i) + ∑ i ∈ N, shift i := by
        dsimp [r']
        rw [Finset.sum_add_distrib]
      have hz0 : z + ∑ i ∈ N, r' i = 0 := by
        calc z + ∑ i ∈ N, r' i
            = z + ((∑ i ∈ N, rn i) + ∑ i ∈ N, shift i) := by rw [h1]
          _ = (z + ∑ i ∈ N, rn i) + ∑ i ∈ N, shift i := by ac_rfl
          _ = (∑ j ∈ T, rt j) + (∑ i ∈ N, p i) • u := by rw [hz_rn, hsum_shift]
          _ = M • u + (∑ i ∈ N, p i) • u := by rw [hsum_rt]
          _ = 0 := by
              rw [G_nsmul_parity M u, G_nsmul_parity (∑ i ∈ N, p i) u]
              have hMpar := Nat.mod_two_eq_zero_or_one M
              rcases hMpar with hM0 | hM1
              · have hM2 : (M - 2) % 2 = 0 := by omega
                rw [hM0, hpar_sum_p, hM2]
                simp [G_add_self]
              · have hM2 : (M - 2) % 2 = 1 := by omega
                rw [hM1, hpar_sum_p, hM2]
                simp [G_add_self]
      exact ((G_add_eq_zero_iff z (∑ i ∈ N, r' i)).1 hz0).symm
    exact five_sum_ne_z_of_no_pair N hNcard r' u hu_ne z hno_r' hz_r' hsum_r'

lemma linHom_notmem_Asum_two {α : Type} [DecidableEq α]
    (T : Finset α) (rt : α → G) {u v : G} (hne : u ≠ v)
    (huv : ∀ j ∈ T, rt j = u ∨ rt j = v)
    (hu_mem : u ∈ T.image rt) (hv_mem : v ∈ T.image rt)
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ T.card - 1) {x : G}
    (hnot : x ∉ Asum T rt k) :
    linHom (u + v) x = 1 + (if k % 2 = 0 then (0 : ZMod 2) else linHom (u + v) u) := by
  let δ : G := u + v
  have hδne : δ ≠ 0 := by
    dsimp [δ]
    exact G_add_ne_zero u v hne
  let ℓ : G →+ ZMod 2 := linHom (u + v)
  have hℓdelta : ℓ δ = 0 := by
    dsimp [ℓ, δ]
    exact linHom_delta (u + v) hδne
  have hAs := Asum_support_two T rt hne huv hu_mem hv_mem hk1 hkM
  rw [hAs] at hnot
  have hxC : x ≠ (if k % 2 = 0 then (0 : G) else u) := by
    intro h
    apply hnot
    rw [h]
    simp
  have hxCd : x ≠ (if k % 2 = 0 then (0 : G) else u) + δ := by
    intro h
    apply hnot
    rw [h]
    simp [δ]
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1mod
  · have hC0 : (if k % 2 = 0 then (0 : G) else u) = 0 := by simp [hk0]
    have hCδ : (if k % 2 = 0 then (0 : G) else u) + δ = δ := by
      rw [hC0, zero_add]
    have hℓx_ne : ℓ x ≠ 0 := by
      intro h0
      have hker := (linHom_eq_zero_iff δ x hδne).1 h0
      rcases hker with hzero | hdelta
      · exact hxC (hzero.trans hC0.symm)
      · exact hxCd (hdelta.trans hCδ.symm)
    have hℓx1 : ℓ x = 1 := linHom_val_add_one δ x hℓx_ne
    rw [hℓx1]
    simp [hk0]
  · have hC1 : (if k % 2 = 0 then (0 : G) else u) = u := by simp [hk1mod]
    have hCδ : (if k % 2 = 0 then (0 : G) else u) + δ = v := by
      rw [hC1]
      dsimp [δ]
      calc u + (u + v) = (u + u) + v := by rw [add_assoc]
        _ = v := by rw [G_add_self, zero_add]
    have hxu_ne0 : x + u ≠ 0 := by
      intro h0
      have hxu := (G_add_eq_zero_iff x u).1 h0
      exact hxC (hxu.trans hC1.symm)
    have hxu_ned : x + u ≠ δ := by
      intro hd
      have hxu := G_eq_add_of_add_eq' x u δ hd
      have hxu' : x = v := by
        dsimp [δ] at hxu
        calc x = (u + v) + u := hxu
          _ = (u + u) + v := by ac_rfl
          _ = v := by rw [G_add_self, zero_add]
      exact hxCd (hxu'.trans hCδ.symm)
    have hℓxu_ne0 : ℓ (x + u) ≠ 0 := by
      intro h0
      have hker := (linHom_eq_zero_iff δ (x + u) hδne).1 h0
      rcases hker with hzero | hdelta
      · exact hxu_ne0 hzero
      · exact hxu_ned hdelta
    have hℓxu1 : ℓ (x + u) = 1 := linHom_val_add_one δ (x + u) hℓxu_ne0
    have hsum1 : ℓ x + ℓ u = 1 := by
      rw [← ℓ.map_add, hℓxu1]
    have hℓxu : ℓ x = 1 + ℓ u :=
      zmod2_eq_one_add_of_add_eq_one (ℓ x) (ℓ u) hsum1
    rw [hℓxu]
    simp [hk1mod, ℓ]

lemma S1_two_contra {α β : Type} [DecidableEq α] [DecidableEq β]
    (N : Finset α) (hNcard : N.card = 5) (rn : α → G)
    (T : Finset β) (rt : β → G) (hTcard : 3 ≤ T.card) (z : G)
    (tval : α → ℕ) (hsum_t : ∑ i ∈ N, tval i = T.card - 2)
    (hqsum : z + (∑ i ∈ N, rn i) + (∑ j ∈ T, rt j) = 0)
    (hsingle : ∀ i ∈ N, z + rn i ∉ Asum T rt (tval i))
    (hpair : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      rn i + rn j ∉ Asum T rt (tval i + tval j + 1))
    (hsupp2 : (T.image rt).card = 2) : False := by
  let M := T.card
  have hM : 3 ≤ M := hTcard
  have hsum_tM : ∑ i ∈ N, tval i = M - 2 := hsum_t
  have hpair_bound := S1_pair_bound N hNcard M hM tval hsum_tM
  obtain ⟨u, v, hne, hsuppuv⟩ := Finset.card_eq_two.mp hsupp2
  have hu_mem : u ∈ T.image rt := by rw [hsuppuv]; simp
  have hv_mem : v ∈ T.image rt := by rw [hsuppuv]; simp
  have huv : ∀ j ∈ T, rt j = u ∨ rt j = v := by
    intro j hj
    have hmem : rt j ∈ T.image rt := Finset.mem_image.mpr ⟨j, hj, rfl⟩
    rw [hsuppuv] at hmem
    simpa using hmem
  let ℓ : G →+ ZMod 2 := linHom (u + v)
  have hℓ_sum_rt : ℓ (∑ j ∈ T, rt j) = (M : ZMod 2) * ℓ u := by
    have hℓv : ℓ v = ℓ u := by
      have hv_eq : v = u + (u + v) := by
        calc v = (u + u) + v := by rw [G_add_self u, zero_add]
          _ = u + (u + v) := by ac_rfl
      calc ℓ v = ℓ (u + (u + v)) := congrArg ℓ hv_eq
        _ = ℓ u + ℓ (u + v) := ℓ.map_add u (u + v)
        _ = ℓ u := by
            have hδ : ℓ (u + v) = 0 := by
              dsimp [ℓ]
              exact linHom_delta (u + v) (G_add_ne_zero u v hne)
            rw [hδ, add_zero]
    calc ℓ (∑ j ∈ T, rt j) = ∑ j ∈ T, ℓ (rt j) := map_sum ℓ rt T
      _ = ∑ j ∈ T, ℓ u := by
          apply Finset.sum_congr rfl
          intro j hj
          rcases huv j hj with h | h
          · rw [h]
          · rw [h, hℓv]
      _ = T.card • ℓ u := Finset.sum_const (ℓ u)
      _ = M • ℓ u := rfl
      _ = (M : ZMod 2) * ℓ u := zmod2_nsmul_eq_mul M (ℓ u)
  -- find h with tval h ≥ 1
  have hsum_ne : ∑ i ∈ N, tval i ≠ 0 := by omega
  obtain ⟨h, hhN, hhne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hth_pos : 0 < tval h := Nat.pos_of_ne_zero hhne
  have hth_le : tval h ≤ M - 2 := by
    have := Finset.single_le_sum (s := N) (f := tval)
      (fun j hj => Nat.zero_le (tval j)) hhN
    omega
  have hlin_h : ℓ (z + rn h) =
      1 + (if tval h % 2 = 0 then (0 : ZMod 2) else ℓ u) := by
    have hkM1 : tval h ≤ T.card - 1 := by omega
    have hres := linHom_notmem_Asum_two T rt hne huv hu_mem hv_mem
      (k := tval h) (by omega) hkM1 (x := z + rn h) (hsingle h hhN)
    simpa [ℓ] using hres
  let R : Finset α := N.erase h
  have hRcard : R.card = 4 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem hhN, hNcard]
  obtain ⟨reps, gid, hreps_sub, hreps_card, hGid_mem, hGid_fix, hGid_fiber⟩ :=
    exists_pairing 2 R (by omega)
  have hreps_card2 : reps.card = 2 := by simpa using hreps_card
  let xr : α → G := fun r => ∑ i ∈ R.filter (fun i => gid i = r), rn i
  let kr : α → ℕ := fun r => (∑ i ∈ R.filter (fun i => gid i = r), tval i) + 1
  have hpairlin : ∀ r ∈ reps, ℓ (xr r) =
      1 + (if kr r % 2 = 0 then (0 : ZMod 2) else ℓ u) := by
    intro r hr
    have hfiber_card : (R.filter (fun i => gid i = r)).card = 2 :=
      hGid_fiber r hr
    obtain ⟨i, j, hij, hfib_eq⟩ := Finset.card_eq_two.mp hfiber_card
    have hi_fib : i ∈ R.filter (fun i => gid i = r) := by
      rw [hfib_eq]; simp
    have hj_fib : j ∈ R.filter (fun i => gid i = r) := by
      rw [hfib_eq]; simp
    have hiR : i ∈ R := (Finset.mem_filter.mp hi_fib).1
    have hjR : j ∈ R := (Finset.mem_filter.mp hj_fib).1
    have hiN : i ∈ N := (Finset.mem_erase.mp hiR).2
    have hjN : j ∈ N := (Finset.mem_erase.mp hjR).2
    have hxr_eq : xr r = rn i + rn j := by
      dsimp [xr]
      rw [hfib_eq, Finset.sum_pair hij]
    have hkr_eq : kr r = tval i + tval j + 1 := by
      dsimp [kr]
      rw [hfib_eq, Finset.sum_pair hij]
    have hk1 : 1 ≤ kr r := by rw [hkr_eq]; omega
    have hkM1 : kr r ≤ T.card - 1 := by
      have hb := hpair_bound i hiN j hjN hij
      rw [hkr_eq]
      exact hb
    have hnot := hpair i hiN j hjN hij
    rw [← hxr_eq, ← hkr_eq] at hnot
    have hres := linHom_notmem_Asum_two T rt hne huv hu_mem hv_mem hk1 hkM1 hnot
    simpa [ℓ] using hres
  have hsum_rn : z + (∑ i ∈ N, rn i) = ∑ j ∈ T, rt j :=
    (G_add_eq_zero_iff _ _).1 hqsum
  have hsum_kr : ∑ r ∈ reps, kr r = M - tval h := by
    have hRsum : ∑ i ∈ R, tval i = (M - 2) - tval h := by
      have h1 := Finset.add_sum_erase N tval hhN
      rw [hsum_tM] at h1
      dsimp [R]
      omega
    calc ∑ r ∈ reps, kr r
        = ∑ r ∈ reps, ((∑ i ∈ R.filter (fun i => gid i = r), tval i) + 1) := rfl
      _ = (∑ r ∈ reps, ∑ i ∈ R.filter (fun i => gid i = r), tval i) +
          ∑ r ∈ reps, (1 : ℕ) := Finset.sum_add_distrib
      _ = (∑ i ∈ R, tval i) + reps.card := by
            rw [Finset.sum_fiberwise_of_maps_to hGid_mem tval]
            simp
      _ = ((M - 2) - tval h) + 2 := by rw [hRsum, hreps_card2]
      _ = M - tval h := by omega
  have hsum_xr : ∑ i ∈ R, rn i = ∑ r ∈ reps, xr r := by
    have hfib := Finset.sum_fiberwise_of_maps_to hGid_mem rn
    exact hfib.symm
  have hcx : (z + rn h) + ∑ r ∈ reps, xr r = ∑ j ∈ T, rt j := by
    have hNsplit : rn h + ∑ i ∈ R, rn i = ∑ i ∈ N, rn i := by
      dsimp [R]
      exact Finset.add_sum_erase N rn hhN
    calc (z + rn h) + ∑ r ∈ reps, xr r
        = (z + rn h) + ∑ i ∈ R, rn i := by rw [hsum_xr]
      _ = z + (rn h + ∑ i ∈ R, rn i) := by ac_rfl
      _ = z + ∑ i ∈ N, rn i := by rw [hNsplit]
      _ = ∑ j ∈ T, rt j := hsum_rn
  have hmap : ℓ ((z + rn h) + ∑ r ∈ reps, xr r) =
      ℓ (z + rn h) + ∑ r ∈ reps, ℓ (xr r) := by
    rw [map_add, map_sum]
  have hmain : ℓ (z + rn h) + ∑ r ∈ reps, ℓ (xr r) = (M : ZMod 2) * ℓ u := by
    calc ℓ (z + rn h) + ∑ r ∈ reps, ℓ (xr r)
        = ℓ ((z + rn h) + ∑ r ∈ reps, xr r) := hmap.symm
      _ = ℓ (∑ j ∈ T, rt j) := by rw [hcx]
      _ = (M : ZMod 2) * ℓ u := hℓ_sum_rt
  have hcond : ∀ n : ℕ,
      (if n % 2 = 0 then (0 : ZMod 2) else ℓ u) = (n : ZMod 2) * ℓ u := by
    intro n
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hcast : (n : ZMod 2) = 0 := by
        rw [← ZMod.natCast_mod n 2]
        simp [h0]
      simp [h0, hcast]
    · have hcast : (n : ZMod 2) = 1 := by
        rw [← ZMod.natCast_mod n 2]
        simp [h1]
      simp [h1, hcast]
  have hsum_ones : ∑ r ∈ reps, (1 : ZMod 2) = 0 := by
    rw [Finset.sum_const, hreps_card2]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [zmod2_nsmul_eq_mul]
    change (2 : ZMod 2) * (1 : ZMod 2) = 0
    rw [h2]
    simp
  have hright : ℓ (z + rn h) + ∑ r ∈ reps, ℓ (xr r) =
      1 + (M : ZMod 2) * ℓ u := by
    rw [hlin_h]
    have hpair_sum : ∑ r ∈ reps, ℓ (xr r) =
        ∑ r ∈ reps, (1 + (if kr r % 2 = 0 then (0 : ZMod 2) else ℓ u)) := by
      apply Finset.sum_congr rfl
      intro r hr
      exact hpairlin r hr
    rw [hpair_sum, Finset.sum_add_distrib, hsum_ones]
    have hcond_sum : ∑ r ∈ reps, (if kr r % 2 = 0 then (0 : ZMod 2) else ℓ u) =
        ((∑ r ∈ reps, kr r : ℕ) : ZMod 2) * ℓ u := by
      calc ∑ r ∈ reps, (if kr r % 2 = 0 then (0 : ZMod 2) else ℓ u)
          = ∑ r ∈ reps, ((kr r : ZMod 2) * ℓ u) := by
              apply Finset.sum_congr rfl
              intro r hr
              exact hcond (kr r)
        _ = (∑ r ∈ reps, (kr r : ZMod 2)) * ℓ u := by rw [Finset.sum_mul]
        _ = ((∑ r ∈ reps, kr r : ℕ) : ZMod 2) * ℓ u := by rw [Nat.cast_sum]
    rw [hcond_sum]
    have hcond_h : (if tval h % 2 = 0 then (0 : ZMod 2) else ℓ u) =
        (tval h : ZMod 2) * ℓ u := hcond (tval h)
    rw [hcond_h]
    have hcast_sum : ((∑ r ∈ reps, kr r : ℕ) : ZMod 2) =
        (M : ZMod 2) - (tval h : ZMod 2) := by
      have hnat : ∑ r ∈ reps, kr r = M - tval h := hsum_kr
      rw [hnat]
      -- cast of nat subtraction = subtract; since tval h ≤ M
      rw [Nat.cast_sub (by omega)]
    rw [hcast_sum]
    have hMsum : (M : ZMod 2) - (tval h : ZMod 2) + (tval h : ZMod 2) =
        (M : ZMod 2) := by ring
    -- reorganize expression
    ring_nf
    -- wait ring_nf in ZMod2 maybe okay
  have hcontra : (M : ZMod 2) * ℓ u = 1 + (M : ZMod 2) * ℓ u :=
    hmain.symm.trans hright
  have h01 : (0 : ZMod 2) = 1 := by
    have h := congrArg (fun w => w + (M : ZMod 2) * ℓ u) hcontra
    calc (0 : ZMod 2) = (M : ZMod 2) * ℓ u + (M : ZMod 2) * ℓ u :=
          (zmod2_add_self ((M : ZMod 2) * ℓ u)).symm
      _ = (1 + (M : ZMod 2) * ℓ u) + (M : ZMod 2) * ℓ u := h
      _ = 1 := by rw [add_assoc, zmod2_add_self, add_zero]
  have hne01 : (0 : ZMod 2) ≠ 1 := by decide
  exact hne01 h01

lemma S1_impossible {α β : Type} [DecidableEq α] [DecidableEq β]
    (N : Finset α) (hNcard : N.card = 5) (rn : α → G)
    (T : Finset β) (rt : β → G) (hTcard : 3 ≤ T.card) (z : G)
    (tval : α → ℕ) (hsum_t : ∑ i ∈ N, tval i = T.card - 2)
    (hqsum : z + (∑ i ∈ N, rn i) + (∑ j ∈ T, rt j) = 0)
    (hsingle : ∀ i ∈ N, z + rn i ∉ Asum T rt (tval i))
    (hpair : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      rn i + rn j ∉ Asum T rt (tval i + tval j + 1)) : False := by
  have hle2 : (T.image rt).card ≤ 2 := by
    by_contra hnot
    exact S1_supp_ge_three_contra N hNcard rn T rt hTcard z tval hsum_t
      hsingle hpair (by omega)
  have hTne : T.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨j0, hj0⟩ := hTne
  have hpos : 0 < (T.image rt).card :=
    Finset.card_pos.mpr ⟨rt j0, Finset.mem_image.mpr ⟨j0, hj0, rfl⟩⟩
  have hcases : (T.image rt).card = 1 ∨ (T.image rt).card = 2 := by omega
  rcases hcases with h1 | h2
  · exact S1_singleton_contra N hNcard rn T rt hTcard z tval hsum_t hqsum
      hsingle hpair h1
  · exact S1_two_contra N hNcard rn T rt hTcard z tval hsum_t hqsum
      hsingle hpair h2

lemma good_no_pair {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℤ) (q : ι → G)
    (hgood : (∑ i ∈ s, (f i, q i)) = 0 ∧
      ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (f i, q i)) = 0 → t = s)
    (N P : Finset ι) (hNs : N ⊆ s) (hPs : P ⊆ s) (hdisjNP : Disjoint N P)
    (hPf : ∀ i ∈ P, f i = 2) (hNcard : 3 ≤ N.card)
    (tval : ι → ℕ) (hneg : ∀ i ∈ N, -f i = 2 * (tval i : ℤ) + 1)
    (i j : ι) (hi : i ∈ N) (hj : j ∈ N) (hij : i ≠ j) :
    q i + q j ∉ Asum P q (tval i + tval j + 1) := by
  intro hmem
  rw [mem_Asum] at hmem
  obtain ⟨T, hTP, hTcard, hTsum⟩ := hmem
  let U : Finset ι := {i, j} ∪ T
  have hdisj : Disjoint ({i, j} : Finset ι) T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.disjoint_left.mp hdisjNP hi (hTP hxT)
    · exact Finset.disjoint_left.mp hdisjNP hj (hTP hxT)
  have hUsub : U ⊆ s := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hxij | hxT
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxij
      rcases hxij with rfl | rfl
      · exact hNs hi
      · exact hNs hj
    · exact hPs (hTP hxT)
  have hUne : U.Nonempty := ⟨i, by simp [U]⟩
  have hsumf : ∑ x ∈ U, f x = 0 := by
    rw [show U = {i, j} ∪ T from rfl, Finset.sum_union hdisj,
      Finset.sum_pair hij]
    have hsumTf : ∑ x ∈ T, f x = 2 * ((tval i + tval j + 1 : ℕ) : ℤ) := by
      calc ∑ x ∈ T, f x = ∑ x ∈ T, (2 : ℤ) := by
            apply Finset.sum_congr rfl
            intro x hx
            exact hPf x (hTP hx)
        _ = (T.card : ℤ) * 2 := by simp
        _ = ((tval i + tval j + 1 : ℕ) : ℤ) * 2 := by rw [hTcard]
        _ = 2 * ((tval i + tval j + 1 : ℕ) : ℤ) := by ring
    have hsumij : f i + f j = -(2 * ((tval i + tval j + 1 : ℕ) : ℤ)) := by
      have hi' := hneg i hi
      have hj' := hneg j hj
      push_cast
      omega
    rw [hsumTf, hsumij]
    ring
  have hsumq : ∑ x ∈ U, q x = 0 := by
    rw [show U = {i, j} ∪ T from rfl, Finset.sum_union hdisj,
      Finset.sum_pair hij, hTsum]
    exact G_add_self (q i + q j)
  have hpairzero : (∑ x ∈ U, (f x, q x)) = 0 :=
    (sum_pair_eq_zero_iff U f q).2 ⟨hsumf, hsumq⟩
  have hUeq : U = s := hgood.2 U hUsub hUne hpairzero
  let Rem : Finset ι := (N.erase i).erase j
  have hjEr : j ∈ N.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hRemcard : Rem.card = N.card - 2 := by
    dsimp [Rem]
    rw [Finset.card_erase_of_mem hjEr, Finset.card_erase_of_mem hi]
    omega
  have hRemne : Rem.Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨l, hlRem⟩ := hRemne
  have hlNi : l ∈ N.erase i := Finset.mem_of_mem_erase hlRem
  have hlN : l ∈ N := Finset.mem_of_mem_erase hlNi
  have hlnei : l ≠ i := (Finset.mem_erase.mp hlNi).1
  have hlnej : l ≠ j := (Finset.mem_erase.mp hlRem).1
  have hlU : l ∈ U := by rw [hUeq]; exact hNs hlN
  rw [Finset.mem_union] at hlU
  rcases hlU with hlij | hlT
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hlij
    rcases hlij with h | h
    · exact hlnei h
    · exact hlnej h
  · exact Finset.disjoint_left.mp hdisjNP hlN (hTP hlT)

lemma good_no_single {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℤ) (q : ι → G)
    (hgood : (∑ i ∈ s, (f i, q i)) = 0 ∧
      ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (f i, q i)) = 0 → t = s)
    (N O P : Finset ι) (hNs : N ⊆ s) (hOs : O ⊆ s) (hPs : P ⊆ s)
    (hdisjNO : Disjoint N O) (hdisjNP : Disjoint N P) (hdisjOP : Disjoint O P)
    (hOf : ∀ i ∈ O, f i = 1) (hPf : ∀ i ∈ P, f i = 2)
    (hNcard : 2 ≤ N.card)
    (tval : ι → ℕ) (hneg : ∀ i ∈ N, -f i = 2 * (tval i : ℤ) + 1)
    (i : ι) (hi : i ∈ N) (o0 : ι) (ho0 : o0 ∈ O) :
    q o0 + q i ∉ Asum P q (tval i) := by
  intro hmem
  rw [mem_Asum] at hmem
  obtain ⟨T, hTP, hTcard, hTsum⟩ := hmem
  let U : Finset ι := {i, o0} ∪ T
  have hdisj : Disjoint ({i, o0} : Finset ι) T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.disjoint_left.mp hdisjNP hi (hTP hxT)
    · exact Finset.disjoint_left.mp hdisjOP ho0 (hTP hxT)
  have hUsub : U ⊆ s := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hxio | hxT
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxio
      rcases hxio with rfl | rfl
      · exact hNs hi
      · exact hOs ho0
    · exact hPs (hTP hxT)
  have hUne : U.Nonempty := ⟨i, by simp [U]⟩
  have hsumf : ∑ x ∈ U, f x = 0 := by
    have hio : i ≠ o0 := fun h => Finset.disjoint_left.mp hdisjNO hi (h ▸ ho0)
    rw [show U = {i, o0} ∪ T from rfl, Finset.sum_union hdisj,
      Finset.sum_pair hio]
    have hsumTf : ∑ x ∈ T, f x = 2 * (tval i : ℤ) := by
      calc ∑ x ∈ T, f x = ∑ x ∈ T, (2 : ℤ) := by
            apply Finset.sum_congr rfl
            intro x hx
            exact hPf x (hTP hx)
        _ = (T.card : ℤ) * 2 := by simp
        _ = (tval i : ℤ) * 2 := by rw [hTcard]
        _ = 2 * (tval i : ℤ) := by ring
    have hsumio : f i + f o0 = -(2 * (tval i : ℤ)) := by
      have hi' := hneg i hi
      have ho' := hOf o0 ho0
      omega
    rw [hsumTf, hsumio]
    ring
  have hsumq : ∑ x ∈ U, q x = 0 := by
    have hio : i ≠ o0 := fun h => Finset.disjoint_left.mp hdisjNO hi (h ▸ ho0)
    rw [show U = {i, o0} ∪ T from rfl, Finset.sum_union hdisj,
      Finset.sum_pair hio, hTsum]
    calc q i + q o0 + (q o0 + q i) = (q o0 + q i) + (q o0 + q i) := by ac_rfl
      _ = 0 := G_add_self _
  have hpairzero : (∑ x ∈ U, (f x, q x)) = 0 :=
    (sum_pair_eq_zero_iff U f q).2 ⟨hsumf, hsumq⟩
  have hUeq : U = s := hgood.2 U hUsub hUne hpairzero
  have hErne : (N.erase i).Nonempty := by
    rw [← Finset.card_pos]
    rw [Finset.card_erase_of_mem hi]
    omega
  obtain ⟨l, hlEr⟩ := hErne
  have hlN : l ∈ N := Finset.mem_of_mem_erase hlEr
  have hlnei : l ≠ i := (Finset.mem_erase.mp hlEr).1
  have hlU : l ∈ U := by rw [hUeq]; exact hNs hlN
  rw [Finset.mem_union] at hlU
  rcases hlU with hlij | hlT
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hlij
    rcases hlij with h | h
    · exact hlnei h
    · subst h
      exact Finset.disjoint_left.mp hdisjNO hlN ho0
  · exact Finset.disjoint_left.mp hdisjNP hlN (hTP hlT)

theorem nozero_nec {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) (q : ι → G)
    (hne : s.Nonempty)
    (hnz : ∀ i ∈ s, f i ≠ 0)
    (hle : ∀ i ∈ s, f i ≤ 2)
    (hsum : ∑ i ∈ s, f i = 0)
    (hgood : (∑ i ∈ s, (f i, q i)) = 0 ∧
      ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (f i, q i)) = 0 → t = s) :
    let n := (s.filter fun i => f i < 0).card
    let m := (s.filter fun i => 0 < f i).card
    let x := ((s.filter fun i => f i = 1).card : ℤ)
    let o := ∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2
    n ≤ 3 ∨ m ≤ 3 ∨ (n = 4 ∧ x + 2 ≤ o) ∨ (n = 5 ∧ x = 0 ∧ o = 4) := by
  let N : Finset ι := s.filter (fun i => f i < 0)
  let O : Finset ι := s.filter (fun i => f i = 1)
  let P : Finset ι := s.filter (fun i => f i = 2)
  change N.card ≤ 3 ∨ (s.filter (fun i => 0 < f i)).card ≤ 3 ∨
    (N.card = 4 ∧ ((O.card : ℤ) + 2 ≤ ∑ i ∈ N, (-f i) % 2)) ∨
    (N.card = 5 ∧ ((O.card : ℤ) = 0 ∧ ∑ i ∈ N, (-f i) % 2 = 4))
  have hs_eq : s = N ∪ (O ∪ P) := by
    dsimp [N, O, P]
    exact filter_neg_one_two_eq s f hnz hle
  have hNf : ∀ i ∈ N, f i < 0 := fun i hi => (Finset.mem_filter.mp hi).2
  have hOf : ∀ i ∈ O, f i = 1 := fun i hi => (Finset.mem_filter.mp hi).2
  have hPf : ∀ i ∈ P, f i = 2 := fun i hi => (Finset.mem_filter.mp hi).2
  have hNs : N ⊆ s := by intro i hi; rw [hs_eq]; simp [hi]
  have hOs : O ⊆ s := by intro i hi; rw [hs_eq]; simp [hi]
  have hPs : P ⊆ s := by intro i hi; rw [hs_eq]; simp [hi]
  have hdisjNO : Disjoint N O := by
    rw [Finset.disjoint_left]
    intro i hiN hiO
    have h1 := hNf i hiN
    have h2 := hOf i hiO
    omega
  have hdisjNP : Disjoint N P := by
    rw [Finset.disjoint_left]
    intro i hiN hiP
    have h1 := hNf i hiN
    have h2 := hPf i hiP
    omega
  have hdisjOP : Disjoint O P := by
    rw [Finset.disjoint_left]
    intro i hiO hiP
    have h1 := hOf i hiO
    have h2 := hPf i hiP
    omega
  have hdisjNOP : Disjoint N (O ∪ P) := by
    rw [Finset.disjoint_left]
    intro i hiN hiOP
    rw [Finset.mem_union] at hiOP
    rcases hiOP with hiO | hiP
    · exact Finset.disjoint_left.mp hdisjNO hiN hiO
    · exact Finset.disjoint_left.mp hdisjNP hiN hiP
  have hsumO_f : ∑ i ∈ O, f i = (O.card : ℤ) := by
    calc ∑ i ∈ O, f i = ∑ i ∈ O, (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hOf i hi
      _ = (O.card : ℤ) := by simp
  have hsumP_f : ∑ i ∈ P, f i = 2 * (P.card : ℤ) := by
    calc ∑ i ∈ P, f i = ∑ i ∈ P, (2 : ℤ) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hPf i hi
      _ = (P.card : ℤ) * 2 := by simp
      _ = 2 * (P.card : ℤ) := by ring
  have hsum_split_f : ∑ i ∈ s, f i = ∑ i ∈ N, f i + (∑ i ∈ O, f i + ∑ i ∈ P, f i) := by
    rw [hs_eq, Finset.sum_union hdisjNOP, Finset.sum_union hdisjOP]
  have hqsum_total : ∑ i ∈ s, q i = 0 :=
    ((sum_pair_eq_zero_iff s f q).1 hgood.1).2
  have hsum_split_q : ∑ i ∈ s, q i = ∑ i ∈ N, q i + (∑ i ∈ O, q i + ∑ i ∈ P, q i) := by
    rw [hs_eq, Finset.sum_union hdisjNOP, Finset.sum_union hdisjOP]
  have hqsplit_zero : ∑ i ∈ N, q i + (∑ i ∈ O, q i + ∑ i ∈ P, q i) = 0 := by
    rw [← hsum_split_q]
    exact hqsum_total
  have hPos_eq : s.filter (fun i => 0 < f i) = O ∪ P := by
    ext i
    dsimp [O, P]
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hiS, hpos⟩
      have hne := hnz i hiS
      have hle' := hle i hiS
      by_cases h1 : f i = 1
      · exact Or.inl ⟨hiS, h1⟩
      · right
        exact ⟨hiS, by omega⟩
    · rintro (⟨hiS, h1⟩ | ⟨hiS, h2⟩)
      · exact ⟨hiS, by omega⟩
      · exact ⟨hiS, by omega⟩
  have hm_eq : (s.filter (fun i => 0 < f i)).card = O.card + P.card := by
    rw [hPos_eq, Finset.card_union_of_disjoint hdisjOP]
  by_cases hn3 : N.card ≤ 3
  · exact Or.inl hn3
  by_cases hm3 : (s.filter (fun i => 0 < f i)).card ≤ 3
  · exact Or.inr (Or.inl hm3)
  have hn4 : 4 ≤ N.card := by omega
  have hm4 : 4 ≤ (s.filter (fun i => 0 < f i)).card := by omega
  by_cases hc4 : N.card = 4 ∧ ((O.card : ℤ) + 2 ≤ ∑ i ∈ N, (-f i) % 2)
  · exact Or.inr (Or.inr (Or.inl hc4))
  by_cases hc5 : N.card = 5 ∧ ((O.card : ℤ) = 0 ∧ ∑ i ∈ N, (-f i) % 2 = 4)
  · exact Or.inr (Or.inr (Or.inr hc5))
  exfalso
  have hpart := partition_lemma s f hnz hle hsum
    (by simpa [N] using hn4) (by simpa using hm4)
    (by simpa [N, O] using hc4) (by simpa [N, O] using hc5)
  rcases hpart with hcolor | hS1 | hS2
  · obtain ⟨c, hne4, hf4⟩ := hcolor
    exact four_block_contra s f q hgood c hne4 hf4
  · -- S1
    have hN5 : N.card = 5 := by simpa [N] using hS1.1
    have hO1int : (O.card : ℤ) = 1 := by simpa [O] using hS1.2.1
    have hO1 : O.card = 1 := by exact_mod_cast hO1int
    have ho5 : ∑ i ∈ N, (-f i) % 2 = 5 := by simpa [N] using hS1.2.2
    obtain ⟨o0, hOeq⟩ := Finset.card_eq_one.mp hO1
    have ho0O : o0 ∈ O := by rw [hOeq]; simp
    let z : G := q o0
    have hsumOq : ∑ i ∈ O, q i = z := by
      rw [hOeq]
      simp [z]
    have hPge3 : 3 ≤ P.card := by
      have h := hm_eq
      rw [hO1] at h
      omega
    let b : ι → ℕ := fun i => ((-f i) % 2).toNat
    have hb_cast : ∀ i ∈ N, (b i : ℤ) = (-f i) % 2 := by
      intro i hi
      dsimp [b]
      exact Int.toNat_of_nonneg (Int.emod_nonneg (-f i) (by norm_num))
    have hb01 : ∀ i ∈ N, b i = 0 ∨ b i = 1 := by
      intro i hi
      have hcast := hb_cast i hi
      have hmod := Int.emod_two_eq_zero_or_one (-f i)
      rcases hmod with h0 | h1
      · left
        have : (b i : ℤ) = 0 := by rw [hcast, h0]
        exact_mod_cast this
      · right
        have : (b i : ℤ) = 1 := by rw [hcast, h1]
        exact_mod_cast this
    have hsum_b_int : ∑ i ∈ N, (b i : ℤ) = (5 : ℤ) := by
      rw [← ho5]
      apply Finset.sum_congr rfl
      intro i hi
      exact hb_cast i hi
    have hsum_b : ∑ i ∈ N, b i = 5 := by exact_mod_cast hsum_b_int
    have hb_all1 : ∀ i ∈ N, b i = 1 := by
      intro i hi
      rcases hb01 i hi with h0 | h1
      · exfalso
        have hsumEr : ∑ x ∈ N.erase i, b x = 5 := by
          have h := Finset.add_sum_erase N b hi
          rw [hsum_b, h0] at h
          omega
        have hcardEr : (N.erase i).card = 4 := by
          rw [Finset.card_erase_of_mem hi, hN5]
        have hle : ∑ x ∈ N.erase i, b x ≤ (N.erase i).card := by
          calc ∑ x ∈ N.erase i, b x ≤ ∑ x ∈ N.erase i, (1 : ℕ) := by
                apply Finset.sum_le_sum
                intro x hx
                have := hb01 x (Finset.mem_of_mem_erase hx)
                omega
            _ = (N.erase i).card := by simp
        omega
      · exact h1
    let tval : ι → ℕ := fun i => if h : i ∈ N then ((-f i) / 2).toNat else 0
    have hneg : ∀ i ∈ N, -f i = 2 * (tval i : ℤ) + 1 := by
      intro i hi
      have hb1 : b i = 1 := hb_all1 i hi
      have hmod : (-f i) % 2 = 1 := by
        have hc := hb_cast i hi
        rw [hb1] at hc
        simpa using hc.symm
      have ha_pos : 0 ≤ -f i := by have := hNf i hi; omega
      have hdiv_nonneg : 0 ≤ (-f i) / 2 := Int.ediv_nonneg ha_pos (by norm_num)
      have htcast : (tval i : ℤ) = (-f i) / 2 := by
        dsimp [tval]
        rw [if_pos hi]
        exact Int.toNat_of_nonneg hdiv_nonneg
      have hmul := Int.mul_ediv_add_emod (-f i) 2
      rw [← htcast, hmod] at hmul
      exact hmul.symm
    have hsumO_f1 : ∑ i ∈ O, f i = 1 := by
      rw [hsumO_f, hO1]
      norm_num
    have hsumNf : ∑ i ∈ N, f i = -(1 + 2 * (P.card : ℤ)) := by
      have htot : ∑ i ∈ N, f i + (1 + 2 * (P.card : ℤ)) = 0 := by
        calc ∑ i ∈ N, f i + (1 + 2 * (P.card : ℤ))
            = ∑ i ∈ N, f i + (∑ i ∈ O, f i + ∑ i ∈ P, f i) := by
                rw [hsumO_f1, hsumP_f]
          _ = ∑ i ∈ s, f i := hsum_split_f.symm
          _ = 0 := hsum
      omega
    have hsumN_neg : ∑ i ∈ N, f i =
        -(2 * (∑ i ∈ N, (tval i : ℤ)) + (N.card : ℤ)) := by
      calc ∑ i ∈ N, f i = ∑ i ∈ N, -(2 * (tval i : ℤ) + 1) := by
            apply Finset.sum_congr rfl
            intro i hi
            have := hneg i hi
            omega
        _ = -(∑ i ∈ N, (2 * (tval i : ℤ) + 1)) := by
            rw [Finset.sum_neg_distrib]
        _ = -(2 * (∑ i ∈ N, (tval i : ℤ)) + (N.card : ℤ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            simp
    have hsum_t_cast : (∑ i ∈ N, tval i : ℤ) = (P.card : ℤ) - 2 := by
      rw [hN5] at hsumN_neg
      omega
    have hsum_t : ∑ i ∈ N, tval i = P.card - 2 := by
      have hcast : ((P.card - 2 : ℕ) : ℤ) = (P.card : ℤ) - 2 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      have : ((∑ i ∈ N, tval i : ℕ) : ℤ) = ((P.card - 2 : ℕ) : ℤ) := by
        rw [hcast, Nat.cast_sum]
        exact hsum_t_cast
      exact_mod_cast this
    have hqsum_abs : z + (∑ i ∈ N, q i) + (∑ j ∈ P, q j) = 0 := by
      have hz := hqsplit_zero
      rw [hsumOq] at hz
      calc z + (∑ i ∈ N, q i) + (∑ j ∈ P, q j)
          = (∑ i ∈ N, q i) + (z + ∑ j ∈ P, q j) := by ac_rfl
        _ = 0 := hz
    have hsingle_abs : ∀ i ∈ N, z + q i ∉ Asum P q (tval i) := by
      intro i hi
      have h := good_no_single s f q hgood N O P hNs hOs hPs hdisjNO hdisjNP
        hdisjOP (fun x hx => hOf x hx) (fun x hx => hPf x hx)
        (by omega) tval hneg i hi o0 ho0O
      simpa [z] using h
    have hpair_abs : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
        q i + q j ∉ Asum P q (tval i + tval j + 1) := by
      intro i hi j hj hij
      exact good_no_pair s f q hgood N P hNs hPs hdisjNP
        (fun x hx => hPf x hx) (by omega) tval hneg i j hi hj hij
    exact S1_impossible N hN5 (fun i => q i) P q hPge3 z tval hsum_t
      hqsum_abs hsingle_abs hpair_abs
  · -- S2
    have hN6 : N.card = 6 := by simpa [N] using hS2.1
    have hO0int : (O.card : ℤ) = 0 := by simpa [O] using hS2.2.1
    have hO0 : O.card = 0 := by exact_mod_cast hO0int
    have ho6 : ∑ i ∈ N, (-f i) % 2 = 6 := by simpa [N] using hS2.2.2
    have hPge4 : 4 ≤ P.card := by
      have h := hm_eq
      rw [hO0] at h
      omega
    let b : ι → ℕ := fun i => ((-f i) % 2).toNat
    have hb_cast : ∀ i ∈ N, (b i : ℤ) = (-f i) % 2 := by
      intro i hi
      dsimp [b]
      exact Int.toNat_of_nonneg (Int.emod_nonneg (-f i) (by norm_num))
    have hb01 : ∀ i ∈ N, b i = 0 ∨ b i = 1 := by
      intro i hi
      have hcast := hb_cast i hi
      have hmod := Int.emod_two_eq_zero_or_one (-f i)
      rcases hmod with h0 | h1
      · left
        have : (b i : ℤ) = 0 := by rw [hcast, h0]
        exact_mod_cast this
      · right
        have : (b i : ℤ) = 1 := by rw [hcast, h1]
        exact_mod_cast this
    have hsum_b_int : ∑ i ∈ N, (b i : ℤ) = (6 : ℤ) := by
      rw [← ho6]
      apply Finset.sum_congr rfl
      intro i hi
      exact hb_cast i hi
    have hsum_b : ∑ i ∈ N, b i = 6 := by exact_mod_cast hsum_b_int
    have hb_all1 : ∀ i ∈ N, b i = 1 := by
      intro i hi
      rcases hb01 i hi with h0 | h1
      · exfalso
        have hsumEr : ∑ x ∈ N.erase i, b x = 6 := by
          have h := Finset.add_sum_erase N b hi
          rw [hsum_b, h0] at h
          omega
        have hcardEr : (N.erase i).card = 5 := by
          rw [Finset.card_erase_of_mem hi, hN6]
        have hle : ∑ x ∈ N.erase i, b x ≤ (N.erase i).card := by
          calc ∑ x ∈ N.erase i, b x ≤ ∑ x ∈ N.erase i, (1 : ℕ) := by
                apply Finset.sum_le_sum
                intro x hx
                have := hb01 x (Finset.mem_of_mem_erase hx)
                omega
            _ = (N.erase i).card := by simp
        omega
      · exact h1
    let tval : ι → ℕ := fun i => if h : i ∈ N then ((-f i) / 2).toNat else 0
    have hneg : ∀ i ∈ N, -f i = 2 * (tval i : ℤ) + 1 := by
      intro i hi
      have hb1 : b i = 1 := hb_all1 i hi
      have hmod : (-f i) % 2 = 1 := by
        have hc := hb_cast i hi
        rw [hb1] at hc
        simpa using hc.symm
      have ha_pos : 0 ≤ -f i := by have := hNf i hi; omega
      have hdiv_nonneg : 0 ≤ (-f i) / 2 := Int.ediv_nonneg ha_pos (by norm_num)
      have htcast : (tval i : ℤ) = (-f i) / 2 := by
        dsimp [tval]
        rw [if_pos hi]
        exact Int.toNat_of_nonneg hdiv_nonneg
      have hmul := Int.mul_ediv_add_emod (-f i) 2
      rw [← htcast, hmod] at hmul
      exact hmul.symm
    have hsumOf : ∑ i ∈ O, f i = 0 := by
      rw [hsumO_f, hO0]
      norm_num
    have hsumNf : ∑ i ∈ N, f i = -(2 * (P.card : ℤ)) := by
      have htot : ∑ i ∈ N, f i + (0 + 2 * (P.card : ℤ)) = 0 := by
        calc ∑ i ∈ N, f i + (0 + 2 * (P.card : ℤ))
            = ∑ i ∈ N, f i + (∑ i ∈ O, f i + ∑ i ∈ P, f i) := by
                rw [hsumOf, hsumP_f]
          _ = ∑ i ∈ s, f i := hsum_split_f.symm
          _ = 0 := hsum
      omega
    have hsumN_neg : ∑ i ∈ N, f i =
        -(2 * (∑ i ∈ N, (tval i : ℤ)) + (N.card : ℤ)) := by
      calc ∑ i ∈ N, f i = ∑ i ∈ N, -(2 * (tval i : ℤ) + 1) := by
            apply Finset.sum_congr rfl
            intro i hi
            have := hneg i hi
            omega
        _ = -(∑ i ∈ N, (2 * (tval i : ℤ) + 1)) := by
            rw [Finset.sum_neg_distrib]
        _ = -(2 * (∑ i ∈ N, (tval i : ℤ)) + (N.card : ℤ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            simp
    have hsum_t_cast : (∑ i ∈ N, tval i : ℤ) = (P.card : ℤ) - 3 := by
      rw [hN6] at hsumN_neg
      omega
    have hsum_t : ∑ i ∈ N, tval i = P.card - 3 := by
      have hcast : ((P.card - 3 : ℕ) : ℤ) = (P.card : ℤ) - 3 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      have : ((∑ i ∈ N, tval i : ℕ) : ℤ) = ((P.card - 3 : ℕ) : ℤ) := by
        rw [hcast, Nat.cast_sum]
        exact hsum_t_cast
      exact_mod_cast this
    have hsumOq : ∑ i ∈ O, q i = 0 := by
      have hOempty : O = ∅ := Finset.card_eq_zero.mp hO0
      rw [hOempty]
      simp
    have hqsum_abs : (∑ i ∈ N, q i) + (∑ j ∈ P, q j) = 0 := by
      have hz := hqsplit_zero
      rw [hsumOq, zero_add] at hz
      exact hz
    have hpair_abs : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
        q i + q j ∉ Asum P q (tval i + tval j + 1) := by
      intro i hi j hj hij
      exact good_no_pair s f q hgood N P hNs hPs hdisjNP
        (fun x hx => hPf x hx) (by omega) tval hneg i j hi hj hij
    exact S2_impossible N hN6 (fun i => q i) P q hPge4 tval hsum_t hqsum_abs hpair_abs

end KLNNec


namespace KLNSuff

abbrev G := Fin 2 → ZMod 2

def enc (r : Fin 4) : G := fun k =>
  if k = 0 then ((r.val % 2 : ℕ) : ZMod 2) else ((r.val / 2 % 2 : ℕ) : ZMod 2)

def fin4 (n : ℕ) : Fin 4 := ⟨n % 4, Nat.mod_lt n (by norm_num)⟩

def res4 (a : ℤ) : Fin 4 :=
  ⟨(a % 4).toNat, by
    have h1 : 0 ≤ a % 4 := Int.emod_nonneg a (by norm_num)
    have h2 : a % 4 < 4 := Int.emod_lt_of_pos a (by norm_num)
    omega⟩

lemma enc_injective : Function.Injective enc := by decide
lemma enc_zero : enc 0 = 0 := by decide
lemma enc_one_ne_zero : enc 1 ≠ 0 := by decide
lemma enc_two_ne_zero : enc 2 ≠ 0 := by decide
lemma enc_three_ne_zero : enc 3 ≠ 0 := by decide
lemma enc_one_ne_two : enc 1 ≠ enc 2 := by decide
lemma enc_one_ne_three : enc 1 ≠ enc 3 := by decide
lemma enc_two_ne_three : enc 2 ≠ enc 3 := by decide
lemma enc_one_add_one : enc 1 + enc 1 = 0 := by decide
lemma enc_two_add_two : enc 2 + enc 2 = 0 := by decide
lemma enc_three_add_three : enc 3 + enc 3 = 0 := by decide
lemma enc_one_add_two : enc 1 + enc 2 = enc 3 := by decide
lemma enc_one_add_three : enc 1 + enc 3 = enc 2 := by decide
lemma enc_two_add_three : enc 2 + enc 3 = enc 1 := by decide
lemma enc_one_add_two_add_three : enc 1 + enc 2 + enc 3 = 0 := by decide

lemma g_add_self (g : G) : g + g = 0 := by
  funext k
  exact CharTwo.add_self_eq_zero (g k)

lemma res4_val (a : ℤ) : (res4 a).val = (a % 4).toNat := rfl

lemma res4_val_int (a : ℤ) : ((res4 a).val : ℤ) = a % 4 := by
  rw [res4_val]
  have h1 : 0 ≤ a % 4 := Int.emod_nonneg a (by norm_num)
  have h2 : a % 4 < 4 := Int.emod_lt_of_pos a (by norm_num)
  omega

lemma int_sum_emod {ι : Type} (s : Finset ι) (g : ι → ℤ) (n : ℤ) :
    (∑ i ∈ s, g i) % n = (∑ i ∈ s, (g i % n)) % n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rw [Int.add_emod]
      rw [ih]
      rw [← Int.add_emod]
      simp

lemma fin4_eq_res4_of_mod_eq (n : ℕ) (a : ℤ) (h : (n : ℤ) % 4 = a % 4) :
    fin4 n = res4 a := by
  apply Fin.ext
  change n % 4 = (a % 4).toNat
  have h1 : 0 ≤ a % 4 := Int.emod_nonneg a (by norm_num)
  have h2 : a % 4 < 4 := Int.emod_lt_of_pos a (by norm_num)
  have h3 : ((n % 4 : ℕ) : ℤ) = (a % 4).toNat := by
    rw [← h]
    omega
  exact_mod_cast h3

lemma exists_zero_sum_proper_of_four_le {ι : Type} [DecidableEq ι]
    (s : Finset ι) (q : ι → G) (hcard : 4 ≤ s.card) :
    ∃ t, t ⊆ s ∧ t.Nonempty ∧ t ≠ s ∧ ∑ i ∈ t, q i = 0 := by
  classical
  by_cases h0 : ∃ i ∈ s, q i = 0
  · obtain ⟨i, hi, hqi⟩ := h0
    refine ⟨{i}, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp at hx
      subst hx
      exact hi
    · simp
    · intro h
      have hc : s.card = 1 := by rw [← h]; simp
      omega
    · simp [hqi]
  · have hnonzero : ∀ i ∈ s, q i ≠ 0 := by
      intro i hi hqi
      exact h0 ⟨i, hi, hqi⟩
    let T : Finset G := Finset.univ.erase 0
    have hTcard : T.card = 3 := by decide
    have hmaps : Set.MapsTo q (↑s : Set ι) (↑T : Set G) := by
      intro i hi
      simp only [T, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      exact hnonzero i hi
    have hclt : T.card < s.card := by omega
    obtain ⟨x, hx, y, hy, hxy, hqxy⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hclt hmaps
    refine ⟨{x, y}, ?_, ?_, ?_, ?_⟩
    · intro z hz
      simp at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    · simp
    · intro h
      have hc : s.card = 2 := by rw [← h]; simp [hxy]
      omega
    · rw [Finset.sum_pair hxy, hqxy, g_add_self]

theorem allzero_iff {ι : Type} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty) :
    (∃ q : ι → G, (∑ i ∈ s, q i) = 0 ∧
      ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, q i) = 0 → t = s) ↔ s.card ≤ 3 := by
  constructor
  · rintro ⟨q, htot, hgood⟩
    by_contra hle3
    have hcard : 4 ≤ s.card := by omega
    obtain ⟨t, hts, htne, htneq, hsum⟩ :=
      exists_zero_sum_proper_of_four_le s q hcard
    exact htneq (hgood t hts htne hsum)
  · intro hle3
    have hpos : 0 < s.card := Finset.card_pos.mpr hs
    have hcases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
    rcases hcases with hc1 | hc2 | hc3
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
      refine ⟨fun _ => 0, ?_, ?_⟩
      · simp
      · intro t ht hne _
        rcases Finset.subset_singleton_iff.mp ht with rfl | rfl
        · exact absurd hne (by simp)
        · rfl
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
      let q : ι → G := fun i => if i = a then enc 1 else if i = b then enc 1 else 0
      refine ⟨q, ?_, ?_⟩
      · rw [Finset.sum_pair hab]
        simp [q, hab, enc_one_add_one]
      · intro t ht hne hzero
        by_cases hts : t = {a, b}
        · exact hts
        · exfalso
          have hproper : t ⊂ ({a, b} : Finset ι) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨ht, hts⟩
          have hcardlt : t.card < 2 := by
            have := Finset.card_lt_card hproper
            simp [hab] at this
            omega
          have htpos : 0 < t.card := Finset.card_pos.mpr hne
          have htc1 : t.card = 1 := by omega
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp htc1
          have hxab : x ∈ ({a, b} : Finset ι) := ht (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxab
          have hqne : q x ≠ 0 := by
            rcases hxab with hxa | hxb
            · rw [hxa]; simp [q, enc_one_ne_zero]
            · rw [hxb]; simp [q, hab.symm, enc_one_ne_zero]
          simp only [Finset.sum_singleton] at hzero
          exact hqne hzero
    · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc3
      let q : ι → G := fun i =>
        if i = a then enc 1 else if i = b then enc 2 else if i = c then enc 3 else 0
      refine ⟨q, ?_, ?_⟩
      · have hqa : q a = enc 1 := by simp [q]
        have hqb : q b = enc 2 := by simp [q, hab.symm]
        have hqc : q c = enc 3 := by simp [q, hac.symm, hbc.symm]
        rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
          Finset.sum_singleton, hqa, hqb, hqc, ← add_assoc, enc_one_add_two_add_three]
      · intro t ht hne hzero
        by_cases hts : t = {a, b, c}
        · exact hts
        · exfalso
          have hproper : t ⊂ ({a, b, c} : Finset ι) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨ht, hts⟩
          have hcardlt : t.card < 3 := by
            have := Finset.card_lt_card hproper
            simp [hab, hac, hbc] at this
            omega
          have htpos : 0 < t.card := Finset.card_pos.mpr hne
          have htc : t.card = 1 ∨ t.card = 2 := by omega
          rcases htc with htc1 | htc2
          · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp htc1
            have hx : x ∈ ({a, b, c} : Finset ι) := ht (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            have hqa : q a = enc 1 := by simp [q]
            have hqb : q b = enc 2 := by simp [q, hab.symm]
            have hqc : q c = enc 3 := by simp [q, hac.symm, hbc.symm]
            have hqne : q x ≠ 0 := by
              rcases hx with hxa | hxb | hxc
              · rw [hxa, hqa]; exact enc_one_ne_zero
              · rw [hxb, hqb]; exact enc_two_ne_zero
              · rw [hxc, hqc]; exact enc_three_ne_zero
            simp only [Finset.sum_singleton] at hzero
            exact hqne hzero
          · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp htc2
            have hx : x ∈ ({a, b, c} : Finset ι) := ht (by simp)
            have hy : y ∈ ({a, b, c} : Finset ι) := ht (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            have hqa : q a = enc 1 := by simp [q]
            have hqb : q b = enc 2 := by simp [q, hab.symm]
            have hqc : q c = enc 3 := by simp [q, hac.symm, hbc.symm]
            rw [Finset.sum_pair hxy] at hzero
            have hpairne : q x + q y ≠ 0 := by
              rcases hx with hxa | hxb | hxc
              · rcases hy with hya | hyb | hyc
                · exfalso; exact hxy (by rw [hxa, hya])
                · rw [hxa, hyb, hqa, hqb]; exact enc_one_add_two ▸ enc_three_ne_zero
                · rw [hxa, hyc, hqa, hqc]; exact enc_one_add_three ▸ enc_two_ne_zero
              · rcases hy with hya | hyb | hyc
                · rw [hxb, hya, hqb, hqa]; rw [add_comm]; exact enc_one_add_two ▸ enc_three_ne_zero
                · exfalso; exact hxy (by rw [hxb, hyb])
                · rw [hxb, hyc, hqb, hqc]; exact enc_two_add_three ▸ enc_one_ne_zero
              · rcases hy with hya | hyb | hyc
                · rw [hxc, hya, hqc, hqa]; rw [add_comm]; exact enc_one_add_three ▸ enc_two_ne_zero
                · rw [hxc, hyb, hqc, hqb]; rw [add_comm]; exact enc_two_add_three ▸ enc_one_ne_zero
                · exfalso; exact hxy (by rw [hxc, hyc])
            exact hpairne hzero

lemma pair_sum_zero_iff {ι : Type} (s : Finset ι) (f : ι → ℤ) (q : ι → G) :
    (∑ i ∈ s, (f i, q i)) = 0 ↔ (∑ i ∈ s, f i) = 0 ∧ (∑ i ∈ s, q i) = 0 := by
  constructor
  · intro h
    have hfst := congrArg Prod.fst h
    have hsnd := congrArg Prod.snd h
    rw [Prod.fst_sum] at hfst
    rw [Prod.snd_sum] at hsnd
    simp at hfst hsnd
    exact ⟨hfst, hsnd⟩
  · rintro ⟨hf, hq⟩
    apply Prod.ext
    · rw [Prod.fst_sum]; exact hf
    · rw [Prod.snd_sum]; exact hq

lemma mem_neg_or_pos {ι : Type} (s : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ s, f i ≠ 0) {i : ι} (hi : i ∈ s) :
    i ∈ s.filter (fun i => f i < 0) ∨ i ∈ s.filter (fun i => 0 < f i) := by
  have h := lt_or_gt_of_ne (hnz i hi)
  rcases h with hlt | hgt
  · exact Or.inl (Finset.mem_filter.mpr ⟨hi, hlt⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨hi, hgt⟩)

lemma disjoint_neg_pos {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    Disjoint (s.filter (fun i => f i < 0)) (s.filter (fun i => 0 < f i)) := by
  rw [Finset.disjoint_left]
  intro i hiN hiP
  have hN := Finset.mem_filter.mp hiN
  have hP := Finset.mem_filter.mp hiP
  omega

lemma sum_s_eq_neg_add_pos {ι : Type} (s : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ s, f i ≠ 0) :
    (∑ i ∈ s.filter (fun i => f i < 0), f i) +
      (∑ i ∈ s.filter (fun i => 0 < f i), f i) = ∑ i ∈ s, f i := by
  classical
  have hs : s = (s.filter (fun i => f i < 0)) ∪ (s.filter (fun i => 0 < f i)) := by
    apply Finset.ext
    intro i
    constructor
    · intro hi
      exact Finset.mem_union.mpr (mem_neg_or_pos s f hnz hi)
    · intro hi
      rw [Finset.mem_union] at hi
      rcases hi with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
  calc (∑ i ∈ s.filter (fun i => f i < 0), f i) +
      (∑ i ∈ s.filter (fun i => 0 < f i), f i)
      = ∑ i ∈ (s.filter (fun i => f i < 0)) ∪ (s.filter (fun i => 0 < f i)), f i :=
        (Finset.sum_union (disjoint_neg_pos s f)).symm
    _ = ∑ i ∈ s, f i := by rw [← hs]

lemma good_of_neg_small {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) (q : ι → G)
    (hs : s.Nonempty)
    (hnz : ∀ i ∈ s, f i ≠ 0)
    (hsum : ∑ i ∈ s, f i = 0)
    (hqpos : ∀ i ∈ s, 0 < f i → q i = 0)
    (hqtot : ∑ i ∈ s.filter (fun i => f i < 0), q i = 0)
    (hqproper : ∀ U, U ⊆ s.filter (fun i => f i < 0) → U.Nonempty →
      U ≠ s.filter (fun i => f i < 0) → ∑ i ∈ U, q i ≠ 0) :
    (∑ i ∈ s, (f i, q i)) = 0 ∧
      ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (f i, q i)) = 0 → t = s := by
  classical
  set Neg : Finset ι := s.filter (fun i => f i < 0)
  set Pos : Finset ι := s.filter (fun i => 0 < f i)
  have hdisj : Disjoint Neg Pos := disjoint_neg_pos s f
  have hs_union : s = Neg ∪ Pos := by
    apply Finset.ext
    intro i
    constructor
    · intro hi
      exact Finset.mem_union.mpr (mem_neg_or_pos s f hnz hi)
    · intro hi
      rw [Finset.mem_union] at hi
      rcases hi with h | h
      · have h' : i ∈ s.filter (fun i => f i < 0) := h
        exact (Finset.mem_filter.mp h').1
      · have h' : i ∈ s.filter (fun i => 0 < f i) := h
        exact (Finset.mem_filter.mp h').1
  have hs_sum : (∑ i ∈ Neg, f i) + (∑ i ∈ Pos, f i) = 0 := by
    have h := sum_s_eq_neg_add_pos s f hnz
    rwa [hsum] at h
  have hqpos_zero : ∀ i ∈ Pos, q i = 0 := by
    intro i hi
    have hi' : i ∈ s.filter (fun i => 0 < f i) := hi
    exact hqpos i (Finset.mem_filter.mp hi').1 (Finset.mem_filter.mp hi').2
  have hqPosZero : (∑ i ∈ Pos, q i) = 0 :=
    Finset.sum_eq_zero (fun i hi => hqpos_zero i hi)
  have hqtot_s : (∑ i ∈ s, q i) = 0 := by
    have hq_union : (∑ i ∈ s, q i) = (∑ i ∈ Neg, q i) + (∑ i ∈ Pos, q i) := by
      rw [hs_union, Finset.sum_union hdisj]
    have hqN : (∑ i ∈ Neg, q i) = 0 := hqtot
    rw [hq_union, hqN, hqPosZero, add_zero]
  refine ⟨(pair_sum_zero_iff s f q).mpr ⟨hsum, hqtot_s⟩, ?_⟩
  intro t ht hne hpairt
  rcases (pair_sum_zero_iff t f q).mp hpairt with ⟨hft, hqt⟩
  set A : Finset ι := t ∩ Neg
  set B : Finset ι := t ∩ Pos
  have hA_sub_Neg : A ⊆ Neg := Finset.inter_subset_right
  have hB_sub_Pos : B ⊆ Pos := Finset.inter_subset_right
  have htAB : t = A ∪ B := by
    apply Finset.ext
    intro i
    constructor
    · intro hi
      have his : i ∈ s := ht hi
      have hmem := mem_neg_or_pos s f hnz his
      rw [Finset.mem_union]
      rcases hmem with hnegm | hposm
      · left
        rw [Finset.mem_inter]
        exact ⟨hi, hnegm⟩
      · right
        rw [Finset.mem_inter]
        exact ⟨hi, hposm⟩
    · intro hi
      rw [Finset.mem_union] at hi
      rcases hi with hA | hB
      · exact (Finset.mem_inter.mp hA).1
      · exact (Finset.mem_inter.mp hB).1
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have hiN : i ∈ Neg := (Finset.mem_inter.mp hiA).2
    have hiP : i ∈ Pos := (Finset.mem_inter.mp hiB).2
    exact (Finset.disjoint_left.mp hdisj) hiN hiP
  have hft_decomp : (∑ i ∈ A, f i) + (∑ i ∈ B, f i) = 0 := by
    have h : (∑ i ∈ A ∪ B, f i) = (∑ i ∈ A, f i) + (∑ i ∈ B, f i) :=
      Finset.sum_union hdisjAB
    rw [← htAB] at h
    omega
  have hqBzero : (∑ i ∈ B, q i) = 0 :=
    Finset.sum_eq_zero (fun i hi => hqpos_zero i (Finset.mem_inter.mp hi).2)
  have hqt_eq_A : (∑ i ∈ t, q i) = (∑ i ∈ A, q i) := by
    have h : (∑ i ∈ A ∪ B, q i) = (∑ i ∈ A, q i) + (∑ i ∈ B, q i) :=
      Finset.sum_union hdisjAB
    rw [← htAB] at h
    rw [h, hqBzero, add_zero]
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hAeq
    have htB : t = B := by
      rw [htAB, hAeq, Finset.empty_union]
    have hBne : B.Nonempty := by
      rw [htB] at hne
      exact hne
    have hBpos : 0 < (∑ i ∈ B, f i) := by
      apply Finset.sum_pos
      · intro i hi
        have hiP : i ∈ Pos := (Finset.mem_inter.mp hi).2
        have hiP' : i ∈ s.filter (fun i => 0 < f i) := hiP
        exact (Finset.mem_filter.mp hiP').2
      · exact hBne
    have hzeroB : (∑ i ∈ B, f i) = 0 := by
      rw [← htB]
      exact hft
    omega
  have hANeg : A = Neg := by
    by_contra hAneq
    have hqA_ne : (∑ i ∈ A, q i) ≠ 0 := by
      apply hqproper A
      · have : A ⊆ s.filter (fun i => f i < 0) := hA_sub_Neg
        exact this
      · exact hAne
      · exact hAneq
    have hqA0 : (∑ i ∈ A, q i) = 0 := by
      rw [← hqt_eq_A]
      exact hqt
    exact hqA_ne hqA0
  have hBsubPos : B ⊆ Pos := hB_sub_Pos
  have hBPos : B = Pos := by
    by_contra hBneq
    have hnotsub : ¬ Pos ⊆ B := by
      intro hsub
      exact hBneq (Finset.Subset.antisymm hBsubPos hsub)
    have hdiffne : (Pos \ B).Nonempty := Finset.sdiff_nonempty.mpr hnotsub
    rcases hdiffne with ⟨i, hi⟩
    have hiP : i ∈ Pos := (Finset.mem_sdiff.mp hi).1
    have hiNB : i ∉ B := (Finset.mem_sdiff.mp hi).2
    have hiP' : i ∈ s.filter (fun i => 0 < f i) := hiP
    have hfi : 0 < f i := (Finset.mem_filter.mp hiP').2
    have hBlt : (∑ i ∈ B, f i) < (∑ i ∈ Pos, f i) := by
      apply Finset.sum_lt_sum_of_subset hBsubPos hiP hiNB hfi
      intro j hjP hjNB
      have hjP' : j ∈ s.filter (fun j => 0 < f j) := hjP
      have hfj : 0 < f j := (Finset.mem_filter.mp hjP').2
      omega
    have hfdecomp' : (∑ i ∈ Neg, f i) + (∑ i ∈ B, f i) = 0 := by
      rw [← hANeg]
      exact hft_decomp
    have hEq : (∑ i ∈ B, f i) = (∑ i ∈ Pos, f i) := by
      omega
    omega
  calc t = A ∪ B := htAB
    _ = Neg ∪ B := by rw [hANeg]
    _ = Neg ∪ Pos := by rw [hBPos]
    _ = s := hs_union.symm

lemma exists_small_labeling {ι : Type} [DecidableEq ι] (A : Finset ι)
    (hA : A.Nonempty) (hcard : A.card ≤ 3) :
    ∃ q : ι → G, (∀ i, i ∉ A → q i = 0) ∧
      (∑ i ∈ A, q i) = 0 ∧
      ∀ U, U ⊆ A → U.Nonempty → U ≠ A → (∑ i ∈ U, q i) ≠ 0 := by
  have hpos : 0 < A.card := Finset.card_pos.mpr hA
  have hcases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
  rcases hcases with hc1 | hc2 | hc3
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · intro i hi
      simp
    · simp
    · intro U hU hUne hUneA
      rcases Finset.subset_singleton_iff.mp hU with rfl | rfl
      · exact absurd hUne (by simp)
      · exact absurd rfl hUneA
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
    let q : ι → G := fun i => if i = a then enc 1 else if i = b then enc 1 else 0
    refine ⟨q, ?_, ?_, ?_⟩
    · intro i hi
      have hia : i ≠ a := by
        intro h; apply hi; simp [h]
      have hib : i ≠ b := by
        intro h; apply hi; simp [h]
      simp [q, hia, hib]
    · rw [Finset.sum_pair hab]
      simp [q, enc_one_add_one]
    · intro U hU hUne hUneA
      have hproper : U ⊂ ({a, b} : Finset ι) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hU, hUneA⟩
      have hcardlt : U.card < 2 := by
        have := Finset.card_lt_card hproper
        simp [hab] at this
        omega
      have hUpos : 0 < U.card := Finset.card_pos.mpr hUne
      have hUc1 : U.card = 1 := by omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hUc1
      have hxab : x ∈ ({a, b} : Finset ι) := hU (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxab
      have hqne : q x ≠ 0 := by
        rcases hxab with hxa | hxb
        · rw [hxa]; simp [q, enc_one_ne_zero]
        · rw [hxb]; simp [q, hab.symm, enc_one_ne_zero]
      simp only [Finset.sum_singleton]
      exact hqne
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc3
    let q : ι → G := fun i =>
      if i = a then enc 1 else if i = b then enc 2 else if i = c then enc 3 else 0
    have hqa : q a = enc 1 := by simp [q]
    have hqb : q b = enc 2 := by simp [q, hab.symm]
    have hqc : q c = enc 3 := by simp [q, hac.symm, hbc.symm]
    refine ⟨q, ?_, ?_, ?_⟩
    · intro i hi
      have hia : i ≠ a := by
        intro h; apply hi; simp [h]
      have hib : i ≠ b := by
        intro h; apply hi; simp [h]
      have hic : i ≠ c := by
        intro h; apply hi; simp [h]
      simp [q, hia, hib, hic]
    · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton, hqa, hqb, hqc, ← add_assoc, enc_one_add_two_add_three]
    · intro U hU hUne hUneA
      have hproper : U ⊂ ({a, b, c} : Finset ι) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hU, hUneA⟩
      have hcardlt : U.card < 3 := by
        have := Finset.card_lt_card hproper
        simp [hab, hac, hbc] at this
        omega
      have hUpos : 0 < U.card := Finset.card_pos.mpr hUne
      have hUc : U.card = 1 ∨ U.card = 2 := by omega
      rcases hUc with hUc1 | hUc2
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hUc1
        have hx : x ∈ ({a, b, c} : Finset ι) := hU (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        have hqne : q x ≠ 0 := by
          rcases hx with hxa | hxb | hxc
          · rw [hxa, hqa]; exact enc_one_ne_zero
          · rw [hxb, hqb]; exact enc_two_ne_zero
          · rw [hxc, hqc]; exact enc_three_ne_zero
        simp only [Finset.sum_singleton]
        exact hqne
      · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hUc2
        have hx : x ∈ ({a, b, c} : Finset ι) := hU (by simp)
        have hy : y ∈ ({a, b, c} : Finset ι) := hU (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rw [Finset.sum_pair hxy]
        have hpairne : q x + q y ≠ 0 := by
          rcases hx with hxa | hxb | hxc
          · rcases hy with hya | hyb | hyc
            · exfalso; exact hxy (by rw [hxa, hya])
            · rw [hxa, hyb, hqa, hqb]; exact enc_one_add_two ▸ enc_three_ne_zero
            · rw [hxa, hyc, hqa, hqc]; exact enc_one_add_three ▸ enc_two_ne_zero
          · rcases hy with hya | hyb | hyc
            · rw [hxb, hya, hqb, hqa]; rw [add_comm]; exact enc_one_add_two ▸ enc_three_ne_zero
            · exfalso; exact hxy (by rw [hxb, hyb])
            · rw [hxb, hyc, hqb, hqc]; exact enc_two_add_three ▸ enc_one_ne_zero
          · rcases hy with hya | hyb | hyc
            · rw [hxc, hya, hqc, hqa]; rw [add_comm]; exact enc_one_add_three ▸ enc_two_ne_zero
            · rw [hxc, hyb, hqc, hqb]; rw [add_comm]; exact enc_two_add_three ▸ enc_one_ne_zero
            · exfalso; exact hxy (by rw [hxc, hyc])
        exact hpairne

lemma good_of_pos_small {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) (q : ι → G)
    (hs : s.Nonempty)
    (hnz : ∀ i ∈ s, f i ≠ 0)
    (hsum : ∑ i ∈ s, f i = 0)
    (hqneg : ∀ i ∈ s, f i < 0 → q i = 0)
    (hqtot : ∑ i ∈ s.filter (fun i => 0 < f i), q i = 0)
    (hqproper : ∀ U, U ⊆ s.filter (fun i => 0 < f i) → U.Nonempty →
      U ≠ s.filter (fun i => 0 < f i) → ∑ i ∈ U, q i ≠ 0) :
    (∑ i ∈ s, (f i, q i)) = 0 ∧
      ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (f i, q i)) = 0 → t = s := by
  classical
  have hfilter : s.filter (fun i => -f i < 0) = s.filter (fun i => 0 < f i) := by
    apply Finset.filter_congr
    intro i hi
    omega
  have hneg := good_of_neg_small s (fun i => -f i) q hs
    (by
      intro i hi h
      have hfi := hnz i hi
      omega)
    (by
      rw [Finset.sum_neg_distrib, hsum]
      simp)
    (by
      intro i hi hpos
      exact hqneg i hi (by omega))
    (by
      rw [hfilter]
      exact hqtot)
    (by
      intro U hU hUne hUneA
      rw [hfilter] at hU
      have hUneA' : U ≠ s.filter (fun i => 0 < f i) := by
        intro h; exact hUneA (by rw [hfilter, h])
      exact hqproper U hU hUne hUneA')
  obtain ⟨htot, hgood⟩ := hneg
  constructor
  · apply (pair_sum_zero_iff s f q).mpr
    constructor
    · have h1 := (pair_sum_zero_iff s (fun i => -f i) q).mp htot |>.1
      rw [Finset.sum_neg_distrib] at h1
      omega
    · exact (pair_sum_zero_iff s (fun i => -f i) q).mp htot |>.2
  · intro t ht hne hpair
    rcases (pair_sum_zero_iff t f q).mp hpair with ⟨hft, hqt⟩
    have hpairaf : (∑ i ∈ t, ((-f i), q i)) = 0 := by
      apply (pair_sum_zero_iff t (fun i => -f i) q).mpr
      constructor
      · rw [Finset.sum_neg_distrib, hft]
        simp
      · exact hqt
    exact hgood t ht hne hpairaf

lemma neg_nonempty {ι : Type} (s : Finset ι) (f : ι → ℤ)
    (hs : s.Nonempty) (hnz : ∀ i ∈ s, f i ≠ 0) (hsum : ∑ i ∈ s, f i = 0) :
    (s.filter (fun i => f i < 0)).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hEmpty
  have hpos : ∀ i ∈ s, 0 < f i := by
    intro i hi
    have hm := mem_neg_or_pos s f hnz hi
    rcases hm with hN | hP
    · rw [hEmpty] at hN
      exact absurd hN (by simp)
    · exact (Finset.mem_filter.mp hP).2
  have h := Finset.sum_pos hpos hs
  omega

lemma pos_nonempty {ι : Type} (s : Finset ι) (f : ι → ℤ)
    (hs : s.Nonempty) (hnz : ∀ i ∈ s, f i ≠ 0) (hsum : ∑ i ∈ s, f i = 0) :
    (s.filter (fun i => 0 < f i)).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hEmpty
  have hneg : ∀ i ∈ s, f i < 0 := by
    intro i hi
    have hm := mem_neg_or_pos s f hnz hi
    rcases hm with hN | hP
    · exact (Finset.mem_filter.mp hN).2
    · rw [hEmpty] at hP
      exact absurd hP (by simp)
  have h := Finset.sum_neg hneg hs
  omega

lemma nozero_case_neg_le3 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (hs : s.Nonempty) (hnz : ∀ i ∈ s, f i ≠ 0) (hsum : ∑ i ∈ s, f i = 0)
    (hle3 : (s.filter (fun i => f i < 0)).card ≤ 3) :
    ∃ q : ι → G, (∑ i ∈ s, (f i, q i)) = 0 ∧
      ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (f i, q i)) = 0 → t = s := by
  classical
  set Neg : Finset ι := s.filter (fun i => f i < 0)
  set Pos : Finset ι := s.filter (fun i => 0 < f i)
  have hNegne : Neg.Nonempty := neg_nonempty s f hs hnz hsum
  obtain ⟨q, hqzero, hqtot, hqproper⟩ := exists_small_labeling Neg hNegne hle3
  refine ⟨q, ?_⟩
  apply good_of_neg_small s f q hs hnz hsum
  · intro i hi hpos
    have hnotmem : i ∉ Neg := by
      intro h
      have h' : i ∈ s.filter (fun i => f i < 0) := h
      have hneg := (Finset.mem_filter.mp h').2
      omega
    exact hqzero i hnotmem
  · exact hqtot
  · intro U hU hUne hUneA
    exact hqproper U hU hUne hUneA

lemma nozero_case_pos_le3 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (hs : s.Nonempty) (hnz : ∀ i ∈ s, f i ≠ 0) (hsum : ∑ i ∈ s, f i = 0)
    (hle3 : (s.filter (fun i => 0 < f i)).card ≤ 3) :
    ∃ q : ι → G, (∑ i ∈ s, (f i, q i)) = 0 ∧
      ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (f i, q i)) = 0 → t = s := by
  classical
  set Neg : Finset ι := s.filter (fun i => f i < 0)
  set Pos : Finset ι := s.filter (fun i => 0 < f i)
  have hPosne : Pos.Nonempty := pos_nonempty s f hs hnz hsum
  obtain ⟨q, hqzero, hqtot, hqproper⟩ := exists_small_labeling Pos hPosne hle3
  refine ⟨q, ?_⟩
  apply good_of_pos_small s f q hs hnz hsum
  · intro i hi hneg
    have hnotmem : i ∉ Pos := by
      intro h
      have h' : i ∈ s.filter (fun i => 0 < f i) := h
      have hpos := (Finset.mem_filter.mp h').2
      omega
    exact hqzero i hnotmem
  · exact hqtot
  · intro U hU hUne hUneA
    exact hqproper U hU hUne hUneA

def h1 (r : Fin 4) : G := enc (fin4 (r.val + 1))
def h2 (r : Fin 4) : G := enc (fin4 (2 + r.val / 2))
def h5o (r : Fin 4) : G := enc (fin4 (r.val / 2))

def oddNat (r : Fin 4) : ℕ := if r = 1 ∨ r = 3 then 1 else 0
def target2 (T : ℕ) : G := enc (fin4 ((T % 4) / 2))

def rodd (u : Fin 2) : Fin 4 := if u = 0 then 1 else 3
def reven (u : Fin 2) : Fin 4 := if u = 0 then 0 else 2

def bsumG4 (f0 f1 f2 f3 : G) (b0 b1 b2 b3 : Bool) : G :=
  (if b0 then f0 else 0) + (if b1 then f1 else 0) +
  (if b2 then f2 else 0) + (if b3 then f3 else 0)

def bsumN4 (n0 n1 n2 n3 : ℕ) (b0 b1 b2 b3 : Bool) : ℕ :=
  (if b0 then n0 else 0) + (if b1 then n1 else 0) +
  (if b2 then n2 else 0) + (if b3 then n3 else 0)

def bsumG5 (f0 f1 f2 f3 f4 : G) (b0 b1 b2 b3 b4 : Bool) : G :=
  (if b0 then f0 else 0) + (if b1 then f1 else 0) +
  (if b2 then f2 else 0) + (if b3 then f3 else 0) + (if b4 then f4 else 0)

def bsumN5 (n0 n1 n2 n3 n4 : ℕ) (b0 b1 b2 b3 b4 : Bool) : ℕ :=
  (if b0 then n0 else 0) + (if b1 then n1 else 0) +
  (if b2 then n2 else 0) + (if b3 then n3 else 0) + (if b4 then n4 else 0)

lemma check_x1_total :
    ∀ a b c d : Fin 4,
      oddNat a + oddNat b + oddNat c + oddNat d = 3 →
      h1 a + h1 b + h1 c + h1 d =
        enc (fin4 (a.val + b.val + c.val + d.val)) := by
  decide

lemma check_x1_sub :
    ∀ a b c d : Fin 4,
      oddNat a + oddNat b + oddNat c + oddNat d = 3 →
      ∀ ba bb bc bd : Bool,
        (ba || bb || bc || bd) = true →
        (ba && bb && bc && bd) = false →
        bsumG4 (h1 a) (h1 b) (h1 c) (h1 d) ba bb bc bd ≠
          enc (fin4 (bsumN4 a.val b.val c.val d.val ba bb bc bd)) := by
  decide

lemma check_x2_total :
    ∀ a b c d : Fin 4,
      oddNat a = 1 → oddNat b = 1 → oddNat c = 1 → oddNat d = 1 →
      h2 a + h2 b + h2 c + h2 d =
        target2 (a.val + b.val + c.val + d.val) := by
  decide

lemma check_x2_sub_odd :
    ∀ a b c d : Fin 4,
      oddNat a = 1 → oddNat b = 1 → oddNat c = 1 → oddNat d = 1 →
      ∀ ba bb bc bd : Bool,
        (ba || bb || bc || bd) = true →
        (ba && bb && bc && bd) = false →
        bsumN4 a.val b.val c.val d.val ba bb bc bd % 2 = 1 →
          (bsumG4 (h2 a) (h2 b) (h2 c) (h2 d) ba bb bc bd ≠ 0 ∧
           bsumG4 (h2 a) (h2 b) (h2 c) (h2 d) ba bb bc bd ≠ enc 1) := by
  decide

lemma check_x2_sub_even :
    ∀ a b c d : Fin 4,
      oddNat a = 1 → oddNat b = 1 → oddNat c = 1 → oddNat d = 1 →
      ∀ ba bb bc bd : Bool,
        (ba || bb || bc || bd) = true →
        (ba && bb && bc && bd) = false →
        bsumN4 a.val b.val c.val d.val ba bb bc bd % 2 ≠ 1 →
          bsumG4 (h2 a) (h2 b) (h2 c) (h2 d) ba bb bc bd ≠
            target2 (bsumN4 a.val b.val c.val d.val ba bb bc bd) := by
  decide

lemma check_n5_total :
    ∀ u0 u1 u2 u3 v : Fin 2,
      h2 (rodd u0) + h5o (rodd u1) + h5o (rodd u2) + h5o (rodd u3) + h2 (reven v) =
        target2 ((rodd u0).val + (rodd u1).val + (rodd u2).val +
          (rodd u3).val + (reven v).val) := by
  decide

lemma check_n5_sub :
    ∀ u0 u1 u2 u3 v : Fin 2,
      ∀ b0 b1 b2 b3 b4 : Bool,
        (b0 || b1 || b2 || b3 || b4) = true →
        (b0 && b1 && b2 && b3 && b4) = false →
        bsumN5 (rodd u0).val (rodd u1).val (rodd u2).val (rodd u3).val (reven v).val
          b0 b1 b2 b3 b4 % 2 = 0 →
        bsumG5 (h2 (rodd u0)) (h5o (rodd u1)) (h5o (rodd u2))
            (h5o (rodd u3)) (h2 (reven v)) b0 b1 b2 b3 b4 ≠
          target2 (bsumN5 (rodd u0).val (rodd u1).val (rodd u2).val
            (rodd u3).val (reven v).val b0 b1 b2 b3 b4) := by
  decide


lemma res4_val_mod_two (a : ℤ) : (((res4 a).val : ℤ) % 2 = a % 2) := by
  rw [res4_val_int]
  omega

lemma fin4_sum_res4_eq_res4_sum {ι : Type} (U : Finset ι) (m : ι → ℤ) :
    fin4 (∑ i ∈ U, (res4 (m i)).val) = res4 (∑ i ∈ U, m i) := by
  apply fin4_eq_res4_of_mod_eq
  have hcast : (((∑ i ∈ U, (res4 (m i)).val : ℕ) : ℤ)) =
      ∑ i ∈ U, ((res4 (m i)).val : ℤ) := by
    push_cast
    rfl
  rw [hcast]
  have h1 : (∑ i ∈ U, ((res4 (m i)).val : ℤ)) % 4 =
      (∑ i ∈ U, (m i % 4)) % 4 := by
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact res4_val_int (m i)
  rw [h1]
  exact (int_sum_emod U m 4).symm

lemma nat_sum_res4_mod_two {ι : Type} (U : Finset ι) (m : ι → ℤ) :
    ((∑ i ∈ U, (res4 (m i)).val : ℕ) : ℤ) % 2 = (∑ i ∈ U, m i) % 2 := by
  have hcast : (((∑ i ∈ U, (res4 (m i)).val : ℕ) : ℤ)) =
      ∑ i ∈ U, ((res4 (m i)).val : ℤ) := by
    push_cast
    rfl
  rw [hcast]
  have h1 : (∑ i ∈ U, ((res4 (m i)).val : ℤ)) % 2 =
      (∑ i ∈ U, (m i % 2)) % 2 := by
    rw [int_sum_emod]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact res4_val_mod_two (m i)
  rw [h1]
  exact (int_sum_emod U m 2).symm

lemma nsmul_G_two (n : ℕ) (g : G) :
    n • g = if n % 2 = 0 then 0 else g := by
  induction n with
  | zero => simp
  | succ n ih =>
      change (Nat.succ n) • g = _
      rw [succ_nsmul, ih]
      have h2 : (2 : ℕ) • g = 0 := by
        rw [two_nsmul, g_add_self]
      by_cases h : n % 2 = 0
      · have h' : (Nat.succ n) % 2 ≠ 0 := by
          rw [Nat.succ_eq_add_one]
          omega
        simp [h, h']
      · have hn1 : n % 2 = 1 := by
          have := Nat.mod_lt n (by norm_num : 0 < 2)
          omega
        have h' : (Nat.succ n) % 2 = 0 := by
          rw [Nat.succ_eq_add_one]
          omega
        have hg : g + g = 0 := g_add_self g
        simp [hn1, h', hg]

lemma sum_const_G {ι : Type} (P : Finset ι) (g : G) :
    (∑ i ∈ P, g) = if P.card % 2 = 0 then 0 else g := by
  rw [Finset.sum_const, nsmul_G_two]

lemma sum_eq_bsumG4 {ι : Type} [DecidableEq ι] (U : Finset ι) (a b c d : ι) (g : ι → G)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hU : U ⊆ ({a, b, c, d} : Finset ι)) :
    ∑ i ∈ U, g i = bsumG4 (g a) (g b) (g c) (g d)
      (decide (a ∈ U)) (decide (b ∈ U)) (decide (c ∈ U)) (decide (d ∈ U)) := by
  have hUf : U = ({a, b, c, d} : Finset ι).filter (fun x => x ∈ U) := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      exact Finset.mem_filter.mpr ⟨hU hx, hx⟩
    · intro hx
      exact (Finset.mem_filter.mp hx).2
  rw [hUf, Finset.sum_filter]
  have hsum : (∑ x ∈ ({a, b, c, d} : Finset ι), if x ∈ U then g x else 0) =
      (if a ∈ U then g a else 0) + (if b ∈ U then g b else 0) +
      (if c ∈ U then g c else 0) + (if d ∈ U then g d else 0) := by
    rw [show ({a, b, c, d} : Finset ι) = insert a (insert b (insert c {d})) from rfl]
    rw [Finset.sum_insert (by simp [hab, hac, had]),
        Finset.sum_insert (by simp [hbc, hbd]),
        Finset.sum_insert (by simp [hcd]),
        Finset.sum_singleton]
    ring
  rw [hsum]
  simp [bsumG4]

lemma sum_eq_bsumN4 {ι : Type} [DecidableEq ι] (U : Finset ι) (a b c d : ι) (g : ι → ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hU : U ⊆ ({a, b, c, d} : Finset ι)) :
    ∑ i ∈ U, g i = bsumN4 (g a) (g b) (g c) (g d)
      (decide (a ∈ U)) (decide (b ∈ U)) (decide (c ∈ U)) (decide (d ∈ U)) := by
  have hUf : U = ({a, b, c, d} : Finset ι).filter (fun x => x ∈ U) := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      exact Finset.mem_filter.mpr ⟨hU hx, hx⟩
    · intro hx
      exact (Finset.mem_filter.mp hx).2
  rw [hUf, Finset.sum_filter]
  have hsum : (∑ x ∈ ({a, b, c, d} : Finset ι), if x ∈ U then g x else 0) =
      (if a ∈ U then g a else 0) + (if b ∈ U then g b else 0) +
      (if c ∈ U then g c else 0) + (if d ∈ U then g d else 0) := by
    rw [show ({a, b, c, d} : Finset ι) = insert a (insert b (insert c {d})) from rfl]
    rw [Finset.sum_insert (by simp [hab, hac, had]),
        Finset.sum_insert (by simp [hbc, hbd]),
        Finset.sum_insert (by simp [hcd]),
        Finset.sum_singleton]
    ring
  rw [hsum]
  simp [bsumN4]

lemma sum_eq_bsumG5 {ι : Type} [DecidableEq ι] (U : Finset ι)
    (a b c d e : ι) (g : ι → G)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hU : U ⊆ ({a, b, c, d, e} : Finset ι)) :
    ∑ i ∈ U, g i = bsumG5 (g a) (g b) (g c) (g d) (g e)
      (decide (a ∈ U)) (decide (b ∈ U)) (decide (c ∈ U))
      (decide (d ∈ U)) (decide (e ∈ U)) := by
  have hUf : U = ({a, b, c, d, e} : Finset ι).filter (fun x => x ∈ U) := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      exact Finset.mem_filter.mpr ⟨hU hx, hx⟩
    · intro hx
      exact (Finset.mem_filter.mp hx).2
  rw [hUf, Finset.sum_filter]
  have hsum : (∑ x ∈ ({a, b, c, d, e} : Finset ι), if x ∈ U then g x else 0) =
      (if a ∈ U then g a else 0) + (if b ∈ U then g b else 0) +
      (if c ∈ U then g c else 0) + (if d ∈ U then g d else 0) +
      (if e ∈ U then g e else 0) := by
    rw [show ({a, b, c, d, e} : Finset ι) =
      insert a (insert b (insert c (insert d {e}))) from rfl]
    rw [Finset.sum_insert (by simp [hab, hac, had, hae]),
        Finset.sum_insert (by simp [hbc, hbd, hbe]),
        Finset.sum_insert (by simp [hcd, hce]),
        Finset.sum_insert (by simp [hde]),
        Finset.sum_singleton]
    ring
  rw [hsum]
  simp [bsumG5]

lemma sum_eq_bsumN5 {ι : Type} [DecidableEq ι] (U : Finset ι)
    (a b c d e : ι) (g : ι → ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hU : U ⊆ ({a, b, c, d, e} : Finset ι)) :
    ∑ i ∈ U, g i = bsumN5 (g a) (g b) (g c) (g d) (g e)
      (decide (a ∈ U)) (decide (b ∈ U)) (decide (c ∈ U))
      (decide (d ∈ U)) (decide (e ∈ U)) := by
  have hUf : U = ({a, b, c, d, e} : Finset ι).filter (fun x => x ∈ U) := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      exact Finset.mem_filter.mpr ⟨hU hx, hx⟩
    · intro hx
      exact (Finset.mem_filter.mp hx).2
  rw [hUf, Finset.sum_filter]
  have hsum : (∑ x ∈ ({a, b, c, d, e} : Finset ι), if x ∈ U then g x else 0) =
      (if a ∈ U then g a else 0) + (if b ∈ U then g b else 0) +
      (if c ∈ U then g c else 0) + (if d ∈ U then g d else 0) +
      (if e ∈ U then g e else 0) := by
    rw [show ({a, b, c, d, e} : Finset ι) =
      insert a (insert b (insert c (insert d {e}))) from rfl]
    rw [Finset.sum_insert (by simp [hab, hac, had, hae]),
        Finset.sum_insert (by simp [hbc, hbd, hbe]),
        Finset.sum_insert (by simp [hcd, hce]),
        Finset.sum_insert (by simp [hde]),
        Finset.sum_singleton]
    ring
  rw [hsum]
  simp [bsumN5]


lemma enc_fin4_zero : enc (fin4 0) = 0 := by decide
lemma enc_fin4_one : enc (fin4 1) = enc 1 := by decide
lemma enc_fin4_two : enc (fin4 2) = enc 2 := by decide
lemma enc_fin4_three : enc (fin4 3) = enc 3 := by decide

lemma res4_two_mul_add (b k : ℕ) :
    res4 ((b : ℤ) + 2 * (k : ℤ)) = fin4 (b + 2 * (k % 2)) := by
  symm
  apply fin4_eq_res4_of_mod_eq
  omega

lemma pos_x1_sum {ι : Type} [DecidableEq ι] (P : Finset ι) (f : ι → ℤ)
    (hvals : ∀ i ∈ P, f i = 1 ∨ f i = 2)
    (hones : (P.filter (fun i => f i = 1)).card ≤ 1) :
    (∑ i ∈ P, (if f i = 1 then enc 1 else enc 2)) =
      enc (res4 (∑ i ∈ P, f i)) := by
  classical
  set P1 : Finset ι := P.filter (fun i => f i = 1)
  set P2 : Finset ι := P.filter (fun i => ¬ f i = 1)
  have hb_le : P1.card ≤ 1 := hones
  have hqP1 : ∀ i ∈ P1, (if f i = 1 then enc 1 else enc 2) = enc 1 := by
    intro i hi
    have hi' : i ∈ P.filter (fun i => f i = 1) := hi
    have hfi := (Finset.mem_filter.mp hi').2
    simp [hfi]
  have hqP2 : ∀ i ∈ P2, (if f i = 1 then enc 1 else enc 2) = enc 2 := by
    intro i hi
    have hi' : i ∈ P.filter (fun i => ¬ f i = 1) := hi
    have hPmem : i ∈ P := (Finset.mem_filter.mp hi').1
    have hne : ¬ f i = 1 := (Finset.mem_filter.mp hi').2
    have hcases := hvals i hPmem
    have hfi : f i = 2 := by
      rcases hcases with h1 | h2
      · exact absurd h1 hne
      · exact h2
    simp [hfi]
  have hqsplit := Finset.sum_filter_add_sum_filter_not P (fun i => f i = 1)
    (fun i => if f i = 1 then enc 1 else enc 2)
  have hq1 : (∑ i ∈ P1, (if f i = 1 then enc 1 else enc 2)) = P1.card • enc 1 := by
    calc (∑ i ∈ P1, (if f i = 1 then enc 1 else enc 2))
        = ∑ i ∈ P1, enc 1 := Finset.sum_congr rfl hqP1
      _ = P1.card • enc 1 := Finset.sum_const (enc 1)
  have hq2 : (∑ i ∈ P2, (if f i = 1 then enc 1 else enc 2)) = P2.card • enc 2 := by
    calc (∑ i ∈ P2, (if f i = 1 then enc 1 else enc 2))
        = ∑ i ∈ P2, enc 2 := Finset.sum_congr rfl hqP2
      _ = P2.card • enc 2 := Finset.sum_const (enc 2)
  have hqsum : (∑ i ∈ P, (if f i = 1 then enc 1 else enc 2)) =
      P1.card • enc 1 + P2.card • enc 2 := by
    rw [← hqsplit]
    rw [hq1, hq2]
  have hfsplit := Finset.sum_filter_add_sum_filter_not P (fun i => f i = 1) f
  have hf1 : (∑ i ∈ P1, f i) = (P1.card : ℤ) := by
    calc (∑ i ∈ P1, f i) = ∑ i ∈ P1, (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i ∈ P.filter (fun i => f i = 1) := hi
          exact (Finset.mem_filter.mp hi').2
      _ = (P1.card : ℤ) := by simp
  have hf2 : (∑ i ∈ P2, f i) = 2 * (P2.card : ℤ) := by
    calc (∑ i ∈ P2, f i) = ∑ i ∈ P2, (2 : ℤ) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i ∈ P.filter (fun i => ¬ f i = 1) := hi
          have hPmem : i ∈ P := (Finset.mem_filter.mp hi').1
          have hne : ¬ f i = 1 := (Finset.mem_filter.mp hi').2
          have hcases := hvals i hPmem
          rcases hcases with h1 | h2
          · exact absurd h1 hne
          · exact h2
      _ = 2 * (P2.card : ℤ) := by simp [mul_comm]
  have hTsum : (∑ i ∈ P, f i) = (P1.card : ℤ) + 2 * (P2.card : ℤ) := by
    rw [← hfsplit]
    rw [hf1, hf2]
  rw [hqsum, hTsum, res4_two_mul_add]
  rw [nsmul_G_two P1.card (enc 1), nsmul_G_two P2.card (enc 2)]
  have hb : P1.card = 0 ∨ P1.card = 1 := by omega
  have hk : P2.card % 2 = 0 ∨ P2.card % 2 = 1 := by
    have := Nat.mod_lt P2.card (by norm_num : 0 < 2)
    omega
  rcases hb with hb0 | hb1 <;> rcases hk with hk0 | hk1
  · rw [hb0, hk0]
    norm_num [enc_fin4_zero]
  · rw [hb0, hk1]
    norm_num [enc_fin4_two]
  · rw [hb1, hk0]
    norm_num [enc_fin4_one]
  · rw [hb1, hk1]
    norm_num [enc_fin4_three, enc_one_add_two]


lemma disjoint_inter_neg_pos {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) (t : Finset ι) :
    Disjoint (t ∩ s.filter (fun i => f i < 0)) (t ∩ s.filter (fun i => 0 < f i)) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  have hi1N : i ∈ s.filter (fun i => f i < 0) := (Finset.mem_inter.mp hi1).2
  have hi2P : i ∈ s.filter (fun i => 0 < f i) := (Finset.mem_inter.mp hi2).2
  exact (Finset.disjoint_left.mp (disjoint_neg_pos s f)) hi1N hi2P

lemma t_eq_inter_neg_union_inter_pos {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ s, f i ≠ 0) {t : Finset ι} (ht : t ⊆ s) :
    t = (t ∩ s.filter (fun i => f i < 0)) ∪ (t ∩ s.filter (fun i => 0 < f i)) := by
  apply Finset.ext
  intro i
  constructor
  · intro hi
    have his : i ∈ s := ht hi
    have hm := mem_neg_or_pos s f hnz his
    rw [Finset.mem_union]
    rcases hm with hN | hP
    · left
      exact Finset.mem_inter.mpr ⟨hi, hN⟩
    · right
      exact Finset.mem_inter.mpr ⟨hi, hP⟩
  · intro hi
    rw [Finset.mem_union] at hi
    rcases hi with h1 | h2
    · exact (Finset.mem_inter.mp h1).1
    · exact (Finset.mem_inter.mp h2).1

lemma sum_t_eq_inter_neg_add_inter_pos {ι : Type} [DecidableEq ι] {M : Type} [AddCommMonoid M]
    (s : Finset ι) (f : ι → ℤ) (g : ι → M)
    (hnz : ∀ i ∈ s, f i ≠ 0) {t : Finset ι} (ht : t ⊆ s) :
    (∑ i ∈ t, g i) =
      (∑ i ∈ t ∩ s.filter (fun i => f i < 0), g i) +
      (∑ i ∈ t ∩ s.filter (fun i => 0 < f i), g i) := by
  have htu := t_eq_inter_neg_union_inter_pos s f hnz ht
  calc (∑ i ∈ t, g i)
      = ∑ i ∈ (t ∩ s.filter (fun i => f i < 0)) ∪
          (t ∩ s.filter (fun i => 0 < f i)), g i := by
          conv_lhs => rw [htu]
    _ = (∑ i ∈ t ∩ s.filter (fun i => f i < 0), g i) +
        (∑ i ∈ t ∩ s.filter (fun i => 0 < f i), g i) :=
        Finset.sum_union (disjoint_inter_neg_pos s f t)

lemma inter_neg_nonempty_of_sum_zero {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ s, f i ≠ 0) {t : Finset ι} (ht : t ⊆ s) (hne : t.Nonempty)
    (hft : (∑ i ∈ t, f i) = 0) :
    (t ∩ s.filter (fun i => f i < 0)).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hEmpty
  have hsum := sum_t_eq_inter_neg_add_inter_pos s f f hnz ht
  rw [hEmpty] at hsum
  simp only [Finset.empty_inter, Finset.sum_empty, zero_add] at hsum
  have htu := t_eq_inter_neg_union_inter_pos s f hnz ht
  rw [hEmpty] at htu
  simp only [Finset.empty_union] at htu
  have htPne : (t ∩ s.filter (fun i => 0 < f i)).Nonempty := by
    rw [← htu]
    exact hne
  have hpos : 0 < (∑ i ∈ t ∩ s.filter (fun i => 0 < f i), f i) := by
    apply Finset.sum_pos
    · intro i hi
      have hi' : i ∈ s.filter (fun i => 0 < f i) := (Finset.mem_inter.mp hi).2
      exact (Finset.mem_filter.mp hi').2
    · exact htPne
  omega

lemma inter_pos_nonempty_of_sum_zero {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ s, f i ≠ 0) {t : Finset ι} (ht : t ⊆ s) (hne : t.Nonempty)
    (hft : (∑ i ∈ t, f i) = 0) :
    (t ∩ s.filter (fun i => 0 < f i)).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hEmpty
  have hsum := sum_t_eq_inter_neg_add_inter_pos s f f hnz ht
  rw [hEmpty] at hsum
  simp only [Finset.empty_inter, Finset.sum_empty, add_zero] at hsum
  have htu := t_eq_inter_neg_union_inter_pos s f hnz ht
  rw [hEmpty] at htu
  simp only [Finset.union_empty] at htu
  have htNne : (t ∩ s.filter (fun i => f i < 0)).Nonempty := by
    rw [← htu]
    exact hne
  have hneg : (∑ i ∈ t ∩ s.filter (fun i => f i < 0), f i) < 0 := by
    apply Finset.sum_neg
    · intro i hi
      have hi' : i ∈ s.filter (fun i => f i < 0) := (Finset.mem_inter.mp hi).2
      exact (Finset.mem_filter.mp hi').2
    · exact htNne
  omega

lemma sum_pos_lt_of_proper_subset {ι : Type} [DecidableEq ι] (Pos : Finset ι) (f : ι → ℤ)
    (hpos : ∀ i ∈ Pos, 0 < f i) {P : Finset ι} (hP : P ⊆ Pos) (hPne : P ≠ Pos) :
    (∑ i ∈ P, f i) < ∑ i ∈ Pos, f i := by
  have hnotsub : ¬ Pos ⊆ P := by
    intro hsub
    exact hPne (Finset.Subset.antisymm hP hsub)
  have hdiffne : (Pos \ P).Nonempty := Finset.sdiff_nonempty.mpr hnotsub
  rcases hdiffne with ⟨i, hi⟩
  have hiPos : i ∈ Pos := (Finset.mem_sdiff.mp hi).1
  have hiNP : i ∉ P := (Finset.mem_sdiff.mp hi).2
  apply Finset.sum_lt_sum_of_subset hP hiPos hiNP (hpos i hiPos)
  intro j hjPos hjNP
  have := hpos j hjPos
  omega

lemma inter_pos_eq_Pos_of_inter_neg_eq_Neg {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ s, f i ≠ 0) (hsum : ∑ i ∈ s, f i = 0)
    {t : Finset ι} (ht : t ⊆ s) (hft : ∑ i ∈ t, f i = 0)
    (hNfull : t ∩ s.filter (fun i => f i < 0) = s.filter (fun i => f i < 0)) :
    t ∩ s.filter (fun i => 0 < f i) = s.filter (fun i => 0 < f i) := by
  classical
  set Neg : Finset ι := s.filter (fun i => f i < 0)
  set Pos : Finset ι := s.filter (fun i => 0 < f i)
  have hPsub : t ∩ s.filter (fun i => 0 < f i) ⊆ Pos := Finset.inter_subset_right
  by_contra hPne
  have hlt := sum_pos_lt_of_proper_subset Pos f
    (by intro i hi; have hi' : i ∈ s.filter (fun i => 0 < f i) := hi; exact (Finset.mem_filter.mp hi').2)
    hPsub hPne
  have hsumt := sum_t_eq_inter_neg_add_inter_pos s f f hnz ht
  have hNegsum_pos : (∑ i ∈ Neg, f i) + (∑ i ∈ Pos, f i) = 0 := by
    have h := sum_s_eq_neg_add_pos s f hnz
    rwa [hsum] at h
  rw [hNfull] at hsumt
  have hsumt' : (∑ i ∈ Neg, f i) + (∑ i ∈ t ∩ s.filter (fun i => 0 < f i), f i) = 0 := by
    rw [← hsumt]
    exact hft
  omega


lemma eq_of_add_eq_zero_char2 {a b : G} (h : a + b = 0) : a = b := by
  have h2 := congrArg (fun x => x + b) h
  simpa [add_assoc, g_add_self] using h2

lemma filter_pos_eq_filter_one {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    (s.filter (fun i => 0 < f i)).filter (fun i => f i = 1) =
      s.filter (fun i => f i = 1) := by
  apply Finset.ext
  intro i
  constructor
  · intro hi
    have hi' := Finset.mem_filter.mp hi
    have hiPos := Finset.mem_filter.mp hi'.1
    exact Finset.mem_filter.mpr ⟨hiPos.1, hi'.2⟩
  · intro hi
    have hi' := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      constructor
      · exact hi'.1
      · rw [hi'.2]; norm_num
    · exact hi'.2

lemma oddNat_val_eq_mod_two (r : Fin 4) : (oddNat r : ℤ) = (r.val : ℤ) % 2 := by
  fin_cases r <;> norm_num [oddNat]

lemma oddNat_res4_cast (a : ℤ) : (oddNat (res4 a) : ℤ) = a % 2 := by
  rw [oddNat_val_eq_mod_two]
  exact res4_val_mod_two a

lemma bool_or4_eq_true {ι : Type} [DecidableEq ι] {U : Finset ι} {a b c d : ι}
    (hU : U ⊆ ({a, b, c, d} : Finset ι)) (hne : U.Nonempty) :
    (decide (a ∈ U) || decide (b ∈ U) || decide (c ∈ U) || decide (d ∈ U)) = true := by
  cases hv : (decide (a ∈ U) || decide (b ∈ U) ||
      decide (c ∈ U) || decide (d ∈ U)) with
  | true => rfl
  | false =>
      exfalso
      rcases hne with ⟨x, hx⟩
      have hxset : x ∈ ({a, b, c, d} : Finset ι) := hU hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxset
      rcases hxset with rfl | rfl | rfl | rfl
      · have hdec : decide (x ∈ U) = true := decide_eq_true hx
        rw [hdec] at hv
        simp at hv
      · have hdec : decide (x ∈ U) = true := decide_eq_true hx
        rw [hdec] at hv
        simp at hv
      · have hdec : decide (x ∈ U) = true := decide_eq_true hx
        rw [hdec] at hv
        simp at hv
      · have hdec : decide (x ∈ U) = true := decide_eq_true hx
        rw [hdec] at hv
        simp at hv

lemma bool_and4_eq_false {ι : Type} [DecidableEq ι] {U : Finset ι} {a b c d : ι}
    (hU : U ⊆ ({a, b, c, d} : Finset ι))
    (hne : U ≠ ({a, b, c, d} : Finset ι)) :
    (decide (a ∈ U) && decide (b ∈ U) && decide (c ∈ U) && decide (d ∈ U)) = false := by
  cases hv : (decide (a ∈ U) && decide (b ∈ U) &&
      decide (c ∈ U) && decide (d ∈ U)) with
  | false => rfl
  | true =>
      exfalso
      have hmem := hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
      apply hne
      apply Finset.Subset.antisymm hU
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hmem.1.1.1
      · exact hmem.1.1.2
      · exact hmem.1.2
      · exact hmem.2

lemma o_parity_x {ι : Type} (s : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ s, f i ≠ 0) (hle : ∀ i ∈ s, f i ≤ 2)
    (hsum : ∑ i ∈ s, f i = 0) :
    (∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2) % 2 =
      (((s.filter (fun i => f i = 1)).card : ℤ)) % 2 := by
  classical
  set Neg : Finset ι := s.filter (fun i => f i < 0)
  set Pos : Finset ι := s.filter (fun i => 0 < f i)
  have hsum_negpos : (∑ i ∈ Neg, f i) + (∑ i ∈ Pos, f i) = 0 := by
    have h := sum_s_eq_neg_add_pos s f hnz
    rwa [hsum] at h
  have hmod_sum : ((∑ i ∈ Neg, f i) + (∑ i ∈ Pos, f i)) % 2 = 0 := by
    rw [hsum_negpos]
    norm_num
  have hNegParity : (∑ i ∈ Neg, f i) % 2 =
      (∑ i ∈ Neg, (-f i) % 2) % 2 := by
    rw [int_sum_emod]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    omega
  have hPosTerm : ∀ i ∈ Pos, (f i % 2) = (if f i = 1 then (1 : ℤ) else 0) := by
    intro i hi
    have hi' : i ∈ s.filter (fun i => 0 < f i) := hi
    have hiS : i ∈ s := (Finset.mem_filter.mp hi').1
    have hpos : 0 < f i := (Finset.mem_filter.mp hi').2
    have hle_i : f i ≤ 2 := hle i hiS
    have hcases : f i = 1 ∨ f i = 2 := by omega
    rcases hcases with h1 | h2
    · simp [h1]
    · simp [h2]
  have hPosFilter : Pos.filter (fun i => f i = 1) = s.filter (fun i => f i = 1) := by
    apply Finset.ext
    intro i
    constructor
    · intro hi
      have hi' := Finset.mem_filter.mp hi
      have hiPos := Finset.mem_filter.mp (show i ∈ s.filter (fun i => 0 < f i) from hi'.1)
      exact Finset.mem_filter.mpr ⟨hiPos.1, hi'.2⟩
    · intro hi
      have hi' := Finset.mem_filter.mp hi
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_filter.mpr
        constructor
        · exact hi'.1
        · rw [hi'.2]; norm_num
      · exact hi'.2
  have hPosSum : (∑ i ∈ Pos, (f i % 2)) = ((s.filter (fun i => f i = 1)).card : ℤ) := by
    calc (∑ i ∈ Pos, (f i % 2))
        = ∑ i ∈ Pos, (if f i = 1 then (1 : ℤ) else 0) :=
          Finset.sum_congr rfl hPosTerm
      _ = ((Pos.filter (fun i => f i = 1)).card : ℤ) :=
          Finset.sum_boole (fun i => f i = 1) Pos
      _ = ((s.filter (fun i => f i = 1)).card : ℤ) := by rw [hPosFilter]
  have hPosParity : (∑ i ∈ Pos, f i) % 2 =
      ((s.filter (fun i => f i = 1)).card : ℤ) % 2 := by
    rw [int_sum_emod, hPosSum]
  rw [Int.add_emod] at hmod_sum
  rw [hNegParity, hPosParity] at hmod_sum
  have hO := Int.emod_two_eq_zero_or_one (∑ i ∈ Neg, (-f i) % 2)
  have hX := Int.emod_two_eq_zero_or_one ((s.filter (fun i => f i = 1)).card : ℤ)
  rcases hO with hO | hO <;> rcases hX with hX | hX <;> omega

lemma o_nonneg {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    0 ≤ ∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2 := by
  apply Finset.sum_nonneg
  intro i hi
  exact Int.emod_nonneg (-f i) (by norm_num)

lemma o_le_card {ι : Type} (s : Finset ι) (f : ι → ℤ) (N : Finset ι)
    (hN : N = s.filter (fun i => f i < 0)) :
    (∑ i ∈ N, (-f i) % 2) ≤ (N.card : ℤ) := by
  calc (∑ i ∈ N, (-f i) % 2) ≤ ∑ i ∈ N, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro i hi
        have h1 : 0 ≤ (-f i) % 2 := Int.emod_nonneg (-f i) (by norm_num)
        have h2 : (-f i) % 2 < 2 := Int.emod_lt_of_pos (-f i) (show (0 : ℤ) < 2 by norm_num)
        omega
    _ = (N.card : ℤ) := by simp

lemma pos_val_cases {ι : Type} {s : Finset ι} {f : ι → ℤ} {i : ι}
    (hi : i ∈ s.filter (fun i => 0 < f i)) (hle : ∀ i ∈ s, f i ≤ 2) :
    f i = 1 ∨ f i = 2 := by
  have hiS : i ∈ s := (Finset.mem_filter.mp hi).1
  have hpos : 0 < f i := (Finset.mem_filter.mp hi).2
  have hlei : f i ≤ 2 := hle i hiS
  omega

lemma nozero_case_n4_x1 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (hs : s.Nonempty) (hnz : ∀ i ∈ s, f i ≠ 0)
    (hle : ∀ i ∈ s, f i ≤ 2) (hsum : ∑ i ∈ s, f i = 0)
    (hn4 : (s.filter (fun i => f i < 0)).card = 4)
    (hx1 : (s.filter (fun i => f i = 1)).card = 1)
    (ho3 : (∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2) = 3) :
    ∃ q : ι → G, (∑ i ∈ s, (f i, q i)) = 0 ∧
      ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (f i, q i)) = 0 → t = s := by
  classical
  set Neg : Finset ι := s.filter (fun i => f i < 0)
  set Pos : Finset ι := s.filter (fun i => 0 < f i)
  have hn4' : Neg.card = 4 := hn4
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hN⟩ :=
    Finset.card_eq_four.mp hn4'
  have haN : a ∈ Neg := by rw [hN]; simp
  have hbN : b ∈ Neg := by rw [hN]; simp
  have hcN : c ∈ Neg := by rw [hN]; simp
  have hdN : d ∈ Neg := by rw [hN]; simp
  have haNeg : f a < 0 := by
    have h : a ∈ s.filter (fun i => f i < 0) := haN
    exact (Finset.mem_filter.mp h).2
  have hbNeg : f b < 0 := by
    have h : b ∈ s.filter (fun i => f i < 0) := hbN
    exact (Finset.mem_filter.mp h).2
  have hcNeg : f c < 0 := by
    have h : c ∈ s.filter (fun i => f i < 0) := hcN
    exact (Finset.mem_filter.mp h).2
  have hdNeg : f d < 0 := by
    have h : d ∈ s.filter (fun i => f i < 0) := hdN
    exact (Finset.mem_filter.mp h).2
  let ra : Fin 4 := res4 (-f a)
  let rb : Fin 4 := res4 (-f b)
  let rc : Fin 4 := res4 (-f c)
  let rd : Fin 4 := res4 (-f d)
  let q : ι → G := fun i =>
    if i = a then h1 ra
    else if i = b then h1 rb
    else if i = c then h1 rc
    else if i = d then h1 rd
    else if 0 < f i then (if f i = 1 then enc 1 else enc 2)
    else 0
  have hqa : q a = h1 ra := by simp [q]
  have hqb : q b = h1 rb := by simp [q, hab.symm]
  have hqc : q c = h1 rc := by simp [q, hac.symm, hbc.symm]
  have hqd : q d = h1 rd := by simp [q, had.symm, hbd.symm, hcd.symm]
  have hs_union : s = Neg ∪ Pos := by
    apply Finset.ext
    intro i
    constructor
    · intro hi
      exact Finset.mem_union.mpr (mem_neg_or_pos s f hnz hi)
    · intro hi
      rw [Finset.mem_union] at hi
      rcases hi with h | h
      · have h' : i ∈ s.filter (fun i => f i < 0) := h
        exact (Finset.mem_filter.mp h').1
      · have h' : i ∈ s.filter (fun i => 0 < f i) := h
        exact (Finset.mem_filter.mp h').1
  have hdisj : Disjoint Neg Pos := disjoint_neg_pos s f
  have hsum_negpos : (∑ i ∈ Neg, f i) + (∑ i ∈ Pos, f i) = 0 := by
    have h := sum_s_eq_neg_add_pos s f hnz
    rwa [hsum] at h
  have hq_pos : ∀ i ∈ Pos, q i = (if f i = 1 then enc 1 else enc 2) := by
    intro i hi
    have hiP : i ∈ s.filter (fun i => 0 < f i) := hi
    have hpos : 0 < f i := (Finset.mem_filter.mp hiP).2
    have hnotNeg : i ∉ Neg := by
      intro hmem
      have h' : i ∈ s.filter (fun i => f i < 0) := hmem
      have hneg := (Finset.mem_filter.mp h').2
      omega
    have hia : i ≠ a := by intro h; apply hnotNeg; rw [h]; exact haN
    have hib : i ≠ b := by intro h; apply hnotNeg; rw [h]; exact hbN
    have hic : i ≠ c := by intro h; apply hnotNeg; rw [h]; exact hcN
    have hid : i ≠ d := by intro h; apply hnotNeg; rw [h]; exact hdN
    simp [q, hia, hib, hic, hid, hpos]
  have hPosSumQ : (∑ i ∈ Pos, q i) = enc (res4 (∑ i ∈ Pos, f i)) := by
    have hrew : (∑ i ∈ Pos, q i) =
        ∑ i ∈ Pos, (if f i = 1 then enc 1 else enc 2) :=
      Finset.sum_congr rfl hq_pos
    rw [hrew]
    apply pos_x1_sum Pos f
    · intro i hi
      exact pos_val_cases hi hle
    · have hsub : Pos.filter (fun i => f i = 1) ⊆ s.filter (fun i => f i = 1) := by
        intro i hi
        have hiP := Finset.mem_filter.mp hi
        have hiPos : i ∈ s.filter (fun i => 0 < f i) := hiP.1
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiPos).1, hiP.2⟩
      have hcard := Finset.card_le_card hsub
      rw [hx1] at hcard
      exact hcard
  have hNegSumQ : (∑ i ∈ Neg, q i) = h1 ra + h1 rb + h1 rc + h1 rd := by
    rw [hN]
    rw [show ({a, b, c, d} : Finset ι) = insert a (insert b (insert c {d})) from rfl]
    rw [Finset.sum_insert (by simp [hab, hac, had]),
        Finset.sum_insert (by simp [hbc, hbd]),
        Finset.sum_insert (by simp [hcd]),
        Finset.sum_singleton, hqa, hqb, hqc, hqd]
    ring
  have hOddNatSum : oddNat ra + oddNat rb + oddNat rc + oddNat rd = 3 := by
    have h1' : (∑ i ∈ Neg, (oddNat (res4 (-f i)) : ℤ)) = 3 := by
      calc (∑ i ∈ Neg, (oddNat (res4 (-f i)) : ℤ))
          = ∑ i ∈ Neg, ((-f i) % 2) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact oddNat_res4_cast (-f i)
        _ = 3 := ho3
    have h2' : (∑ i ∈ Neg, (oddNat (res4 (-f i)) : ℤ)) =
        ((oddNat ra + oddNat rb + oddNat rc + oddNat rd : ℕ) : ℤ) := by
      rw [hN]
      rw [show ({a, b, c, d} : Finset ι) = insert a (insert b (insert c {d})) from rfl]
      rw [Finset.sum_insert (by simp [hab, hac, had]),
          Finset.sum_insert (by simp [hbc, hbd]),
          Finset.sum_insert (by simp [hcd]),
          Finset.sum_singleton]
      simp [ra, rb, rc, rd]
      push_cast
      ring
    have h3' : ((oddNat ra + oddNat rb + oddNat rc + oddNat rd : ℕ) : ℤ) = 3 := by
      rw [← h2']
      exact h1'
    exact_mod_cast h3'
  have hresSum : fin4 (ra.val + rb.val + rc.val + rd.val) = res4 (∑ i ∈ Neg, -f i) := by
    have h := fin4_sum_res4_eq_res4_sum Neg (fun i => -f i)
    have hsumRes : (∑ i ∈ Neg, (res4 (-f i)).val) =
        ra.val + rb.val + rc.val + rd.val := by
      rw [hN]
      rw [show ({a, b, c, d} : Finset ι) = insert a (insert b (insert c {d})) from rfl]
      rw [Finset.sum_insert (by simp [hab, hac, had]),
          Finset.sum_insert (by simp [hbc, hbd]),
          Finset.sum_insert (by simp [hcd]),
          Finset.sum_singleton]
      simp [ra, rb, rc, rd]
      ring
    rwa [hsumRes] at h
  have hresEq : fin4 (ra.val + rb.val + rc.val + rd.val) =
      res4 (∑ i ∈ Pos, f i) := by
    rw [hresSum]
    have hnegmag : (∑ i ∈ Neg, -f i) = ∑ i ∈ Pos, f i := by
      rw [Finset.sum_neg_distrib]
      omega
    rw [hnegmag]
  have hNegSumQ' : (∑ i ∈ Neg, q i) = enc (res4 (∑ i ∈ Pos, f i)) := by
    rw [hNegSumQ, check_x1_total ra rb rc rd hOddNatSum, hresEq]
  have htotQ : (∑ i ∈ s, q i) = 0 := by
    have hq_union : (∑ i ∈ s, q i) = (∑ i ∈ Neg, q i) + (∑ i ∈ Pos, q i) := by
      conv_lhs => rw [hs_union]
      rw [Finset.sum_union hdisj]
    rw [hq_union, hNegSumQ', hPosSumQ, g_add_self]
  refine ⟨q, (pair_sum_zero_iff s f q).mpr ⟨hsum, htotQ⟩, ?_⟩
  intro t ht hne hpairt
  rcases (pair_sum_zero_iff t f q).mp hpairt with ⟨hft, hqt⟩
  set tN : Finset ι := t ∩ Neg
  set tP : Finset ι := t ∩ Pos
  have ht_union : t = tN ∪ tP := by
    have h := t_eq_inter_neg_union_inter_pos s f hnz ht
    simpa [tN, tP, Neg, Pos] using h
  have hdisjNP : Disjoint tN tP := by
    simpa [tN, tP, Neg, Pos] using disjoint_inter_neg_pos s f t
  have htNne : tN.Nonempty := by
    simpa [tN, Neg] using inter_neg_nonempty_of_sum_zero s f hnz ht hne hft
  have htPne : tP.Nonempty := by
    simpa [tP, Pos] using inter_pos_nonempty_of_sum_zero s f hnz ht hne hft
  have htNsub : tN ⊆ Neg := by simpa [tN] using Finset.inter_subset_right
  have htPsub : tP ⊆ Pos := by simpa [tP] using Finset.inter_subset_right
  have hft_split : (∑ i ∈ tN, f i) + (∑ i ∈ tP, f i) = 0 := by
    have h := sum_t_eq_inter_neg_add_inter_pos s f f hnz ht
    have h' : (∑ i ∈ t, f i) = (∑ i ∈ tN, f i) + (∑ i ∈ tP, f i) := by
      simpa [tN, tP, Neg, Pos] using h
    rw [← h']
    exact hft
  have hqt_split : (∑ i ∈ tN, q i) + (∑ i ∈ tP, q i) = 0 := by
    have h := sum_t_eq_inter_neg_add_inter_pos s f q hnz ht
    have h' : (∑ i ∈ t, q i) = (∑ i ∈ tN, q i) + (∑ i ∈ tP, q i) := by
      simpa [tN, tP, Neg, Pos] using h
    rw [← h']
    exact hqt
  by_cases hNfull : tN = Neg
  · have htPfull : tP = Pos := by
      have hNfull' : t ∩ s.filter (fun i => f i < 0) = s.filter (fun i => f i < 0) := by
        simpa [tN, Neg] using hNfull
      simpa [tP, Pos] using
        inter_pos_eq_Pos_of_inter_neg_eq_Neg s f hnz hsum ht hft hNfull'
    calc t = tN ∪ tP := ht_union
      _ = Neg ∪ Pos := by rw [hNfull, htPfull]
      _ = s := hs_union.symm
  · exfalso
    have hqP_eq : (∑ i ∈ tP, q i) = enc (res4 (∑ i ∈ tP, f i)) := by
      have hpossum := pos_x1_sum tP f
        (by
          intro i hi
          exact pos_val_cases (htPsub hi) hle)
        (by
          have hsub : tP.filter (fun i => f i = 1) ⊆ s.filter (fun i => f i = 1) := by
            intro i hi
            have hi' := Finset.mem_filter.mp hi
            have hiPos : i ∈ s.filter (fun i => 0 < f i) := htPsub hi'.1
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiPos).1, hi'.2⟩
          have hcard := Finset.card_le_card hsub
          rw [hx1] at hcard
          exact hcard)
      have hrew : (∑ i ∈ tP, q i) =
          ∑ i ∈ tP, (if f i = 1 then enc 1 else enc 2) :=
        Finset.sum_congr rfl (fun i hi => hq_pos i (htPsub hi))
      rw [hrew]
      exact hpossum
    have hT_eq : (∑ i ∈ tN, (-f i)) = ∑ i ∈ tP, f i := by
      rw [Finset.sum_neg_distrib]
      omega
    have hUset : tN ⊆ ({a, b, c, d} : Finset ι) := by
      intro i hi
      have hiN : i ∈ Neg := htNsub hi
      rw [hN] at hiN
      exact hiN
    have hqN_eq : (∑ i ∈ tN, q i) = bsumG4 (h1 ra) (h1 rb) (h1 rc) (h1 rd)
        (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN)) := by
      have h := sum_eq_bsumG4 tN a b c d q hab hac had hbc hbd hcd hUset
      simpa [hqa, hqb, hqc, hqd] using h
    have hNRes_eq : (∑ i ∈ tN, (res4 (-f i)).val) =
        bsumN4 ra.val rb.val rc.val rd.val
          (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN)) := by
      have h := sum_eq_bsumN4 tN a b c d (fun i => (res4 (-f i)).val)
        hab hac had hbc hbd hcd hUset
      simpa [ra, rb, rc, rd] using h
    have hfinN : fin4 (bsumN4 ra.val rb.val rc.val rd.val
        (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN))) =
        res4 (∑ i ∈ tN, (-f i)) := by
      have h := fin4_sum_res4_eq_res4_sum tN (fun i => -f i)
      rwa [hNRes_eq] at h
    have hOr : (decide (a ∈ tN) || decide (b ∈ tN) ||
        decide (c ∈ tN) || decide (d ∈ tN)) = true :=
      bool_or4_eq_true hUset htNne
    have hAnd : (decide (a ∈ tN) && decide (b ∈ tN) &&
        decide (c ∈ tN) && decide (d ∈ tN)) = false := by
      apply bool_and4_eq_false hUset
      intro hset
      apply hNfull
      rw [hN]
      exact hset
    have hcheck := check_x1_sub ra rb rc rd hOddNatSum
      (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN))
      hOr hAnd
    have heqNP : (∑ i ∈ tN, q i) = (∑ i ∈ tP, q i) :=
      eq_of_add_eq_zero_char2 hqt_split
    have hN_eq_enc : (∑ i ∈ tN, q i) =
        enc (fin4 (bsumN4 ra.val rb.val rc.val rd.val
          (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN)))) := by
      rw [heqNP, hqP_eq, ← hT_eq, ← hfinN]
    have hG_eq_enc : bsumG4 (h1 ra) (h1 rb) (h1 rc) (h1 rd)
        (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN)) =
        enc (fin4 (bsumN4 ra.val rb.val rc.val rd.val
          (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN)))) := by
      rw [← hqN_eq]
      exact hN_eq_enc
    exact hcheck hG_eq_enc


lemma sum_q2pos {ι : Type} [DecidableEq ι] (P : Finset ι) (p0 : ι) :
    (∑ i ∈ P, (if i = p0 then (0 : G) else enc 1)) =
      (P.erase p0).card • enc 1 := by
  have hzero : (if p0 = p0 then (0 : G) else enc 1) = 0 := by simp
  calc (∑ i ∈ P, (if i = p0 then (0 : G) else enc 1))
      = ∑ i ∈ P.erase p0, (if i = p0 then (0 : G) else enc 1) :=
        (Finset.sum_erase P hzero).symm
    _ = ∑ i ∈ P.erase p0, enc 1 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ p0 := (Finset.mem_erase.mp hi).1
        simp [hne]
    _ = (P.erase p0).card • enc 1 := Finset.sum_const (enc 1)

lemma target2_fin4_val (x : ℕ) : target2 x = target2 (fin4 x).val := by
  unfold target2
  have hval : (fin4 x).val = x % 4 := rfl
  rw [hval]
  have hlt : x % 4 < 4 := Nat.mod_lt x (by norm_num)
  have hmod : (x % 4) % 4 = x % 4 := Nat.mod_eq_of_lt hlt
  rw [hmod]

lemma target2_res4_eq (T : ℤ) (hT : T % 2 = 0) :
    target2 (res4 T).val =
      if ((T / 2) % 2 = 0) then (0 : G) else enc 1 := by
  unfold target2
  have hnonneg : 0 ≤ T % 4 := Int.emod_nonneg T (by norm_num)
  have hlt : T % 4 < 4 := Int.emod_lt_of_pos T (by norm_num)
  have hval : (res4 T).val = (T % 4).toNat := rfl
  have hmod2 := Int.emod_two_eq_zero_or_one T
  rcases hmod2 with h2zero | h2one
  · -- T even
    have h4cases : T % 4 = 0 ∨ T % 4 = 2 := by omega
    rcases h4cases with h40 | h42
    · have hval0 : (res4 T).val = 0 := by rw [hval, h40]; rfl
      have hdiv : (T / 2) % 2 = 0 := by omega
      rw [hval0, hdiv]
      norm_num [enc_fin4_zero]
    · have hval2 : (res4 T).val = 2 := by rw [hval, h42]; rfl
      have hdiv : (T / 2) % 2 ≠ 0 := by omega
      rw [hval2, if_neg hdiv]
      norm_num [enc_fin4_one]
  · omega

lemma card_ones_mod_two_eq_sum_mod_two {ι : Type} [DecidableEq ι]
    (P : Finset ι) (f : ι → ℤ)
    (hvals : ∀ i ∈ P, f i = 1 ∨ f i = 2) :
    (((P.filter (fun i => f i = 1)).card : ℕ) : ℤ) % 2 = (∑ i ∈ P, f i) % 2 := by
  classical
  set P1 : Finset ι := P.filter (fun i => f i = 1)
  set P2 : Finset ι := P.filter (fun i => ¬ f i = 1)
  have hfsplit := Finset.sum_filter_add_sum_filter_not P (fun i => f i = 1) f
  have hf1 : (∑ i ∈ P1, f i) = (P1.card : ℤ) := by
    calc (∑ i ∈ P1, f i) = ∑ i ∈ P1, (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i ∈ P.filter (fun i => f i = 1) := hi
          exact (Finset.mem_filter.mp hi').2
      _ = (P1.card : ℤ) := by simp
  have hf2 : (∑ i ∈ P2, f i) = 2 * (P2.card : ℤ) := by
    calc (∑ i ∈ P2, f i) = ∑ i ∈ P2, (2 : ℤ) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i ∈ P.filter (fun i => ¬ f i = 1) := hi
          have hPmem : i ∈ P := (Finset.mem_filter.mp hi').1
          have hne : ¬ f i = 1 := (Finset.mem_filter.mp hi').2
          rcases hvals i hPmem with h1 | h2
          · exact absurd h1 hne
          · exact h2
      _ = 2 * (P2.card : ℤ) := by simp [mul_comm]
  have hT : (∑ i ∈ P, f i) = (P1.card : ℤ) + 2 * (P2.card : ℤ) := by
    rw [← hfsplit]
    rw [hf1, hf2]
  have : (∑ i ∈ P, f i) % 2 = ((P1.card : ℤ) % 2) := by
    rw [hT]
    omega
  have hP1eq : P1 = P.filter (fun i => f i = 1) := rfl
  omega

lemma pos_x2_sum_even {ι : Type} [DecidableEq ι] (P : Finset ι) (f : ι → ℤ) (p0 : ι)
    (hvals : ∀ i ∈ P, f i = 1 ∨ f i = 2)
    (hp0val : f p0 = 1)
    (hble2 : (P.filter (fun i => f i = 1)).card ≤ 2)
    (hble1 : p0 ∉ P → (P.filter (fun i => f i = 1)).card ≤ 1)
    (heven : (P.filter (fun i => f i = 1)).card % 2 = 0) :
    (∑ i ∈ P, (if i = p0 then (0 : G) else enc 1)) =
      if (((∑ i ∈ P, f i) / 2) % 2 = 0) then (0 : G) else enc 1 := by
  classical
  set P1 : Finset ι := P.filter (fun i => f i = 1)
  set P2 : Finset ι := P.filter (fun i => ¬ f i = 1)
  have hfsplit := Finset.sum_filter_add_sum_filter_not P (fun i => f i = 1) f
  have hf1 : (∑ i ∈ P1, f i) = (P1.card : ℤ) := by
    calc (∑ i ∈ P1, f i) = ∑ i ∈ P1, (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i ∈ P.filter (fun i => f i = 1) := hi
          exact (Finset.mem_filter.mp hi').2
      _ = (P1.card : ℤ) := by simp
  have hf2 : (∑ i ∈ P2, f i) = 2 * (P2.card : ℤ) := by
    calc (∑ i ∈ P2, f i) = ∑ i ∈ P2, (2 : ℤ) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i ∈ P.filter (fun i => ¬ f i = 1) := hi
          have hPmem : i ∈ P := (Finset.mem_filter.mp hi').1
          have hne : ¬ f i = 1 := (Finset.mem_filter.mp hi').2
          rcases hvals i hPmem with h1 | h2
          · exact absurd h1 hne
          · exact h2
      _ = 2 * (P2.card : ℤ) := by simp [mul_comm]
  have hT : (∑ i ∈ P, f i) = (P1.card : ℤ) + 2 * (P2.card : ℤ) := by
    rw [← hfsplit]
    rw [hf1, hf2]
  have hbcases : P1.card = 0 ∨ P1.card = 2 := by omega
  rw [sum_q2pos]
  rcases hbcases with hb0 | hb2
  · have hp0not : p0 ∉ P := by
      intro hp
      have hmemP1 : p0 ∈ P1 := Finset.mem_filter.mpr ⟨hp, hp0val⟩
      have hposc : 0 < P1.card := Finset.card_pos.mpr ⟨p0, hmemP1⟩
      omega
    have hP1empty : P1 = ∅ := Finset.card_eq_zero.mp hb0
    have hP2eq : P2 = P := by
      apply Finset.filter_eq_self.mpr
      intro i hi h1
      have hmemP1 : i ∈ P1 := Finset.mem_filter.mpr ⟨hi, h1⟩
      rw [hP1empty] at hmemP1
      simp at hmemP1
    have herase : P.erase p0 = P := Finset.erase_eq_self.mpr hp0not
    have hcard : (P.erase p0).card = P2.card := by
      rw [herase, ← hP2eq]
    rw [hcard, hT, hb0]
    change P2.card • (enc 1 : G) =
      if (((0 : ℤ) + 2 * (P2.card : ℤ)) / 2) % 2 = 0 then (0 : G) else enc 1
    have hdiv : ((0 : ℤ) + 2 * (P2.card : ℤ)) / 2 = (P2.card : ℤ) := by
      rw [zero_add]
      exact Int.mul_ediv_cancel_left (P2.card : ℤ) (by norm_num)
    rw [hdiv, nsmul_G_two]
    by_cases hz : P2.card % 2 = 0
    · have hzint : (P2.card : ℤ) % 2 = 0 := by omega
      rw [if_pos hz, if_pos hzint]
    · have hzint : ¬ ((P2.card : ℤ) % 2 = 0) := by omega
      rw [if_neg hz, if_neg hzint]
  · have hp0inP : p0 ∈ P := by
      by_contra hp0not
      have hle := hble1 hp0not
      omega
    have herase : (P.erase p0).card = P.card - 1 := Finset.card_erase_of_mem hp0inP
    have hPcard : P.card = P1.card + P2.card := by
      have hdisj : Disjoint P1 P2 := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h1 := (Finset.mem_filter.mp hi1).2
        have h2 := (Finset.mem_filter.mp hi2).2
        exact h2 h1
      have hunion : P1 ∪ P2 = P := by
        apply Finset.ext
        intro i
        constructor
        · intro hi
          rw [Finset.mem_union] at hi
          rcases hi with h | h
          · exact (Finset.mem_filter.mp h).1
          · exact (Finset.mem_filter.mp h).1
        · intro hi
          by_cases h1 : f i = 1
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi, h1⟩))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi, h1⟩))
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have herase2 : (P.erase p0).card = P2.card + 1 := by
      omega
    rw [herase2, hT, hb2]
    change (P2.card + 1) • (enc 1 : G) =
      if (((2 : ℤ) + 2 * (P2.card : ℤ)) / 2) % 2 = 0 then (0 : G) else enc 1
    have hdiv : ((2 : ℤ) + 2 * (P2.card : ℤ)) / 2 = 1 + (P2.card : ℤ) := by
      rw [show (2 : ℤ) + 2 * (P2.card : ℤ) = 2 * (1 + (P2.card : ℤ)) by ring]
      exact Int.mul_ediv_cancel_left (1 + (P2.card : ℤ)) (by norm_num)
    rw [hdiv, nsmul_G_two]
    by_cases hz : (P2.card + 1) % 2 = 0
    · have hcast : (((P2.card + 1 : ℕ) : ℤ)) % 2 = 0 := by exact_mod_cast hz
      have hzint : (1 + (P2.card : ℤ)) % 2 = 0 := by omega
      rw [if_pos hz, if_pos hzint]
    · have hzint : ¬ ((1 + (P2.card : ℤ)) % 2 = 0) := by
        intro hzi
        apply hz
        have hcast : (((P2.card + 1 : ℕ) : ℤ)) % 2 = 0 := by omega
        exact_mod_cast hcast
      rw [if_neg hz, if_neg hzint]

lemma nozero_case_n4_x2 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (hs : s.Nonempty) (hnz : ∀ i ∈ s, f i ≠ 0)
    (hle : ∀ i ∈ s, f i ≤ 2) (hsum : ∑ i ∈ s, f i = 0)
    (hn4 : (s.filter (fun i => f i < 0)).card = 4)
    (hx2 : (s.filter (fun i => f i = 1)).card = 2)
    (ho4 : (∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2) = 4) :
    ∃ q : ι → G, (∑ i ∈ s, (f i, q i)) = 0 ∧
      ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (f i, q i)) = 0 → t = s := by
  classical
  set Neg : Finset ι := s.filter (fun i => f i < 0)
  set Pos : Finset ι := s.filter (fun i => 0 < f i)
  have hn4' : Neg.card = 4 := hn4
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hN⟩ :=
    Finset.card_eq_four.mp hn4'
  have haN : a ∈ Neg := by rw [hN]; simp
  have hbN : b ∈ Neg := by rw [hN]; simp
  have hcN : c ∈ Neg := by rw [hN]; simp
  have hdN : d ∈ Neg := by rw [hN]; simp
  obtain ⟨p0, p1, hp01, hX⟩ := Finset.card_eq_two.mp hx2
  have hp0X : p0 ∈ s.filter (fun i => f i = 1) := by rw [hX]; simp
  have hp1X : p1 ∈ s.filter (fun i => f i = 1) := by rw [hX]; simp
  have hp0S : p0 ∈ s := (Finset.mem_filter.mp hp0X).1
  have hp1S : p1 ∈ s := (Finset.mem_filter.mp hp1X).1
  have hp0val : f p0 = 1 := (Finset.mem_filter.mp hp0X).2
  have hp1val : f p1 = 1 := (Finset.mem_filter.mp hp1X).2
  have hp0Pos : p0 ∈ Pos := by
    have : p0 ∈ s.filter (fun i => 0 < f i) :=
      Finset.mem_filter.mpr ⟨hp0S, by rw [hp0val]; norm_num⟩
    exact this
  have hp1Pos : p1 ∈ Pos := by
    have : p1 ∈ s.filter (fun i => 0 < f i) :=
      Finset.mem_filter.mpr ⟨hp1S, by rw [hp1val]; norm_num⟩
    exact this
  let ra : Fin 4 := res4 (-f a)
  let rb : Fin 4 := res4 (-f b)
  let rc : Fin 4 := res4 (-f c)
  let rd : Fin 4 := res4 (-f d)
  let q : ι → G := fun i =>
    if i = a then h2 ra
    else if i = b then h2 rb
    else if i = c then h2 rc
    else if i = d then h2 rd
    else if i = p0 then 0
    else if 0 < f i then enc 1
    else 0
  have hqa : q a = h2 ra := by simp [q]
  have hqb : q b = h2 rb := by simp [q, hab.symm]
  have hqc : q c = h2 rc := by simp [q, hac.symm, hbc.symm]
  have hqd : q d = h2 rd := by simp [q, had.symm, hbd.symm, hcd.symm]
  have hs_union : s = Neg ∪ Pos := by
    apply Finset.ext
    intro i
    constructor
    · intro hi
      exact Finset.mem_union.mpr (mem_neg_or_pos s f hnz hi)
    · intro hi
      rw [Finset.mem_union] at hi
      rcases hi with h | h
      · have h' : i ∈ s.filter (fun i => f i < 0) := h
        exact (Finset.mem_filter.mp h').1
      · have h' : i ∈ s.filter (fun i => 0 < f i) := h
        exact (Finset.mem_filter.mp h').1
  have hdisj : Disjoint Neg Pos := disjoint_neg_pos s f
  have hsum_negpos : (∑ i ∈ Neg, f i) + (∑ i ∈ Pos, f i) = 0 := by
    have h := sum_s_eq_neg_add_pos s f hnz
    rwa [hsum] at h
  have hq_pos : ∀ i ∈ Pos, q i = (if i = p0 then (0 : G) else enc 1) := by
    intro i hi
    have hiP : i ∈ s.filter (fun i => 0 < f i) := hi
    have hpos : 0 < f i := (Finset.mem_filter.mp hiP).2
    have hnotNeg : i ∉ Neg := by
      intro hmem
      have h' : i ∈ s.filter (fun i => f i < 0) := hmem
      have hneg := (Finset.mem_filter.mp h').2
      omega
    have hia : i ≠ a := by intro h; apply hnotNeg; rw [h]; exact haN
    have hib : i ≠ b := by intro h; apply hnotNeg; rw [h]; exact hbN
    have hic : i ≠ c := by intro h; apply hnotNeg; rw [h]; exact hcN
    have hid : i ≠ d := by intro h; apply hnotNeg; rw [h]; exact hdN
    simp [q, hia, hib, hic, hid, hpos]
  have hPosFilter1 : Pos.filter (fun i => f i = 1) = s.filter (fun i => f i = 1) :=
    filter_pos_eq_filter_one s f
  have hPosSumQ : (∑ i ∈ Pos, q i) =
      if (((∑ i ∈ Pos, f i) / 2) % 2 = 0) then (0 : G) else enc 1 := by
    have hrew : (∑ i ∈ Pos, q i) =
        ∑ i ∈ Pos, (if i = p0 then (0 : G) else enc 1) :=
      Finset.sum_congr rfl hq_pos
    rw [hrew]
    apply pos_x2_sum_even Pos f p0
    · intro i hi
      exact pos_val_cases hi hle
    · exact hp0val
    · rw [hPosFilter1, hx2]
    · intro hp0not
      exact absurd hp0Pos hp0not
    · rw [hPosFilter1, hx2]
  have hsumPosEven : (∑ i ∈ Pos, f i) % 2 = 0 := by
    have hpar := card_ones_mod_two_eq_sum_mod_two Pos f
      (fun i hi => pos_val_cases hi hle)
    rw [hPosFilter1, hx2] at hpar
    norm_num at hpar
    omega
  have hNegSumQ : (∑ i ∈ Neg, q i) = h2 ra + h2 rb + h2 rc + h2 rd := by
    rw [hN]
    rw [show ({a, b, c, d} : Finset ι) = insert a (insert b (insert c {d})) from rfl]
    rw [Finset.sum_insert (by simp [hab, hac, had]),
        Finset.sum_insert (by simp [hbc, hbd]),
        Finset.sum_insert (by simp [hcd]),
        Finset.sum_singleton, hqa, hqb, hqc, hqd]
    ring
  have hOddNatSum : oddNat ra + oddNat rb + oddNat rc + oddNat rd = 4 := by
    have h1' : (∑ i ∈ Neg, (oddNat (res4 (-f i)) : ℤ)) = 4 := by
      calc (∑ i ∈ Neg, (oddNat (res4 (-f i)) : ℤ))
          = ∑ i ∈ Neg, ((-f i) % 2) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact oddNat_res4_cast (-f i)
        _ = 4 := ho4
    have h2' : (∑ i ∈ Neg, (oddNat (res4 (-f i)) : ℤ)) =
        ((oddNat ra + oddNat rb + oddNat rc + oddNat rd : ℕ) : ℤ) := by
      rw [hN]
      rw [show ({a, b, c, d} : Finset ι) = insert a (insert b (insert c {d})) from rfl]
      rw [Finset.sum_insert (by simp [hab, hac, had]),
          Finset.sum_insert (by simp [hbc, hbd]),
          Finset.sum_insert (by simp [hcd]),
          Finset.sum_singleton]
      simp [ra, rb, rc, rd]
      push_cast
      ring
    have h3' : ((oddNat ra + oddNat rb + oddNat rc + oddNat rd : ℕ) : ℤ) = 4 := by
      rw [← h2']
      exact h1'
    exact_mod_cast h3'
  have hOdd1 : ∀ r : Fin 4, oddNat r ≤ 1 := by
    intro r
    unfold oddNat
    split_ifs <;> norm_num
  have hOdd_a : oddNat ra = 1 := by
    have := hOdd1 ra; have := hOdd1 rb; have := hOdd1 rc; have := hOdd1 rd; omega
  have hOdd_b : oddNat rb = 1 := by
    have := hOdd1 ra; have := hOdd1 rb; have := hOdd1 rc; have := hOdd1 rd; omega
  have hOdd_c : oddNat rc = 1 := by
    have := hOdd1 ra; have := hOdd1 rb; have := hOdd1 rc; have := hOdd1 rd; omega
  have hOdd_d : oddNat rd = 1 := by
    have := hOdd1 ra; have := hOdd1 rb; have := hOdd1 rc; have := hOdd1 rd; omega
  have hresSum : fin4 (ra.val + rb.val + rc.val + rd.val) = res4 (∑ i ∈ Neg, -f i) := by
    have h := fin4_sum_res4_eq_res4_sum Neg (fun i => -f i)
    have hsumRes : (∑ i ∈ Neg, (res4 (-f i)).val) =
        ra.val + rb.val + rc.val + rd.val := by
      rw [hN]
      rw [show ({a, b, c, d} : Finset ι) = insert a (insert b (insert c {d})) from rfl]
      rw [Finset.sum_insert (by simp [hab, hac, had]),
          Finset.sum_insert (by simp [hbc, hbd]),
          Finset.sum_insert (by simp [hcd]),
          Finset.sum_singleton]
      simp [ra, rb, rc, rd]
      ring
    rwa [hsumRes] at h
  have hnegmag : (∑ i ∈ Neg, -f i) = ∑ i ∈ Pos, f i := by
    rw [Finset.sum_neg_distrib]
    omega
  have hTNegEven : (∑ i ∈ Neg, -f i) % 2 = 0 := by
    rw [hnegmag]
    exact hsumPosEven
  have hNegSumQ' : (∑ i ∈ Neg, q i) =
      if (((∑ i ∈ Pos, f i) / 2) % 2 = 0) then (0 : G) else enc 1 := by
    rw [hNegSumQ, check_x2_total ra rb rc rd hOdd_a hOdd_b hOdd_c hOdd_d]
    have ht := target2_fin4_val (ra.val + rb.val + rc.val + rd.val)
    rw [ht, hresSum]
    rw [target2_res4_eq (∑ i ∈ Neg, -f i) hTNegEven, hnegmag]
  have htotQ : (∑ i ∈ s, q i) = 0 := by
    have hq_union : (∑ i ∈ s, q i) = (∑ i ∈ Neg, q i) + (∑ i ∈ Pos, q i) := by
      conv_lhs => rw [hs_union]
      rw [Finset.sum_union hdisj]
    rw [hq_union, hNegSumQ', hPosSumQ, g_add_self]
  refine ⟨q, (pair_sum_zero_iff s f q).mpr ⟨hsum, htotQ⟩, ?_⟩
  intro t ht hne hpairt
  rcases (pair_sum_zero_iff t f q).mp hpairt with ⟨hft, hqt⟩
  set tN : Finset ι := t ∩ Neg
  set tP : Finset ι := t ∩ Pos
  have ht_union : t = tN ∪ tP := by
    have h := t_eq_inter_neg_union_inter_pos s f hnz ht
    simpa [tN, tP, Neg, Pos] using h
  have hdisjNP : Disjoint tN tP := by
    simpa [tN, tP, Neg, Pos] using disjoint_inter_neg_pos s f t
  have htNne : tN.Nonempty := by
    simpa [tN, Neg] using inter_neg_nonempty_of_sum_zero s f hnz ht hne hft
  have htPne : tP.Nonempty := by
    simpa [tP, Pos] using inter_pos_nonempty_of_sum_zero s f hnz ht hne hft
  have htNsub : tN ⊆ Neg := by simpa [tN] using Finset.inter_subset_right
  have htPsub : tP ⊆ Pos := by simpa [tP] using Finset.inter_subset_right
  have hft_split : (∑ i ∈ tN, f i) + (∑ i ∈ tP, f i) = 0 := by
    have h := sum_t_eq_inter_neg_add_inter_pos s f f hnz ht
    have h' : (∑ i ∈ t, f i) = (∑ i ∈ tN, f i) + (∑ i ∈ tP, f i) := by
      simpa [tN, tP, Neg, Pos] using h
    rw [← h']
    exact hft
  have hqt_split : (∑ i ∈ tN, q i) + (∑ i ∈ tP, q i) = 0 := by
    have h := sum_t_eq_inter_neg_add_inter_pos s f q hnz ht
    have h' : (∑ i ∈ t, q i) = (∑ i ∈ tN, q i) + (∑ i ∈ tP, q i) := by
      simpa [tN, tP, Neg, Pos] using h
    rw [← h']
    exact hqt
  by_cases hNfull : tN = Neg
  · have htPfull : tP = Pos := by
      have hNfull' : t ∩ s.filter (fun i => f i < 0) = s.filter (fun i => f i < 0) := by
        simpa [tN, Neg] using hNfull
      simpa [tP, Pos] using
        inter_pos_eq_Pos_of_inter_neg_eq_Neg s f hnz hsum ht hft hNfull'
    calc t = tN ∪ tP := ht_union
      _ = Neg ∪ Pos := by rw [hNfull, htPfull]
      _ = s := hs_union.symm
  · exfalso
    have htPvals : ∀ i ∈ tP, f i = 1 ∨ f i = 2 := by
      intro i hi
      exact pos_val_cases (htPsub hi) hle
    have hT_eq : (∑ i ∈ tN, (-f i)) = ∑ i ∈ tP, f i := by
      rw [Finset.sum_neg_distrib]
      omega
    have hUset : tN ⊆ ({a, b, c, d} : Finset ι) := by
      intro i hi
      have hiN : i ∈ Neg := htNsub hi
      rw [hN] at hiN
      exact hiN
    have hqN_eq : (∑ i ∈ tN, q i) = bsumG4 (h2 ra) (h2 rb) (h2 rc) (h2 rd)
        (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN)) := by
      have h := sum_eq_bsumG4 tN a b c d q hab hac had hbc hbd hcd hUset
      simpa [hqa, hqb, hqc, hqd] using h
    have hNRes_eq : (∑ i ∈ tN, (res4 (-f i)).val) =
        bsumN4 ra.val rb.val rc.val rd.val
          (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN)) := by
      have h := sum_eq_bsumN4 tN a b c d (fun i => (res4 (-f i)).val)
        hab hac had hbc hbd hcd hUset
      simpa [ra, rb, rc, rd] using h
    have hfinN : fin4 (bsumN4 ra.val rb.val rc.val rd.val
        (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN))) =
        res4 (∑ i ∈ tN, (-f i)) := by
      have h := fin4_sum_res4_eq_res4_sum tN (fun i => -f i)
      rwa [hNRes_eq] at h
    have hOr : (decide (a ∈ tN) || decide (b ∈ tN) ||
        decide (c ∈ tN) || decide (d ∈ tN)) = true :=
      bool_or4_eq_true hUset htNne
    have hAnd : (decide (a ∈ tN) && decide (b ∈ tN) &&
        decide (c ∈ tN) && decide (d ∈ tN)) = false := by
      apply bool_and4_eq_false hUset
      intro hset
      apply hNfull
      rw [hN]
      exact hset
    have heqNP : (∑ i ∈ tN, q i) = (∑ i ∈ tP, q i) :=
      eq_of_add_eq_zero_char2 hqt_split
    have hqP_or : (∑ i ∈ tP, q i) = 0 ∨ (∑ i ∈ tP, q i) = enc 1 := by
      have hrew : (∑ i ∈ tP, q i) =
          ∑ i ∈ tP, (if i = p0 then (0 : G) else enc 1) :=
        Finset.sum_congr rfl (fun i hi => hq_pos i (htPsub hi))
      rw [hrew, sum_q2pos, nsmul_G_two]
      by_cases hcase : (tP.erase p0).card % 2 = 0
      · left; rw [if_pos hcase]
      · right; rw [if_neg hcase]
    have hSparity : ((bsumN4 ra.val rb.val rc.val rd.val
        (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN)) : ℕ) : ℤ) % 2 =
        (∑ i ∈ tN, (-f i)) % 2 := by
      have hmod := nat_sum_res4_mod_two tN (fun i => -f i)
      rw [hNRes_eq] at hmod
      exact hmod
    by_cases hSodd : (bsumN4 ra.val rb.val rc.val rd.val
        (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN))) % 2 = 1
    · have hcheck := check_x2_sub_odd ra rb rc rd hOdd_a hOdd_b hOdd_c hOdd_d
        (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN))
        hOr hAnd hSodd
      have hL_eq : bsumG4 (h2 ra) (h2 rb) (h2 rc) (h2 rd)
          (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN)) =
          ∑ i ∈ tP, q i := by
        rw [← hqN_eq, heqNP]
      rcases hqP_or with hqP0 | hqP1
      · apply hcheck.1
        rw [hL_eq, hqP0]
      · apply hcheck.2
        rw [hL_eq, hqP1]
    · have hSeven : (bsumN4 ra.val rb.val rc.val rd.val
          (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN))) % 2 = 0 := by
        have hlt := Nat.mod_lt (bsumN4 ra.val rb.val rc.val rd.val
          (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN))) (by norm_num : 0 < 2)
        omega
      have hcheck := check_x2_sub_even ra rb rc rd hOdd_a hOdd_b hOdd_c hOdd_d
        (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN))
        hOr hAnd (by omega)
      have hSintEven : ((bsumN4 ra.val rb.val rc.val rd.val
          (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN)) : ℕ) : ℤ) % 2 = 0 := by
        have hcast : (((bsumN4 ra.val rb.val rc.val rd.val
          (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN))) % 2 : ℕ) : ℤ) = 0 := by
          rw [hSeven]; norm_num
        omega
      have hTeven : (∑ i ∈ tP, f i) % 2 = 0 := by
        have h := hSparity
        have hT := hT_eq
        omega
      have hbEven : (tP.filter (fun i => f i = 1)).card % 2 = 0 := by
        have hpar := card_ones_mod_two_eq_sum_mod_two tP f htPvals
        have hcardcast : (((tP.filter (fun i => f i = 1)).card : ℕ) : ℤ) % 2 = 0 := by
          have hlt := Nat.mod_lt (tP.filter (fun i => f i = 1)).card (by norm_num : 0 < 2)
          omega
        omega
      have htPble2 : (tP.filter (fun i => f i = 1)).card ≤ 2 := by
        have hsub : tP.filter (fun i => f i = 1) ⊆ s.filter (fun i => f i = 1) := by
          intro i hi
          have hi' := Finset.mem_filter.mp hi
          have hiPos : i ∈ s.filter (fun i => 0 < f i) := htPsub hi'.1
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiPos).1, hi'.2⟩
        have hcard := Finset.card_le_card hsub
        rw [hx2] at hcard
        exact hcard
      have htPble1 : p0 ∉ tP → (tP.filter (fun i => f i = 1)).card ≤ 1 := by
        intro hp0not
        have hsubP1 : tP.filter (fun i => f i = 1) ⊆ ({p1} : Finset ι) := by
          intro i hi
          have hi' := Finset.mem_filter.mp hi
          have hiX : i ∈ s.filter (fun i => f i = 1) := by
            have hiPos : i ∈ s.filter (fun i => 0 < f i) := htPsub hi'.1
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiPos).1, hi'.2⟩
          rw [hX] at hiX
          simp only [Finset.mem_insert, Finset.mem_singleton] at hiX
          rcases hiX with rfl | rfl
          · exact absurd hi'.1 hp0not
          · simp
        have hcard := Finset.card_le_card hsubP1
        simpa using hcard
      have hqP_eq : (∑ i ∈ tP, q i) =
          if (((∑ i ∈ tP, f i) / 2) % 2 = 0) then (0 : G) else enc 1 := by
        have hrew : (∑ i ∈ tP, q i) =
            ∑ i ∈ tP, (if i = p0 then (0 : G) else enc 1) :=
          Finset.sum_congr rfl (fun i hi => hq_pos i (htPsub hi))
        rw [hrew]
        exact pos_x2_sum_even tP f p0 htPvals hp0val htPble2 htPble1 hbEven
      have htarget_eq : target2 (bsumN4 ra.val rb.val rc.val rd.val
          (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN))) =
          if (((∑ i ∈ tP, f i) / 2) % 2 = 0) then (0 : G) else enc 1 := by
        have h1' := target2_fin4_val (bsumN4 ra.val rb.val rc.val rd.val
          (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN)))
        rw [h1', hfinN, hT_eq]
        exact target2_res4_eq (∑ i ∈ tP, f i) hTeven
      have hL_eq : bsumG4 (h2 ra) (h2 rb) (h2 rc) (h2 rd)
          (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN)) =
          target2 (bsumN4 ra.val rb.val rc.val rd.val
            (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN)) (decide (d ∈ tN))) := by
        rw [← hqN_eq, heqNP, hqP_eq, htarget_eq]
      exact hcheck hL_eq


lemma check_x0_o4 :
    ∀ b0 b1 b2 b3 : Bool,
      (b0 || b1 || b2 || b3) = true →
      (b0 && b1 && b2 && b3) = false →
      (((if b0 then (1 : ℕ) else 0) + (if b1 then 1 else 0) +
        (if b2 then 1 else 0) + (if b3 then 1 else 0)) % 2 = 0) →
      bsumG4 (0 : G) (enc 1) (enc 2) (enc 3) b0 b1 b2 b3 ≠ 0 := by
  decide

lemma check_x0_o2 :
    ∀ b0 b1 b2 b3 : Bool,
      (b0 || b1 || b2 || b3) = true →
      (b0 && b1 && b2 && b3) = false →
      (((if b0 then (1 : ℕ) else 0) + (if b1 then 1 else 0)) % 2 = 0) →
      bsumG4 (0 : G) (enc 1) (enc 2) (enc 3) b0 b1 b2 b3 ≠ 0 := by
  decide

lemma card_filter_odd_eq_o {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    (((s.filter (fun i => f i < 0)).filter
      (fun i => (((-f i) % 2) = 1))).card : ℤ) =
      ∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2 := by
  classical
  set Neg : Finset ι := s.filter (fun i => f i < 0)
  have hterm : ∀ i ∈ Neg, ((-f i) % 2) =
      (if ((-f i) % 2 = 1) then (1 : ℤ) else 0) := by
    intro i hi
    have h1 : 0 ≤ (-f i) % 2 := Int.emod_nonneg (-f i) (by norm_num)
    have h2 : (-f i) % 2 < 2 := Int.emod_lt_of_pos (-f i) (show (0 : ℤ) < 2 by norm_num)
    omega
  calc ((Neg.filter (fun i => ((-f i) % 2 = 1))).card : ℤ)
      = ∑ i ∈ Neg, (if ((-f i) % 2 = 1) then (1 : ℤ) else 0) :=
        (Finset.sum_boole (fun i => ((-f i) % 2 = 1)) Neg).symm
    _ = ∑ i ∈ Neg, (-f i) % 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hterm i hi).symm

lemma pos_all_two_of_card_one_zero {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (hle : ∀ i ∈ s, f i ≤ 2)
    (hzero : (s.filter (fun i => f i = 1)).card = 0) :
    ∀ i ∈ s.filter (fun i => 0 < f i), f i = 2 := by
  intro i hi
  have hcases := pos_val_cases hi hle
  rcases hcases with h1 | h2
  · have hmem : i ∈ s.filter (fun i => f i = 1) := by
      have hiS := (Finset.mem_filter.mp hi).1
      exact Finset.mem_filter.mpr ⟨hiS, h1⟩
    have hposcard : 0 < (s.filter (fun i => f i = 1)).card :=
      Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  · exact h2


lemma good_x0 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) (q : ι → G)
    (hs : s.Nonempty) (hnz : ∀ i ∈ s, f i ≠ 0)
    (hle : ∀ i ∈ s, f i ≤ 2) (hsum : ∑ i ∈ s, f i = 0)
    (hx0 : (s.filter (fun i => f i = 1)).card = 0)
    (hqpos : ∀ i ∈ s.filter (fun i => 0 < f i), q i = 0)
    (hqtotNeg : (∑ i ∈ s.filter (fun i => f i < 0), q i) = 0)
    (hqproper : ∀ U, U ⊆ s.filter (fun i => f i < 0) → U.Nonempty →
      U ≠ s.filter (fun i => f i < 0) →
      ((∑ i ∈ U, -f i) % 2 = 0) → (∑ i ∈ U, q i) ≠ 0) :
    (∑ i ∈ s, (f i, q i)) = 0 ∧
      ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (f i, q i)) = 0 → t = s := by
  classical
  set Neg : Finset ι := s.filter (fun i => f i < 0)
  set Pos : Finset ι := s.filter (fun i => 0 < f i)
  have hs_union : s = Neg ∪ Pos := by
    apply Finset.ext
    intro i
    constructor
    · intro hi
      exact Finset.mem_union.mpr (mem_neg_or_pos s f hnz hi)
    · intro hi
      rw [Finset.mem_union] at hi
      rcases hi with h | h
      · have h' : i ∈ s.filter (fun i => f i < 0) := h
        exact (Finset.mem_filter.mp h').1
      · have h' : i ∈ s.filter (fun i => 0 < f i) := h
        exact (Finset.mem_filter.mp h').1
  have hdisj : Disjoint Neg Pos := disjoint_neg_pos s f
  have hqpos_zero : ∀ i ∈ Pos, q i = 0 := hqpos
  have hqPosZero : (∑ i ∈ Pos, q i) = 0 :=
    Finset.sum_eq_zero (fun i hi => hqpos_zero i hi)
  have hqtot_s : (∑ i ∈ s, q i) = 0 := by
    have hq_union : (∑ i ∈ s, q i) = (∑ i ∈ Neg, q i) + (∑ i ∈ Pos, q i) := by
      conv_lhs => rw [hs_union]
      rw [Finset.sum_union hdisj]
    have hqN : (∑ i ∈ Neg, q i) = 0 := hqtotNeg
    rw [hq_union, hqN, hqPosZero, add_zero]
  refine ⟨(pair_sum_zero_iff s f q).mpr ⟨hsum, hqtot_s⟩, ?_⟩
  intro t ht hne hpairt
  rcases (pair_sum_zero_iff t f q).mp hpairt with ⟨hft, hqt⟩
  set tN : Finset ι := t ∩ Neg
  set tP : Finset ι := t ∩ Pos
  have htNne : tN.Nonempty := by
    simpa [tN, Neg] using inter_neg_nonempty_of_sum_zero s f hnz ht hne hft
  have htNsub : tN ⊆ Neg := by simpa [tN] using Finset.inter_subset_right
  have htPsub : tP ⊆ Pos := by simpa [tP] using Finset.inter_subset_right
  have hft_split : (∑ i ∈ tN, f i) + (∑ i ∈ tP, f i) = 0 := by
    have h := sum_t_eq_inter_neg_add_inter_pos s f f hnz ht
    have h' : (∑ i ∈ t, f i) = (∑ i ∈ tN, f i) + (∑ i ∈ tP, f i) := by
      simpa [tN, tP, Neg, Pos] using h
    rw [← h']
    exact hft
  have hTPsum : (∑ i ∈ tP, f i) = 2 * (tP.card : ℤ) := by
    calc (∑ i ∈ tP, f i) = ∑ i ∈ tP, (2 : ℤ) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact pos_all_two_of_card_one_zero s f hle hx0 i (htPsub hi)
      _ = 2 * (tP.card : ℤ) := by simp [mul_comm]
  have hMagEven : (∑ i ∈ tN, -f i) % 2 = 0 := by
    have h1 : (∑ i ∈ tN, f i) % 2 = 0 := by
      have hft2 : (∑ i ∈ tN, f i) = -(2 * (tP.card : ℤ)) := by omega
      rw [hft2]
      omega
    rw [Finset.sum_neg_distrib]
    omega
  by_cases hNfull : tN = Neg
  · have htPfull : tP = Pos := by
      have hNfull' : t ∩ s.filter (fun i => f i < 0) = s.filter (fun i => f i < 0) := by
        simpa [tN, Neg] using hNfull
      simpa [tP, Pos] using
        inter_pos_eq_Pos_of_inter_neg_eq_Neg s f hnz hsum ht hft hNfull'
    have ht_union : t = tN ∪ tP := by
      have h := t_eq_inter_neg_union_inter_pos s f hnz ht
      simpa [tN, tP, Neg, Pos] using h
    calc t = tN ∪ tP := ht_union
      _ = Neg ∪ Pos := by rw [hNfull, htPfull]
      _ = s := hs_union.symm
  · exfalso
    have hqU_ne : (∑ i ∈ tN, q i) ≠ 0 := by
      apply hqproper tN
      · have h : tN ⊆ Neg := htNsub
        exact h
      · exact htNne
      · exact hNfull
      · exact hMagEven
    have hqt_split : (∑ i ∈ tN, q i) + (∑ i ∈ tP, q i) = 0 := by
      have h := sum_t_eq_inter_neg_add_inter_pos s f q hnz ht
      have h' : (∑ i ∈ t, q i) = (∑ i ∈ tN, q i) + (∑ i ∈ tP, q i) := by
        simpa [tN, tP, Neg, Pos] using h
      rw [← h']
      exact hqt
    have hqPzero : (∑ i ∈ tP, q i) = 0 :=
      Finset.sum_eq_zero (fun i hi => hqpos_zero i (htPsub hi))
    rw [hqPzero, add_zero] at hqt_split
    exact hqU_ne hqt_split


lemma bsumN4_mod_two_eq_parity (r0 r1 r2 r3 : ℕ) (b0 b1 b2 b3 : Bool) :
    ((if b0 then r0 else 0) + (if b1 then r1 else 0) +
      (if b2 then r2 else 0) + (if b3 then r3 else 0)) % 2 =
    (((if b0 then r0 % 2 else 0) + (if b1 then r1 % 2 else 0) +
      (if b2 then r2 % 2 else 0) + (if b3 then r3 % 2 else 0)) % 2) := by
  have t0 : (if b0 then r0 else 0) =
      2 * (if b0 then r0 / 2 else 0) + (if b0 then r0 % 2 else 0) := by
    cases b0 <;> simp <;> omega
  have t1 : (if b1 then r1 else 0) =
      2 * (if b1 then r1 / 2 else 0) + (if b1 then r1 % 2 else 0) := by
    cases b1 <;> simp <;> omega
  have t2 : (if b2 then r2 else 0) =
      2 * (if b2 then r2 / 2 else 0) + (if b2 then r2 % 2 else 0) := by
    cases b2 <;> simp <;> omega
  have t3 : (if b3 then r3 else 0) =
      2 * (if b3 then r3 / 2 else 0) + (if b3 then r3 % 2 else 0) := by
    cases b3 <;> simp <;> omega
  change ((if b0 then r0 else 0) + (if b1 then r1 else 0) +
      (if b2 then r2 else 0) + (if b3 then r3 else 0)) % 2 =
    (((if b0 then r0 % 2 else 0) + (if b1 then r1 % 2 else 0) +
      (if b2 then r2 % 2 else 0) + (if b3 then r3 % 2 else 0)) % 2)
  rw [t0, t1, t2, t3]
  omega

lemma bsumN4_mod_two_eq_ones (r0 r1 r2 r3 : ℕ) (b0 b1 b2 b3 : Bool)
    (h0 : r0 % 2 = 1) (h1 : r1 % 2 = 1) (h2 : r2 % 2 = 1) (h3 : r3 % 2 = 1) :
    ((if b0 then r0 else 0) + (if b1 then r1 else 0) +
      (if b2 then r2 else 0) + (if b3 then r3 else 0)) % 2 =
    (((if b0 then 1 else 0) + (if b1 then 1 else 0) +
      (if b2 then 1 else 0) + (if b3 then 1 else 0)) % 2) := by
  rw [bsumN4_mod_two_eq_parity, h0, h1, h2, h3]

lemma bsumN4_mod_two_eq_first_two (r0 r1 r2 r3 : ℕ) (b0 b1 b2 b3 : Bool)
    (h0 : r0 % 2 = 1) (h1 : r1 % 2 = 1) (h2 : r2 % 2 = 0) (h3 : r3 % 2 = 0) :
    ((if b0 then r0 else 0) + (if b1 then r1 else 0) +
      (if b2 then r2 else 0) + (if b3 then r3 else 0)) % 2 =
    (((if b0 then 1 else 0) + (if b1 then 1 else 0)) % 2) := by
  rw [bsumN4_mod_two_eq_parity, h0, h1, h2, h3]
  simp


lemma nozero_case_n4_x0 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (hs : s.Nonempty) (hnz : ∀ i ∈ s, f i ≠ 0)
    (hle : ∀ i ∈ s, f i ≤ 2) (hsum : ∑ i ∈ s, f i = 0)
    (hn4 : (s.filter (fun i => f i < 0)).card = 4)
    (hx0 : (s.filter (fun i => f i = 1)).card = 0)
    (ho : (∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2) = 2 ∨
      (∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2) = 4) :
    ∃ q : ι → G, (∑ i ∈ s, (f i, q i)) = 0 ∧
      ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (f i, q i)) = 0 → t = s := by
  classical
  set Neg : Finset ι := s.filter (fun i => f i < 0)
  set Pos : Finset ι := s.filter (fun i => 0 < f i)
  have hn4' : Neg.card = 4 := hn4
  have hOdd1 : ∀ r : Fin 4, oddNat r ≤ 1 := by
    intro r; unfold oddNat; split_ifs <;> norm_num
  have hval_mod2_of_odd1 : ∀ r : Fin 4, oddNat r = 1 → r.val % 2 = 1 := by
    intro r hr
    have hc := oddNat_val_eq_mod_two r
    rw [hr] at hc
    norm_num at hc
    omega
  have hval_mod2_of_odd0 : ∀ r : Fin 4, oddNat r = 0 → r.val % 2 = 0 := by
    intro r hr
    have hc := oddNat_val_eq_mod_two r
    rw [hr] at hc
    norm_num at hc
    omega
  rcases ho with ho2 | ho4
  · -- o = 2
    set OddM : Finset ι := Neg.filter (fun i => ((-f i) % 2 = 1))
    set EvenM : Finset ι := Neg.filter (fun i => ¬ ((-f i) % 2 = 1))
    have hOddCardZ : (OddM.card : ℤ) = 2 := by
      have h := card_filter_odd_eq_o s f
      have h2 : (∑ i ∈ Neg, (-f i) % 2) = 2 := ho2
      simpa [OddM, Neg] using h.trans ho2
    have hOddCardNat : OddM.card = 2 := by exact_mod_cast hOddCardZ
    have hEvenCardNat : EvenM.card = 2 := by
      have h := Finset.card_filter_add_card_filter_not (s := Neg)
        (p := fun i => ((-f i) % 2 = 1))
      have h' : OddM.card + EvenM.card = 4 := by
        have hh : OddM.card + EvenM.card = Neg.card := by
          simpa [OddM, EvenM] using h
        omega
      omega
    obtain ⟨o1, o2, ho12, hOddEq⟩ := Finset.card_eq_two.mp hOddCardNat
    obtain ⟨e1, e2, he12, hEvenEq⟩ := Finset.card_eq_two.mp hEvenCardNat
    have ho1Odd : o1 ∈ OddM := by rw [hOddEq]; simp
    have ho2Odd : o2 ∈ OddM := by rw [hOddEq]; simp
    have he1Even : e1 ∈ EvenM := by rw [hEvenEq]; simp
    have he2Even : e2 ∈ EvenM := by rw [hEvenEq]; simp
    have ho1prop : (-f o1) % 2 = 1 := by
      have : o1 ∈ Neg.filter (fun i => ((-f i) % 2 = 1)) := ho1Odd
      exact (Finset.mem_filter.mp this).2
    have ho2prop : (-f o2) % 2 = 1 := by
      have : o2 ∈ Neg.filter (fun i => ((-f i) % 2 = 1)) := ho2Odd
      exact (Finset.mem_filter.mp this).2
    have he1prop : (-f e1) % 2 ≠ 1 := by
      have : e1 ∈ Neg.filter (fun i => ¬ ((-f i) % 2 = 1)) := he1Even
      exact (Finset.mem_filter.mp this).2
    have he2prop : (-f e2) % 2 ≠ 1 := by
      have : e2 ∈ Neg.filter (fun i => ¬ ((-f i) % 2 = 1)) := he2Even
      exact (Finset.mem_filter.mp this).2
    have he1zero : (-f e1) % 2 = 0 := by
      have h1 : 0 ≤ (-f e1) % 2 := Int.emod_nonneg (-f e1) (by norm_num)
      have h2 : (-f e1) % 2 < 2 := Int.emod_lt_of_pos (-f e1) (show (0 : ℤ) < 2 by norm_num)
      omega
    have he2zero : (-f e2) % 2 = 0 := by
      have h1 : 0 ≤ (-f e2) % 2 := Int.emod_nonneg (-f e2) (by norm_num)
      have h2 : (-f e2) % 2 < 2 := Int.emod_lt_of_pos (-f e2) (show (0 : ℤ) < 2 by norm_num)
      omega
    have ho1oddNat : oddNat (res4 (-f o1)) = 1 := by
      have hc := oddNat_res4_cast (-f o1)
      have hcast : ((oddNat (res4 (-f o1)) : ℕ) : ℤ) = 1 := by omega
      exact_mod_cast hcast
    have ho2oddNat : oddNat (res4 (-f o2)) = 1 := by
      have hc := oddNat_res4_cast (-f o2)
      have hcast : ((oddNat (res4 (-f o2)) : ℕ) : ℤ) = 1 := by omega
      exact_mod_cast hcast
    have he1oddNat : oddNat (res4 (-f e1)) = 0 := by
      have hc := oddNat_res4_cast (-f e1)
      have hcast : ((oddNat (res4 (-f e1)) : ℕ) : ℤ) = 0 := by omega
      exact_mod_cast hcast
    have he2oddNat : oddNat (res4 (-f e2)) = 0 := by
      have hc := oddNat_res4_cast (-f e2)
      have hcast : ((oddNat (res4 (-f e2)) : ℕ) : ℤ) = 0 := by omega
      exact_mod_cast hcast
    have hro1par : (res4 (-f o1)).val % 2 = 1 := hval_mod2_of_odd1 _ ho1oddNat
    have hro2par : (res4 (-f o2)).val % 2 = 1 := hval_mod2_of_odd1 _ ho2oddNat
    have hre1par : (res4 (-f e1)).val % 2 = 0 := hval_mod2_of_odd0 _ he1oddNat
    have hre2par : (res4 (-f e2)).val % 2 = 0 := hval_mod2_of_odd0 _ he2oddNat
    have ho1e1 : o1 ≠ e1 := by intro h; rw [h] at ho1prop; omega
    have ho1e2 : o1 ≠ e2 := by intro h; rw [h] at ho1prop; omega
    have ho2e1 : o2 ≠ e1 := by intro h; rw [h] at ho2prop; omega
    have ho2e2 : o2 ≠ e2 := by intro h; rw [h] at ho2prop; omega
    have hNegEq : Neg = {o1, o2, e1, e2} := by
      have hun := Finset.filter_union_filter_not_eq (fun i => ((-f i) % 2 = 1)) Neg
      have hun2 : OddM ∪ EvenM = Neg := by
        simpa [OddM, EvenM] using hun
      calc Neg = OddM ∪ EvenM := hun2.symm
        _ = {o1, o2} ∪ {e1, e2} := by rw [hOddEq, hEvenEq]
        _ = {o1, o2, e1, e2} := by
            apply Finset.ext
            intro x
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            tauto
    let q : ι → G := fun i =>
      if i = o1 then 0 else if i = o2 then enc 1
      else if i = e1 then enc 2 else if i = e2 then enc 3 else 0
    have hqo1 : q o1 = 0 := by simp [q]
    have hqo2 : q o2 = enc 1 := by simp [q, ho12.symm]
    have hqe1 : q e1 = enc 2 := by simp [q, ho1e1.symm, ho2e1.symm]
    have hqe2 : q e2 = enc 3 := by
      simp [q, ho1e2.symm, ho2e2.symm, he12.symm]
    refine ⟨q, ?_⟩
    apply good_x0 s f q hs hnz hle hsum hx0
    · intro i hi
      have hiP : i ∈ s.filter (fun i => 0 < f i) := hi
      have hnotNeg : i ∉ Neg := by
        intro hmem
        have h' : i ∈ s.filter (fun i => f i < 0) := hmem
        have hneg := (Finset.mem_filter.mp h').2
        have hpos := (Finset.mem_filter.mp hiP).2
        omega
      have hio1 : i ≠ o1 := by intro h; apply hnotNeg; rw [h, hNegEq]; simp
      have hio2 : i ≠ o2 := by intro h; apply hnotNeg; rw [h, hNegEq]; simp
      have hie1 : i ≠ e1 := by intro h; apply hnotNeg; rw [h, hNegEq]; simp
      have hie2 : i ≠ e2 := by intro h; apply hnotNeg; rw [h, hNegEq]; simp
      simp [q, hio1, hio2, hie1, hie2]
    · change (∑ i ∈ Neg, q i) = 0
      rw [hNegEq]
      rw [show ({o1, o2, e1, e2} : Finset ι) =
        insert o1 (insert o2 (insert e1 {e2})) from rfl]
      rw [Finset.sum_insert (by simp [ho12, ho1e1, ho1e2]),
          Finset.sum_insert (by simp [ho2e1, ho2e2]),
          Finset.sum_insert (by simp [he12]),
          Finset.sum_singleton, hqo1, hqo2, hqe1, hqe2]
      rw [zero_add, enc_two_add_three, enc_one_add_one]
    · intro U hU hUne hUneA hUeven
      have hUset : U ⊆ ({o1, o2, e1, e2} : Finset ι) := by
        intro i hi
        have hiN : i ∈ Neg := hU hi
        rw [hNegEq] at hiN
        exact hiN
      have hqU_eq : (∑ i ∈ U, q i) = bsumG4 (0 : G) (enc 1) (enc 2) (enc 3)
          (decide (o1 ∈ U)) (decide (o2 ∈ U)) (decide (e1 ∈ U)) (decide (e2 ∈ U)) := by
        have h := sum_eq_bsumG4 U o1 o2 e1 e2 q ho12 ho1e1 ho1e2 ho2e1 ho2e2 he12 hUset
        simpa [hqo1, hqo2, hqe1, hqe2] using h
      have hNRes_eq : (∑ i ∈ U, (res4 (-f i)).val) =
          bsumN4 (res4 (-f o1)).val (res4 (-f o2)).val
            (res4 (-f e1)).val (res4 (-f e2)).val
            (decide (o1 ∈ U)) (decide (o2 ∈ U)) (decide (e1 ∈ U)) (decide (e2 ∈ U)) := by
        have h := sum_eq_bsumN4 U o1 o2 e1 e2 (fun i => (res4 (-f i)).val)
          ho12 ho1e1 ho1e2 ho2e1 ho2e2 he12 hUset
        exact h
      have hSint : ((∑ i ∈ U, (res4 (-f i)).val : ℕ) : ℤ) % 2 = 0 := by
        rw [nat_sum_res4_mod_two U (fun i => -f i)]
        exact hUeven
      have hSnat : bsumN4 (res4 (-f o1)).val (res4 (-f o2)).val
          (res4 (-f e1)).val (res4 (-f e2)).val
          (decide (o1 ∈ U)) (decide (o2 ∈ U)) (decide (e1 ∈ U)) (decide (e2 ∈ U)) % 2 = 0 := by
        rw [hNRes_eq] at hSint
        omega
      have hCount : (((if decide (o1 ∈ U) then (1 : ℕ) else 0) +
          (if decide (o2 ∈ U) then 1 else 0)) % 2 = 0) := by
        have hpar := bsumN4_mod_two_eq_first_two
          (res4 (-f o1)).val (res4 (-f o2)).val (res4 (-f e1)).val (res4 (-f e2)).val
          (decide (o1 ∈ U)) (decide (o2 ∈ U)) (decide (e1 ∈ U)) (decide (e2 ∈ U))
          hro1par hro2par hre1par hre2par
        dsimp only [bsumN4] at hSnat
        rw [hpar] at hSnat
        exact hSnat
      have hOr : (decide (o1 ∈ U) || decide (o2 ∈ U) ||
          decide (e1 ∈ U) || decide (e2 ∈ U)) = true :=
        bool_or4_eq_true hUset hUne
      have hAnd : (decide (o1 ∈ U) && decide (o2 ∈ U) &&
          decide (e1 ∈ U) && decide (e2 ∈ U)) = false := by
        apply bool_and4_eq_false hUset
        intro hset
        apply hUneA
        have hUNeg : U = Neg := by rw [hset]; exact hNegEq.symm
        exact hUNeg
      intro hzeroU
      have hcheck := check_x0_o2 (decide (o1 ∈ U)) (decide (o2 ∈ U))
        (decide (e1 ∈ U)) (decide (e2 ∈ U)) hOr hAnd hCount
      apply hcheck
      rw [← hqU_eq]
      exact hzeroU
  · -- o = 4
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hN⟩ :=
      Finset.card_eq_four.mp hn4'
    have haN : a ∈ Neg := by rw [hN]; simp
    have hbN : b ∈ Neg := by rw [hN]; simp
    have hcN : c ∈ Neg := by rw [hN]; simp
    have hdN : d ∈ Neg := by rw [hN]; simp
    let ra : Fin 4 := res4 (-f a)
    let rb : Fin 4 := res4 (-f b)
    let rc : Fin 4 := res4 (-f c)
    let rd : Fin 4 := res4 (-f d)
    have hOddNatSum : oddNat ra + oddNat rb + oddNat rc + oddNat rd = 4 := by
      have h1' : (∑ i ∈ Neg, (oddNat (res4 (-f i)) : ℤ)) = 4 := by
        calc (∑ i ∈ Neg, (oddNat (res4 (-f i)) : ℤ))
            = ∑ i ∈ Neg, ((-f i) % 2) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact oddNat_res4_cast (-f i)
          _ = 4 := ho4
      have h2' : (∑ i ∈ Neg, (oddNat (res4 (-f i)) : ℤ)) =
          ((oddNat ra + oddNat rb + oddNat rc + oddNat rd : ℕ) : ℤ) := by
        rw [hN]
        rw [show ({a, b, c, d} : Finset ι) = insert a (insert b (insert c {d})) from rfl]
        rw [Finset.sum_insert (by simp [hab, hac, had]),
            Finset.sum_insert (by simp [hbc, hbd]),
            Finset.sum_insert (by simp [hcd]),
            Finset.sum_singleton]
        simp [ra, rb, rc, rd]
        push_cast
        ring
      have h3' : ((oddNat ra + oddNat rb + oddNat rc + oddNat rd : ℕ) : ℤ) = 4 := by
        rw [← h2']
        exact h1'
      exact_mod_cast h3'
    have hOdd_a : oddNat ra = 1 := by
      have := hOdd1 ra; have := hOdd1 rb; have := hOdd1 rc; have := hOdd1 rd; omega
    have hOdd_b : oddNat rb = 1 := by
      have := hOdd1 ra; have := hOdd1 rb; have := hOdd1 rc; have := hOdd1 rd; omega
    have hOdd_c : oddNat rc = 1 := by
      have := hOdd1 ra; have := hOdd1 rb; have := hOdd1 rc; have := hOdd1 rd; omega
    have hOdd_d : oddNat rd = 1 := by
      have := hOdd1 ra; have := hOdd1 rb; have := hOdd1 rc; have := hOdd1 rd; omega
    have hrapar : ra.val % 2 = 1 := hval_mod2_of_odd1 _ hOdd_a
    have hrbpar : rb.val % 2 = 1 := hval_mod2_of_odd1 _ hOdd_b
    have hrcpar : rc.val % 2 = 1 := hval_mod2_of_odd1 _ hOdd_c
    have hrdpar : rd.val % 2 = 1 := hval_mod2_of_odd1 _ hOdd_d
    let q : ι → G := fun i =>
      if i = a then 0 else if i = b then enc 1
      else if i = c then enc 2 else if i = d then enc 3 else 0
    have hqa : q a = 0 := by simp [q]
    have hqb : q b = enc 1 := by simp [q, hab.symm]
    have hqc : q c = enc 2 := by simp [q, hac.symm, hbc.symm]
    have hqd : q d = enc 3 := by simp [q, had.symm, hbd.symm, hcd.symm]
    refine ⟨q, ?_⟩
    apply good_x0 s f q hs hnz hle hsum hx0
    · intro i hi
      have hiP : i ∈ s.filter (fun i => 0 < f i) := hi
      have hnotNeg : i ∉ Neg := by
        intro hmem
        have h' : i ∈ s.filter (fun i => f i < 0) := hmem
        have hneg := (Finset.mem_filter.mp h').2
        have hpos := (Finset.mem_filter.mp hiP).2
        omega
      have hia : i ≠ a := by intro h; apply hnotNeg; rw [h]; exact haN
      have hib : i ≠ b := by intro h; apply hnotNeg; rw [h]; exact hbN
      have hic : i ≠ c := by intro h; apply hnotNeg; rw [h]; exact hcN
      have hid : i ≠ d := by intro h; apply hnotNeg; rw [h]; exact hdN
      simp [q, hia, hib, hic, hid]
    · change (∑ i ∈ Neg, q i) = 0
      rw [hN]
      rw [show ({a, b, c, d} : Finset ι) = insert a (insert b (insert c {d})) from rfl]
      rw [Finset.sum_insert (by simp [hab, hac, had]),
          Finset.sum_insert (by simp [hbc, hbd]),
          Finset.sum_insert (by simp [hcd]),
          Finset.sum_singleton, hqa, hqb, hqc, hqd]
      rw [zero_add, enc_two_add_three, enc_one_add_one]
    · intro U hU hUne hUneA hUeven
      have hUset : U ⊆ ({a, b, c, d} : Finset ι) := by
        intro i hi
        have hiN : i ∈ Neg := hU hi
        rw [hN] at hiN
        exact hiN
      have hqU_eq : (∑ i ∈ U, q i) = bsumG4 (0 : G) (enc 1) (enc 2) (enc 3)
          (decide (a ∈ U)) (decide (b ∈ U)) (decide (c ∈ U)) (decide (d ∈ U)) := by
        have h := sum_eq_bsumG4 U a b c d q hab hac had hbc hbd hcd hUset
        simpa [hqa, hqb, hqc, hqd] using h
      have hNRes_eq : (∑ i ∈ U, (res4 (-f i)).val) =
          bsumN4 ra.val rb.val rc.val rd.val
            (decide (a ∈ U)) (decide (b ∈ U)) (decide (c ∈ U)) (decide (d ∈ U)) := by
        have h := sum_eq_bsumN4 U a b c d (fun i => (res4 (-f i)).val)
          hab hac had hbc hbd hcd hUset
        simpa [ra, rb, rc, rd] using h
      have hSint : ((∑ i ∈ U, (res4 (-f i)).val : ℕ) : ℤ) % 2 = 0 := by
        rw [nat_sum_res4_mod_two U (fun i => -f i)]
        exact hUeven
      have hSnat : bsumN4 ra.val rb.val rc.val rd.val
          (decide (a ∈ U)) (decide (b ∈ U)) (decide (c ∈ U)) (decide (d ∈ U)) % 2 = 0 := by
        rw [hNRes_eq] at hSint
        omega
      have hCount : (((if decide (a ∈ U) then (1 : ℕ) else 0) +
          (if decide (b ∈ U) then 1 else 0) +
          (if decide (c ∈ U) then 1 else 0) +
          (if decide (d ∈ U) then 1 else 0)) % 2 = 0) := by
        have hpar := bsumN4_mod_two_eq_ones ra.val rb.val rc.val rd.val
          (decide (a ∈ U)) (decide (b ∈ U)) (decide (c ∈ U)) (decide (d ∈ U))
          hrapar hrbpar hrcpar hrdpar
        dsimp only [bsumN4] at hSnat
        rw [hpar] at hSnat
        exact hSnat
      have hOr : (decide (a ∈ U) || decide (b ∈ U) ||
          decide (c ∈ U) || decide (d ∈ U)) = true :=
        bool_or4_eq_true hUset hUne
      have hAnd : (decide (a ∈ U) && decide (b ∈ U) &&
          decide (c ∈ U) && decide (d ∈ U)) = false := by
        apply bool_and4_eq_false hUset
        intro hset
        apply hUneA
        have hUNeg : U = Neg := by rw [hset]; exact hN.symm
        exact hUNeg
      intro hzeroU
      have hcheck := check_x0_o4 (decide (a ∈ U)) (decide (b ∈ U))
        (decide (c ∈ U)) (decide (d ∈ U)) hOr hAnd hCount
      apply hcheck
      rw [← hqU_eq]
      exact hzeroU


lemma bool_or5_eq_true {ι : Type} [DecidableEq ι] {U : Finset ι} {a b c d e : ι}
    (hU : U ⊆ ({a, b, c, d, e} : Finset ι)) (hne : U.Nonempty) :
    (decide (a ∈ U) || decide (b ∈ U) || decide (c ∈ U) ||
      decide (d ∈ U) || decide (e ∈ U)) = true := by
  cases hv : (decide (a ∈ U) || decide (b ∈ U) || decide (c ∈ U) ||
      decide (d ∈ U) || decide (e ∈ U)) with
  | true => rfl
  | false =>
      exfalso
      rcases hne with ⟨x, hx⟩
      have hxset : x ∈ ({a, b, c, d, e} : Finset ι) := hU hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxset
      rcases hxset with rfl | rfl | rfl | rfl | rfl
      · have hdec : decide (x ∈ U) = true := decide_eq_true hx
        rw [hdec] at hv; simp at hv
      · have hdec : decide (x ∈ U) = true := decide_eq_true hx
        rw [hdec] at hv; simp at hv
      · have hdec : decide (x ∈ U) = true := decide_eq_true hx
        rw [hdec] at hv; simp at hv
      · have hdec : decide (x ∈ U) = true := decide_eq_true hx
        rw [hdec] at hv; simp at hv
      · have hdec : decide (x ∈ U) = true := decide_eq_true hx
        rw [hdec] at hv; simp at hv

lemma bool_and5_eq_false {ι : Type} [DecidableEq ι] {U : Finset ι} {a b c d e : ι}
    (hU : U ⊆ ({a, b, c, d, e} : Finset ι))
    (hne : U ≠ ({a, b, c, d, e} : Finset ι)) :
    (decide (a ∈ U) && decide (b ∈ U) && decide (c ∈ U) &&
      decide (d ∈ U) && decide (e ∈ U)) = false := by
  cases hv : (decide (a ∈ U) && decide (b ∈ U) && decide (c ∈ U) &&
      decide (d ∈ U) && decide (e ∈ U)) with
  | false => rfl
  | true =>
      exfalso
      have hmem := hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
      apply hne
      apply Finset.Subset.antisymm hU
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hmem.1.1.1.1
      · exact hmem.1.1.1.2
      · exact hmem.1.1.2
      · exact hmem.1.2
      · exact hmem.2


lemma nozero_case_n5 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (hs : s.Nonempty) (hnz : ∀ i ∈ s, f i ≠ 0)
    (hle : ∀ i ∈ s, f i ≤ 2) (hsum : ∑ i ∈ s, f i = 0)
    (hn5 : (s.filter (fun i => f i < 0)).card = 5)
    (hx0 : (s.filter (fun i => f i = 1)).card = 0)
    (ho4 : (∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2) = 4) :
    ∃ q : ι → G, (∑ i ∈ s, (f i, q i)) = 0 ∧
      ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (f i, q i)) = 0 → t = s := by
  classical
  set Neg : Finset ι := s.filter (fun i => f i < 0)
  set Pos : Finset ι := s.filter (fun i => 0 < f i)
  have hn5' : Neg.card = 5 := hn5
  have hval_mod2_of_odd1 : ∀ r : Fin 4, oddNat r = 1 → r.val % 2 = 1 := by
    intro r hr
    have hc := oddNat_val_eq_mod_two r
    rw [hr] at hc; norm_num at hc; omega
  have hval_mod2_of_odd0 : ∀ r : Fin 4, oddNat r = 0 → r.val % 2 = 0 := by
    intro r hr
    have hc := oddNat_val_eq_mod_two r
    rw [hr] at hc; norm_num at hc; omega
  have exists_u_odd : ∀ r : Fin 4, oddNat r = 1 → ∃ u : Fin 2, rodd u = r := by
    intro r hr
    fin_cases r
    · norm_num [oddNat] at hr
    · exact ⟨0, by simp [rodd]⟩
    · norm_num [oddNat] at hr
    · exact ⟨1, by simp [rodd]⟩
  have exists_v_even : ∀ r : Fin 4, oddNat r = 0 → ∃ v : Fin 2, reven v = r := by
    intro r hr
    fin_cases r
    · exact ⟨0, by simp [reven]⟩
    · norm_num [oddNat] at hr
    · exact ⟨1, by simp [reven]⟩
    · norm_num [oddNat] at hr
  set OddM : Finset ι := Neg.filter (fun i => ((-f i) % 2 = 1))
  set EvenM : Finset ι := Neg.filter (fun i => ¬ ((-f i) % 2 = 1))
  have hOddCardZ : (OddM.card : ℤ) = 4 := by
    have h := card_filter_odd_eq_o s f
    have h4 : (∑ i ∈ Neg, (-f i) % 2) = 4 := ho4
    simpa [OddM, Neg] using h.trans ho4
  have hOddCardNat : OddM.card = 4 := by exact_mod_cast hOddCardZ
  have hEvenCardNat : EvenM.card = 1 := by
    have h := Finset.card_filter_add_card_filter_not (s := Neg)
      (p := fun i => ((-f i) % 2 = 1))
    have hh : OddM.card + EvenM.card = Neg.card := by
      simpa [OddM, EvenM] using h
    omega
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hOddEq⟩ :=
    Finset.card_eq_four.mp hOddCardNat
  obtain ⟨e, hEvenEq⟩ := Finset.card_eq_one.mp hEvenCardNat
  have haOdd : a ∈ OddM := by rw [hOddEq]; simp
  have hbOdd : b ∈ OddM := by rw [hOddEq]; simp
  have hcOdd : c ∈ OddM := by rw [hOddEq]; simp
  have hdOdd : d ∈ OddM := by rw [hOddEq]; simp
  have heEven : e ∈ EvenM := by rw [hEvenEq]; simp
  have haprop : (-f a) % 2 = 1 := by
    have : a ∈ Neg.filter (fun i => ((-f i) % 2 = 1)) := haOdd
    exact (Finset.mem_filter.mp this).2
  have hbprop : (-f b) % 2 = 1 := by
    have : b ∈ Neg.filter (fun i => ((-f i) % 2 = 1)) := hbOdd
    exact (Finset.mem_filter.mp this).2
  have hcprop : (-f c) % 2 = 1 := by
    have : c ∈ Neg.filter (fun i => ((-f i) % 2 = 1)) := hcOdd
    exact (Finset.mem_filter.mp this).2
  have hdprop : (-f d) % 2 = 1 := by
    have : d ∈ Neg.filter (fun i => ((-f i) % 2 = 1)) := hdOdd
    exact (Finset.mem_filter.mp this).2
  have heprop_ne : (-f e) % 2 ≠ 1 := by
    have : e ∈ Neg.filter (fun i => ¬ ((-f i) % 2 = 1)) := heEven
    exact (Finset.mem_filter.mp this).2
  have heprop : (-f e) % 2 = 0 := by
    have h1 : 0 ≤ (-f e) % 2 := Int.emod_nonneg (-f e) (by norm_num)
    have h2 : (-f e) % 2 < 2 := Int.emod_lt_of_pos (-f e) (show (0 : ℤ) < 2 by norm_num)
    omega
  have hoddNat_of_prop1 : ∀ i : ι, (-f i) % 2 = 1 → oddNat (res4 (-f i)) = 1 := by
    intro i hi
    have hc := oddNat_res4_cast (-f i)
    have hcast : ((oddNat (res4 (-f i)) : ℕ) : ℤ) = 1 := by omega
    exact_mod_cast hcast
  have hoddNat_of_prop0 : ∀ i : ι, (-f i) % 2 = 0 → oddNat (res4 (-f i)) = 0 := by
    intro i hi
    have hc := oddNat_res4_cast (-f i)
    have hcast : ((oddNat (res4 (-f i)) : ℕ) : ℤ) = 0 := by omega
    exact_mod_cast hcast
  let ra : Fin 4 := res4 (-f a)
  let rb : Fin 4 := res4 (-f b)
  let rc : Fin 4 := res4 (-f c)
  let rd : Fin 4 := res4 (-f d)
  let re : Fin 4 := res4 (-f e)
  have hOdd_a : oddNat ra = 1 := hoddNat_of_prop1 a haprop
  have hOdd_b : oddNat rb = 1 := hoddNat_of_prop1 b hbprop
  have hOdd_c : oddNat rc = 1 := hoddNat_of_prop1 c hcprop
  have hOdd_d : oddNat rd = 1 := hoddNat_of_prop1 d hdprop
  have hOdd_e : oddNat re = 0 := hoddNat_of_prop0 e heprop
  have hrapar : ra.val % 2 = 1 := hval_mod2_of_odd1 _ hOdd_a
  have hrbpar : rb.val % 2 = 1 := hval_mod2_of_odd1 _ hOdd_b
  have hrcpar : rc.val % 2 = 1 := hval_mod2_of_odd1 _ hOdd_c
  have hrdpar : rd.val % 2 = 1 := hval_mod2_of_odd1 _ hOdd_d
  have hrepar : re.val % 2 = 0 := hval_mod2_of_odd0 _ hOdd_e
  obtain ⟨u0, hu0⟩ := exists_u_odd ra hOdd_a
  obtain ⟨u1, hu1⟩ := exists_u_odd rb hOdd_b
  obtain ⟨u2, hu2⟩ := exists_u_odd rc hOdd_c
  obtain ⟨u3, hu3⟩ := exists_u_odd rd hOdd_d
  obtain ⟨v0, hv0⟩ := exists_v_even re hOdd_e
  have hae : a ≠ e := by intro h; have h1 := haprop; rw [h] at h1; omega
  have hbe : b ≠ e := by intro h; have h1 := hbprop; rw [h] at h1; omega
  have hce : c ≠ e := by intro h; have h1 := hcprop; rw [h] at h1; omega
  have hde : d ≠ e := by intro h; have h1 := hdprop; rw [h] at h1; omega
  have hNegEq : Neg = {a, b, c, d, e} := by
    have hun := Finset.filter_union_filter_not_eq (fun i => ((-f i) % 2 = 1)) Neg
    have hun2 : OddM ∪ EvenM = Neg := by simpa [OddM, EvenM] using hun
    calc Neg = OddM ∪ EvenM := hun2.symm
      _ = {a, b, c, d} ∪ {e} := by rw [hOddEq, hEvenEq]
      _ = {a, b, c, d, e} := by
          apply Finset.ext
          intro x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          tauto
  let q : ι → G := fun i =>
    if i = a then h2 ra
    else if i = b then h5o rb
    else if i = c then h5o rc
    else if i = d then h5o rd
    else if i = e then h2 re
    else if 0 < f i then enc 1 else 0
  have hqa : q a = h2 ra := by simp [q]
  have hqb : q b = h5o rb := by simp [q, hab.symm]
  have hqc : q c = h5o rc := by simp [q, hac.symm, hbc.symm]
  have hqd : q d = h5o rd := by simp [q, had.symm, hbd.symm, hcd.symm]
  have hqe : q e = h2 re := by simp [q, hae.symm, hbe.symm, hce.symm, hde.symm]
  have hs_union : s = Neg ∪ Pos := by
    apply Finset.ext
    intro i
    constructor
    · intro hi
      exact Finset.mem_union.mpr (mem_neg_or_pos s f hnz hi)
    · intro hi
      rw [Finset.mem_union] at hi
      rcases hi with h | h
      · have h' : i ∈ s.filter (fun i => f i < 0) := h
        exact (Finset.mem_filter.mp h').1
      · have h' : i ∈ s.filter (fun i => 0 < f i) := h
        exact (Finset.mem_filter.mp h').1
  have hdisj : Disjoint Neg Pos := disjoint_neg_pos s f
  have hsum_negpos : (∑ i ∈ Neg, f i) + (∑ i ∈ Pos, f i) = 0 := by
    have h := sum_s_eq_neg_add_pos s f hnz
    rwa [hsum] at h
  have hpos_two : ∀ i ∈ Pos, f i = 2 := by
    intro i hi
    exact pos_all_two_of_card_one_zero s f hle hx0 i hi
  have hq_pos : ∀ i ∈ Pos, q i = enc 1 := by
    intro i hi
    have hiP : i ∈ s.filter (fun i => 0 < f i) := hi
    have hpos : 0 < f i := (Finset.mem_filter.mp hiP).2
    have hnotNeg : i ∉ Neg := by
      intro hmem
      have h' : i ∈ s.filter (fun i => f i < 0) := hmem
      have hneg := (Finset.mem_filter.mp h').2
      omega
    have hia : i ≠ a := by intro h; apply hnotNeg; rw [h, hNegEq]; simp
    have hib : i ≠ b := by intro h; apply hnotNeg; rw [h, hNegEq]; simp
    have hic : i ≠ c := by intro h; apply hnotNeg; rw [h, hNegEq]; simp
    have hid : i ≠ d := by intro h; apply hnotNeg; rw [h, hNegEq]; simp
    have hie : i ≠ e := by intro h; apply hnotNeg; rw [h, hNegEq]; simp
    simp [q, hia, hib, hic, hid, hie, hpos]
  have hTPsum : (∑ i ∈ Pos, f i) = 2 * (Pos.card : ℤ) := by
    calc (∑ i ∈ Pos, f i) = ∑ i ∈ Pos, (2 : ℤ) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hpos_two i hi
      _ = 2 * (Pos.card : ℤ) := by simp [mul_comm]
  have hPosSumQ : (∑ i ∈ Pos, q i) =
      if (((∑ i ∈ Pos, f i) / 2) % 2 = 0) then (0 : G) else enc 1 := by
    have hrew : (∑ i ∈ Pos, q i) = ∑ i ∈ Pos, (enc 1 : G) :=
      Finset.sum_congr rfl hq_pos
    rw [hrew, sum_const_G]
    rw [hTPsum]
    have hdiv : (2 * (Pos.card : ℤ)) / 2 = (Pos.card : ℤ) :=
      Int.mul_ediv_cancel_left (Pos.card : ℤ) (by norm_num)
    rw [hdiv]
    by_cases hz : Pos.card % 2 = 0
    · have hzi : (Pos.card : ℤ) % 2 = 0 := by omega
      rw [if_pos hz, if_pos hzi]
    · have hzi : ¬ ((Pos.card : ℤ) % 2 = 0) := by omega
      rw [if_neg hz, if_neg hzi]
  have hNegSumQ : (∑ i ∈ Neg, q i) =
      h2 ra + h5o rb + h5o rc + h5o rd + h2 re := by
    change (∑ i ∈ Neg, q i) = _
    rw [hNegEq]
    rw [show ({a, b, c, d, e} : Finset ι) =
      insert a (insert b (insert c (insert d {e}))) from rfl]
    rw [Finset.sum_insert (by simp [hab, hac, had, hae]),
        Finset.sum_insert (by simp [hbc, hbd, hbe]),
        Finset.sum_insert (by simp [hcd, hce]),
        Finset.sum_insert (by simp [hde]),
        Finset.sum_singleton, hqa, hqb, hqc, hqd, hqe]
    ring
  have hresSum : fin4 (ra.val + rb.val + rc.val + rd.val + re.val) =
      res4 (∑ i ∈ Neg, -f i) := by
    have h := fin4_sum_res4_eq_res4_sum Neg (fun i => -f i)
    have hsumRes : (∑ i ∈ Neg, (res4 (-f i)).val) =
        ra.val + rb.val + rc.val + rd.val + re.val := by
      change (∑ i ∈ Neg, (res4 (-f i)).val) = _
      rw [hNegEq]
      rw [show ({a, b, c, d, e} : Finset ι) =
        insert a (insert b (insert c (insert d {e}))) from rfl]
      rw [Finset.sum_insert (by simp [hab, hac, had, hae]),
          Finset.sum_insert (by simp [hbc, hbd, hbe]),
          Finset.sum_insert (by simp [hcd, hce]),
          Finset.sum_insert (by simp [hde]),
          Finset.sum_singleton]
      simp [ra, rb, rc, rd, re]
      ring
    rwa [hsumRes] at h
  have hnegmag : (∑ i ∈ Neg, -f i) = ∑ i ∈ Pos, f i := by
    rw [Finset.sum_neg_distrib]
    omega
  have hTNegEven : (∑ i ∈ Neg, -f i) % 2 = 0 := by
    rw [hnegmag, hTPsum]
    omega
  have hNegSumQ' : (∑ i ∈ Neg, q i) =
      if (((∑ i ∈ Pos, f i) / 2) % 2 = 0) then (0 : G) else enc 1 := by
    rw [hNegSumQ]
    have htot := check_n5_total u0 u1 u2 u3 v0
    rw [hu0, hu1, hu2, hu3, hv0] at htot
    rw [htot]
    have ht := target2_fin4_val (ra.val + rb.val + rc.val + rd.val + re.val)
    rw [ht, hresSum, target2_res4_eq (∑ i ∈ Neg, -f i) hTNegEven, hnegmag]
  have htotQ : (∑ i ∈ s, q i) = 0 := by
    have hq_union : (∑ i ∈ s, q i) = (∑ i ∈ Neg, q i) + (∑ i ∈ Pos, q i) := by
      conv_lhs => rw [hs_union]
      rw [Finset.sum_union hdisj]
    rw [hq_union, hNegSumQ', hPosSumQ, g_add_self]
  refine ⟨q, (pair_sum_zero_iff s f q).mpr ⟨hsum, htotQ⟩, ?_⟩
  intro t ht hne hpairt
  rcases (pair_sum_zero_iff t f q).mp hpairt with ⟨hft, hqt⟩
  set tN : Finset ι := t ∩ Neg
  set tP : Finset ι := t ∩ Pos
  have ht_union : t = tN ∪ tP := by
    have h := t_eq_inter_neg_union_inter_pos s f hnz ht
    simpa [tN, tP, Neg, Pos] using h
  have htNne : tN.Nonempty := by
    simpa [tN, Neg] using inter_neg_nonempty_of_sum_zero s f hnz ht hne hft
  have htPne : tP.Nonempty := by
    simpa [tP, Pos] using inter_pos_nonempty_of_sum_zero s f hnz ht hne hft
  have htNsub : tN ⊆ Neg := by simpa [tN] using Finset.inter_subset_right
  have htPsub : tP ⊆ Pos := by simpa [tP] using Finset.inter_subset_right
  have hft_split : (∑ i ∈ tN, f i) + (∑ i ∈ tP, f i) = 0 := by
    have h := sum_t_eq_inter_neg_add_inter_pos s f f hnz ht
    have h' : (∑ i ∈ t, f i) = (∑ i ∈ tN, f i) + (∑ i ∈ tP, f i) := by
      simpa [tN, tP, Neg, Pos] using h
    rw [← h']
    exact hft
  have hqt_split : (∑ i ∈ tN, q i) + (∑ i ∈ tP, q i) = 0 := by
    have h := sum_t_eq_inter_neg_add_inter_pos s f q hnz ht
    have h' : (∑ i ∈ t, q i) = (∑ i ∈ tN, q i) + (∑ i ∈ tP, q i) := by
      simpa [tN, tP, Neg, Pos] using h
    rw [← h']
    exact hqt
  by_cases hNfull : tN = Neg
  · have htPfull : tP = Pos := by
      have hNfull' : t ∩ s.filter (fun i => f i < 0) = s.filter (fun i => f i < 0) := by
        simpa [tN, Neg] using hNfull
      simpa [tP, Pos] using
        inter_pos_eq_Pos_of_inter_neg_eq_Neg s f hnz hsum ht hft hNfull'
    calc t = tN ∪ tP := ht_union
      _ = Neg ∪ Pos := by rw [hNfull, htPfull]
      _ = s := hs_union.symm
  · exfalso
    have htP_two : ∀ i ∈ tP, f i = 2 := by
      intro i hi
      exact hpos_two i (htPsub hi)
    have hT_eq : (∑ i ∈ tN, (-f i)) = ∑ i ∈ tP, f i := by
      rw [Finset.sum_neg_distrib]
      omega
    have hTPsum_t : (∑ i ∈ tP, f i) = 2 * (tP.card : ℤ) := by
      calc (∑ i ∈ tP, f i) = ∑ i ∈ tP, (2 : ℤ) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact htP_two i hi
        _ = 2 * (tP.card : ℤ) := by simp [mul_comm]
    have hTeven : (∑ i ∈ tP, f i) % 2 = 0 := by
      rw [hTPsum_t]
      omega
    have hqP_eq : (∑ i ∈ tP, q i) =
        if (((∑ i ∈ tP, f i) / 2) % 2 = 0) then (0 : G) else enc 1 := by
      have hrew : (∑ i ∈ tP, q i) = ∑ i ∈ tP, (enc 1 : G) :=
        Finset.sum_congr rfl (fun i hi => hq_pos i (htPsub hi))
      rw [hrew, sum_const_G, hTPsum_t]
      have hdiv : (2 * (tP.card : ℤ)) / 2 = (tP.card : ℤ) :=
        Int.mul_ediv_cancel_left (tP.card : ℤ) (by norm_num)
      rw [hdiv]
      by_cases hz : tP.card % 2 = 0
      · have hzi : (tP.card : ℤ) % 2 = 0 := by omega
        rw [if_pos hz, if_pos hzi]
      · have hzi : ¬ ((tP.card : ℤ) % 2 = 0) := by omega
        rw [if_neg hz, if_neg hzi]
    have hUset : tN ⊆ ({a, b, c, d, e} : Finset ι) := by
      intro i hi
      have hiN : i ∈ Neg := htNsub hi
      rw [hNegEq] at hiN
      exact hiN
    have hqN_eq : (∑ i ∈ tN, q i) =
        bsumG5 (h2 ra) (h5o rb) (h5o rc) (h5o rd) (h2 re)
          (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN))
          (decide (d ∈ tN)) (decide (e ∈ tN)) := by
      have h := sum_eq_bsumG5 tN a b c d e q hab hac had hae hbc hbd hbe hcd hce hde hUset
      simpa [hqa, hqb, hqc, hqd, hqe] using h
    have hNRes_eq : (∑ i ∈ tN, (res4 (-f i)).val) =
        bsumN5 ra.val rb.val rc.val rd.val re.val
          (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN))
          (decide (d ∈ tN)) (decide (e ∈ tN)) := by
      have h := sum_eq_bsumN5 tN a b c d e (fun i => (res4 (-f i)).val)
        hab hac had hae hbc hbd hbe hcd hce hde hUset
      simpa [ra, rb, rc, rd, re] using h
    have hfinN : fin4 (bsumN5 ra.val rb.val rc.val rd.val re.val
        (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN))
        (decide (d ∈ tN)) (decide (e ∈ tN))) =
        res4 (∑ i ∈ tN, (-f i)) := by
      have h := fin4_sum_res4_eq_res4_sum tN (fun i => -f i)
      rwa [hNRes_eq] at h
    have hOr : (decide (a ∈ tN) || decide (b ∈ tN) || decide (c ∈ tN) ||
        decide (d ∈ tN) || decide (e ∈ tN)) = true :=
      bool_or5_eq_true hUset htNne
    have hAnd : (decide (a ∈ tN) && decide (b ∈ tN) && decide (c ∈ tN) &&
        decide (d ∈ tN) && decide (e ∈ tN)) = false := by
      apply bool_and5_eq_false hUset
      intro hset
      apply hNfull
      have hUNeg : tN = Neg := by rw [hset]; exact hNegEq.symm
      exact hUNeg
    have hTNegEven : (∑ i ∈ tN, (-f i)) % 2 = 0 := by
      rw [hT_eq]
      exact hTeven
    have hSnat : bsumN5 ra.val rb.val rc.val rd.val re.val
        (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN))
        (decide (d ∈ tN)) (decide (e ∈ tN)) % 2 = 0 := by
      have hSint : ((∑ i ∈ tN, (res4 (-f i)).val : ℕ) : ℤ) % 2 = 0 := by
        rw [nat_sum_res4_mod_two tN (fun i => -f i)]
        exact hTNegEven
      rw [hNRes_eq] at hSint
      omega
    have htarget_eq : target2 (bsumN5 ra.val rb.val rc.val rd.val re.val
        (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN))
        (decide (d ∈ tN)) (decide (e ∈ tN))) =
        if (((∑ i ∈ tP, f i) / 2) % 2 = 0) then (0 : G) else enc 1 := by
      have h1' := target2_fin4_val (bsumN5 ra.val rb.val rc.val rd.val re.val
        (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN))
        (decide (d ∈ tN)) (decide (e ∈ tN)))
      rw [h1', hfinN, hT_eq]
      exact target2_res4_eq (∑ i ∈ tP, f i) hTeven
    rw [← hu0, ← hu1, ← hu2, ← hu3, ← hv0] at hSnat
    have hcheck := check_n5_sub u0 u1 u2 u3 v0
      (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN))
      (decide (d ∈ tN)) (decide (e ∈ tN)) hOr hAnd hSnat
    rw [hu0, hu1, hu2, hu3, hv0] at hcheck
    have heqNP : (∑ i ∈ tN, q i) = (∑ i ∈ tP, q i) :=
      eq_of_add_eq_zero_char2 hqt_split
    have hL_eq : bsumG5 (h2 ra) (h5o rb) (h5o rc) (h5o rd) (h2 re)
        (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN))
        (decide (d ∈ tN)) (decide (e ∈ tN)) =
        target2 (bsumN5 ra.val rb.val rc.val rd.val re.val
          (decide (a ∈ tN)) (decide (b ∈ tN)) (decide (c ∈ tN))
          (decide (d ∈ tN)) (decide (e ∈ tN))) := by
      rw [← hqN_eq, heqNP, hqP_eq, htarget_eq]
    exact hcheck hL_eq


theorem nozero_suff {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (hs : s.Nonempty)
    (hnz : ∀ i ∈ s, f i ≠ 0)
    (hle : ∀ i ∈ s, f i ≤ 2)
    (hsum : ∑ i ∈ s, f i = 0)
    (hcond :
      let n := (s.filter fun i => f i < 0).card
      let m := (s.filter fun i => 0 < f i).card
      let x := ((s.filter fun i => f i = 1).card : ℤ)
      let o := ∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2
      n ≤ 3 ∨ m ≤ 3 ∨ (n = 4 ∧ x + 2 ≤ o) ∨ (n = 5 ∧ x = 0 ∧ o = 4)) :
    let n := (s.filter fun i => f i < 0).card
    let m := (s.filter fun i => 0 < f i).card
    let x := ((s.filter fun i => f i = 1).card : ℤ)
    let o := ∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2
    ∃ q : ι → G, (∑ i ∈ s, (f i, q i)) = 0 ∧
      ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (f i, q i)) = 0 → t = s := by
  classical
  dsimp only at hcond ⊢
  set Neg : Finset ι := s.filter (fun i => f i < 0)
  set Pos : Finset ι := s.filter (fun i => 0 < f i)
  set x : ℤ := ((s.filter (fun i => f i = 1)).card : ℤ)
  set o : ℤ := ∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2
  rcases hcond with hn3 | hm3 | h4 | h5
  · exact nozero_case_neg_le3 s f hs hnz hsum hn3
  · exact nozero_case_pos_le3 s f hs hnz hsum hm3
  · rcases h4 with ⟨hn4, hxo⟩
    have hx_nonneg : 0 ≤ x := by
      have h : 0 ≤ ((s.filter (fun i => f i = 1)).card : ℤ) := by
        exact_mod_cast Nat.zero_le _
      exact h
    have ho_nonneg : 0 ≤ o := o_nonneg s f
    have ho_le4 : o ≤ 4 := by
      have h := o_le_card s f Neg (show Neg = s.filter (fun i => f i < 0) from rfl)
      rw [hn4] at h
      change (∑ i ∈ Neg, (-f i) % 2) ≤ (4 : ℤ) at h
      exact h
    have ho_par : o % 2 = x % 2 := o_parity_x s f hnz hle hsum
    have hxcases : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hxcases with hx0 | hx1 | hx2
    · have hx0nat : (s.filter (fun i => f i = 1)).card = 0 := by
        have : ((s.filter (fun i => f i = 1)).card : ℤ) = 0 := hx0
        exact_mod_cast this
      have ho24 : (∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2) = 2 ∨
          (∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2) = 4 := by
        have : o = 2 ∨ o = 4 := by omega
        exact this
      exact nozero_case_n4_x0 s f hs hnz hle hsum hn4 hx0nat ho24
    · have hx1nat : (s.filter (fun i => f i = 1)).card = 1 := by
        have : ((s.filter (fun i => f i = 1)).card : ℤ) = 1 := hx1
        exact_mod_cast this
      have ho3 : (∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2) = 3 := by
        have : o = 3 := by omega
        exact this
      exact nozero_case_n4_x1 s f hs hnz hle hsum hn4 hx1nat ho3
    · have hx2nat : (s.filter (fun i => f i = 1)).card = 2 := by
        have : ((s.filter (fun i => f i = 1)).card : ℤ) = 2 := hx2
        exact_mod_cast this
      have ho4 : (∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2) = 4 := by
        have : o = 4 := by omega
        exact this
      exact nozero_case_n4_x2 s f hs hnz hle hsum hn4 hx2nat ho4
  · rcases h5 with ⟨hn5, hx0, ho4⟩
    have hx0nat : (s.filter (fun i => f i = 1)).card = 0 := by
      have : ((s.filter (fun i => f i = 1)).card : ℤ) = 0 := hx0
      exact_mod_cast this
    exact nozero_case_n5 s f hs hnz hle hsum hn5 hx0nat ho4


end KLNSuff


namespace KLNMixed
abbrev G := Fin 2 → ZMod 2

lemma G_add_self (g : G) : g + g = 0 := by decide +revert

lemma G_card_three_zero (a b c : G) :
    a = 0 ∨ b = 0 ∨ c = 0 ∨ a + b = 0 ∨ a + c = 0 ∨ b + c = 0 ∨ a + b + c = 0 := by
  decide +revert

lemma sum_pair_fst {ι : Type} (t : Finset ι) (f : ι → ℤ) (q : ι → G) :
    (∑ i ∈ t, (f i, q i)).1 = ∑ i ∈ t, f i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

lemma sum_pair_snd {ι : Type} (t : Finset ι) (f : ι → ℤ) (q : ι → G) :
    (∑ i ∈ t, (f i, q i)).2 = ∑ i ∈ t, q i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

lemma pair_sum_eq_zero_iff {ι : Type} (t : Finset ι) (f : ι → ℤ) (q : ι → G) :
    (∑ i ∈ t, (f i, q i)) = 0 ↔ (∑ i ∈ t, f i = 0 ∧ ∑ i ∈ t, q i = 0) := by
  constructor
  · intro h
    have h1 : (∑ i ∈ t, (f i, q i)).1 = 0 := by rw [h]; rfl
    have h2 : (∑ i ∈ t, (f i, q i)).2 = 0 := by rw [h]; rfl
    exact ⟨(sum_pair_fst t f q) ▸ h1, (sum_pair_snd t f q) ▸ h2⟩
  · rintro ⟨h1, h2⟩
    apply Prod.ext
    · rw [sum_pair_fst]; exact h1
    · rw [sum_pair_snd]; exact h2


section Counts
variable {ι : Type} [DecidableEq ι]

def negSet (U : Finset ι) (f : ι → ℤ) : Finset ι := U.filter (fun i => f i < 0)
def posSet (U : Finset ι) (f : ι → ℤ) : Finset ι := U.filter (fun i => 0 < f i)
def oneSet (U : Finset ι) (f : ι → ℤ) : Finset ι := U.filter (fun i => f i = 1)
def twoSet (U : Finset ι) (f : ι → ℤ) : Finset ι := U.filter (fun i => f i = 2)
def oddNegSet (U : Finset ι) (f : ι → ℤ) : Finset ι :=
  (negSet U f).filter (fun i => (-f i) % 2 = 1)
def evenNegSet (U : Finset ι) (f : ι → ℤ) : Finset ι :=
  (negSet U f).filter (fun i => (-f i) % 2 = 0)

def nCard (U : Finset ι) (f : ι → ℤ) : ℕ := (negSet U f).card
def xCard (U : Finset ι) (f : ι → ℤ) : ℕ := (oneSet U f).card
def oCard (U : Finset ι) (f : ι → ℤ) : ℕ := (oddNegSet U f).card
def yCard (U : Finset ι) (f : ι → ℤ) : ℕ := (twoSet U f).card
def oCnt (U : Finset ι) (f : ι → ℤ) : ℤ :=
  ∑ i ∈ negSet U f, (-f i) % 2

lemma sum_emod_two (N : Finset ι) (g : ι → ℤ) :
    (∑ i ∈ N, g i % 2) = ((N.filter (fun i => g i % 2 = 1)).card : ℤ) := by
  have h : (∑ i ∈ N, g i % 2) =
      (∑ i ∈ N, if g i % 2 = 1 then (1 : ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    rcases Int.emod_two_eq_zero_or_one (g i) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [h]
  simp [Finset.sum_boole]

lemma oCnt_eq_card (U : Finset ι) (f : ι → ℤ) :
    oCnt U f = (oCard U f : ℤ) := by
  simp [oCnt, oCard, oddNegSet, sum_emod_two]

lemma one_two_eq_pos (U : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2) :
    oneSet U f ∪ twoSet U f = posSet U f := by
  classical
  ext i
  simp only [oneSet, twoSet, posSet, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hi, h1⟩ | ⟨hi, h2⟩)
    · exact ⟨hi, by omega⟩
    · exact ⟨hi, by omega⟩
  · rintro ⟨hi, hp⟩
    have hne : f i ≠ 0 := hnz i hi
    have hle' : f i ≤ 2 := hle i hi
    have : f i = 1 ∨ f i = 2 := by omega
    rcases this with h1 | h2
    · exact Or.inl ⟨hi, h1⟩
    · exact Or.inr ⟨hi, h2⟩

lemma one_disjoint_two (U : Finset ι) (f : ι → ℤ) :
    Disjoint (oneSet U f) (twoSet U f) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp [oneSet, twoSet] at h1 h2
  omega

lemma neg_disjoint_pos (U : Finset ι) (f : ι → ℤ) :
    Disjoint (negSet U f) (posSet U f) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp [negSet, posSet] at h1 h2
  omega

lemma neg_union_pos (U : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ U, f i ≠ 0) :
    negSet U f ∪ posSet U f = U := by
  classical
  ext i
  simp only [negSet, posSet, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  · intro hi
    have hne : f i ≠ 0 := hnz i hi
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨hi, h⟩
    · exact Or.inr ⟨hi, h⟩

lemma odd_even_neg_union (U : Finset ι) (f : ι → ℤ) :
    oddNegSet U f ∪ evenNegSet U f = negSet U f := by
  classical
  ext i
  simp only [oddNegSet, evenNegSet, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  · intro hi
    rcases Int.emod_two_eq_zero_or_one ((-f i)) with h0 | h1
    · exact Or.inr ⟨hi, h0⟩
    · exact Or.inl ⟨hi, h1⟩

lemma odd_disjoint_even_neg (U : Finset ι) (f : ι → ℤ) :
    Disjoint (oddNegSet U f) (evenNegSet U f) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp [oddNegSet, evenNegSet] at h1 h2
  omega

lemma sum_pos_eq (U : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2) :
    (∑ i ∈ posSet U f, f i) = (xCard U f : ℤ) + 2 * (yCard U f : ℤ) := by
  classical
  have hU : posSet U f = oneSet U f ∪ twoSet U f := (one_two_eq_pos U f hnz hle).symm
  rw [hU, Finset.sum_union (one_disjoint_two U f)]
  have h1 : (∑ i ∈ oneSet U f, f i) = (xCard U f : ℤ) := by
    have hconst : (∑ i ∈ oneSet U f, f i) = ∑ i ∈ oneSet U f, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    rw [hconst]
    simp [oneSet, xCard]
  have h2 : (∑ i ∈ twoSet U f, f i) = 2 * (yCard U f : ℤ) := by
    have : (∑ i ∈ twoSet U f, f i) = ∑ i ∈ twoSet U f, (2 : ℤ) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [twoSet] at hi
      exact hi.2
    rw [this]
    simp [twoSet, yCard, mul_comm]
  rw [h1, h2]

lemma sum_neg_mag_eq (U : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2)
    (hsum : ∑ i ∈ U, f i = 0) :
    (∑ i ∈ negSet U f, (-f i)) = (xCard U f : ℤ) + 2 * (yCard U f : ℤ) := by
  classical
  have hu := neg_union_pos U f hnz
  have hsum' : (∑ i ∈ negSet U f, f i) + (∑ i ∈ posSet U f, f i) = 0 := by
    rw [← Finset.sum_union (neg_disjoint_pos U f), hu]
    exact hsum
  have hneg : (∑ i ∈ negSet U f, (-f i)) = - (∑ i ∈ negSet U f, f i) := by
    simp [Finset.sum_neg_distrib]
  have hpos := sum_pos_eq U f hnz hle
  have hnegSum : (∑ i ∈ negSet U f, f i) = -((xCard U f : ℤ) + 2 * (yCard U f : ℤ)) := by
    rw [hpos] at hsum'
    omega
  rw [hneg, hnegSum]
  ring

end Counts

section Helpers
variable {ι : Type} [DecidableEq ι]

lemma oCnt_modEq_x (U : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2)
    (hsum : ∑ i ∈ U, f i = 0) :
    oCnt U f ≡ (xCard U f : ℤ) [ZMOD 2] := by
  have h1 : oCnt U f ≡ (∑ i ∈ negSet U f, (-f i)) [ZMOD 2] := by
    unfold oCnt
    apply Int.ModEq.sum
    intro i hi
    unfold Int.ModEq
    simp [Int.emod_emod]
  have h2 : (xCard U f : ℤ) + 2 * (yCard U f : ℤ) ≡ (xCard U f : ℤ) [ZMOD 2] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(yCard U f : ℤ), ?_⟩
    ring
  calc
    oCnt U f ≡ (∑ i ∈ negSet U f, (-f i)) [ZMOD 2] := h1
    _ = (xCard U f : ℤ) + 2 * (yCard U f : ℤ) := sum_neg_mag_eq U f hnz hle hsum
    _ ≡ (xCard U f : ℤ) [ZMOD 2] := h2

lemma parity_exists (U : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2)
    (hsum : ∑ i ∈ U, f i = 0) :
    ∃ t : ℤ, (oCard U f : ℤ) - (xCard U f : ℤ) = 2 * t := by
  have hm := oCnt_modEq_x U f hnz hle hsum
  rw [oCnt_eq_card] at hm
  rw [Int.modEq_iff_dvd] at hm
  rcases hm with ⟨t, ht⟩
  exact ⟨-t, by omega⟩

lemma oCard_le_nCard (U : Finset ι) (f : ι → ℤ) :
    oCard U f ≤ nCard U f := by
  apply Finset.card_le_card
  intro i hi
  simp [oddNegSet, negSet] at hi
  simp [negSet, hi.1]

lemma exists_partition_of_card {κ : Type} [DecidableEq κ]
    (N : Finset κ) (P : Finset ι) (c : κ → ℕ)
    (hsum : ∑ i ∈ N, c i = P.card) :
    ∃ B : κ → Finset ι,
      (∀ i ∈ N, B i ⊆ P ∧ (B i).card = c i) ∧
      (∀ i ∈ N, ∀ j ∈ N, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ p ∈ P, ∃ i ∈ N, p ∈ B i) := by
  classical
  revert P c
  induction N using Finset.induction_on with
  | empty =>
      intro P c hsum
      have hP : P = ∅ := by
        apply Finset.card_eq_zero.mp
        simpa using hsum.symm
      refine ⟨fun _ => ∅, ?_, ?_, ?_⟩
      · intro i hi; simp at hi
      · intro i hi; simp at hi
      · intro p hp; rw [hP] at hp; simp at hp
  | insert a N ha ih =>
      intro P c hsum
      rw [Finset.sum_insert ha] at hsum
      have hca : c a ≤ P.card := by omega
      obtain ⟨A, hAP, hAcard⟩ := Finset.exists_subset_card_eq hca
      let P' := P \ A
      have hP'card : P'.card = ∑ i ∈ N, c i := by
        have hcarddiff := Finset.card_sdiff_of_subset hAP
        simp only [P']
        rw [hcarddiff, hAcard]
        omega
      obtain ⟨B', hB'sub, hB'disj, hB'cover⟩ := ih P' c hP'card.symm
      let B : κ → Finset ι := fun i => if i = a then A else B' i
      refine ⟨B, ?_, ?_, ?_⟩
      · intro i hi
        rw [Finset.mem_insert] at hi
        rcases hi with hia | hiN
        · subst i
          simp [B, hAP, hAcard]
        · have hne : i ≠ a := fun h => ha (h ▸ hiN)
          have hsub := (hB'sub i hiN).1
          have hcard := (hB'sub i hiN).2
          simp [B, hne, hsub.trans (Finset.sdiff_subset), hcard]
      · intro i hi j hj hij
        rw [Finset.mem_insert] at hi hj
        rcases hi with hia | hiN
        · subst i
          rcases hj with hja | hjN
          · subst j
            exact (hij rfl).elim
          · have hne : j ≠ a := fun h => ha (h ▸ hjN)
            rw [Finset.disjoint_left]
            intro x hx hx'
            have hx'P' : x ∈ P' := (hB'sub j hjN).1 (by simpa [B, hne] using hx')
            exact (Finset.mem_sdiff.mp hx'P').2 (by simpa [B] using hx)
        · rcases hj with hja | hjN
          · subst j
            have hne : i ≠ a := fun h => ha (h ▸ hiN)
            rw [Finset.disjoint_left]
            intro x hx hx'
            have hxP' : x ∈ P' := (hB'sub i hiN).1 (by simpa [B, hne] using hx)
            exact (Finset.mem_sdiff.mp hxP').2 (by simpa [B] using hx')
          · have hnei : i ≠ a := fun h => ha (h ▸ hiN)
            have hnej : j ≠ a := fun h => ha (h ▸ hjN)
            simpa [B, hnei, hnej] using hB'disj i hiN j hjN hij
      · intro p hp
        by_cases hpA : p ∈ A
        · exact ⟨a, Finset.mem_insert_self a N, by simp [B, hpA]⟩
        · have hpP' : p ∈ P' := Finset.mem_sdiff.mpr ⟨hp, hpA⟩
          obtain ⟨i, hiN, hpi⟩ := hB'cover p hpP'
          refine ⟨i, Finset.mem_insert_of_mem hiN, ?_⟩
          have hne : i ≠ a := fun h => ha (h ▸ hiN)
          simpa [B, hne] using hpi

lemma exists_bounded_sum {κ : Type} [DecidableEq κ]
    (N : Finset κ) (c : κ → ℕ) (L : ℕ)
    (hL : L ≤ ∑ i ∈ N, c i) :
    ∃ q : κ → ℕ, (∀ i ∈ N, q i ≤ c i) ∧ (∑ i ∈ N, q i = L) := by
  classical
  revert c L
  induction N using Finset.induction_on with
  | empty =>
      intro c L hL
      have hL0 : L = 0 := by simpa using hL
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro i hi; simp at hi
      · simp [hL0]
  | insert a N ha ih =>
      intro c L hL
      rw [Finset.sum_insert ha] at hL
      by_cases hle : L ≤ c a
      · refine ⟨fun i => if i = a then L else 0, ?_, ?_⟩
        · intro i hi
          rw [Finset.mem_insert] at hi
          rcases hi with hia | hiN
          · subst i
            simp [hle]
          · have hne : i ≠ a := fun h => ha (h ▸ hiN)
            simp [hne]
        · rw [Finset.sum_insert ha]
          have hzero : (∑ i ∈ N, (if i = a then L else 0)) = 0 := by
            apply Finset.sum_eq_zero
            intro i hiN
            have hne : i ≠ a := fun h => ha (h ▸ hiN)
            simp [hne]
          simp [hzero]
      · have hrem : L - c a ≤ ∑ i ∈ N, c i := by omega
        obtain ⟨q', hq'bound, hq'sum⟩ := ih c (L - c a) hrem
        refine ⟨fun i => if i = a then c a else q' i, ?_, ?_⟩
        · intro i hi
          rw [Finset.mem_insert] at hi
          rcases hi with hia | hiN
          · subst i
            simp
          · have hne : i ≠ a := fun h => ha (h ▸ hiN)
            simp [hne]
            exact hq'bound i hiN
        · rw [Finset.sum_insert ha]
          have hsumN : (∑ i ∈ N, (if i = a then c a else q' i)) = ∑ i ∈ N, q' i := by
            apply Finset.sum_congr rfl
            intro i hiN
            have hne : i ≠ a := fun h => ha (h ▸ hiN)
            simp [hne]
          rw [hsumN, hq'sum]
          simp
          omega

end Helpers

section SubsetSums
variable {ι : Type} [DecidableEq ι]

lemma sum_eq_two_card (P : Finset ι) (f : ι → ℤ)
    (hval : ∀ i ∈ P, f i = 2) :
    (∑ i ∈ P, f i) = 2 * (P.card : ℤ) := by
  have h : (∑ i ∈ P, f i) = ∑ i ∈ P, (2 : ℤ) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hval i hi
  rw [h]
  simp [mul_comm]

lemma subset_sum_all_two (P : Finset ι) (f : ι → ℤ)
    (hval : ∀ i ∈ P, f i = 2)
    (a : ℤ) (ha0 : 0 ≤ a) (haeven : a % 2 = 0)
    (hale : a ≤ ∑ i ∈ P, f i) :
    ∃ Q ⊆ P, ∑ i ∈ Q, f i = a := by
  classical
  rw [sum_eq_two_card P f hval] at hale
  have hdvd : (2 : ℤ) ∣ a := Int.dvd_iff_emod_eq_zero.mpr haeven
  rcases hdvd with ⟨t, ht⟩
  have ht0 : 0 ≤ t := by omega
  let c : ℕ := t.toNat
  have hct : (c : ℤ) = t := Int.toNat_of_nonneg ht0
  have hc_le_int : (c : ℤ) ≤ (P.card : ℤ) := by omega
  have hc_le : c ≤ P.card := by omega
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq hc_le
  refine ⟨Q, hQP, ?_⟩
  rw [sum_eq_two_card Q f (fun i hi => hval i (hQP hi)), hQcard]
  omega

lemma sum_one_two (P : Finset ι) (f : ι → ℤ)
    (hval : ∀ i ∈ P, f i = 1 ∨ f i = 2) :
    (∑ i ∈ P, f i) =
      ((P.filter (fun i => f i = 1)).card : ℤ) +
      2 * ((P.filter (fun i => f i = 2)).card : ℤ) := by
  classical
  let P1 := P.filter (fun i => f i = 1)
  let P2 := P.filter (fun i => f i = 2)
  have hunion : P1 ∪ P2 = P := by
    ext i
    simp only [P1, P2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      rcases hval i hi with h1 | h2
      · exact Or.inl ⟨hi, h1⟩
      · exact Or.inr ⟨hi, h2⟩
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [P1, P2, Finset.mem_filter] at h1 h2
    omega
  have hsumP : (∑ i ∈ P, f i) = ∑ i ∈ (P1 ∪ P2), f i := by rw [hunion]
  rw [hsumP, Finset.sum_union hdisj]
  have h1 : (∑ i ∈ P1, f i) = (P1.card : ℤ) := by
    have hconst : (∑ i ∈ P1, f i) = ∑ i ∈ P1, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    rw [hconst]
    simp
  have h2 : (∑ i ∈ P2, f i) = 2 * (P2.card : ℤ) := by
    apply sum_eq_two_card
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  rw [h1, h2]

lemma subset_sum_one_two (P : Finset ι) (f : ι → ℤ)
    (hval : ∀ i ∈ P, f i = 1 ∨ f i = 2)
    (hone : ∃ i ∈ P, f i = 1)
    (a : ℤ) (ha0 : 0 ≤ a) (hale : a ≤ ∑ i ∈ P, f i) :
    ∃ Q ⊆ P, ∑ i ∈ Q, f i = a := by
  classical
  let P1 := P.filter (fun i => f i = 1)
  let P2 := P.filter (fun i => f i = 2)
  have hsum := sum_one_two P f hval
  have hXpos : 1 ≤ P1.card := by
    rcases hone with ⟨i, hiP, hi1⟩
    have himem : i ∈ P1 := by simp [P1, hiP, hi1]
    exact Finset.card_pos.mpr ⟨i, himem⟩
  let A : ℕ := a.toNat
  have hAcast : (A : ℤ) = a := Int.toNat_of_nonneg ha0
  have hAleInt : (A : ℤ) ≤ (P1.card : ℤ) + 2 * (P2.card : ℤ) := by
    simpa [P1, P2, hAcast] using hale.trans_eq hsum
  have hAle : A ≤ P1.card + 2 * P2.card := by omega
  let c : ℕ := min P2.card (A / 2)
  let b : ℕ := A - 2 * c
  have hcle : c ≤ P2.card := Nat.min_le_left _ _
  have hcdiv : c ≤ A / 2 := Nat.min_le_right _ _
  have hbc : b + 2 * c = A := by
    have h2c : 2 * c ≤ A := by omega
    dsimp [b]
    omega
  have hbX : b ≤ P1.card := by
    by_cases hY : P2.card ≤ A / 2
    · have hcY : c = P2.card := Nat.min_eq_left hY
      dsimp [b]
      rw [hcY]
      omega
    · have hYlt : A / 2 < P2.card := Nat.lt_of_not_ge hY
      have hcA : c = A / 2 := Nat.min_eq_right (le_of_lt hYlt)
      have hmod : A - 2 * (A / 2) = A % 2 := by omega
      have hmodle : A % 2 ≤ 1 := by omega
      dsimp [b]
      rw [hcA]
      omega
  obtain ⟨Q1, hQ1P1, hQ1card⟩ := Finset.exists_subset_card_eq (by simpa [P1] using hbX)
  obtain ⟨Q2, hQ2P2, hQ2card⟩ := Finset.exists_subset_card_eq (by simpa [P2] using hcle)
  have hQ1P : Q1 ⊆ P := hQ1P1.trans (Finset.filter_subset _ _)
  have hQ2P : Q2 ⊆ P := hQ2P2.trans (Finset.filter_subset _ _)
  have hdisj : Disjoint Q1 Q2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hx1' : x ∈ P1 := hQ1P1 hx1
    have hx2' : x ∈ P2 := hQ2P2 hx2
    simp only [P1, P2, Finset.mem_filter] at hx1' hx2'
    omega
  refine ⟨Q1 ∪ Q2, Finset.union_subset hQ1P hQ2P, ?_⟩
  rw [Finset.sum_union hdisj]
  have hsum1 : (∑ i ∈ Q1, f i) = (b : ℤ) := by
    have hconst : (∑ i ∈ Q1, f i) = ∑ i ∈ Q1, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hiP1 := hQ1P1 hi
      exact (Finset.mem_filter.mp hiP1).2
    rw [hconst]
    simp [hQ1card]
  have hsum2 : (∑ i ∈ Q2, f i) = 2 * (c : ℤ) := by
    rw [← hQ2card]
    apply sum_eq_two_card
    intro i hi
    have hiP2 := hQ2P2 hi
    exact (Finset.mem_filter.mp hiP2).2
  rw [hsum1, hsum2]
  omega

end SubsetSums

section AtomType
variable {ι : Type} [DecidableEq ι]

lemma single_lt_sum_erase {N : Finset ι} {g : ι → ℤ}
    (hpos : ∀ i ∈ N, 0 < g i) {p q : ι} (hp : p ∈ N) (hq : q ∈ N) (hqp : q ≠ p) :
    g p < ∑ i ∈ N, g i := by
  have hqE : q ∈ N.erase p := Finset.mem_erase.mpr ⟨hqp, hq⟩
  have hposE : 0 < ∑ i ∈ N.erase p, g i := by
    apply Finset.sum_pos
    · intro i hi
      exact hpos i (Finset.mem_of_mem_erase hi)
    · exact ⟨q, hqE⟩
  have hdec := Finset.add_sum_erase N g hp
  omega

lemma atom_type (U : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2)
    {A : Finset ι} (hAU : A ⊆ U) (hAne : A.Nonempty)
    (hAsum : ∑ i ∈ A, f i = 0)
    (hatom : ∀ B ⊆ A, B.Nonempty → B ≠ A → (∑ i ∈ B, f i ≠ 0)) :
    (∃ p ∈ A, f p < 0 ∧ (∀ i ∈ A, i ≠ p → 0 < f i))
    ∨
    (∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ f p < 0 ∧ f q < 0 ∧
        (-f p) % 2 = 1 ∧ (-f q) % 2 = 1 ∧
        (∀ i ∈ A, i ≠ p → i ≠ q → f i = 2)) := by
  classical
  have hnzA : ∀ i ∈ A, f i ≠ 0 := fun i hi => hnz i (hAU hi)
  have hleA : ∀ i ∈ A, f i ≤ 2 := fun i hi => hle i (hAU hi)
  let N := negSet A f
  let P := posSet A f
  have hPsubA : P ⊆ A := by
    intro i hi
    have hi' : i ∈ A.filter (fun i => 0 < f i) := by simpa [P, posSet] using hi
    exact (Finset.mem_filter.mp hi').1
  have hNsubA : N ⊆ A := by
    intro i hi
    have hi' : i ∈ A.filter (fun i => f i < 0) := by simpa [N, negSet] using hi
    exact (Finset.mem_filter.mp hi').1
  have hp_mem_iff : ∀ i, i ∈ P ↔ i ∈ A ∧ 0 < f i := by
    intro i; simp [P, posSet]
  have hn_mem_iff : ∀ i, i ∈ N ↔ i ∈ A ∧ f i < 0 := by
    intro i; simp [N, negSet]
  have hNne : N.Nonempty := by
    by_contra hNne'
    have hNempty : N = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNne'
    have hApos : ∀ i ∈ A, 0 < f i := by
      intro i hi
      have hne := hnzA i hi
      have hnotneg : ¬ f i < 0 := by
        intro hlt
        have hiN : i ∈ N := (hn_mem_iff i).mpr ⟨hi, hlt⟩
        rw [hNempty] at hiN
        simp at hiN
      omega
    have hsumpos : 0 < ∑ i ∈ A, f i :=
      Finset.sum_pos (fun i hi => hApos i hi) hAne
    omega
  have hmag_eq : (∑ i ∈ N, (-f i)) = (∑ i ∈ P, f i) := by
    have h1 := sum_neg_mag_eq A f hnzA hleA hAsum
    have h2 := sum_pos_eq A f hnzA hleA
    simpa [N, P] using h1.trans h2.symm
  have hmag_pos : ∀ i ∈ N, 0 < (-f i) := by
    intro i hi
    have h := (hn_mem_iff i).mp hi
    omega
  have hvalP : ∀ i ∈ P, f i = 1 ∨ f i = 2 := by
    intro i hi
    have h := (hp_mem_iff i).mp hi
    have hle' : f i ≤ 2 := hleA i h.1
    omega
  have hcontra_subset :
      ∀ {p q : ι} (hpN : p ∈ N) (hqN : q ∈ N) (hpq : p ≠ q)
        (hQ : ∃ Q ⊆ P, ∑ i ∈ Q, f i = -f p),
        False := by
    intro p q hpN hqN hpq hQ
    rcases hQ with ⟨Q, hQP, hQsum⟩
    have hpA : p ∈ A := hNsubA hpN
    have hpq_neg : f p < 0 := ((hn_mem_iff p).mp hpN).2
    have hpQ : p ∉ Q := by
      intro hpQ
      have hpP := hQP hpQ
      have hpos := ((hp_mem_iff p).mp hpP).2
      omega
    have hBsub : insert p Q ⊆ A := by
      apply Finset.insert_subset
      · exact hpA
      · exact hQP.trans hPsubA
    have hBne : (insert p Q).Nonempty := ⟨p, Finset.mem_insert_self p Q⟩
    have hBneq : insert p Q ≠ A := by
      intro hBeq
      have hqA : q ∈ A := hNsubA hqN
      have hqB : q ∈ insert p Q := by rw [hBeq]; exact hqA
      rcases Finset.mem_insert.mp hqB with hqp | hqQ
      · exact hpq hqp.symm
      · have hqP := hQP hqQ
        have hqneg := ((hn_mem_iff q).mp hqN).2
        have hqpos := ((hp_mem_iff q).mp hqP).2
        omega
    have hsumB : (∑ i ∈ insert p Q, f i) = 0 := by
      rw [Finset.sum_insert hpQ, hQsum]
      omega
    exact (hatom (insert p Q) hBsub hBne hBneq) hsumB
  by_cases hNcard1 : N.card = 1
  · left
    obtain ⟨p, hNeq⟩ := Finset.card_eq_one.mp hNcard1
    have hpN : p ∈ N := by rw [hNeq]; simp
    have hpA : p ∈ A := hNsubA hpN
    have hfp : f p < 0 := ((hn_mem_iff p).mp hpN).2
    refine ⟨p, hpA, hfp, ?_⟩
    intro i hiA hip
    have hne := hnzA i hiA
    have hnotneg : ¬ f i < 0 := by
      intro hlt
      have hiN : i ∈ N := (hn_mem_iff i).mpr ⟨hiA, hlt⟩
      have : i = p := by
        rw [hNeq] at hiN
        simpa using hiN
      exact hip this
    omega
  · right
    have hN2 : 1 < N.card := by
      have hpos : 0 < N.card := Finset.card_pos.mpr hNne
      omega
    obtain ⟨p, hpN, q, hqN, hpq⟩ := Finset.one_lt_card.mp hN2
    have hqp : q ≠ p := hpq.symm
    have hPnoone : ∀ i ∈ P, f i ≠ 1 := by
      intro r hrP hfr1
      have hp_lt : (-f p) < ∑ i ∈ N, (-f i) :=
        single_lt_sum_erase hmag_pos hpN hqN hqp
      have hale : (-f p) ≤ ∑ i ∈ P, f i := by rw [← hmag_eq]; omega
      have hnegp : 0 ≤ -f p := by
        have := ((hn_mem_iff p).mp hpN).2
        omega
      obtain ⟨Q, hQP, hQsum⟩ :=
        subset_sum_one_two P f hvalP ⟨r, hrP, hfr1⟩ (-f p) hnegp hale
      exact hcontra_subset hpN hqN hpq ⟨Q, hQP, hQsum⟩
    have hPtwo : ∀ i ∈ P, f i = 2 := by
      intro i hi
      rcases hvalP i hi with h1 | h2
      · exact False.elim (hPnoone i hi h1)
      · exact h2
    have hNodd : ∀ i ∈ N, (-f i) % 2 = 1 := by
      intro r hrN
      rcases Int.emod_two_eq_zero_or_one (-f r) with h0 | h1
      · exfalso
        have herase : (N.erase r).Nonempty := by
          have hcardpos : 0 < (N.erase r).card := by
            rw [Finset.card_erase_of_mem hrN]
            omega
          exact Finset.card_pos.mp hcardpos
        obtain ⟨s, hsE⟩ := herase
        have hsN : s ∈ N := Finset.mem_of_mem_erase hsE
        have hsr : s ≠ r := (Finset.mem_erase.mp hsE).1
        have hr_lt : (-f r) < ∑ i ∈ N, (-f i) :=
          single_lt_sum_erase hmag_pos hrN hsN hsr
        have hale : (-f r) ≤ ∑ i ∈ P, f i := by rw [← hmag_eq]; omega
        have hneg0 : 0 ≤ -f r := le_of_lt (hmag_pos r hrN)
        obtain ⟨Q, hQP, hQsum⟩ :=
          subset_sum_all_two P f hPtwo (-f r) hneg0 h0 hale
        exact hcontra_subset hrN hsN hsr.symm ⟨Q, hQP, hQsum⟩
      · exact h1
    have hNcard_le2 : N.card ≤ 2 := by
      by_contra hgt
      have hN3 : 2 < N.card := by omega
      have hEraseCard : 1 < (N.erase p).card := by
        rw [Finset.card_erase_of_mem hpN]
        omega
      obtain ⟨q', hq'E, r, hrE, hqr⟩ := Finset.one_lt_card.mp hEraseCard
      have hq'N : q' ∈ N := Finset.mem_of_mem_erase hq'E
      have hq'p : q' ≠ p := (Finset.mem_erase.mp hq'E).1
      have hrN : r ∈ N := Finset.mem_of_mem_erase hrE
      have hrp : r ≠ p := (Finset.mem_erase.mp hrE).1
      have hmod_sum : ((-f p) + (-f q')) % 2 = 0 := by
        have hp1 := hNodd p hpN
        have hq1 := hNodd q' hq'N
        omega
      have hposE : ∀ i ∈ N.erase p, 0 < (-f i) := by
        intro i hi
        exact hmag_pos i (Finset.mem_of_mem_erase hi)
      have hq'_lt_erase : (-f q') < ∑ i ∈ N.erase p, (-f i) :=
        single_lt_sum_erase hposE hq'E hrE hqr.symm
      have hdec := Finset.add_sum_erase N (fun i => -f i) hpN
      have hp_lt : (-f p) + (-f q') < ∑ i ∈ N, (-f i) := by omega
      have hale : (-f p) + (-f q') ≤ ∑ i ∈ P, f i := by rw [← hmag_eq]; omega
      have hneg0 : 0 ≤ (-f p) + (-f q') := by
        have := hmag_pos p hpN
        have := hmag_pos q' hq'N
        omega
      obtain ⟨Q, hQP, hQsum⟩ :=
        subset_sum_all_two P f hPtwo ((-f p) + (-f q')) hneg0 hmod_sum hale
      have hpA : p ∈ A := hNsubA hpN
      have hq'A : q' ∈ A := hNsubA hq'N
      have hpq' : p ≠ q' := hq'p.symm
      have hpQ : p ∉ Q := by
        intro hpQ
        have hpP := hQP hpQ
        have := ((hp_mem_iff p).mp hpP).2
        have := ((hn_mem_iff p).mp hpN).2
        omega
      have hq'Q : q' ∉ Q := by
        intro hq'Q
        have hq'P := hQP hq'Q
        have := ((hp_mem_iff q').mp hq'P).2
        have := ((hn_mem_iff q').mp hq'N).2
        omega
      let B := insert p (insert q' Q)
      have hBsub : B ⊆ A := by
        apply Finset.insert_subset
        · exact hpA
        · apply Finset.insert_subset
          · exact hq'A
          · exact hQP.trans hPsubA
      have hBne : B.Nonempty := ⟨p, Finset.mem_insert_self p (insert q' Q)⟩
      have hBneq : B ≠ A := by
        intro hBeq
        have hrA : r ∈ A := hNsubA hrN
        have hrB : r ∈ B := by rw [hBeq]; exact hrA
        simp only [B, Finset.mem_insert] at hrB
        rcases hrB with hrp' | hrq' | hrQ
        · exact hrp hrp'
        · exact hqr hrq'.symm
        · have hrP := hQP hrQ
          have := ((hp_mem_iff r).mp hrP).2
          have := ((hn_mem_iff r).mp hrN).2
          omega
      have hpQ' : p ∉ insert q' Q := by
        simp only [Finset.mem_insert]
        rintro (h | h)
        · exact hpq' h
        · exact hpQ h
      have hsumB : (∑ i ∈ B, f i) = 0 := by
        dsimp [B]
        rw [Finset.sum_insert hpQ', Finset.sum_insert hq'Q, hQsum]
        have hp_neg := ((hn_mem_iff p).mp hpN).2
        have hq_neg := ((hn_mem_iff q').mp hq'N).2
        omega
      exact (hatom B hBsub hBne hBneq) hsumB
    have hNcard2 : N.card = 2 := le_antisymm hNcard_le2 (Nat.succ_le_of_lt hN2)
    have hpA : p ∈ A := hNsubA hpN
    have hqA : q ∈ A := hNsubA hqN
    have hfp : f p < 0 := ((hn_mem_iff p).mp hpN).2
    have hfq : f q < 0 := ((hn_mem_iff q).mp hqN).2
    have hoddp : (-f p) % 2 = 1 := hNodd p hpN
    have hoddq : (-f q) % 2 = 1 := hNodd q hqN
    have hpair_sub : ({p, q} : Finset ι) ⊆ N := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hpN
      · exact hqN
    have hpair_eq : ({p, q} : Finset ι) = N := by
      apply Finset.eq_of_subset_of_card_le hpair_sub
      simp [hpq, hNcard2]
    refine ⟨p, hpA, q, hqA, hpq, hfp, hfq, hoddp, hoddq, ?_⟩
    intro i hiA hip hiq
    have hne := hnzA i hiA
    have hnotneg : ¬ f i < 0 := by
      intro hlt
      have hiN : i ∈ N := (hn_mem_iff i).mpr ⟨hiA, hlt⟩
      have hipq : i ∈ ({p, q} : Finset ι) := by
        rw [hpair_eq]; exact hiN
      simp only [Finset.mem_insert, Finset.mem_singleton] at hipq
      rcases hipq with h | h
      · exact hip h
      · exact hiq h
    have hipos : 0 < f i := by omega
    have hiP : i ∈ P := (hp_mem_iff i).mpr ⟨hiA, hipos⟩
    rcases hvalP i hiP with h1 | h2
    · exact False.elim (hPnoone i hiP h1)
    · exact h2

end AtomType

section BoundCases
variable {ι : Type} [DecidableEq ι]

lemma nCard_pos (U : Finset ι) (f : ι → ℤ)
    (hU : U.Nonempty)
    (hnz : ∀ i ∈ U, f i ≠ 0)
    (hsum : ∑ i ∈ U, f i = 0) :
    0 < nCard U f := by
  classical
  by_contra hnot
  have hcard0 : nCard U f = 0 := Nat.eq_zero_of_not_pos hnot
  have hnegempty : negSet U f = ∅ := Finset.card_eq_zero.mp hcard0
  have hpos : ∀ i ∈ U, 0 < f i := by
    intro i hi
    have hne := hnz i hi
    have hnotneg : ¬ f i < 0 := by
      intro hlt
      have hiN : i ∈ negSet U f := by simp [negSet, hi, hlt]
      rw [hnegempty] at hiN
      simp at hiN
    omega
  have hsumpos : 0 < ∑ i ∈ U, f i :=
    Finset.sum_pos (fun i hi => hpos i hi) hU
  omega

lemma bound_le_two_cases (U : Finset ι) (f : ι → ℤ)
    (hU : U.Nonempty)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2)
    (hsum : ∑ i ∈ U, f i = 0)
    (hB : 2 * (nCard U f : ℤ) - max 0 ((oCard U f : ℤ) - (xCard U f : ℤ)) ≤ 2) :
    nCard U f = 1 ∨ (nCard U f = 2 ∧ oCard U f = 2 ∧ xCard U f = 0) := by
  classical
  obtain ⟨t, ht⟩ := parity_exists U f hnz hle hsum
  have hnpos : 0 < nCard U f := nCard_pos U f hU hnz hsum
  have ho_le_n : (oCard U f : ℤ) ≤ (nCard U f : ℤ) := by
    exact_mod_cast oCard_le_nCard U f
  have hxnonneg : (0 : ℤ) ≤ (xCard U f : ℤ) := by
    exact_mod_cast Nat.zero_le (xCard U f)
  by_cases hox : (xCard U f : ℤ) ≤ (oCard U f : ℤ)
  · have hmax : max 0 ((oCard U f : ℤ) - (xCard U f : ℤ)) =
        (oCard U f : ℤ) - (xCard U f : ℤ) := max_eq_right (by omega)
    have hB' : 2 * (nCard U f : ℤ) - ((oCard U f : ℤ) - (xCard U f : ℤ)) ≤ 2 := by
      rwa [hmax] at hB
    have ht_nonneg : 0 ≤ t := by omega
    have hnt : (nCard U f : ℤ) - t ≤ 1 := by omega
    have ht_le1 : t ≤ 1 := by omega
    by_cases ht0 : t = 0
    · have hn_le : (nCard U f : ℤ) ≤ 1 := by omega
      have hn_ge : (1 : ℤ) ≤ (nCard U f : ℤ) := by omega
      have hn_eq : (nCard U f : ℤ) = 1 := by omega
      left
      exact_mod_cast hn_eq
    · have ht1 : t = 1 := by omega
      have hn_le : (nCard U f : ℤ) ≤ 2 := by omega
      have ho_ge : (2 : ℤ) ≤ (oCard U f : ℤ) := by omega
      have hn_ge : (2 : ℤ) ≤ (nCard U f : ℤ) := by omega
      have hn_eq : (nCard U f : ℤ) = 2 := by omega
      have ho_eq : (oCard U f : ℤ) = 2 := by omega
      have hx_eq : (xCard U f : ℤ) = 0 := by omega
      right
      exact ⟨by exact_mod_cast hn_eq, by exact_mod_cast ho_eq, by exact_mod_cast hx_eq⟩
  · have hmax : max 0 ((oCard U f : ℤ) - (xCard U f : ℤ)) = 0 := max_eq_left (by omega)
    have hB' : 2 * (nCard U f : ℤ) ≤ 2 := by rwa [hmax] at hB
    have hn_le : (nCard U f : ℤ) ≤ 1 := by omega
    have hn_ge : (1 : ℤ) ≤ (nCard U f : ℤ) := by omega
    have hn_eq : (nCard U f : ℤ) = 1 := by omega
    left
    exact_mod_cast hn_eq

end BoundCases

section NoProper
variable {ι : Type} [DecidableEq ι]

lemma nCard_one_no_proper (U : Finset ι) (f : ι → ℤ)
    (hU : U.Nonempty)
    (hnz : ∀ i ∈ U, f i ≠ 0)
    (hsum : ∑ i ∈ U, f i = 0)
    (hn : nCard U f = 1) :
    ∀ A ⊆ U, A.Nonempty → A ≠ U → (∑ i ∈ A, f i ≠ 0) := by
  classical
  intro A hAU hAne hAneU hAsum
  have hNcard : (negSet U f).card = 1 := by simpa [nCard] using hn
  obtain ⟨p, hNeq⟩ := Finset.card_eq_one.mp hNcard
  have hpN : p ∈ negSet U f := by rw [hNeq]; simp
  have hpU : p ∈ U := (Finset.mem_filter.mp hpN).1
  have hfpneg : f p < 0 := (Finset.mem_filter.mp hpN).2
  have hotherpos : ∀ i ∈ U, i ≠ p → 0 < f i := by
    intro i hiU hip
    have hne := hnz i hiU
    have hnotneg : ¬ f i < 0 := by
      intro hlt
      have hiN : i ∈ negSet U f := by simp [negSet, hiU, hlt]
      have : i = p := by rw [hNeq] at hiN; simpa using hiN
      exact hip this
    omega
  have hAhasneg : ∃ r ∈ A, f r < 0 := by
    by_contra hno
    have hposA : ∀ i ∈ A, 0 < f i := by
      intro i hiA
      have hne := hnz i (hAU hiA)
      have hnotneg : ¬ f i < 0 := fun hlt => hno ⟨i, hiA, hlt⟩
      omega
    have hpossum : 0 < ∑ i ∈ A, f i :=
      Finset.sum_pos (fun i hi => hposA i hi) hAne
    omega
  obtain ⟨r, hrA, hrneg⟩ := hAhasneg
  have hpA : p ∈ A := by
    have hrU := hAU hrA
    have hrN : r ∈ negSet U f := by simp [negSet, hrU, hrneg]
    have : r = p := by rw [hNeq] at hrN; simpa using hrN
    rwa [this] at hrA
  have hBsubP : A.erase p ⊆ posSet U f := by
    intro i hiB
    have hiA := Finset.mem_of_mem_erase hiB
    have hip := (Finset.mem_erase.mp hiB).1
    have hiU := hAU hiA
    have hpos : 0 < f i := hotherpos i hiU hip
    simp [posSet, hiU, hpos]
  have hP_eq : posSet U f = U.erase p := by
    ext i
    simp only [posSet, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hiU, hpos⟩
      refine ⟨?_, hiU⟩
      intro hip
      rw [hip] at hpos
      omega
    · rintro ⟨hip, hiU⟩
      exact ⟨hiU, hotherpos i hiU hip⟩
  have hsumB : (∑ i ∈ A.erase p, f i) = ∑ i ∈ posSet U f, f i := by
    have hAdec := Finset.add_sum_erase A f hpA
    have hUdec := Finset.add_sum_erase U f hpU
    rw [← hP_eq] at hUdec
    omega
  have hB_eq_P : A.erase p = posSet U f := by
    by_contra hne
    have hdiffne : (posSet U f \ (A.erase p)).Nonempty := by
      have hneempty : posSet U f \ (A.erase p) ≠ ∅ := by
        intro hempty
        have hsub : posSet U f ⊆ A.erase p := by
          intro i hiP
          by_contra hiB
          have : i ∈ posSet U f \ (A.erase p) := Finset.mem_sdiff.mpr ⟨hiP, hiB⟩
          rw [hempty] at this
          simp at this
        exact hne (Finset.Subset.antisymm hBsubP hsub)
      exact Finset.nonempty_iff_ne_empty.mpr hneempty
    have hdiffpos : 0 < ∑ i ∈ (posSet U f \ (A.erase p)), f i := by
      apply Finset.sum_pos
      · intro i hi
        have hiP := (Finset.mem_sdiff.mp hi).1
        exact (Finset.mem_filter.mp hiP).2
      · exact hdiffne
    have hsdiff := Finset.sum_sdiff (f := f) hBsubP
    omega
  have hAeq : A = U := by
    have hAins := Finset.insert_erase hpA
    have hUins := Finset.insert_erase hpU
    rw [← hAins, ← hUins, hB_eq_P, hP_eq]
  exact hAneU hAeq

lemma nCard_two_odd_no_ones_no_proper (U : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2)
    (hsum : ∑ i ∈ U, f i = 0)
    (hn : nCard U f = 2) (ho : oCard U f = 2) (hx : xCard U f = 0) :
    ∀ A ⊆ U, A.Nonempty → A ≠ U → (∑ i ∈ A, f i ≠ 0) := by
  classical
  have hNcard : (negSet U f).card = 2 := by simpa [nCard] using hn
  have hOcard : (oddNegSet U f).card = 2 := by simpa [oCard] using ho
  have hOnecard : (oneSet U f).card = 0 := by simpa [xCard] using hx
  have hOneempty : oneSet U f = ∅ := Finset.card_eq_zero.mp hOnecard
  have hOsubN : oddNegSet U f ⊆ negSet U f := Finset.filter_subset _ _
  have hOeqN : oddNegSet U f = negSet U f := by
    apply Finset.eq_of_subset_of_card_le hOsubN
    simp [hOcard, hNcard]
  have hNodd : ∀ i ∈ negSet U f, (-f i) % 2 = 1 := by
    intro i hiN
    have hiO : i ∈ oddNegSet U f := by rw [hOeqN]; exact hiN
    exact (Finset.mem_filter.mp hiO).2
  have hPtwo : ∀ i ∈ U, 0 < f i → f i = 2 := by
    intro i hiU hpos
    have hle' := hle i hiU
    have hne := hnz i hiU
    have h12 : f i = 1 ∨ f i = 2 := by omega
    rcases h12 with h1 | h2
    · exfalso
      have hiO : i ∈ oneSet U f := by simp [oneSet, hiU, h1]
      rw [hOneempty] at hiO
      simp at hiO
    · exact h2
  intro A hAU hAne hAneU hAsum
  have hnzA : ∀ i ∈ A, f i ≠ 0 := fun i hi => hnz i (hAU hi)
  have hAnegne : (negSet A f).Nonempty := by
    by_contra hne
    have hApos : ∀ i ∈ A, 0 < f i := by
      intro i hiA
      have hne' := hnzA i hiA
      have hnotneg : ¬ f i < 0 := by
        intro hlt
        have : i ∈ negSet A f := by simp [negSet, hiA, hlt]
        exact hne ⟨i, this⟩
      omega
    have hpossum : 0 < ∑ i ∈ A, f i :=
      Finset.sum_pos (fun i hi => hApos i hi) hAne
    omega
  have hAk_sub_N : negSet A f ⊆ negSet U f := by
    intro i hi
    have := Finset.mem_filter.mp hi
    simp [negSet, hAU this.1, this.2]
  have hAcard_pos : 0 < (negSet A f).card := Finset.card_pos.mpr hAnegne
  have hAcard_le2 : (negSet A f).card ≤ 2 := by
    calc (negSet A f).card ≤ (negSet U f).card := Finset.card_le_card hAk_sub_N
      _ = 2 := hNcard
  by_cases hAcard1 : (negSet A f).card = 1
  · obtain ⟨p, hNeqA⟩ := Finset.card_eq_one.mp hAcard1
    have hpNA : p ∈ negSet A f := by rw [hNeqA]; simp
    have hpA : p ∈ A := (Finset.mem_filter.mp hpNA).1
    have hfpneg : f p < 0 := (Finset.mem_filter.mp hpNA).2
    have hpN : p ∈ negSet U f := hAk_sub_N hpNA
    have hoddp : (-f p) % 2 = 1 := hNodd p hpN
    have herase_two : ∀ i ∈ A.erase p, f i = 2 := by
      intro i hiB
      have hiA := Finset.mem_of_mem_erase hiB
      have hip := (Finset.mem_erase.mp hiB).1
      have hne := hnzA i hiA
      have hnotneg : ¬ f i < 0 := by
        intro hlt
        have hiNA : i ∈ negSet A f := by simp [negSet, hiA, hlt]
        have : i = p := by rw [hNeqA] at hiNA; simpa using hiNA
        exact hip this
      have hipos : 0 < f i := by omega
      exact hPtwo i (hAU hiA) hipos
    have hsumErase : (∑ i ∈ A.erase p, f i) = 2 * ((A.erase p).card : ℤ) :=
      sum_eq_two_card (A.erase p) f herase_two
    have hAdec := Finset.add_sum_erase A f hpA
    have hEq : (-f p) = 2 * ((A.erase p).card : ℤ) := by omega
    have hmod0 : (-f p) % 2 = 0 := by
      rw [hEq]
      omega
    omega
  · have hAcard2 : (negSet A f).card = 2 := by omega
    have hNegEq : negSet A f = negSet U f := by
      apply Finset.eq_of_subset_of_card_le hAk_sub_N
      simp [hAcard2, hNcard]
    have hAdecomp : (∑ i ∈ A, f i) =
        (∑ i ∈ negSet A f, f i) + (∑ i ∈ posSet A f, f i) := by
      have h := Finset.sum_union (f := f) (neg_disjoint_pos A f)
      rw [neg_union_pos A f hnzA] at h
      omega
    have hUdecomp : (∑ i ∈ U, f i) =
        (∑ i ∈ negSet U f, f i) + (∑ i ∈ posSet U f, f i) := by
      have h := Finset.sum_union (f := f) (neg_disjoint_pos U f)
      rw [neg_union_pos U f hnz] at h
      omega
    have hPsub : posSet A f ⊆ posSet U f := by
      intro i hi
      have := Finset.mem_filter.mp hi
      simp [posSet, hAU this.1, this.2]
    have hpossumEq : (∑ i ∈ posSet A f, f i) = ∑ i ∈ posSet U f, f i := by
      have hnegEq : (∑ i ∈ negSet A f, f i) = (∑ i ∈ negSet U f, f i) := by
        rw [hNegEq]
      omega
    have hP_eq : posSet A f = posSet U f := by
      by_contra hne
      have hdiffne : (posSet U f \ posSet A f).Nonempty := by
        have hneempty : posSet U f \ posSet A f ≠ ∅ := by
          intro hempty
          apply hne
          apply Finset.Subset.antisymm hPsub
          intro i hiPU
          by_contra hiPA
          have : i ∈ posSet U f \ posSet A f := Finset.mem_sdiff.mpr ⟨hiPU, hiPA⟩
          rw [hempty] at this
          simp at this
        exact Finset.nonempty_iff_ne_empty.mpr hneempty
      have hdiffpos : 0 < ∑ i ∈ (posSet U f \ posSet A f), f i := by
        apply Finset.sum_pos
        · intro i hi
          have hiPU := (Finset.mem_sdiff.mp hi).1
          have hiU := (Finset.mem_filter.mp hiPU).1
          have hipos := (Finset.mem_filter.mp hiPU).2
          have htwo := hPtwo i hiU hipos
          omega
        · exact hdiffne
      have hsdiff := Finset.sum_sdiff (f := f) hPsub
      omega
    have hAeq : A = U := by
      apply Finset.Subset.antisymm hAU
      intro i hiU
      have hne := hnz i hiU
      have hnegpos : f i < 0 ∨ 0 < f i := by omega
      rcases hnegpos with hlt | hpos
      · have hiNA : i ∈ negSet A f := by
          have hiNU : i ∈ negSet U f := by simp [negSet, hiU, hlt]
          rw [hNegEq]; exact hiNU
        exact (Finset.mem_filter.mp hiNA).1
      · have hiPA : i ∈ posSet A f := by
          have hiPU : i ∈ posSet U f := by simp [posSet, hiU, hpos]
          rw [hP_eq]; exact hiPU
        exact (Finset.mem_filter.mp hiPA).1
    exact hAneU hAeq

end NoProper

section AtomIff
variable {ι : Type} [DecidableEq ι]

lemma atom_iff_bound_two (U : Finset ι) (f : ι → ℤ)
    (hU : U.Nonempty)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2)
    (hsum : ∑ i ∈ U, f i = 0) :
    (∀ A ⊆ U, A.Nonempty → A ≠ U → (∑ i ∈ A, f i ≠ 0)) ↔
      2 * (nCard U f : ℤ) - max 0 ((oCard U f : ℤ) - (xCard U f : ℤ)) ≤ 2 := by
  classical
  constructor
  · intro hatom
    have htype := atom_type U f hnz hle (subset_refl U) hU hsum hatom
    rcases htype with ⟨p, hpU, hfp, hother⟩ | ⟨p, hpU, q, hqU, hpq, hfp, hfq, hoddp, hoddq, hother⟩
    · have hNset : negSet U f = {p} := by
        ext i
        simp only [negSet, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hiU, hlt⟩
          by_contra hip
          have := hother i hiU hip
          omega
        · intro hip
          rw [hip]
          exact ⟨hpU, hfp⟩
      have hNc : nCard U f = 1 := by
        simp [nCard, hNset]
      have hmaxnonneg : (0 : ℤ) ≤ max 0 ((oCard U f : ℤ) - (xCard U f : ℤ)) :=
        le_max_left _ _
      rw [hNc]
      omega
    · have hNset : negSet U f = {p, q} := by
        ext i
        constructor
        · intro hi
          have h := Finset.mem_filter.mp hi
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hip : i = p
          · exact Or.inl hip
          · by_cases hiq : i = q
            · exact Or.inr hiq
            · have := hother i h.1 hip hiq
              omega
        · intro hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hpU, hfp⟩
          · exact Finset.mem_filter.mpr ⟨hqU, hfq⟩
      have hNcard : (negSet U f).card = 2 := by
        rw [hNset]
        simp [hpq]
      have hNc : nCard U f = 2 := by simpa [nCard] using hNcard
      have hOneempty : oneSet U f = ∅ := by
        ext i
        simp only [oneSet, Finset.mem_filter]
        constructor
        · rintro ⟨hiU, hfi1⟩
          by_cases hip : i = p
          · rw [hip] at hfi1
            omega
          · by_cases hiq : i = q
            · rw [hiq] at hfi1
              omega
            · have := hother i hiU hip hiq
              omega
        · intro h
          simp at h
      have hXc : xCard U f = 0 := by
        simp [xCard, hOneempty]
      have hOcard : (oddNegSet U f).card = 2 := by
        have hpair_sub : ({p, q} : Finset ι) ⊆ oddNegSet U f := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨hpU, hfp⟩, hoddp⟩
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨hqU, hfq⟩, hoddq⟩
        have hpair_card : ({p, q} : Finset ι).card = 2 := by simp [hpq]
        have hle1 : 2 ≤ (oddNegSet U f).card := by
          rw [← hpair_card]
          exact Finset.card_le_card hpair_sub
        have hle2 : (oddNegSet U f).card ≤ 2 := by
          calc (oddNegSet U f).card ≤ (negSet U f).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = 2 := hNcard
        omega
      have hOc : oCard U f = 2 := by simpa [oCard] using hOcard
      rw [hNc, hOc, hXc]
      norm_num
  · intro hB
    rcases bound_le_two_cases U f hU hnz hle hsum hB with hn1 | ⟨hn2, ho2, hx0⟩
    · exact nCard_one_no_proper U f hU hnz hsum hn1
    · exact nCard_two_odd_no_ones_no_proper U f hnz hle hsum hn2 ho2 hx0

end AtomIff

section MoreHelpers
variable {ι : Type} [DecidableEq ι]

lemma oCard_zmod_xCard (U : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2)
    (hsum : ∑ i ∈ U, f i = 0) :
    ((oCard U f : ℕ) : ZMod 2) = ((xCard U f : ℕ) : ZMod 2) := by
  have hm := oCnt_modEq_x U f hnz hle hsum
  rw [oCnt_eq_card] at hm
  have hz : (((oCard U f : ℕ) : ℤ) : ZMod 2) =
      (((xCard U f : ℕ) : ℤ) : ZMod 2) := by
    exact (ZMod.intCast_eq_intCast_iff ((oCard U f : ℕ) : ℤ)
      ((xCard U f : ℕ) : ℤ) 2).mpr hm
  simpa using hz

lemma sum_indicator_mem (T S : Finset ι) :
    (∑ i ∈ T, (if i ∈ S then (1 : ZMod 2) else 0)) =
      ((T.filter (fun i => i ∈ S)).card : ZMod 2) := by
  simpa using (Finset.sum_boole (R := ZMod 2) (p := fun i => i ∈ S) T)

lemma sum_ind_neg (U T : Finset ι) (f : ι → ℤ) (hTU : T ⊆ U) :
    (∑ i ∈ T, (if i ∈ negSet U f then (1 : ZMod 2) else 0)) =
      ((negSet T f).card : ZMod 2) := by
  rw [sum_indicator_mem T (negSet U f)]
  congr 2
  ext i
  simp only [negSet, Finset.mem_filter]
  constructor
  · rintro ⟨hiT, hiU, hlt⟩
    exact ⟨hiT, hlt⟩
  · rintro ⟨hiT, hlt⟩
    exact ⟨hiT, hTU hiT, hlt⟩

lemma eq_of_negSet_eq (U T : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ U, f i ≠ 0)
    (hTU : T ⊆ U)
    (hTsum : ∑ i ∈ T, f i = 0)
    (hUsum : ∑ i ∈ U, f i = 0)
    (hNegEq : negSet T f = negSet U f) :
    T = U := by
  classical
  have hnzT : ∀ i ∈ T, f i ≠ 0 := fun i hi => hnz i (hTU hi)
  have hTdecomp : (∑ i ∈ T, f i) =
      (∑ i ∈ negSet T f, f i) + (∑ i ∈ posSet T f, f i) := by
    have h := Finset.sum_union (f := f) (neg_disjoint_pos T f)
    rw [neg_union_pos T f hnzT] at h
    omega
  have hUdecomp : (∑ i ∈ U, f i) =
      (∑ i ∈ negSet U f, f i) + (∑ i ∈ posSet U f, f i) := by
    have h := Finset.sum_union (f := f) (neg_disjoint_pos U f)
    rw [neg_union_pos U f hnz] at h
    omega
  have hPsub : posSet T f ⊆ posSet U f := by
    intro i hi
    have h := Finset.mem_filter.mp hi
    simp [posSet, hTU h.1, h.2]
  have hpossumEq : (∑ i ∈ posSet T f, f i) = ∑ i ∈ posSet U f, f i := by
    have hnegSumEq : (∑ i ∈ negSet T f, f i) = (∑ i ∈ negSet U f, f i) := by
      rw [hNegEq]
    omega
  have hPosEq : posSet T f = posSet U f := by
    by_contra hne
    have hdiffne : (posSet U f \ posSet T f).Nonempty := by
      have hneempty : posSet U f \ posSet T f ≠ ∅ := by
        intro hempty
        apply hne
        apply Finset.Subset.antisymm hPsub
        intro i hiPU
        by_contra hiPT
        have : i ∈ posSet U f \ posSet T f := Finset.mem_sdiff.mpr ⟨hiPU, hiPT⟩
        rw [hempty] at this
        simp at this
      exact Finset.nonempty_iff_ne_empty.mpr hneempty
    have hdiffpos : 0 < ∑ i ∈ (posSet U f \ posSet T f), f i := by
      apply Finset.sum_pos
      · intro i hi
        have hiPU := (Finset.mem_sdiff.mp hi).1
        exact (Finset.mem_filter.mp hiPU).2
      · exact hdiffne
    have hsdiff := Finset.sum_sdiff (f := f) hPsub
    omega
  apply Finset.Subset.antisymm hTU
  intro i hiU
  have hne := hnz i hiU
  have hnegpos : f i < 0 ∨ 0 < f i := by omega
  rcases hnegpos with hlt | hpos
  · have hiNT : i ∈ negSet T f := by
      have hiNU : i ∈ negSet U f := by simp [negSet, hiU, hlt]
      rw [hNegEq]; exact hiNU
    exact (Finset.mem_filter.mp hiNT).1
  · have hiPT : i ∈ posSet T f := by
      have hiPU : i ∈ posSet U f := by simp [posSet, hiU, hpos]
      rw [hPosEq]; exact hiPU
    exact (Finset.mem_filter.mp hiPT).1

lemma bound_le_four_cases (U : Finset ι) (f : ι → ℤ)
    (hU : U.Nonempty)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2)
    (hsum : ∑ i ∈ U, f i = 0)
    (hB4 : 2 * (nCard U f : ℤ) - max 0 ((oCard U f : ℤ) - (xCard U f : ℤ)) ≤ 4)
    (hB2 : ¬ (2 * (nCard U f : ℤ) - max 0 ((oCard U f : ℤ) - (xCard U f : ℤ)) ≤ 2)) :
    (nCard U f = 2 ∧ (oCard U f : ℤ) ≤ (xCard U f : ℤ)) ∨
    (nCard U f = 3 ∧ oCard U f = 2 ∧ xCard U f = 0) ∨
    (nCard U f = 3 ∧ oCard U f = 3 ∧ xCard U f = 1) ∨
    (nCard U f = 4 ∧ oCard U f = 4 ∧ xCard U f = 0) := by
  classical
  obtain ⟨t, ht⟩ := parity_exists U f hnz hle hsum
  have hnpos : 0 < nCard U f := nCard_pos U f hU hnz hsum
  have ho_le_n : (oCard U f : ℤ) ≤ (nCard U f : ℤ) := by
    exact_mod_cast oCard_le_nCard U f
  have hxnonneg : (0 : ℤ) ≤ (xCard U f : ℤ) := by
    exact_mod_cast Nat.zero_le (xCard U f)
  have hB2' : 2 < 2 * (nCard U f : ℤ) -
      max 0 ((oCard U f : ℤ) - (xCard U f : ℤ)) := by omega
  by_cases hox : (xCard U f : ℤ) ≤ (oCard U f : ℤ)
  · have hmax : max 0 ((oCard U f : ℤ) - (xCard U f : ℤ)) =
        (oCard U f : ℤ) - (xCard U f : ℤ) := max_eq_right (by omega)
    have hB4' : 2 * (nCard U f : ℤ) -
        ((oCard U f : ℤ) - (xCard U f : ℤ)) ≤ 4 := by rwa [hmax] at hB4
    have hB2'' : 2 < 2 * (nCard U f : ℤ) -
        ((oCard U f : ℤ) - (xCard U f : ℤ)) := by rwa [hmax] at hB2'
    have ht_nonneg : 0 ≤ t := by omega
    have hR : (nCard U f : ℤ) - t = 2 := by omega
    have hxt : (xCard U f : ℤ) + t ≤ 2 := by omega
    have ht_le2 : t ≤ 2 := by omega
    by_cases ht0 : t = 0
    · left
      have hn_eq : (nCard U f : ℤ) = 2 := by omega
      have hn : nCard U f = 2 := by exact_mod_cast hn_eq
      have hox' : (oCard U f : ℤ) ≤ (xCard U f : ℤ) := by omega
      exact ⟨hn, hox'⟩
    · by_cases ht1 : t = 1
      · have hn_eq : (nCard U f : ℤ) = 3 := by omega
        have hn : nCard U f = 3 := by exact_mod_cast hn_eq
        have hxle1 : (xCard U f : ℤ) ≤ 1 := by omega
        have hxge0 := hxnonneg
        by_cases hx0 : (xCard U f : ℤ) = 0
        · right; left
          have hxcast : xCard U f = 0 := by exact_mod_cast hx0
          have ho_eq : (oCard U f : ℤ) = 2 := by omega
          have ho : oCard U f = 2 := by exact_mod_cast ho_eq
          exact ⟨hn, ho, hxcast⟩
        · right; right; left
          have hx1 : (xCard U f : ℤ) = 1 := by omega
          have hxcast : xCard U f = 1 := by exact_mod_cast hx1
          have ho_eq : (oCard U f : ℤ) = 3 := by omega
          have ho : oCard U f = 3 := by exact_mod_cast ho_eq
          exact ⟨hn, ho, hxcast⟩
      · have ht2 : t = 2 := by omega
        right; right; right
        have hn_eq : (nCard U f : ℤ) = 4 := by omega
        have hn : nCard U f = 4 := by exact_mod_cast hn_eq
        have hx0 : (xCard U f : ℤ) = 0 := by omega
        have hxcast : xCard U f = 0 := by exact_mod_cast hx0
        have ho_eq : (oCard U f : ℤ) = 4 := by omega
        have ho : oCard U f = 4 := by exact_mod_cast ho_eq
        exact ⟨hn, ho, hxcast⟩
  · left
    have hmax : max 0 ((oCard U f : ℤ) - (xCard U f : ℤ)) = 0 := max_eq_left (by omega)
    have hB4' : 2 * (nCard U f : ℤ) ≤ 4 := by rwa [hmax] at hB4
    have hB2'' : 2 < 2 * (nCard U f : ℤ) := by rwa [hmax] at hB2'
    have hn_eq : (nCard U f : ℤ) = 2 := by omega
    have hn : nCard U f = 2 := by exact_mod_cast hn_eq
    have hox' : (oCard U f : ℤ) ≤ (xCard U f : ℤ) := by omega
    exact ⟨hn, hox'⟩

end MoreHelpers

section TRestrict
variable {ι : Type} [DecidableEq ι]

lemma neg_nonempty_of_sum_zero (T : Finset ι) (f : ι → ℤ)
    (hTne : T.Nonempty)
    (hnzT : ∀ i ∈ T, f i ≠ 0)
    (hTsum : ∑ i ∈ T, f i = 0) :
    (negSet T f).Nonempty := by
  classical
  by_contra hne
  have hTpos : ∀ i ∈ T, 0 < f i := by
    intro i hi
    have hne' := hnzT i hi
    have hnotneg : ¬ f i < 0 := by
      intro hlt
      have : i ∈ negSet T f := by simp [negSet, hi, hlt]
      exact hne ⟨i, this⟩
    omega
  have hpossum : 0 < ∑ i ∈ T, f i :=
    Finset.sum_pos (fun i hi => hTpos i hi) hTne
  omega

lemma oneSet_subset (U T : Finset ι) (f : ι → ℤ) (hTU : T ⊆ U) :
    oneSet T f ⊆ oneSet U f := by
  intro i hi
  have h := Finset.mem_filter.mp hi
  simp [oneSet, hTU h.1, h.2]

lemma xCard_zero_of_oneSubset (U T : Finset ι) (f : ι → ℤ)
    (hTU : T ⊆ U) (hOneU : oneSet U f = ∅) :
    xCard T f = 0 := by
  have hsub := oneSet_subset U T f hTU
  have hempty : oneSet T f = ∅ := by
    rw [hOneU] at hsub
    exact Finset.subset_empty.mp hsub
  simp [xCard, hempty]

lemma oCard_even_of_xCard_zero (T : Finset ι) (f : ι → ℤ)
    (hnzT : ∀ i ∈ T, f i ≠ 0) (hleT : ∀ i ∈ T, f i ≤ 2)
    (hTsum : ∑ i ∈ T, f i = 0)
    (hxT : xCard T f = 0) :
    Even (oCard T f) := by
  have hz := oCard_zmod_xCard T f hnzT hleT hTsum
  rw [hxT] at hz
  simp at hz
  exact ZMod.natCast_eq_zero_iff_even.mp hz

lemma posSet_subset_pos (U T : Finset ι) (f : ι → ℤ) (hTU : T ⊆ U) :
    posSet T f ⊆ posSet U f := by
  intro i hi
  have h := Finset.mem_filter.mp hi
  simp [posSet, hTU h.1, h.2]

lemma negSet_subset_neg (U T : Finset ι) (f : ι → ℤ) (hTU : T ⊆ U) :
    negSet T f ⊆ negSet U f := by
  intro i hi
  have h := Finset.mem_filter.mp hi
  simp [negSet, hTU h.1, h.2]

lemma posCard_eq_xCard_add_yCard (U : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2) :
    (posSet U f).card = xCard U f + yCard U f := by
  classical
  have hunion := one_two_eq_pos U f hnz hle
  have hdisj := one_disjoint_two U f
  have hcard := Finset.card_union_of_disjoint hdisj
  -- hcard: (oneSet U f ∪ twoSet U f).card = one.card + two.card
  rw [hunion] at hcard
  simpa [xCard, yCard] using hcard

end TRestrict

section BinarySuffCases
variable {ι : Type} [DecidableEq ι]

lemma binary_b_n2 (U : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ U, f i ≠ 0)
    (hsum : ∑ i ∈ U, f i = 0)
    (hn : nCard U f = 2) :
    ∃ b : ι → ZMod 2,
      (∑ i ∈ U, b i) = 0 ∧
      ∀ T ⊆ U, T.Nonempty → T ≠ U → (∑ i ∈ T, f i = 0) → (∑ i ∈ T, b i) = 1 := by
  classical
  let S := negSet U f
  let b : ι → ZMod 2 := fun i => if i ∈ S then 1 else 0
  have hNcard : S.card = 2 := by simpa [S, nCard] using hn
  refine ⟨b, ?_, ?_⟩
  · dsimp [b, S]
    rw [sum_ind_neg U U f (subset_refl U)]
    rw [hNcard]
    decide
  · intro T hTU hTne hTneU hTsum
    have hnzT : ∀ i ∈ T, f i ≠ 0 := fun i hi => hnz i (hTU hi)
    have hTnegne := neg_nonempty_of_sum_zero T f hTne hnzT hTsum
    have hsub : negSet T f ⊆ negSet U f := negSet_subset_neg U T f hTU
    have hTpos : 0 < (negSet T f).card := Finset.card_pos.mpr hTnegne
    have hTle : (negSet T f).card ≤ 2 := by
      calc (negSet T f).card ≤ (negSet U f).card := Finset.card_le_card hsub
        _ = 2 := by simpa [nCard] using hn
    have hTne2 : (negSet T f).card ≠ 2 := by
      intro h2
      have hEq : negSet T f = negSet U f := by
        apply Finset.eq_of_subset_of_card_le hsub
        have hNU : (negSet U f).card = 2 := by simpa [nCard] using hn
        simp [h2, hNU]
      have : T = U := eq_of_negSet_eq U T f hnz hTU hTsum hsum hEq
      exact hTneU this
    have hcard1 : (negSet T f).card = 1 := by omega
    dsimp [b, S]
    rw [sum_ind_neg U T f hTU, hcard1]
    decide

lemma binary_b_n3_o2_x0 (U : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2)
    (hsum : ∑ i ∈ U, f i = 0)
    (hn : nCard U f = 3) (ho : oCard U f = 2) (hx : xCard U f = 0) :
    ∃ b : ι → ZMod 2,
      (∑ i ∈ U, b i) = 0 ∧
      ∀ T ⊆ U, T.Nonempty → T ≠ U → (∑ i ∈ T, f i = 0) → (∑ i ∈ T, b i) = 1 := by
  classical
  have hNcard : (negSet U f).card = 3 := by simpa [nCard] using hn
  have hOcard : (oddNegSet U f).card = 2 := by simpa [oCard] using ho
  have hXcard : (oneSet U f).card = 0 := by simpa [xCard] using hx
  have hOneempty : oneSet U f = ∅ := Finset.card_eq_zero.mp hXcard
  have hOddSubN : oddNegSet U f ⊆ negSet U f := Finset.filter_subset _ _
  have hDiffCard : (negSet U f \ oddNegSet U f).card = 1 := by
    have hcarddiff := Finset.card_sdiff_of_subset hOddSubN
    rw [hcarddiff, hNcard, hOcard]
  obtain ⟨e, hDiffEq⟩ := Finset.card_eq_one.mp hDiffCard
  have heDiff : e ∈ negSet U f \ oddNegSet U f := by
    rw [hDiffEq]; simp
  have heN : e ∈ negSet U f := (Finset.mem_sdiff.mp heDiff).1
  have heNotOdd : e ∉ oddNegSet U f := (Finset.mem_sdiff.mp heDiff).2
  have heU : e ∈ U := (Finset.mem_filter.mp heN).1
  have heNeg : f e < 0 := (Finset.mem_filter.mp heN).2
  have hOddPos : 0 < (oddNegSet U f).card := by omega
  obtain ⟨q, hqOdd⟩ := Finset.card_pos.mp hOddPos
  have hqN : q ∈ negSet U f := Finset.filter_subset _ _ hqOdd
  have hqU : q ∈ U := (Finset.mem_filter.mp hqN).1
  have hqNeg : f q < 0 := (Finset.mem_filter.mp hqN).2
  have hqOddVal : (-f q) % 2 = 1 := (Finset.mem_filter.mp hqOdd).2
  have heq : e ≠ q := by
    intro h
    apply heNotOdd
    rw [h]
    exact hqOdd
  have hUS : ({e, q} : Finset ι) ⊆ U := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact heU
    · exact hqU
  let b : ι → ZMod 2 := fun i => if i ∈ ({e, q} : Finset ι) then 1 else 0
  have hfilterU : U.filter (fun i => i ∈ ({e, q} : Finset ι)) = {e, q} := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · intro h; exact h.2
    · intro hi; exact ⟨hUS hi, hi⟩
  have hPairCard : ({e, q} : Finset ι).card = 2 := by simp [heq]
  refine ⟨b, ?_, ?_⟩
  · dsimp [b]
    rw [sum_indicator_mem U ({e, q}), hfilterU, hPairCard]
    decide
  · intro T hTU hTne hTneU hTsum
    have hnzT : ∀ i ∈ T, f i ≠ 0 := fun i hi => hnz i (hTU hi)
    have hleT : ∀ i ∈ T, f i ≤ 2 := fun i hi => hle i (hTU hi)
    have hTnegne := neg_nonempty_of_sum_zero T f hTne hnzT hTsum
    have hxT : xCard T f = 0 := xCard_zero_of_oneSubset U T f hTU hOneempty
    have hevenT : Even (oCard T f) :=
      oCard_even_of_xCard_zero T f hnzT hleT hTsum hxT
    have hOddTsubN : oddNegSet T f ⊆ negSet T f := Finset.filter_subset _ _
    have hOddTsubOddU : oddNegSet T f ⊆ oddNegSet U f := by
      intro i hi
      have h := Finset.mem_filter.mp hi
      have hN := h.1
      have hOdd := h.2
      have hNm := Finset.mem_filter.mp hN
      have hNu : i ∈ negSet U f := by
        have hTU' := hTU hNm.1
        simp [negSet, hTU', hNm.2]
      exact Finset.mem_filter.mpr ⟨hNu, hOdd⟩
    have hOddTle2 : (oddNegSet T f).card ≤ 2 := by
      calc (oddNegSet T f).card ≤ (oddNegSet U f).card := Finset.card_le_card hOddTsubOddU
        _ = 2 := hOcard
    have hOddTle2o : oCard T f ≤ 2 := by simpa [oCard] using hOddTle2
    have hOddTc : oCard T f = 0 ∨ oCard T f = 2 := by
      rcases hevenT with ⟨k, hk⟩
      omega
    rcases hOddTc with hOdd0 | hOdd2
    · have hOddTempty : oddNegSet T f = ∅ := by
        apply Finset.card_eq_zero.mp
        simpa [oCard] using hOdd0
      have heT : e ∈ T := by
        obtain ⟨r, hrNT⟩ := hTnegne
        have hrNm := Finset.mem_filter.mp hrNT
        have hrN : r ∈ negSet U f := negSet_subset_neg U T f hTU hrNT
        have hrNotOdd : r ∉ oddNegSet U f := by
          intro hro
          have hroVal : (-f r) % 2 = 1 := (Finset.mem_filter.mp hro).2
          have : r ∈ oddNegSet T f := Finset.mem_filter.mpr ⟨hrNT, hroVal⟩
          rw [hOddTempty] at this
          simp at this
        have hrDiff : r ∈ negSet U f \ oddNegSet U f :=
          Finset.mem_sdiff.mpr ⟨hrN, hrNotOdd⟩
        have hre : r = e := by
          rw [hDiffEq] at hrDiff
          simpa using hrDiff
        have hrT := hrNm.1
        rwa [hre] at hrT
      have hqNotT : q ∉ T := by
        intro hqT
        have hqNT : q ∈ negSet T f := by
          have hqNm := Finset.mem_filter.mp hqN
          simp [negSet, hqT, hqNm.2]
        have : q ∈ oddNegSet T f := Finset.mem_filter.mpr ⟨hqNT, hqOddVal⟩
        rw [hOddTempty] at this
        simp at this
      have hFilterEq : T.filter (fun i => i ∈ ({e, q} : Finset ι)) = {e} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hiT, hie | hiq⟩
          · exact hie
          · exact False.elim (hqNotT (by rwa [← hiq]))
        · intro hie
          refine ⟨?_, Or.inl hie⟩
          rw [hie]
          exact heT
      dsimp [b]
      rw [sum_indicator_mem T ({e, q}), hFilterEq]
      simp
    · have hOddTcard : (oddNegSet T f).card = 2 := by simpa [oCard] using hOdd2
      have hOddEq : oddNegSet T f = oddNegSet U f := by
        apply Finset.eq_of_subset_of_card_le hOddTsubOddU
        simp [hOddTcard, hOcard]
      have hqT : q ∈ T := by
        have hqOT : q ∈ oddNegSet T f := by rw [hOddEq]; exact hqOdd
        have hqNT : q ∈ negSet T f := (Finset.mem_filter.mp hqOT).1
        exact (Finset.mem_filter.mp hqNT).1
      have heNotT : e ∉ T := by
        intro heT
        have heNT : e ∈ negSet T f := by
          have heNm := Finset.mem_filter.mp heN
          simp [negSet, heT, heNm.2]
        have heNotOddT : e ∉ oddNegSet T f := by
          intro heOT
          have : e ∈ oddNegSet U f := by rwa [hOddEq] at heOT
          exact heNotOdd this
        have hInsSub : insert e (oddNegSet T f) ⊆ negSet T f := by
          apply Finset.insert_subset
          · exact heNT
          · exact hOddTsubN
        have hInsCard : (insert e (oddNegSet T f)).card = 3 := by
          rw [Finset.card_insert_of_notMem heNotOddT]
          have hOddTcard : (oddNegSet T f).card = 2 := by simpa [oCard] using hOdd2
          omega
        have hNTcard_ge3 : 3 ≤ (negSet T f).card := by
          rw [← hInsCard]
          exact Finset.card_le_card hInsSub
        have hNTsub : negSet T f ⊆ negSet U f := negSet_subset_neg U T f hTU
        have hNTcard_le3 : (negSet T f).card ≤ 3 := by
          calc (negSet T f).card ≤ (negSet U f).card := Finset.card_le_card hNTsub
            _ = 3 := hNcard
        have hNTcard3 : (negSet T f).card = 3 := by omega
        have hNegEq : negSet T f = negSet U f := by
          apply Finset.eq_of_subset_of_card_le hNTsub
          simp [hNTcard3, hNcard]
        have : T = U := eq_of_negSet_eq U T f hnz hTU hTsum hsum hNegEq
        exact hTneU this
      have hFilterEq : T.filter (fun i => i ∈ ({e, q} : Finset ι)) = {q} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hiT, hie | hiq⟩
          · exact False.elim (heNotT (by rw [← hie]; exact hiT))
          · exact hiq
        · intro hiq
          refine ⟨?_, Or.inr hiq⟩
          rw [hiq]
          exact hqT
      dsimp [b]
      rw [sum_indicator_mem T ({e, q}), hFilterEq]
      simp

end BinarySuffCases

section AllOddHelpers
variable {ι : Type} [DecidableEq ι]

def kVal (f : ι → ℤ) (i : ι) : ℕ := (-f i).toNat / 2

lemma zmod2_nat_eq_one {n : ℕ} (h : n % 2 = 1) : (n : ZMod 2) = 1 := by
  change (n : ZMod 2) = ((1 : ℕ) : ZMod 2)
  rw [ZMod.natCast_eq_natCast_iff']
  simpa [h]

lemma zmod2_nat_eq_zero {n : ℕ} (h : n % 2 = 0) : (n : ZMod 2) = 0 := by
  change (n : ZMod 2) = ((0 : ℕ) : ZMod 2)
  rw [ZMod.natCast_eq_natCast_iff']
  simpa [h]

lemma odd_mag_eq_two_k_add_one (f : ι → ℤ) {i : ι}
    (hneg : f i < 0) (hodd : (-f i) % 2 = 1) :
    (-f i) = 2 * (kVal f i : ℤ) + 1 := by
  have hnonneg : 0 ≤ -f i := by omega
  let m : ℕ := (-f i).toNat
  have hm_cast : (m : ℤ) = -f i := Int.toNat_of_nonneg hnonneg
  have hm_mod_cast : ((m % 2 : ℕ) : ℤ) = (-f i) % 2 := by
    calc
      ((m % 2 : ℕ) : ℤ) = (m : ℤ) % (2 : ℤ) := Int.natCast_mod m 2
      _ = (-f i) % 2 := by rw [hm_cast]
  have hm_mod : m % 2 = 1 := by
    have : ((m % 2 : ℕ) : ℤ) = (1 : ℤ) := by rw [hm_mod_cast, hodd]
    exact_mod_cast this
  have hdiv := Nat.div_add_mod m 2
  have hm_eq : m = 2 * (m / 2) + 1 := by
    omega
  calc
    (-f i) = (m : ℤ) := hm_cast.symm
    _ = ((2 * (m / 2) + 1 : ℕ) : ℤ) := by exact_mod_cast hm_eq
    _ = 2 * (kVal f i : ℤ) + 1 := by
      have hk : kVal f i = m / 2 := rfl
      rw [hk]
      push_cast
      ring

lemma sum_neg_mag_eq_two_sum_k_add_card (T : Finset ι) (f : ι → ℤ)
    (hNegOdd : ∀ i ∈ negSet T f, (-f i) % 2 = 1) :
    (∑ i ∈ negSet T f, (-f i)) =
      2 * ((∑ i ∈ negSet T f, kVal f i : ℕ) : ℤ) + ((negSet T f).card : ℤ) := by
  classical
  have hterm : ∀ i ∈ negSet T f,
      (-f i) = 2 * (kVal f i : ℤ) + 1 := by
    intro i hi
    have hneg : f i < 0 := (Finset.mem_filter.mp hi).2
    exact odd_mag_eq_two_k_add_one f hneg (hNegOdd i hi)
  calc
    (∑ i ∈ negSet T f, (-f i)) =
        ∑ i ∈ negSet T f, (2 * (kVal f i : ℤ) + 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hterm i hi
    _ = 2 * (∑ i ∈ negSet T f, (kVal f i : ℤ)) + (negSet T f).card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Nat.cast_sum]
    _ = 2 * ((∑ i ∈ negSet T f, kVal f i : ℕ) : ℤ) + ((negSet T f).card : ℤ) := by
      simp [Nat.cast_sum]

lemma sum_b_all_odd (U T : Finset ι) (f : ι → ℤ)
    (hTU : T ⊆ U)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2)
    (hNegOddU : ∀ i ∈ negSet U f, (-f i) % 2 = 1) :
    (∑ i ∈ T,
        (if i ∈ negSet U f then ((kVal f i : ℕ) : ZMod 2) else 1)) =
      (((∑ i ∈ negSet T f, kVal f i) + xCard T f + yCard T f : ℕ) : ZMod 2) := by
  classical
  have hnzT : ∀ i ∈ T, f i ≠ 0 := fun i hi => hnz i (hTU hi)
  have hleT : ∀ i ∈ T, f i ≤ 2 := fun i hi => hle i (hTU hi)
  have hunion : negSet T f ∪ posSet T f = T := neg_union_pos T f hnzT
  have hdisj : Disjoint (negSet T f) (posSet T f) := neg_disjoint_pos T f
  have hsumT : (∑ i ∈ T,
      (if i ∈ negSet U f then ((kVal f i : ℕ) : ZMod 2) else 1)) =
      (∑ i ∈ negSet T f,
        (if i ∈ negSet U f then ((kVal f i : ℕ) : ZMod 2) else 1)) +
      (∑ i ∈ posSet T f,
        (if i ∈ negSet U f then ((kVal f i : ℕ) : ZMod 2) else 1)) := by
    rw [← Finset.sum_union hdisj, hunion]
  rw [hsumT]
  have hnegSum : (∑ i ∈ negSet T f,
      (if i ∈ negSet U f then ((kVal f i : ℕ) : ZMod 2) else 1)) =
      (((∑ i ∈ negSet T f, kVal f i : ℕ) : ℕ) : ZMod 2) := by
    have hmem : ∀ i ∈ negSet T f, i ∈ negSet U f :=
      fun i hi => negSet_subset_neg U T f hTU hi
    have hcongr : (∑ i ∈ negSet T f,
        (if i ∈ negSet U f then ((kVal f i : ℕ) : ZMod 2) else 1)) =
        ∑ i ∈ negSet T f, ((kVal f i : ℕ) : ZMod 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [hmem i hi]
    rw [hcongr]
    simp [Nat.cast_sum]
  have hposSum : (∑ i ∈ posSet T f,
      (if i ∈ negSet U f then ((kVal f i : ℕ) : ZMod 2) else 1)) =
      ((posSet T f).card : ZMod 2) := by
    have hcongr : (∑ i ∈ posSet T f,
        (if i ∈ negSet U f then ((kVal f i : ℕ) : ZMod 2) else 1)) =
        ∑ i ∈ posSet T f, (1 : ZMod 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hpos : 0 < f i := (Finset.mem_filter.mp hi).2
      have hnotneg : i ∉ negSet U f := by
        intro hN
        have hneg := (Finset.mem_filter.mp hN).2
        omega
      simp [hnotneg]
    rw [hcongr]
    simp
  rw [hnegSum, hposSum]
  have hposCard := posCard_eq_xCard_add_yCard T f hnzT hleT
  rw [hposCard]
  push_cast
  ring

end AllOddHelpers

section AllOddSuff
variable {ι : Type} [DecidableEq ι]

lemma neg_odd_of_oCard_eq_nCard (U : Finset ι) (f : ι → ℤ)
    (h : oCard U f = nCard U f) :
    ∀ i ∈ negSet U f, (-f i) % 2 = 1 := by
  have hSub : oddNegSet U f ⊆ negSet U f := Finset.filter_subset _ _
  have hEq : oddNegSet U f = negSet U f := by
    apply Finset.eq_of_subset_of_card_le hSub
    simp [oCard, nCard] at h
    simp [h]
  intro i hi
  have hiO : i ∈ oddNegSet U f := by rw [hEq]; exact hi
  exact (Finset.mem_filter.mp hiO).2

lemma sum_b_all_odd_proper (U T : Finset ι) (f : ι → ℤ)
    (hTU : T ⊆ U)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2)
    (hNegOddU : ∀ i ∈ negSet U f, (-f i) % 2 = 1)
    (hTne : T.Nonempty) (hTshum : ∑ i ∈ T, f i = 0)
    (hTcase : (nCard T f = 1 ∧ xCard T f = 1) ∨
              (nCard T f = 2 ∧ xCard T f = 0)) :
    (∑ i ∈ T,
        (if i ∈ negSet U f then ((kVal f i : ℕ) : ZMod 2) else 1)) = 1 := by
  classical
  have hnzT : ∀ i ∈ T, f i ≠ 0 := fun i hi => hnz i (hTU hi)
  have hleT : ∀ i ∈ T, f i ≤ 2 := fun i hi => hle i (hTU hi)
  have hNegOddT : ∀ i ∈ negSet T f, (-f i) % 2 = 1 := by
    intro i hi
    exact hNegOddU i (negSet_subset_neg U T f hTU hi)
  let K : ℕ := ∑ i ∈ negSet T f, kVal f i
  have hMagEq : (∑ i ∈ negSet T f, (-f i)) =
      (xCard T f : ℤ) + 2 * (yCard T f : ℤ) :=
    sum_neg_mag_eq T f hnzT hleT hTshum
  have hMagK : (∑ i ∈ negSet T f, (-f i)) =
      2 * (K : ℤ) + (nCard T f : ℤ) := by
    have h := sum_neg_mag_eq_two_sum_k_add_card T f hNegOddT
    simpa [K, nCard] using h
  have hInt : 2 * (K : ℤ) + (nCard T f : ℤ) =
      (xCard T f : ℤ) + 2 * (yCard T f : ℤ) := by omega
  have hsumB := sum_b_all_odd U T f hTU hnz hle hNegOddU
  rw [hsumB]
  dsimp [K] at hInt
  rcases hTcase with ⟨hnT, hxT⟩ | ⟨hnT, hxT⟩
  · have hEq : (∑ i ∈ negSet T f, kVal f i) = yCard T f := by
      rw [hnT, hxT] at hInt
      have hInt' : 2 * ((∑ i ∈ negSet T f, kVal f i : ℕ) : ℤ) =
          2 * (yCard T f : ℤ) := by omega
      have : ((∑ i ∈ negSet T f, kVal f i : ℕ) : ℤ) = (yCard T f : ℤ) := by omega
      omega
    have hExpr : (∑ i ∈ negSet T f, kVal f i) + xCard T f + yCard T f =
        2 * yCard T f + 1 := by omega
    rw [hExpr]
    exact zmod2_nat_eq_one (by omega)
  · have hEq : yCard T f = (∑ i ∈ negSet T f, kVal f i) + 1 := by
      rw [hnT, hxT] at hInt
      have hInt' : 2 * ((∑ i ∈ negSet T f, kVal f i : ℕ) : ℤ) + 2 =
          2 * (yCard T f : ℤ) := by omega
      have : ((∑ i ∈ negSet T f, kVal f i : ℕ) : ℤ) + 1 = (yCard T f : ℤ) := by omega
      omega
    have hExpr : (∑ i ∈ negSet T f, kVal f i) + xCard T f + yCard T f =
        2 * (∑ i ∈ negSet T f, kVal f i) + 1 := by omega
    rw [hExpr]
    exact zmod2_nat_eq_one (by omega)

end AllOddSuff

section AllOddSuffMore
variable {ι : Type} [DecidableEq ι]

lemma binary_b_n3_o3_x1 (U : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2)
    (hsum : ∑ i ∈ U, f i = 0)
    (hn : nCard U f = 3) (ho : oCard U f = 3) (hx : xCard U f = 1) :
    ∃ b : ι → ZMod 2,
      (∑ i ∈ U, b i) = 0 ∧
      ∀ T ⊆ U, T.Nonempty → T ≠ U → (∑ i ∈ T, f i = 0) → (∑ i ∈ T, b i) = 1 := by
  classical
  have hNegOddU : ∀ i ∈ negSet U f, (-f i) % 2 = 1 :=
    neg_odd_of_oCard_eq_nCard U f (by omega)
  let b : ι → ZMod 2 := fun i =>
    if i ∈ negSet U f then ((kVal f i : ℕ) : ZMod 2) else 1
  refine ⟨b, ?_, ?_⟩
  · dsimp [b]
    rw [sum_b_all_odd U U f (subset_refl U) hnz hle hNegOddU]
    have hMagEq : (∑ i ∈ negSet U f, (-f i)) =
        (xCard U f : ℤ) + 2 * (yCard U f : ℤ) :=
      sum_neg_mag_eq U f hnz hle hsum
    have hMagK : (∑ i ∈ negSet U f, (-f i)) =
        2 * ((∑ i ∈ negSet U f, kVal f i : ℕ) : ℤ) + (nCard U f : ℤ) := by
      have h := sum_neg_mag_eq_two_sum_k_add_card U f hNegOddU
      simpa [nCard] using h
    have hInt : 2 * ((∑ i ∈ negSet U f, kVal f i : ℕ) : ℤ) +
        (nCard U f : ℤ) = (xCard U f : ℤ) + 2 * (yCard U f : ℤ) := by omega
    have hExpr : (∑ i ∈ negSet U f, kVal f i) + xCard U f + yCard U f =
        2 * (∑ i ∈ negSet U f, kVal f i) + 2 := by
      rw [hn, hx] at hInt
      omega
    rw [hExpr]
    exact zmod2_nat_eq_zero (by omega)
  · intro T hTU hTne hTneU hTsum
    have hnzT : ∀ i ∈ T, f i ≠ 0 := fun i hi => hnz i (hTU hi)
    have hleT : ∀ i ∈ T, f i ≤ 2 := fun i hi => hle i (hTU hi)
    have hNegOddT : ∀ i ∈ negSet T f, (-f i) % 2 = 1 := by
      intro i hi
      exact hNegOddU i (negSet_subset_neg U T f hTU hi)
    have hOddT_eq_N : oddNegSet T f = negSet T f := by
      ext i
      simp only [oddNegSet, Finset.mem_filter]
      constructor
      · intro h; exact h.1
      · intro hi; exact ⟨hi, hNegOddT i hi⟩
    have hoT_eq_nT : oCard T f = nCard T f := by
      simp [oCard, nCard, hOddT_eq_N]
    have hzpar := oCard_zmod_xCard T f hnzT hleT hTsum
    rw [hoT_eq_nT] at hzpar
    have hTnegne := neg_nonempty_of_sum_zero T f hTne hnzT hTsum
    have hNTpos : 0 < nCard T f := by
      have := Finset.card_pos.mpr hTnegne
      simpa [nCard] using this
    have hNTle3 : nCard T f ≤ 3 := by
      have hsub := negSet_subset_neg U T f hTU
      calc nCard T f = (negSet T f).card := rfl
        _ ≤ (negSet U f).card := Finset.card_le_card hsub
        _ = 3 := by simpa [nCard] using hn
    have hNTne3 : nCard T f ≠ 3 := by
      intro h3
      have hTcard3 : (negSet T f).card = 3 := by simpa [nCard] using h3
      have hUcard3 : (negSet U f).card = 3 := by simpa [nCard] using hn
      have hsub := negSet_subset_neg U T f hTU
      have hEq : negSet T f = negSet U f := by
        apply Finset.eq_of_subset_of_card_le hsub
        simp [hTcard3, hUcard3]
      have : T = U := eq_of_negSet_eq U T f hnz hTU hTsum hsum hEq
      exact hTneU this
    have hxTle1 : xCard T f ≤ 1 := by
      have hsub := oneSet_subset U T f hTU
      calc xCard T f = (oneSet T f).card := rfl
        _ ≤ (oneSet U f).card := Finset.card_le_card hsub
        _ = 1 := by simpa [xCard] using hx
    have hxTcases : xCard T f = 0 ∨ xCard T f = 1 := by omega
    rcases hxTcases with hxT0 | hxT1
    · have hz : (nCard T f : ZMod 2) = ((0 : ℕ) : ZMod 2) := by
        simpa [hxT0] using hzpar
      have hmod : nCard T f % 2 = 0 := by
        have := (ZMod.natCast_eq_natCast_iff' (nCard T f) 0 2).mp hz
        simpa using this
      have hnT : nCard T f = 2 := by omega
      exact sum_b_all_odd_proper U T f hTU hnz hle hNegOddU hTne hTsum
        (Or.inr ⟨hnT, hxT0⟩)
    · have hz : (nCard T f : ZMod 2) = ((1 : ℕ) : ZMod 2) := by
        simpa [hxT1] using hzpar
      have hmod : nCard T f % 2 = 1 := by
        have := (ZMod.natCast_eq_natCast_iff' (nCard T f) 1 2).mp hz
        simpa using this
      have hnT : nCard T f = 1 := by omega
      exact sum_b_all_odd_proper U T f hTU hnz hle hNegOddU hTne hTsum
        (Or.inl ⟨hnT, hxT1⟩)

lemma binary_b_n4_o4_x0 (U : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2)
    (hsum : ∑ i ∈ U, f i = 0)
    (hn : nCard U f = 4) (ho : oCard U f = 4) (hx : xCard U f = 0) :
    ∃ b : ι → ZMod 2,
      (∑ i ∈ U, b i) = 0 ∧
      ∀ T ⊆ U, T.Nonempty → T ≠ U → (∑ i ∈ T, f i = 0) → (∑ i ∈ T, b i) = 1 := by
  classical
  have hNegOddU : ∀ i ∈ negSet U f, (-f i) % 2 = 1 :=
    neg_odd_of_oCard_eq_nCard U f (by omega)
  let b : ι → ZMod 2 := fun i =>
    if i ∈ negSet U f then ((kVal f i : ℕ) : ZMod 2) else 1
  refine ⟨b, ?_, ?_⟩
  · dsimp [b]
    rw [sum_b_all_odd U U f (subset_refl U) hnz hle hNegOddU]
    have hMagEq : (∑ i ∈ negSet U f, (-f i)) =
        (xCard U f : ℤ) + 2 * (yCard U f : ℤ) :=
      sum_neg_mag_eq U f hnz hle hsum
    have hMagK : (∑ i ∈ negSet U f, (-f i)) =
        2 * ((∑ i ∈ negSet U f, kVal f i : ℕ) : ℤ) + (nCard U f : ℤ) := by
      have h := sum_neg_mag_eq_two_sum_k_add_card U f hNegOddU
      simpa [nCard] using h
    have hInt : 2 * ((∑ i ∈ negSet U f, kVal f i : ℕ) : ℤ) +
        (nCard U f : ℤ) = (xCard U f : ℤ) + 2 * (yCard U f : ℤ) := by omega
    have hExpr : (∑ i ∈ negSet U f, kVal f i) + xCard U f + yCard U f =
        2 * (∑ i ∈ negSet U f, kVal f i) + 2 := by
      rw [hn, hx] at hInt
      omega
    rw [hExpr]
    exact zmod2_nat_eq_zero (by omega)
  · intro T hTU hTne hTneU hTsum
    have hnzT : ∀ i ∈ T, f i ≠ 0 := fun i hi => hnz i (hTU hi)
    have hleT : ∀ i ∈ T, f i ≤ 2 := fun i hi => hle i (hTU hi)
    have hNegOddT : ∀ i ∈ negSet T f, (-f i) % 2 = 1 := by
      intro i hi
      exact hNegOddU i (negSet_subset_neg U T f hTU hi)
    have hOddT_eq_N : oddNegSet T f = negSet T f := by
      ext i
      simp only [oddNegSet, Finset.mem_filter]
      constructor
      · intro h; exact h.1
      · intro hi; exact ⟨hi, hNegOddT i hi⟩
    have hoT_eq_nT : oCard T f = nCard T f := by
      simp [oCard, nCard, hOddT_eq_N]
    have hzpar := oCard_zmod_xCard T f hnzT hleT hTsum
    rw [hoT_eq_nT] at hzpar
    have hXcard : (oneSet U f).card = 0 := by simpa [xCard] using hx
    have hOneempty : oneSet U f = ∅ := Finset.card_eq_zero.mp hXcard
    have hxT0 : xCard T f = 0 := xCard_zero_of_oneSubset U T f hTU hOneempty
    have hz : (nCard T f : ZMod 2) = ((0 : ℕ) : ZMod 2) := by
      simpa [hxT0] using hzpar
    have hmod : nCard T f % 2 = 0 := by
      have := (ZMod.natCast_eq_natCast_iff' (nCard T f) 0 2).mp hz
      simpa using this
    have hTnegne := neg_nonempty_of_sum_zero T f hTne hnzT hTsum
    have hNTpos : 0 < nCard T f := by
      have := Finset.card_pos.mpr hTnegne
      simpa [nCard] using this
    have hNTle4 : nCard T f ≤ 4 := by
      have hsub := negSet_subset_neg U T f hTU
      calc nCard T f = (negSet T f).card := rfl
        _ ≤ (negSet U f).card := Finset.card_le_card hsub
        _ = 4 := by simpa [nCard] using hn
    have hNTne4 : nCard T f ≠ 4 := by
      intro h4
      have hTcard4 : (negSet T f).card = 4 := by simpa [nCard] using h4
      have hUcard4 : (negSet U f).card = 4 := by simpa [nCard] using hn
      have hsub := negSet_subset_neg U T f hTU
      have hEq : negSet T f = negSet U f := by
        apply Finset.eq_of_subset_of_card_le hsub
        simp [hTcard4, hUcard4]
      have : T = U := eq_of_negSet_eq U T f hnz hTU hTsum hsum hEq
      exact hTneU this
    have hnT : nCard T f = 2 := by omega
    exact sum_b_all_odd_proper U T f hTU hnz hle hNegOddU hTne hTsum
      (Or.inr ⟨hnT, hxT0⟩)

end AllOddSuffMore

section MagHelpers
variable {ι : Type} [DecidableEq ι]

def magVal (f : ι → ℤ) (i : ι) : ℕ := (-f i).toNat
def epsVal (f : ι → ℤ) (i : ι) : ℕ := magVal f i % 2
def capVal (f : ι → ℤ) (i : ι) : ℕ := magVal f i / 2

lemma magVal_int_cast (f : ι → ℤ) {i : ι} (hneg : f i < 0) :
    (magVal f i : ℤ) = -f i := by
  have h : 0 ≤ -f i := by omega
  exact Int.toNat_of_nonneg h

lemma magVal_eq_eps_add_two_cap (f : ι → ℤ) (i : ι) :
    magVal f i = epsVal f i + 2 * capVal f i := by
  have h := Nat.div_add_mod (magVal f i) 2
  dsimp [epsVal, capVal]
  omega

lemma epsVal_eq_indicator (f : ι → ℤ) {i : ι} (hneg : f i < 0) :
    epsVal f i = if (-f i) % 2 = 1 then 1 else 0 := by
  have hcast : ((epsVal f i : ℕ) : ℤ) = (-f i) % 2 := by
    dsimp [epsVal]
    calc
      ((magVal f i % 2 : ℕ) : ℤ) = (magVal f i : ℤ) % (2 : ℤ) := Int.natCast_mod (magVal f i) 2
      _ = (-f i) % 2 := by rw [magVal_int_cast f hneg]
  rcases Int.emod_two_eq_zero_or_one ((-f i)) with h0 | h1
  · have : epsVal f i = 0 := by
      have : ((epsVal f i : ℕ) : ℤ) = (0 : ℤ) := by rw [hcast, h0]
      omega
    simp [this, h0]
  · have : epsVal f i = 1 := by
      have : ((epsVal f i : ℕ) : ℤ) = (1 : ℤ) := by rw [hcast, h1]
      exact_mod_cast this
    simp [this, h1]

lemma sum_epsVal_eq_odd_card (U S : Finset ι) (f : ι → ℤ) (hS : S ⊆ negSet U f) :
    (∑ i ∈ S, epsVal f i) =
      (S.filter (fun i => (-f i) % 2 = 1)).card := by
  classical
  have hcongr : (∑ i ∈ S, epsVal f i) =
      ∑ i ∈ S, (if (-f i) % 2 = 1 then (1 : ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hneg : f i < 0 := (Finset.mem_filter.mp (hS hi)).2
    exact epsVal_eq_indicator f hneg
  rw [hcongr]
  simpa using (Finset.sum_boole (R := ℕ) (p := fun i => (-f i) % 2 = 1) S)

lemma sum_magVal_eq_eps_add_two_cap (S : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ S, magVal f i) =
      (∑ i ∈ S, epsVal f i) + 2 * (∑ i ∈ S, capVal f i) := by
  calc
    (∑ i ∈ S, magVal f i) =
        ∑ i ∈ S, (epsVal f i + 2 * capVal f i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact magVal_eq_eps_add_two_cap f i
    _ = (∑ i ∈ S, epsVal f i) + (∑ i ∈ S, 2 * capVal f i) := by
      rw [Finset.sum_add_distrib]
    _ = (∑ i ∈ S, epsVal f i) + 2 * (∑ i ∈ S, capVal f i) := by
      rw [Finset.mul_sum]

lemma sum_magVal_negSet_eq (U : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2)
    (hsum : ∑ i ∈ U, f i = 0) :
    (∑ i ∈ negSet U f, magVal f i) = xCard U f + 2 * yCard U f := by
  have hInt : ((∑ i ∈ negSet U f, magVal f i : ℕ) : ℤ) =
      ((xCard U f + 2 * yCard U f : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    have h1 : (∑ i ∈ negSet U f, (magVal f i : ℤ)) =
        (∑ i ∈ negSet U f, (-f i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact magVal_int_cast f (Finset.mem_filter.mp hi).2
    rw [h1, sum_neg_mag_eq U f hnz hle hsum]
    push_cast
    ring
  exact_mod_cast hInt

lemma exists_partition_of_card_le {κ : Type} [DecidableEq κ]
    (N : Finset κ) (P : Finset ι) (c : κ → ℕ)
    (hsum : ∑ i ∈ N, c i ≤ P.card) :
    ∃ B : κ → Finset ι,
      (∀ i ∈ N, B i ⊆ P ∧ (B i).card = c i) ∧
      (∀ i ∈ N, ∀ j ∈ N, i ≠ j → Disjoint (B i) (B j)) := by
  classical
  obtain ⟨P', hP'P, hP'card⟩ := Finset.exists_subset_card_eq hsum
  obtain ⟨B, hBsub, hBdisj, _⟩ :=
    exists_partition_of_card N P' c hP'card.symm
  refine ⟨B, ?_, ?_⟩
  · intro i hi
    exact ⟨(hBsub i hi).1.trans hP'P, (hBsub i hi).2⟩
  · intro i hi j hj hij
    exact hBdisj i hi j hj hij

end MagHelpers

section ThreeBlocks
variable {ι : Type} [DecidableEq ι]

def ThreeBlocks (U : Finset ι) (f : ι → ℤ) (A B C : Finset ι) : Prop :=
  A ⊆ U ∧ B ⊆ U ∧ C ⊆ U ∧
  A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧
  Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
  (∑ i ∈ A, f i = 0) ∧ (∑ i ∈ B, f i = 0) ∧ (∑ i ∈ C, f i = 0)

lemma three_blocks_tau_zero (U : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2)
    (hsum : ∑ i ∈ U, f i = 0)
    (hox : (oCard U f : ℤ) ≤ (xCard U f : ℤ))
    (hn3 : 3 ≤ nCard U f) :
    ∃ A B C : Finset ι, ThreeBlocks U f A B C := by
  classical
  let N := negSet U f
  let P1 := oneSet U f
  let P2 := twoSet U f
  have hNcard : N.card = nCard U f := rfl
  have h3N : 3 ≤ N.card := by simpa [hNcard] using hn3
  obtain ⟨N3, hN3N, hN3card⟩ := Finset.exists_subset_card_eq h3N
  let O3 := N3.filter (fun i => (-f i) % 2 = 1)
  let r : ℕ := O3.card
  have hr_le_x : r ≤ xCard U f := by
    have hO3sub : O3 ⊆ oddNegSet U f := by
      intro i hi
      have hO3m := Finset.mem_filter.mp hi
      have hiN3 := hO3m.1
      have hiN := hN3N hiN3
      have hiNm := Finset.mem_filter.mp hiN
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hiNm.1, hiNm.2⟩, hO3m.2⟩
    have hcardO3 : r ≤ oCard U f := by
      calc r = O3.card := rfl
        _ ≤ (oddNegSet U f).card := Finset.card_le_card hO3sub
        _ = oCard U f := rfl
    have hoxNat : oCard U f ≤ xCard U f := by omega
    omega
  have heps_sum : (∑ i ∈ N3, epsVal f i) = r := by
    have h := sum_epsVal_eq_odd_card U N3 f hN3N
    simpa [r, O3] using h
  let SumCap : ℕ := ∑ i ∈ N3, capVal f i
  have hsum3 : (∑ i ∈ N3, magVal f i) = r + 2 * SumCap := by
    have h := sum_magVal_eq_eps_add_two_cap N3 f
    rw [h, heps_sum]
  have hsumN : (∑ i ∈ N, magVal f i) = xCard U f + 2 * yCard U f :=
    sum_magVal_negSet_eq U f hnz hle hsum
  have hIneq : r + 2 * SumCap ≤ xCard U f + 2 * yCard U f := by
    have hsdiff := Finset.sum_sdiff (f := fun i => magVal f i) hN3N
    omega
  have hΔexists : ∃ q : ι → ℕ,
      (∀ i ∈ N3, q i ≤ capVal f i) ∧
      (∑ i ∈ N3, q i = if SumCap ≤ yCard U f then 0 else SumCap - yCard U f) := by
    by_cases hcap : SumCap ≤ yCard U f
    · obtain ⟨q, hq1, hq2⟩ :=
        exists_bounded_sum N3 (capVal f) 0 (by simp)
      exact ⟨q, hq1, by simpa [hcap] using hq2⟩
    · have hΔle : SumCap - yCard U f ≤ SumCap := Nat.sub_le _ _
      obtain ⟨q, hq1, hq2⟩ :=
        exists_bounded_sum N3 (capVal f) (SumCap - yCard U f) hΔle
      exact ⟨q, hq1, by simpa [hcap] using hq2⟩
  obtain ⟨q, hq_le, hq_sum_if⟩ := hΔexists
  let pSize : ι → ℕ := fun i => epsVal f i + 2 * q i
  let tSize : ι → ℕ := fun i => capVal f i - q i
  have hp_sum : (∑ i ∈ N3, pSize i) = r + 2 * (∑ i ∈ N3, q i) := by
    dsimp [pSize]
    rw [Finset.sum_add_distrib]
    have h2 : (∑ i ∈ N3, 2 * q i) = 2 * (∑ i ∈ N3, q i) := by
      rw [Finset.mul_sum]
    rw [h2, heps_sum]
  have ht_sum : (∑ i ∈ N3, tSize i) = SumCap - (∑ i ∈ N3, q i) := by
    dsimp [tSize]
    have h := Finset.sum_tsub_distrib N3 (f := capVal f) (g := q) hq_le
    simpa [SumCap] using h
  have hp_le_x : (∑ i ∈ N3, pSize i) ≤ P1.card := by
    have hP1card : P1.card = xCard U f := rfl
    rw [hP1card, hp_sum]
    have hqsum := hq_sum_if
    by_cases hcap : SumCap ≤ yCard U f
    · have hq0 : (∑ i ∈ N3, q i) = 0 := by simpa [hcap] using hqsum
      omega
    · have hqval : (∑ i ∈ N3, q i) = SumCap - yCard U f := by simpa [hcap] using hqsum
      omega
  have ht_le_y : (∑ i ∈ N3, tSize i) ≤ P2.card := by
    have hP2card : P2.card = yCard U f := rfl
    rw [hP2card, ht_sum]
    have hqsum := hq_sum_if
    by_cases hcap : SumCap ≤ yCard U f
    · have hq0 : (∑ i ∈ N3, q i) = 0 := by simpa [hcap] using hqsum
      omega
    · have hqval : (∑ i ∈ N3, q i) = SumCap - yCard U f := by simpa [hcap] using hqsum
      omega
  obtain ⟨B1, hB1sub, hB1disj⟩ :=
    exists_partition_of_card_le N3 P1 pSize hp_le_x
  obtain ⟨B2, hB2sub, hB2disj⟩ :=
    exists_partition_of_card_le N3 P2 tSize ht_le_y
  let block : ι → Finset ι := fun i => insert i (B1 i ∪ B2 i)
  have hP1pos : ∀ i ∈ P1, f i = 1 := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hP2pos : ∀ i ∈ P2, f i = 2 := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hP1subU : P1 ⊆ U := Finset.filter_subset _ _
  have hP2subU : P2 ⊆ U := Finset.filter_subset _ _
  have hP12disj : Disjoint P1 P2 := one_disjoint_two U f
  have hblock_sub : ∀ i ∈ N3, block i ⊆ U := by
    intro i hiN3
    have hiU : i ∈ U := (Finset.mem_filter.mp (hN3N hiN3)).1
    have hB1U : B1 i ⊆ U := (hB1sub i hiN3).1.trans hP1subU
    have hB2U : B2 i ⊆ U := (hB2sub i hiN3).1.trans hP2subU
    intro x hx
    have hx' := hx
    simp only [block, Finset.mem_insert, Finset.mem_union] at hx'
    rcases hx' with rfl | hx1 | hx2
    · exact hiU
    · exact hB1U hx1
    · exact hB2U hx2
  have hblock_ne : ∀ i ∈ N3, (block i).Nonempty := by
    intro i hiN3
    exact ⟨i, Finset.mem_insert_self i _⟩
  have hblock_disj : ∀ i ∈ N3, ∀ j ∈ N3, i ≠ j → Disjoint (block i) (block j) := by
    intro i hiN3 j hjN3 hij
    have hiN : i ∈ N := hN3N hiN3
    have hjN : j ∈ N := hN3N hjN3
    have hineg : f i < 0 := (Finset.mem_filter.mp hiN).2
    have hjneg : f j < 0 := (Finset.mem_filter.mp hjN).2
    have hB1i_pos : ∀ x ∈ B1 i, 0 < f x := by
      intro x hx
      have hxP := (hB1sub i hiN3).1 hx
      rw [hP1pos x hxP]
      omega
    have hB2i_pos : ∀ x ∈ B2 i, 0 < f x := by
      intro x hx
      have hxP := (hB2sub i hiN3).1 hx
      rw [hP2pos x hxP]
      omega
    have hB1j_pos : ∀ x ∈ B1 j, 0 < f x := by
      intro x hx
      have hxP := (hB1sub j hjN3).1 hx
      rw [hP1pos x hxP]
      omega
    have hB2j_pos : ∀ x ∈ B2 j, 0 < f x := by
      intro x hx
      have hxP := (hB2sub j hjN3).1 hx
      rw [hP2pos x hxP]
      omega
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [block, Finset.mem_insert, Finset.mem_union] at hxi hxj
    rcases hxi with hxi_eq | hxi1 | hxi2
    · rw [hxi_eq] at hxj
      rcases hxj with hxj_eq | hxj1 | hxj2
      · exact hij hxj_eq
      · have := hB1j_pos i hxj1
        omega
      · have := hB2j_pos i hxj2
        omega
    · rcases hxj with hxj_eq | hxj1 | hxj2
      · rw [hxj_eq] at hxi1
        have := hB1i_pos j hxi1
        omega
      · exact Finset.disjoint_left.mp (hB1disj i hiN3 j hjN3 hij) hxi1 hxj1
      · have hxP1 := (hB1sub i hiN3).1 hxi1
        have hxP2 := (hB2sub j hjN3).1 hxj2
        have hxI : x ∈ P1 ∩ P2 := Finset.mem_inter.mpr ⟨hxP1, hxP2⟩
        have hempty : P1 ∩ P2 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hP12disj
        rw [hempty] at hxI
        simp at hxI
    · rcases hxj with hxj_eq | hxj1 | hxj2
      · rw [hxj_eq] at hxi2
        have := hB2i_pos j hxi2
        omega
      · have hxP2 := (hB2sub i hiN3).1 hxi2
        have hxP1 := (hB1sub j hjN3).1 hxj1
        have hxI : x ∈ P1 ∩ P2 := Finset.mem_inter.mpr ⟨hxP1, hxP2⟩
        have hempty : P1 ∩ P2 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hP12disj
        rw [hempty] at hxI
        simp at hxI
      · exact Finset.disjoint_left.mp (hB2disj i hiN3 j hjN3 hij) hxi2 hxj2
  have hblock_sum : ∀ i ∈ N3, (∑ x ∈ block i, f x) = 0 := by
    intro i hiN3
    have hiN : i ∈ N := hN3N hiN3
    have hineg : f i < 0 := (Finset.mem_filter.mp hiN).2
    have hB1subP := (hB1sub i hiN3).1
    have hB2subP := (hB2sub i hiN3).1
    have hB1card := (hB1sub i hiN3).2
    have hB2card := (hB2sub i hiN3).2
    have hiNotB1 : i ∉ B1 i := by
      intro h
      have hpos := hP1pos i (hB1subP h)
      omega
    have hiNotB2 : i ∉ B2 i := by
      intro h
      have hpos := hP2pos i (hB2subP h)
      omega
    have hiNotUnion : i ∉ B1 i ∪ B2 i := by
      simp [hiNotB1, hiNotB2]
    have hdisj12 : Disjoint (B1 i) (B2 i) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxP1 := hB1subP hx1
      have hxP2 := hB2subP hx2
      have hxI : x ∈ P1 ∩ P2 := Finset.mem_inter.mpr ⟨hxP1, hxP2⟩
      have hempty : P1 ∩ P2 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hP12disj
      rw [hempty] at hxI
      simp at hxI
    have hsumB1 : (∑ x ∈ B1 i, f x) = (pSize i : ℤ) := by
      calc
        (∑ x ∈ B1 i, f x) = ∑ x ∈ B1 i, (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact hP1pos x (hB1subP hx)
        _ = ((B1 i).card : ℤ) := by simp
        _ = (pSize i : ℤ) := by rw [hB1card]
    have hsumB2 : (∑ x ∈ B2 i, f x) = 2 * (tSize i : ℤ) := by
      calc
        (∑ x ∈ B2 i, f x) = ∑ x ∈ B2 i, (2 : ℤ) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact hP2pos x (hB2subP hx)
        _ = 2 * ((B2 i).card : ℤ) := by
          simp [mul_comm]
        _ = 2 * (tSize i : ℤ) := by rw [hB2card]
    dsimp [block]
    rw [Finset.sum_insert hiNotUnion, Finset.sum_union hdisj12, hsumB1, hsumB2]
    have hmag := magVal_int_cast f hineg
    have hmagNat := magVal_eq_eps_add_two_cap f i
    have hmagNatCast : (magVal f i : ℤ) =
        (epsVal f i : ℤ) + 2 * (capVal f i : ℤ) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hmagNat
      simpa [Nat.cast_add, Nat.cast_mul] using this
    have hqle := hq_le i hiN3
    have hqcast : (tSize i : ℤ) = (capVal f i : ℤ) - (q i : ℤ) := by
      dsimp [tSize]
      exact Nat.cast_sub hqle
    have hpsize : (pSize i : ℤ) = (epsVal f i : ℤ) + 2 * (q i : ℤ) := by
      dsimp [pSize]
    omega
  obtain ⟨i1, i2, i3, h12, h13, h23, hN3eq⟩ := Finset.card_eq_three.mp hN3card
  have hi1 : i1 ∈ N3 := by rw [hN3eq]; simp
  have hi2 : i2 ∈ N3 := by rw [hN3eq]; simp
  have hi3 : i3 ∈ N3 := by rw [hN3eq]; simp
  refine ⟨block i1, block i2, block i3, ?_⟩
  refine ⟨hblock_sub i1 hi1, hblock_sub i2 hi2, hblock_sub i3 hi3,
    hblock_ne i1 hi1, hblock_ne i2 hi2, hblock_ne i3 hi3,
    ?_, ?_, ?_,
    hblock_sum i1 hi1, hblock_sum i2 hi2, hblock_sum i3 hi3⟩
  · exact hblock_disj i1 hi1 i2 hi2 h12
  · exact hblock_disj i1 hi1 i3 hi3 h13
  · exact hblock_disj i2 hi2 i3 hi3 h23

end ThreeBlocks

section MagParity
variable {ι : Type} [DecidableEq ι]

lemma magVal_eq_two_cap_of_even (f : ι → ℤ) {i : ι}
    (hneg : f i < 0) (heven : (-f i) % 2 = 0) :
    magVal f i = 2 * capVal f i := by
  have hm := magVal_eq_eps_add_two_cap f i
  have heps0 : epsVal f i = 0 := by
    have hind := epsVal_eq_indicator f hneg
    simp [hind, heven]
  omega

lemma magVal_eq_two_cap_add_one_of_odd (f : ι → ℤ) {i : ι}
    (hneg : f i < 0) (hodd : (-f i) % 2 = 1) :
    magVal f i = 2 * capVal f i + 1 := by
  have hm := magVal_eq_eps_add_two_cap f i
  have heps1 : epsVal f i = 1 := by
    have hind := epsVal_eq_indicator f hneg
    simp [hind, hodd]
  omega

lemma sum_f_odd_subset (U S : Finset ι) (f : ι → ℤ)
    (hS : S ⊆ oddNegSet U f) :
    (∑ i ∈ S, f i) =
      -(2 * ((∑ i ∈ S, capVal f i : ℕ) : ℤ) + (S.card : ℤ)) := by
  classical
  have hterm : ∀ i ∈ S, f i = -(2 * (capVal f i : ℤ) + 1) := by
    intro i hi
    have hiO := hS hi
    have hiNm := Finset.mem_filter.mp hiO
    have hiN := Finset.mem_filter.mp hiNm.1
    have hneg : f i < 0 := hiN.2
    have hodd : (-f i) % 2 = 1 := hiNm.2
    have hm := magVal_eq_two_cap_add_one_of_odd f hneg hodd
    have hcast : (magVal f i : ℤ) = -f i := magVal_int_cast f hneg
    have hmcast : (2 * (capVal f i : ℤ) + 1) = (magVal f i : ℤ) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hm
      simpa [Nat.cast_add, Nat.cast_mul] using this.symm
    omega
  calc
    (∑ i ∈ S, f i) = ∑ i ∈ S, (-(2 * (capVal f i : ℤ) + 1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hterm i hi
    _ = -(∑ i ∈ S, (2 * (capVal f i : ℤ) + 1)) := by
      rw [Finset.sum_neg_distrib]
    _ = -(∑ i ∈ S, 2 * (capVal f i : ℤ) + ∑ i ∈ S, (1 : ℤ)) := by
      rw [Finset.sum_add_distrib]
    _ = -(2 * ((∑ i ∈ S, capVal f i : ℕ) : ℤ) + (S.card : ℤ)) := by
      rw [← Finset.mul_sum]
      simp [Nat.cast_sum]

end MagParity

section ThreeBlocksTauPos
variable {ι : Type} [DecidableEq ι]

lemma three_blocks_tau_pos (U : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2)
    (hsum : ∑ i ∈ U, f i = 0)
    (T : ℕ)
    (hTnat : oCard U f = xCard U f + 2 * T)
    (hR : 3 ≤ nCard U f - T) :
    ∃ A B C : Finset ι, ThreeBlocks U f A B C := by
  classical
  let N := negSet U f
  let P1 := oneSet U f
  let P2 := twoSet U f
  let O := oddNegSet U f
  let E := evenNegSet U f
  have hNcard_split : nCard U f = oCard U f + E.card := by
    have hcard_union := Finset.card_union_of_disjoint (odd_disjoint_even_neg U f)
    rw [odd_even_neg_union U f] at hcard_union
    simpa [nCard, oCard, E] using hcard_union
  have hEsubN : E ⊆ N := by
    intro i hi
    exact Finset.filter_subset _ _ hi
  have hNsubU : N ⊆ U := Finset.filter_subset _ _
  have hP1subU : P1 ⊆ U := Finset.filter_subset _ _
  have hP2subU : P2 ⊆ U := Finset.filter_subset _ _
  have hP12disj : Disjoint P1 P2 := one_disjoint_two U f
  have hOsubN : O ⊆ N := Finset.filter_subset _ _
  have hycap : (∑ i ∈ N, capVal f i) + T = yCard U f := by
    have hMagSum : (∑ i ∈ N, magVal f i) = xCard U f + 2 * yCard U f :=
      sum_magVal_negSet_eq U f hnz hle hsum
    have hMagSplit : (∑ i ∈ N, magVal f i) =
        (∑ i ∈ N, epsVal f i) + 2 * (∑ i ∈ N, capVal f i) :=
      sum_magVal_eq_eps_add_two_cap N f
    have hEpsSum : (∑ i ∈ N, epsVal f i) = oCard U f := by
      have h := sum_epsVal_eq_odd_card U N f (subset_refl N)
      simpa [oCard, oddNegSet, N] using h
    have hEq : xCard U f + 2 * yCard U f =
        xCard U f + 2 * T + 2 * (∑ i ∈ N, capVal f i) := by
      rw [← hMagSum, hMagSplit, hEpsSum, hTnat]
    omega
  let IdxO := Fin T ⊕ Fin (xCard U f)
  let cO : IdxO → ℕ := fun idx =>
    match idx with
    | Sum.inl _ => 2
    | Sum.inr _ => 1
  have hcO_sum : (∑ idx ∈ (Finset.univ : Finset IdxO), cO idx) =
      (oddNegSet U f).card := by
    have h1 : (∑ idx : IdxO, cO idx) = 2 * T + xCard U f := by
      dsimp [IdxO]
      rw [Fintype.sum_sum_type]
      simp [cO]
      omega
    have h1' : (∑ idx ∈ (Finset.univ : Finset IdxO), cO idx) =
        2 * T + xCard U f := by simpa using h1
    rw [h1']
    have ho : oCard U f = xCard U f + 2 * T := hTnat
    change 2 * T + xCard U f = (oddNegSet U f).card
    have hcard : (oddNegSet U f).card = oCard U f := rfl
    omega
  obtain ⟨OB, hOBsub, hOBdisj, hOBcover⟩ :=
    exists_partition_of_card (Finset.univ : Finset IdxO) (oddNegSet U f) cO hcO_sum
  have hOB_sub_all : ∀ idx : IdxO, OB idx ⊆ oddNegSet U f := by
    intro idx
    exact (hOBsub idx (Finset.mem_univ idx)).1
  have hOB_card_all : ∀ idx : IdxO, (OB idx).card = cO idx := by
    intro idx
    exact (hOBsub idx (Finset.mem_univ idx)).2
  have hOB_disj_all : ∀ idx jdx : IdxO, idx ≠ jdx → Disjoint (OB idx) (OB jdx) := by
    intro idx jdx hij
    exact hOBdisj idx (Finset.mem_univ idx) jdx (Finset.mem_univ jdx) hij
  let Idx := IdxO ⊕ ι
  let Kleft : Finset Idx := (Finset.univ : Finset IdxO).image Sum.inl
  let Kright : Finset Idx := E.image Sum.inr
  let K : Finset Idx := Kleft ∪ Kright
  let negBlock : Idx → Finset ι := fun idx =>
    match idx with
    | Sum.inl idx0 => OB idx0
    | Sum.inr i => {i}
  let oneTarget : Idx → ℕ := fun idx =>
    match idx with
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr _) => 1
    | Sum.inr _ => 0
  let twoTarget : Idx → ℕ := fun idx =>
    match idx with
    | Sum.inl (Sum.inl j) => (∑ i ∈ OB (Sum.inl j), capVal f i) + 1
    | Sum.inl (Sum.inr k) => (∑ i ∈ OB (Sum.inr k), capVal f i)
    | Sum.inr i => capVal f i
  have hKdisj : Disjoint Kleft Kright := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    simp only [Kleft, Kright, Finset.mem_image, Finset.mem_univ, true_and] at hxL hxR
    rcases hxL with ⟨a, ha⟩
    rcases hxR with ⟨i, hi, hEq⟩
    have : Sum.inl a = Sum.inr i := ha.trans hEq.symm
    exact (Sum.inl_ne_inr this).elim
  have hIcard : (Finset.univ : Finset IdxO).card = T + xCard U f := by
    dsimp [IdxO]
    simp [Fintype.card_sum]
  have hKleft_card : Kleft.card = T + xCard U f := by
    dsimp [Kleft]
    rw [Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj h)]
    exact hIcard
  have hKright_card : Kright.card = E.card := by
    dsimp [Kright]
    exact Finset.card_image_of_injective E (fun a b h => Sum.inr.inj h)
  have hKcard_eq : K.card = T + xCard U f + E.card := by
    dsimp [K]
    rw [Finset.card_union_of_disjoint hKdisj, hKleft_card, hKright_card]
  have hKcard : K.card = nCard U f - T := by
    rw [hKcard_eq, hNcard_split]
    have hTle : T ≤ nCard U f := by
      have h1 : T ≤ oCard U f := by omega
      have h2 : oCard U f ≤ nCard U f := oCard_le_nCard U f
      omega
    omega
  have hmem_right : ∀ i, Sum.inr i ∈ K → i ∈ E := by
    intro i h
    have h' := h
    simp only [K, Kleft, Kright, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at h'
    rcases h' with ⟨a, ha⟩ | ⟨j, hj, hEq⟩
    · exact (Sum.inl_ne_inr ha).elim
    · have hji : j = i := Sum.inr.inj hEq
      rwa [hji] at hj
  have hsum_one_left : (∑ idx ∈ Kleft, oneTarget idx) = xCard U f := by
    dsimp [Kleft]
    rw [Finset.sum_image (by
      intro a ha b hb hab
      exact Sum.inl.inj hab)]
    have hconv : (∑ idx ∈ (Finset.univ : Finset IdxO), oneTarget (Sum.inl idx)) =
        ∑ idx : IdxO, oneTarget (Sum.inl idx) := by simp
    rw [hconv, Fintype.sum_sum_type]
    simp [oneTarget]
  have hsum_one_right : (∑ idx ∈ Kright, oneTarget idx) = 0 := by
    dsimp [Kright]
    rw [Finset.sum_image (by
      intro a ha b hb hab
      exact Sum.inr.inj hab)]
    apply Finset.sum_eq_zero
    intro i hi
    simp [oneTarget]
  have hsum_one_K : (∑ idx ∈ K, oneTarget idx) = xCard U f := by
    dsimp [K]
    rw [Finset.sum_union hKdisj, hsum_one_left, hsum_one_right, add_zero]
  have hOBunion : (Finset.univ : Finset IdxO).biUnion OB = oddNegSet U f := by
    apply Finset.Subset.antisymm
    · intro x hx
      rw [Finset.mem_biUnion] at hx
      rcases hx with ⟨idx, hi, hxOB⟩
      exact hOB_sub_all idx hxOB
    · intro x hx
      obtain ⟨idx, hi, hxOB⟩ := hOBcover x hx
      exact Finset.mem_biUnion.mpr ⟨idx, hi, hxOB⟩
  have hpd : Set.PairwiseDisjoint (↑(Finset.univ : Finset IdxO)) OB := by
    intro a ha b hb hab
    exact hOB_disj_all a b hab
  have hbiSum : (∑ idx : IdxO, ∑ i ∈ OB idx, capVal f i) =
      ∑ i ∈ oddNegSet U f, capVal f i := by
    have h := Finset.sum_biUnion (f := fun i => capVal f i) hpd
    rw [hOBunion] at h
    simpa using h.symm
  have hsum_two_left : (∑ idx ∈ Kleft, twoTarget idx) =
      (∑ i ∈ oddNegSet U f, capVal f i) + T := by
    dsimp [Kleft]
    rw [Finset.sum_image (by
      intro a ha b hb hab
      exact Sum.inl.inj hab)]
    have hconv : (∑ idx ∈ (Finset.univ : Finset IdxO), twoTarget (Sum.inl idx)) =
        ∑ idx : IdxO, twoTarget (Sum.inl idx) := by simp
    rw [hconv]
    have hsplit : (∑ idx : IdxO, twoTarget (Sum.inl idx)) =
        (∑ idx : IdxO, ∑ i ∈ OB idx, capVal f i) + T := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [twoTarget, Finset.sum_add_distrib, Finset.sum_const, Fintype.card_fin]
      omega
    rw [hsplit, hbiSum]
  have hsum_two_right : (∑ idx ∈ Kright, twoTarget idx) =
      ∑ i ∈ E, capVal f i := by
    dsimp [Kright]
    rw [Finset.sum_image (by
      intro a ha b hb hab
      exact Sum.inr.inj hab)]
  have hodd_even_cap : (∑ i ∈ oddNegSet U f, capVal f i) +
      (∑ i ∈ E, capVal f i) = ∑ i ∈ N, capVal f i := by
    have hdisj := odd_disjoint_even_neg U f
    rw [← Finset.sum_union hdisj]
    congr 1
    exact odd_even_neg_union U f
  have hsum_two_K : (∑ idx ∈ K, twoTarget idx) = yCard U f := by
    dsimp [K]
    rw [Finset.sum_union hKdisj, hsum_two_left, hsum_two_right]
    have hre : (∑ i ∈ oddNegSet U f, capVal f i) + T +
        (∑ i ∈ E, capVal f i) =
        ((∑ i ∈ oddNegSet U f, capVal f i) +
          (∑ i ∈ E, capVal f i)) + T := by omega
    rw [hre, hodd_even_cap, hycap]
  have hKge3 : 3 ≤ K.card := by
    rw [hKcard]
    exact hR
  obtain ⟨K3, hK3K, hK3card⟩ := Finset.exists_subset_card_eq hKge3
  have hle_one : (∑ idx ∈ K3, oneTarget idx) ≤ xCard U f := by
    rw [← hsum_one_K]
    have hsdiff := Finset.sum_sdiff (f := oneTarget) hK3K
    omega
  have hle_two : (∑ idx ∈ K3, twoTarget idx) ≤ yCard U f := by
    rw [← hsum_two_K]
    have hsdiff := Finset.sum_sdiff (f := twoTarget) hK3K
    omega
  have hle_one' : (∑ idx ∈ K3, oneTarget idx) ≤ P1.card := by
    simpa [P1, xCard] using hle_one
  have hle_two' : (∑ idx ∈ K3, twoTarget idx) ≤ P2.card := by
    simpa [P2, yCard] using hle_two
  obtain ⟨B1, hB1sub, hB1disj⟩ :=
    exists_partition_of_card_le K3 P1 oneTarget hle_one'
  obtain ⟨B2, hB2sub, hB2disj⟩ :=
    exists_partition_of_card_le K3 P2 twoTarget hle_two'
  let block : Idx → Finset ι := fun idx => (negBlock idx ∪ B1 idx) ∪ B2 idx
  have hP1pos : ∀ i ∈ P1, f i = 1 := fun i hi => (Finset.mem_filter.mp hi).2
  have hP2pos : ∀ i ∈ P2, f i = 2 := fun i hi => (Finset.mem_filter.mp hi).2
  have hnegBlock_sub_neg : ∀ idx ∈ K, negBlock idx ⊆ N := by
    intro idx hidx
    rcases idx with idx0 | i
    · exact (hOB_sub_all idx0).trans hOsubN
    · have hiE := hmem_right i hidx
      intro x hx
      have hxi : x = i := by simpa [negBlock] using hx
      rw [hxi]
      exact hEsubN hiE
  have hnegBlock_ne : ∀ idx ∈ K, (negBlock idx).Nonempty := by
    intro idx hidx
    rcases idx with idx0 | i
    · rcases idx0 with j | k
      · have hc := hOB_card_all (Sum.inl j)
        have hc2 : (OB (Sum.inl j)).card = 2 := by simpa [cO] using hc
        exact Finset.card_pos.mp (by rw [hc2]; decide)
      · have hc := hOB_card_all (Sum.inr k)
        have hc1 : (OB (Sum.inr k)).card = 1 := by simpa [cO] using hc
        exact Finset.card_pos.mp (by rw [hc1]; decide)
    · exact ⟨i, by simp [negBlock]⟩
  have hnegBlock_disj : ∀ idx ∈ K, ∀ jdx ∈ K, idx ≠ jdx →
      Disjoint (negBlock idx) (negBlock jdx) := by
    intro idx hidx jdx hjdx hneq
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rcases idx with idx0 | i <;> rcases jdx with jdx0 | j
    · have hneq0 : idx0 ≠ jdx0 := fun h => hneq (by rw [h])
      exact Finset.disjoint_left.mp (hOB_disj_all idx0 jdx0 hneq0) hxi hxj
    · have hxO := hOB_sub_all idx0 hxi
      have hxj_eq : x = j := by simpa [negBlock] using hxj
      have hjE := hmem_right j hjdx
      have hxO2 : j ∈ oddNegSet U f := by rw [← hxj_eq]; exact hxO
      exact Finset.disjoint_left.mp (odd_disjoint_even_neg U f) hxO2 hjE
    · have hxi_eq : x = i := by simpa [negBlock] using hxi
      have hiE := hmem_right i hidx
      have hxjO := hOB_sub_all jdx0 hxj
      have hxO2 : i ∈ oddNegSet U f := by rw [← hxi_eq]; exact hxjO
      exact Finset.disjoint_left.mp (odd_disjoint_even_neg U f) hxO2 hiE
    · have hxi_eq : x = i := by simpa [negBlock] using hxi
      have hxj_eq : x = j := by simpa [negBlock] using hxj
      have hij : i ≠ j := by intro h; apply hneq; rw [h]
      exact hij (hxi_eq.symm.trans hxj_eq)
  have hblock_sub : ∀ idx ∈ K3, block idx ⊆ U := by
    intro idx hidxK3
    have hidxK := hK3K hidxK3
    have hnegU : negBlock idx ⊆ U := (hnegBlock_sub_neg idx hidxK).trans hNsubU
    have hB1U : B1 idx ⊆ U := (hB1sub idx hidxK3).1.trans hP1subU
    have hB2U : B2 idx ⊆ U := (hB2sub idx hidxK3).1.trans hP2subU
    intro x hx
    simp only [block, Finset.mem_union] at hx
    rcases hx with (hxN | hxB1) | hxB2
    · exact hnegU hxN
    · exact hB1U hxB1
    · exact hB2U hxB2
  have hblock_ne : ∀ idx ∈ K3, (block idx).Nonempty := by
    intro idx hidx
    have := hnegBlock_ne idx (hK3K hidx)
    rcases this with ⟨x, hx⟩
    exact ⟨x, by simp [block, hx]⟩
  have hsumB1 : ∀ idx ∈ K3, (∑ x ∈ B1 idx, f x) = (oneTarget idx : ℤ) := by
    intro idx hidx
    have hB1P := (hB1sub idx hidx).1
    have hB1card := (hB1sub idx hidx).2
    calc
      (∑ x ∈ B1 idx, f x) = ∑ x ∈ B1 idx, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hP1pos x (hB1P hx)
      _ = ((B1 idx).card : ℤ) := by simp
      _ = (oneTarget idx : ℤ) := by rw [hB1card]
  have hsumB2 : ∀ idx ∈ K3, (∑ x ∈ B2 idx, f x) = 2 * (twoTarget idx : ℤ) := by
    intro idx hidx
    have hB2P := (hB2sub idx hidx).1
    have hB2card := (hB2sub idx hidx).2
    calc
      (∑ x ∈ B2 idx, f x) = ∑ x ∈ B2 idx, (2 : ℤ) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hP2pos x (hB2P hx)
      _ = 2 * ((B2 idx).card : ℤ) := by simp [mul_comm]
      _ = 2 * (twoTarget idx : ℤ) := by rw [hB2card]
  have hblock_sum : ∀ idx ∈ K3, (∑ x ∈ block idx, f x) = 0 := by
    intro idx hidxK3
    have hidxK := hK3K hidxK3
    have hnegNeg : ∀ x ∈ negBlock idx, f x < 0 := by
      intro x hx
      have hxN := hnegBlock_sub_neg idx hidxK hx
      exact (Finset.mem_filter.mp hxN).2
    have hB1P := (hB1sub idx hidxK3).1
    have hB2P := (hB2sub idx hidxK3).1
    have hNB1 : Disjoint (negBlock idx) (B1 idx) := by
      rw [Finset.disjoint_left]
      intro x hxN hxB1
      have hlt := hnegNeg x hxN
      have h1v := hP1pos x (hB1P hxB1)
      omega
    have hNB2 : Disjoint (negBlock idx) (B2 idx) := by
      rw [Finset.disjoint_left]
      intro x hxN hxB2
      have hlt := hnegNeg x hxN
      have h2v := hP2pos x (hB2P hxB2)
      omega
    have hB12 : Disjoint (B1 idx) (B2 idx) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1v := hP1pos x (hB1P hx1)
      have h2v := hP2pos x (hB2P hx2)
      omega
    have hUB2 : Disjoint (negBlock idx ∪ B1 idx) (B2 idx) := by
      rw [Finset.disjoint_left]
      intro x hxU hxB2
      rw [Finset.mem_union] at hxU
      rcases hxU with hxN | hx1
      · exact Finset.disjoint_left.mp hNB2 hxN hxB2
      · exact Finset.disjoint_left.mp hB12 hx1 hxB2
    dsimp [block]
    rw [Finset.sum_union hUB2, Finset.sum_union hNB1,
      hsumB1 idx hidxK3, hsumB2 idx hidxK3]
    rcases idx with idx0 | i
    · rcases idx0 with j | k
      · -- pair block
        dsimp [negBlock, oneTarget, twoTarget]
        have hnegSum := sum_f_odd_subset U (OB (Sum.inl j)) f (hOB_sub_all (Sum.inl j))
        have hcard := hOB_card_all (Sum.inl j)
        have hcard2 : (OB (Sum.inl j)).card = 2 := by simpa [cO] using hcard
        rw [hnegSum, hcard2]
        simp
        ring
      · -- odd single
        dsimp [negBlock, oneTarget, twoTarget]
        have hnegSum := sum_f_odd_subset U (OB (Sum.inr k)) f (hOB_sub_all (Sum.inr k))
        have hcard := hOB_card_all (Sum.inr k)
        have hcard1 : (OB (Sum.inr k)).card = 1 := by simpa [cO] using hcard
        rw [hnegSum, hcard1]
        ring
    · -- even singleton
      have hiE := hmem_right i hidxK
      have hiE' := Finset.mem_filter.mp hiE
      have hiN := hiE'.1
      have hEven : (-f i) % 2 = 0 := hiE'.2
      have hneg : f i < 0 := (Finset.mem_filter.mp hiN).2
      have hm := magVal_eq_two_cap_of_even f hneg hEven
      have hcast : (magVal f i : ℤ) = -f i := magVal_int_cast f hneg
      have hmcast : (2 * (capVal f i : ℤ)) = (magVal f i : ℤ) := by
        have := congrArg (fun n : ℕ => (n : ℤ)) hm
        simpa [Nat.cast_mul] using this.symm
      dsimp [negBlock, oneTarget, twoTarget]
      simp only [Finset.sum_singleton]
      have hfi : f i = -(2 * (capVal f i : ℤ)) := by omega
      rw [hfi]
      ring
  have hblock_disj : ∀ idx ∈ K3, ∀ jdx ∈ K3, idx ≠ jdx →
      Disjoint (block idx) (block jdx) := by
    intro idx hidxK3 jdx hjdxK3 hneq
    have hidxK := hK3K hidxK3
    have hjdxK := hK3K hjdxK3
    have hNegDisj := hnegBlock_disj idx hidxK jdx hjdxK hneq
    have hB1Disj := hB1disj idx hidxK3 jdx hjdxK3 hneq
    have hB2Disj := hB2disj idx hidxK3 jdx hjdxK3 hneq
    have hNeg_i_neg : ∀ x ∈ negBlock idx, f x < 0 := by
      intro x hx
      exact (Finset.mem_filter.mp (hnegBlock_sub_neg idx hidxK hx)).2
    have hNeg_j_neg : ∀ x ∈ negBlock jdx, f x < 0 := by
      intro x hx
      exact (Finset.mem_filter.mp (hnegBlock_sub_neg jdx hjdxK hx)).2
    have hB1_i_pos : ∀ x ∈ B1 idx, f x = 1 := by
      intro x hx; exact hP1pos x ((hB1sub idx hidxK3).1 hx)
    have hB1_j_pos : ∀ x ∈ B1 jdx, f x = 1 := by
      intro x hx; exact hP1pos x ((hB1sub jdx hjdxK3).1 hx)
    have hB2_i_pos : ∀ x ∈ B2 idx, f x = 2 := by
      intro x hx; exact hP2pos x ((hB2sub idx hidxK3).1 hx)
    have hB2_j_pos : ∀ x ∈ B2 jdx, f x = 2 := by
      intro x hx; exact hP2pos x ((hB2sub jdx hjdxK3).1 hx)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [block, Finset.mem_union] at hxi hxj
    rcases hxi with (hxNi | hx1i) | hx2i <;> rcases hxj with (hxNj | hx1j) | hx2j
    · exact Finset.disjoint_left.mp hNegDisj hxNi hxNj
    · have := hNeg_i_neg x hxNi; have := hB1_j_pos x hx1j; omega
    · have := hNeg_i_neg x hxNi; have := hB2_j_pos x hx2j; omega
    · have := hB1_i_pos x hx1i; have := hNeg_j_neg x hxNj; omega
    · exact Finset.disjoint_left.mp hB1Disj hx1i hx1j
    · have := hB1_i_pos x hx1i; have := hB2_j_pos x hx2j; omega
    · have := hB2_i_pos x hx2i; have := hNeg_j_neg x hxNj; omega
    · have := hB2_i_pos x hx2i; have := hB1_j_pos x hx1j; omega
    · exact Finset.disjoint_left.mp hB2Disj hx2i hx2j
  obtain ⟨i1, i2, i3, h12, h13, h23, hK3eq⟩ := Finset.card_eq_three.mp hK3card
  have hi1 : i1 ∈ K3 := by rw [hK3eq]; simp
  have hi2 : i2 ∈ K3 := by rw [hK3eq]; simp
  have hi3 : i3 ∈ K3 := by rw [hK3eq]; simp
  refine ⟨block i1, block i2, block i3, ?_⟩
  refine ⟨hblock_sub i1 hi1, hblock_sub i2 hi2, hblock_sub i3 hi3,
    hblock_ne i1 hi1, hblock_ne i2 hi2, hblock_ne i3 hi3,
    ?_, ?_, ?_,
    hblock_sum i1 hi1, hblock_sum i2 hi2, hblock_sum i3 hi3⟩
  · exact hblock_disj i1 hi1 i2 hi2 h12
  · exact hblock_disj i1 hi1 i3 hi3 h13
  · exact hblock_disj i2 hi2 i3 hi3 h23

end ThreeBlocksTauPos

section BinaryIff
variable {ι : Type} [DecidableEq ι]

lemma three_blocks_of_bound_gt_four (U : Finset ι) (f : ι → ℤ)
    (hU : U.Nonempty)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2)
    (hsum : ∑ i ∈ U, f i = 0)
    (hB : 4 < 2 * (nCard U f : ℤ) -
      max 0 ((oCard U f : ℤ) - (xCard U f : ℤ))) :
    ∃ A B C : Finset ι, ThreeBlocks U f A B C := by
  classical
  obtain ⟨t, ht⟩ := parity_exists U f hnz hle hsum
  have ho_le_n : (oCard U f : ℤ) ≤ (nCard U f : ℤ) := by
    exact_mod_cast oCard_le_nCard U f
  by_cases hox : (xCard U f : ℤ) ≤ (oCard U f : ℤ)
  · have hmax : max 0 ((oCard U f : ℤ) - (xCard U f : ℤ)) =
        (oCard U f : ℤ) - (xCard U f : ℤ) := max_eq_right (by omega)
    have hB' : 4 < 2 * (nCard U f : ℤ) -
        ((oCard U f : ℤ) - (xCard U f : ℤ)) := by rwa [hmax] at hB
    have ht_nonneg : 0 ≤ t := by omega
    let T : ℕ := t.toNat
    have hTt : (T : ℤ) = t := Int.toNat_of_nonneg ht_nonneg
    have hTnat : oCard U f = xCard U f + 2 * T := by
      have hInt : ((oCard U f : ℕ) : ℤ) =
          ((xCard U f + 2 * T : ℕ) : ℤ) := by
        push_cast
        omega
      exact_mod_cast hInt
    have hRint : (3 : ℤ) ≤ (nCard U f : ℤ) - (T : ℤ) := by omega
    have hR : 3 ≤ nCard U f - T := by omega
    exact three_blocks_tau_pos U f hnz hle hsum T hTnat hR
  · have hmax : max 0 ((oCard U f : ℤ) - (xCard U f : ℤ)) = 0 :=
      max_eq_left (by omega)
    have hB2 : 4 < 2 * (nCard U f : ℤ) := by rwa [hmax] at hB
    have hn3int : (3 : ℤ) ≤ (nCard U f : ℤ) := by omega
    have hn3 : 3 ≤ nCard U f := by omega
    have hoxNat : (oCard U f : ℤ) ≤ (xCard U f : ℤ) := by omega
    exact three_blocks_tau_zero U f hnz hle hsum hoxNat hn3

lemma binary_system_iff (U : Finset ι) (f : ι → ℤ)
    (hU : U.Nonempty)
    (hnz : ∀ i ∈ U, f i ≠ 0) (hle : ∀ i ∈ U, f i ≤ 2)
    (hsum : ∑ i ∈ U, f i = 0) :
    (∃ b : ι → ZMod 2,
      (∑ i ∈ U, b i) = 0 ∧
      ∀ T ⊆ U, T.Nonempty → T ≠ U → (∑ i ∈ T, f i = 0) → (∑ i ∈ T, b i) = 1) ↔
      2 * (nCard U f : ℤ) - max 0 ((oCard U f : ℤ) - (xCard U f : ℤ)) ≤ 4 := by
  classical
  constructor
  · rintro ⟨b, hbtot, hbprop⟩
    by_contra hnot
    have hgt : 4 < 2 * (nCard U f : ℤ) -
        max 0 ((oCard U f : ℤ) - (xCard U f : ℤ)) := by omega
    obtain ⟨P, Q, R, hTB⟩ := three_blocks_of_bound_gt_four U f hU hnz hle hsum hgt
    rcases hTB with ⟨hPU, hQU, hRU, hPne, hQne, hRne, hPQ, hPR, hQR,
      hPsum, hQsum, hRsum⟩
    have hPneq : P ≠ U := by
      intro hPeq
      rcases hQne with ⟨x, hxQ⟩
      have hxP : x ∈ P := by rw [hPeq]; exact hQU hxQ
      exact Finset.disjoint_left.mp hPQ hxP hxQ
    have hQneq : Q ≠ U := by
      intro hQeq
      rcases hPne with ⟨x, hxP⟩
      have hxQ : x ∈ Q := by rw [hQeq]; exact hPU hxP
      exact Finset.disjoint_left.mp hPQ hxP hxQ
    have hPUne : (P ∪ Q).Nonempty := by
      rcases hPne with ⟨x, hx⟩
      exact ⟨x, Finset.mem_union_left Q hx⟩
    have hPUsub : P ∪ Q ⊆ U := Finset.union_subset hPU hQU
    have hPUsum : (∑ i ∈ P ∪ Q, f i) = 0 := by
      rw [Finset.sum_union (f := f) hPQ, hPsum, hQsum]
      ring
    have hPUneq : P ∪ Q ≠ U := by
      intro hPUeq
      rcases hRne with ⟨x, hxR⟩
      have hxU : x ∈ U := hRU hxR
      have hxPQ : x ∈ P ∪ Q := by rw [hPUeq]; exact hxU
      rw [Finset.mem_union] at hxPQ
      rcases hxPQ with hxP | hxQ
      · exact Finset.disjoint_left.mp hPR hxP hxR
      · exact Finset.disjoint_left.mp hQR hxQ hxR
    have hP1 : (∑ i ∈ P, b i) = 1 := hbprop P hPU hPne hPneq hPsum
    have hQ1 : (∑ i ∈ Q, b i) = 1 := hbprop Q hQU hQne hQneq hQsum
    have hPU1 : (∑ i ∈ P ∪ Q, b i) = 1 :=
      hbprop (P ∪ Q) hPUsub hPUne hPUneq hPUsum
    have hPU0 : (∑ i ∈ P ∪ Q, b i) = 0 := by
      rw [Finset.sum_union (f := b) hPQ, hP1, hQ1]
      decide
    rw [hPU1] at hPU0
    exact absurd hPU0 (by decide)
  · intro hB
    by_cases hB2 : 2 * (nCard U f : ℤ) -
        max 0 ((oCard U f : ℤ) - (xCard U f : ℤ)) ≤ 2
    · have hatom := (atom_iff_bound_two U f hU hnz hle hsum).mpr hB2
      refine ⟨fun _ => 0, ?_, ?_⟩
      · simp
      · intro T hTU hTne hTneU hTsum
        exact False.elim ((hatom T hTU hTne hTneU) hTsum)
    · rcases bound_le_four_cases U f hU hnz hle hsum hB hB2 with
        ⟨hn, hox⟩ | ⟨hn, ho, hx⟩ | ⟨hn, ho, hx⟩ | ⟨hn, ho, hx⟩
      · exact binary_b_n2 U f hnz hsum hn
      · exact binary_b_n3_o2_x0 U f hnz hle hsum hn ho hx
      · exact binary_b_n3_o3_x1 U f hnz hle hsum hn ho hx
      · exact binary_b_n4_o4_x0 U f hnz hle hsum hn ho hx

end BinaryIff

section GroupLemmas

def eA : G := fun i => if i = 0 then 1 else 0
def eB : G := fun i => if i = 0 then 0 else 1
def eC : G := fun _ => 1
def phiA : G → ZMod 2 := fun g => g 0
def phiB : G → ZMod 2 := fun g => g 1
def phiC : G → ZMod 2 := fun g => g 0 + g 1

lemma G_nonzero_eq_three (a : G) (ha : a ≠ 0) :
    a = eA ∨ a = eB ∨ a = eC := by
  decide +revert

lemma G_add_ne_zero_iff (a b : G) : a + b = 0 ↔ a = b := by
  decide +revert

lemma G_four_cover (a b : G) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    a + b ≠ 0 ∧ a + b ≠ a ∧ a + b ≠ b ∧
      ∀ c : G, c = 0 ∨ c = a ∨ c = b ∨ c = a + b := by
  rcases G_nonzero_eq_three a ha with rfl | rfl | rfl <;>
    rcases G_nonzero_eq_three b hb with rfl | rfl | rfl <;>
    simp_all <;> decide

lemma phiA_zero : phiA 0 = 0 := by decide
lemma phiB_zero : phiB 0 = 0 := by decide
lemma phiC_zero : phiC 0 = 0 := by decide
lemma phiA_add : ∀ g h : G, phiA (g + h) = phiA g + phiA h := by
  decide +revert
lemma phiB_add : ∀ g h : G, phiB (g + h) = phiB g + phiB h := by
  decide +revert
lemma phiC_add : ∀ g h : G, phiC (g + h) = phiC g + phiC h := by
  decide +revert
lemma phiA_kernel : ∀ g : G, phiA g = 0 ↔ g = 0 ∨ g = eB := by
  decide +revert
lemma phiB_kernel : ∀ g : G, phiB g = 0 ↔ g = 0 ∨ g = eA := by
  decide +revert
lemma phiC_kernel : ∀ g : G, phiC g = 0 ↔ g = 0 ∨ g = eC := by
  decide +revert

lemma G_exists_phi (a : G) (ha : a ≠ 0) :
    ∃ φ : G → ZMod 2,
      φ 0 = 0 ∧
      (∀ g : G, φ g = 0 ↔ g = 0 ∨ g = a) ∧
      (∀ g h : G, φ (g + h) = φ g + φ h) := by
  rcases G_nonzero_eq_three a ha with rfl | rfl | rfl
  · exact ⟨phiB, phiB_zero, phiB_kernel, phiB_add⟩
  · exact ⟨phiA, phiA_zero, phiA_kernel, phiA_add⟩
  · exact ⟨phiC, phiC_zero, phiC_kernel, phiC_add⟩

lemma G_exists_phi_w :
    ∃ (a : G) (φ : G → ZMod 2) (w : G),
      a ≠ 0 ∧ φ 0 = 0 ∧
      (∀ g : G, φ g = 0 ↔ g = 0 ∨ g = a) ∧
      (∀ g h : G, φ (g + h) = φ g + φ h) ∧
      φ w = 1 := by
  refine ⟨eA, phiB, eB, ?_, phiB_zero, phiB_kernel, phiB_add, ?_⟩
  · decide
  · decide

lemma ZMod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  decide +revert

lemma ZMod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  rcases ZMod2_eq_zero_or_one x with h | h
  · exact False.elim (hx h)
  · exact h

lemma G_sum_indicator_even {κ : Type} [DecidableEq κ]
    (S : Finset κ) (b : κ → ZMod 2) (w : G)
    (hb : ∀ i, b i = 0 ∨ b i = 1)
    (hsum : ∑ i ∈ S, b i = 0) :
    (∑ i ∈ S, if b i = 1 then w else 0) = 0 := by
  classical
  let C := S.filter (fun i => b i = 1)
  have hfilter_sum : (∑ i ∈ S, (if b i = 1 then w else 0)) =
      ∑ i ∈ S, (if i ∈ C then w else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : b i = 1
    · simp [C, h, hi]
    · simp [C, h, hi]
  have hCsum : (∑ i ∈ S, b i) = (C.card : ZMod 2) := by
    have hcongr : (∑ i ∈ S, b i) =
        ∑ i ∈ S, (if b i = 1 then (1 : ZMod 2) else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rcases hb i with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hcongr]
    simpa [C] using (Finset.sum_boole (R := ZMod 2)
      (p := fun i => b i = 1) S)
  have hCeven : Even C.card := by
    have hz : (C.card : ZMod 2) = 0 := by rw [← hCsum, hsum]
    exact ZMod.natCast_eq_zero_iff_even.mp hz
  rw [hfilter_sum]
  have hsumC : (∑ i ∈ S, (if i ∈ C then w else 0)) = ∑ i ∈ C, w := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp [C]
  rw [hsumC]
  rw [Finset.sum_const]
  rcases hCeven with ⟨k, hk⟩
  have h2w : (2 : ℕ) • w = 0 := by
    rw [two_nsmul]
    exact G_add_self w
  have hk2 : C.card = 2 * k := by omega
  rw [hk2, mul_nsmul, h2w, nsmul_zero]

lemma zero_sum_free_card_le_two {κ : Type} [DecidableEq κ]
    (Z : Finset κ) (q : κ → G)
    (hfree : ∀ A ⊆ Z, A.Nonempty → (∑ i ∈ A, q i) ≠ 0) :
    Z.card ≤ 2 := by
  classical
  by_contra h
  have h3 : 3 ≤ Z.card := by omega
  obtain ⟨A, hAZ, hAcard⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨a, b, c, hab, hac, hbc, hAeq⟩ := Finset.card_eq_three.mp hAcard
  have haZ : a ∈ Z := hAZ (by rw [hAeq]; simp)
  have hbZ : b ∈ Z := hAZ (by rw [hAeq]; simp)
  have hcZ : c ∈ Z := hAZ (by rw [hAeq]; simp)
  rcases G_card_three_zero (q a) (q b) (q c) with
    h0 | h0 | h0 | h0 | h0 | h0 | h0
  · refine hfree {a} ?_ (by simp) ?_
    · intro x hx; rw [Finset.mem_singleton.mp hx]; exact haZ
    · simpa using h0
  · refine hfree {b} ?_ (by simp) ?_
    · intro x hx; rw [Finset.mem_singleton.mp hx]; exact hbZ
    · simpa using h0
  · refine hfree {c} ?_ (by simp) ?_
    · intro x hx; rw [Finset.mem_singleton.mp hx]; exact hcZ
    · simpa using h0
  · refine hfree ({a, b} : Finset κ) ?_ (by simp) ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact haZ
      · exact hbZ
    · have hsum : (∑ i ∈ ({a, b} : Finset κ), q i) = q a + q b := by
        rw [Finset.sum_insert]
        · simp
        · simp [hab]
      rw [hsum]; exact h0
  · refine hfree ({a, c} : Finset κ) ?_ (by simp) ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact haZ
      · exact hcZ
    · have hsum : (∑ i ∈ ({a, c} : Finset κ), q i) = q a + q c := by
        rw [Finset.sum_insert]
        · simp
        · simp [hac]
      rw [hsum]; exact h0
  · refine hfree ({b, c} : Finset κ) ?_ (by simp) ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hbZ
      · exact hcZ
    · have hsum : (∑ i ∈ ({b, c} : Finset κ), q i) = q b + q c := by
        rw [Finset.sum_insert]
        · simp
        · simp [hbc]
      rw [hsum]; exact h0
  · refine hfree ({a, b, c} : Finset κ) ?_ (by simp) ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact haZ
      · exact hbZ
      · exact hcZ
    · have hsum : (∑ i ∈ ({a, b, c} : Finset κ), q i) = q a + q b + q c := by
        rw [Finset.sum_insert]
        · rw [Finset.sum_insert]
          · simp [add_assoc]
          · simp [hbc]
        · simp [hab, hac]
      rw [hsum]
      exact h0

end GroupLemmas

section SplitHelpers
variable {ι : Type} [DecidableEq ι]

lemma sum_s_eq_sum_u_add_sdiff {M : Type} [AddCommMonoid M]
    (s u : Finset ι) (hsub : u ⊆ s) (g : ι → M) :
    (∑ i ∈ s, g i) = (∑ i ∈ u, g i) + (∑ i ∈ s \ u, g i) := by
  classical
  have hs : s = u ∪ (s \ u) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hi
      by_cases hiu : i ∈ u
      · exact Or.inl hiu
      · exact Or.inr ⟨hi, hiu⟩
    · rintro (h | ⟨h, _⟩)
      · exact hsub h
      · exact h
  have hdisj : Disjoint u (s \ u) := by
    rw [Finset.disjoint_left]
    intro i hiu his
    exact (Finset.mem_sdiff.mp his).2 hiu
  have hsum_eq : (∑ i ∈ s, g i) = ∑ i ∈ (u ∪ (s \ u)), g i := by
    exact congrArg (fun X : Finset ι => ∑ i ∈ X, g i) hs
  rw [hsum_eq, Finset.sum_union hdisj]

lemma sum_zero_of_subset_sdiff (s u : Finset ι) (f : ι → ℤ)
    (hout : ∀ i ∈ s, i ∉ u → f i = 0)
    {A : Finset ι} (hA : A ⊆ s \ u) :
    (∑ i ∈ A, f i) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have hiZ := Finset.mem_sdiff.mp (hA hi)
  exact hout i hiZ.1 hiZ.2

lemma inter_disjoint_sdiff_s (s u T : Finset ι) :
    Disjoint (T ∩ u) (T ∩ (s \ u)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have hxu : x ∈ u := (Finset.mem_inter.mp hx1).2
  have hxZ : x ∈ s \ u := (Finset.mem_inter.mp hx2).2
  exact (Finset.mem_sdiff.mp hxZ).2 hxu

lemma inter_union_sdiff_of_subset (s u T : Finset ι) (hT : T ⊆ s) :
    (T ∩ u) ∪ (T ∩ (s \ u)) = T := by
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro (⟨hxT, _⟩ | ⟨hxT, _, _⟩) <;> exact hxT
  · intro hxT
    by_cases hxu : x ∈ u
    · exact Or.inl ⟨hxT, hxu⟩
    · exact Or.inr ⟨hxT, hT hxT, hxu⟩

lemma eA_ne_zero : eA ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  apply h1
  simpa [eA] using h0

lemma eB_ne_zero : eB ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  apply h10
  simpa [eB] using h1

lemma eA_ne_eB : eA ≠ eB := by
  intro h
  have h0 := congrFun h 0
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  apply h10
  simpa [eA, eB] using h0

end SplitHelpers

section GoodReductions
variable {ι : Type} [DecidableEq ι]

def GoodQ (s u : Finset ι) (f : ι → ℤ) (q : ι → G) : Prop :=
  (∑ i ∈ s, (f i, q i)) = 0 ∧
    ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (f i, q i)) = 0 → t = s

lemma good_k2_iff_atom (s u : Finset ι) (f : ι → ℤ)
    (hsub : u ⊆ s)
    (hout : ∀ i ∈ s, i ∉ u → f i = 0)
    (hsum : ∑ i ∈ u, f i = 0)
    (hu : u.Nonempty)
    (hk : (s \ u).card = 2) :
    (∃ q : ι → G, GoodQ s u f q) ↔
      (∀ A ⊆ u, A.Nonempty → A ≠ u → (∑ i ∈ A, f i ≠ 0)) := by
  classical
  let Z := s \ u
  have hZcard : Z.card = 2 := hk
  constructor
  · rintro ⟨q, hqpair, hqgood⟩
    obtain ⟨z1, z2, hz12, hZeq⟩ := Finset.card_eq_two.mp hZcard
    have hz1Z : z1 ∈ Z := by rw [hZeq]; simp
    have hz2Z : z2 ∈ Z := by rw [hZeq]; simp
    have hz1s : z1 ∈ s := (Finset.mem_sdiff.mp hz1Z).1
    have hz2s : z2 ∈ s := (Finset.mem_sdiff.mp hz2Z).1
    have hz1notu : z1 ∉ u := (Finset.mem_sdiff.mp hz1Z).2
    have hz2notu : z2 ∉ u := (Finset.mem_sdiff.mp hz2Z).2
    have hZfree : ∀ A ⊆ Z, A.Nonempty → (∑ i ∈ A, q i) ≠ 0 := by
      intro A hAZ hAne hAq
      have hAf : (∑ i ∈ A, f i) = 0 := sum_zero_of_subset_sdiff s u f hout hAZ
      have hpair : (∑ i ∈ A, (f i, q i)) = 0 :=
        (pair_sum_eq_zero_iff A f q).mpr ⟨hAf, hAq⟩
      have hpropers : A ≠ s := by
        intro hAs
        rcases hu with ⟨x, hxu⟩
        have hxA : x ∈ A := by rw [hAs]; exact hsub hxu
        have hxZ : x ∈ Z := hAZ hxA
        exact (Finset.mem_sdiff.mp hxZ).2 hxu
      have hAeq := hqgood A (hAZ.trans (Finset.sdiff_subset)) hAne hpair
      exact hpropers hAeq
    have hq1ne : q z1 ≠ 0 := by
      have hf := hZfree {z1} (by rw [hZeq]; simp) (by simp)
      simpa using hf
    have hq2ne : q z2 ≠ 0 := by
      have hf := hZfree {z2} (by rw [hZeq]; simp) (by simp)
      simpa using hf
    have hq12ne : q z1 ≠ q z2 := by
      intro heq
      have hf := hZfree {z1, z2}
        (by intro x hx; simpa [hZeq] using hx) (by simp)
      apply hf
      have hsum : (∑ i ∈ ({z1, z2} : Finset ι), q i) = 0 := by
        rw [Finset.sum_insert (by simp [hz12])]
        simp only [Finset.sum_singleton]
        rw [← heq]
        exact G_add_self (q z1)
      exact hsum
    intro A hAu hAne hAneu hAsum
    have hexr : ∃ r, r ∈ u ∧ r ∉ A := by
      by_contra hno
      have hsubA : u ⊆ A := by
        intro r hr
        by_contra hrA
        exact hno ⟨r, hr, hrA⟩
      exact hAneu (Finset.Subset.antisymm hAu hsubA)
    obtain ⟨r, hrU, hrNotA⟩ := hexr
    let c := ∑ i ∈ A, q i
    have hcover := (G_four_cover (q z1) (q z2) hq1ne hq2ne hq12ne).2.2.2
    have hBexists : ∃ B : Finset ι, B ⊆ Z ∧ (∑ i ∈ B, q i) = c := by
      rcases hcover c with hc0 | hca | hcb | hcab
      · refine ⟨∅, by simp, ?_⟩
        simp [c, hc0]
      · refine ⟨{z1}, ?_, ?_⟩
        · intro x hx; rw [Finset.mem_singleton.mp hx]; exact hz1Z
        · simp [c, hca]
      · refine ⟨{z2}, ?_, ?_⟩
        · intro x hx; rw [Finset.mem_singleton.mp hx]; exact hz2Z
        · simp [c, hcb]
      · refine ⟨{z1, z2}, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · have hsum : (∑ i ∈ ({z1, z2} : Finset ι), q i) = q z1 + q z2 := by
            rw [Finset.sum_insert]
            · simp
            · simp [hz12]
          rw [hsum]
          exact hcab.symm
    obtain ⟨B, hBZ, hBsum⟩ := hBexists
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      have hxu := hAu hxA
      have hxZ := hBZ hxB
      exact (Finset.mem_sdiff.mp hxZ).2 hxu
    have hTsub : A ∪ B ⊆ s :=
      Finset.union_subset (hAu.trans hsub) (hBZ.trans (Finset.sdiff_subset))
    have hTne : (A ∪ B).Nonempty := by
      rcases hAne with ⟨x, hx⟩
      exact ⟨x, Finset.mem_union_left B hx⟩
    have hfB : (∑ i ∈ B, f i) = 0 :=
      sum_zero_of_subset_sdiff s u f hout hBZ
    have hfT : (∑ i ∈ A ∪ B, f i) = 0 := by
      rw [Finset.sum_union (f := f) hAB, hAsum, hfB]
      ring
    have hqT : (∑ i ∈ A ∪ B, q i) = 0 := by
      rw [Finset.sum_union (f := q) hAB]
      have hAq : (∑ i ∈ A, q i) = c := rfl
      rw [hAq, hBsum]
      exact G_add_self c
    have hpairT : (∑ i ∈ A ∪ B, (f i, q i)) = 0 :=
      (pair_sum_eq_zero_iff (A ∪ B) f q).mpr ⟨hfT, hqT⟩
    have hTpropers : A ∪ B ≠ s := by
      intro hTs
      have hrT : r ∈ A ∪ B := by rw [hTs]; exact hsub hrU
      rw [Finset.mem_union] at hrT
      rcases hrT with hrA | hrB
      · exact hrNotA hrA
      · have hrZ := hBZ hrB
        exact (Finset.mem_sdiff.mp hrZ).2 hrU
    have hTeq := hqgood (A ∪ B) hTsub hTne hpairT
    exact hTpropers hTeq
  · intro hAtom
    obtain ⟨z1, z2, hz12, hZeq⟩ := Finset.card_eq_two.mp hZcard
    have hz1Z : z1 ∈ Z := by rw [hZeq]; simp
    have hz2Z : z2 ∈ Z := by rw [hZeq]; simp
    have hz1notu : z1 ∉ u := (Finset.mem_sdiff.mp hz1Z).2
    have hz2notu : z2 ∉ u := (Finset.mem_sdiff.mp hz2Z).2
    obtain ⟨i0, hi0u⟩ := hu
    let a : G := eA
    let b : G := eB
    let c0 : G := a + b
    let q : ι → G := fun i =>
      if i = z1 then a else if i = z2 then b else (if i = i0 then c0 else 0)
    have hqz1 : q z1 = a := by simp [q]
    have hqz2 : q z2 = b := by
      simp [q, hz12.symm]
    have hqi0 : q i0 = c0 := by
      have hi0z1 : i0 ≠ z1 := fun h => hz1notu (h ▸ hi0u)
      have hi0z2 : i0 ≠ z2 := fun h => hz2notu (h ▸ hi0u)
      simp [q, hi0z1, hi0z2]
    have hqu : (∑ i ∈ u, q i) = c0 := by
      have hcongr : ∀ i ∈ u, q i = (if i = i0 then c0 else 0) := by
        intro i hi
        have hiz1 : i ≠ z1 := fun h => hz1notu (h ▸ hi)
        have hiz2 : i ≠ z2 := fun h => hz2notu (h ▸ hi)
        simp [q, hiz1, hiz2]
      calc
        (∑ i ∈ u, q i) = ∑ i ∈ u, (if i = i0 then c0 else 0) :=
          Finset.sum_congr rfl hcongr
        _ = c0 := by simp [hi0u]
    have hqZ : (∑ i ∈ Z, q i) = c0 := by
      rw [hZeq]
      have hsum : (∑ i ∈ ({z1, z2} : Finset ι), q i) = q z1 + q z2 := by
        rw [Finset.sum_insert]
        · simp
        · simp [hz12]
      rw [hsum, hqz1, hqz2]
    have hfs : (∑ i ∈ s, f i) = 0 := by
      rw [sum_s_eq_sum_u_add_sdiff s u hsub f, hsum]
      have hZf : (∑ i ∈ Z, f i) = 0 :=
        sum_zero_of_subset_sdiff s u f hout (subset_refl Z)
      rw [hZf]
      ring
    have hqs : (∑ i ∈ s, q i) = 0 := by
      rw [sum_s_eq_sum_u_add_sdiff s u hsub q, hqu, hqZ]
      exact G_add_self c0
    have hpairS : (∑ i ∈ s, (f i, q i)) = 0 :=
      (pair_sum_eq_zero_iff s f q).mpr ⟨hfs, hqs⟩
    have hZfree : ∀ C ⊆ Z, C.Nonempty → (∑ i ∈ C, q i) ≠ 0 := by
      intro C hCZ hCne hCsum
      have hz1nz : a ≠ 0 := eA_ne_zero
      have hz2nz : b ≠ 0 := eB_ne_zero
      have hab : a ≠ b := eA_ne_eB
      by_cases h1 : z1 ∈ C
      · by_cases h2 : z2 ∈ C
        · have hCeq : C = Z := by
            apply Finset.Subset.antisymm hCZ
            intro x hx
            rw [hZeq] at hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact h1
            · exact h2
          have hsumC : (∑ i ∈ C, q i) = a + b := by
            rw [hCeq, hZeq]
            have hsum : (∑ i ∈ ({z1, z2} : Finset ι), q i) = q z1 + q z2 := by
              rw [Finset.sum_insert]
              · simp
              · simp [hz12]
            rw [hsum, hqz1, hqz2]
          rw [hsumC] at hCsum
          have hne0 : a + b ≠ 0 := (G_four_cover a b hz1nz hz2nz hab).1
          exact hne0 hCsum
        · have hCeq : C = {z1} := by
            apply Finset.Subset.antisymm
            · intro x hx
              have hxZ := hCZ hx
              rw [Finset.mem_singleton]
              rw [hZeq] at hxZ
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxZ
              rcases hxZ with h | h
              · exact h
              · exfalso; apply h2; rw [← h]; exact hx
            · intro x hx; rw [Finset.mem_singleton.mp hx]; exact h1
          have hsumC : (∑ i ∈ C, q i) = a := by
            rw [hCeq]; simp [hqz1]
          rw [hsumC] at hCsum
          exact hz1nz hCsum
      · by_cases h2 : z2 ∈ C
        · have hCeq : C = {z2} := by
            apply Finset.Subset.antisymm
            · intro x hx
              have hxZ := hCZ hx
              rw [Finset.mem_singleton]
              rw [hZeq] at hxZ
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxZ
              rcases hxZ with h | h
              · exfalso; apply h1; rw [← h]; exact hx
              · exact h
            · intro x hx; rw [Finset.mem_singleton.mp hx]; exact h2
          have hsumC : (∑ i ∈ C, q i) = b := by
            rw [hCeq]; simp [hqz2]
          rw [hsumC] at hCsum
          exact hz2nz hCsum
        · have hCempty : C = ∅ := by
            apply Finset.subset_empty.mp
            intro x hx
            have hxZ := hCZ hx
            rw [hZeq] at hxZ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxZ
            rcases hxZ with h | h
            · exfalso; exact h1 (by rw [← h]; exact hx)
            · exfalso; exact h2 (by rw [← h]; exact hx)
          exact (Finset.not_nonempty_iff_eq_empty.mpr hCempty) hCne
    refine ⟨q, hpairS, ?_⟩
    intro T hTs hTne hTpair
    have hsumTf : (∑ i ∈ T, f i) = 0 := (pair_sum_eq_zero_iff T f q).mp hTpair |>.1
    have hsumTq : (∑ i ∈ T, q i) = 0 := (pair_sum_eq_zero_iff T f q).mp hTpair |>.2
    let A := T ∩ u
    let B := T ∩ Z
    have hAB : Disjoint A B := inter_disjoint_sdiff_s s u T
    have hTsplit : A ∪ B = T := inter_union_sdiff_of_subset s u T hTs
    have hfA : (∑ i ∈ A, f i) = 0 := by
      have hBf : (∑ i ∈ B, f i) = 0 :=
        sum_zero_of_subset_sdiff s u f hout (Finset.inter_subset_right)
      have h := Finset.sum_union (f := f) hAB
      rw [hTsplit, hsumTf] at h
      omega
    have hqAqB : (∑ i ∈ A, q i) + (∑ i ∈ B, q i) = 0 := by
      have h := Finset.sum_union (f := q) hAB
      rw [hTsplit, hsumTq] at h
      exact h.symm
    have hAu : A ⊆ u := Finset.inter_subset_right
    by_cases hAne : A.Nonempty
    · have hAeq : A = u := by
        by_contra hAneU
        exact (hAtom A hAu hAne hAneU) hfA
      have hTqA : (∑ i ∈ A, q i) = c0 := by rw [hAeq]; exact hqu
      have hBq : (∑ i ∈ B, q i) = c0 := by
        have hsum0 : c0 + (∑ i ∈ B, q i) = 0 := by
          rw [← hTqA]; exact hqAqB
        calc
          (∑ i ∈ B, q i) = 0 + (∑ i ∈ B, q i) := (zero_add _).symm
          _ = (c0 + c0) + (∑ i ∈ B, q i) := by rw [G_add_self c0]
          _ = c0 + (c0 + (∑ i ∈ B, q i)) := by rw [add_assoc]
          _ = c0 + 0 := by rw [hsum0]
          _ = c0 := add_zero c0
      have hBsubZ : B ⊆ Z := Finset.inter_subset_right
      have hB_eq : B = Z := by
        have hz1 : z1 ∈ B := by
          by_contra hz1notB
          by_cases hz2B : z2 ∈ B
          · have hBeq : B = {z2} := by
              apply Finset.Subset.antisymm
              · intro x hx
                rw [Finset.mem_singleton]
                have hxZ := hBsubZ hx
                rw [hZeq] at hxZ
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxZ
                rcases hxZ with h | h
                · exfalso; apply hz1notB; rw [← h]; exact hx
                · exact h
              · intro x hx
                rw [Finset.mem_singleton.mp hx]
                exact hz2B
            have hsumB : (∑ i ∈ B, q i) = b := by rw [hBeq]; simp [hqz2]
            rw [hsumB] at hBq
            have hne : a + b ≠ b := (G_four_cover a b eA_ne_zero eB_ne_zero eA_ne_eB).2.2.1
            have hBq' : b = a + b := by simpa [c0] using hBq
            exact hne hBq'.symm
          · have hBempty : B = ∅ := by
              apply Finset.subset_empty.mp
              intro x hx
              have hxZ := hBsubZ hx
              rw [hZeq] at hxZ
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxZ
              rcases hxZ with h | h
              · exfalso; exact hz1notB (by rw [← h]; exact hx)
              · exfalso; exact hz2B (by rw [← h]; exact hx)
            have hsumB : (∑ i ∈ B, q i) = 0 := by rw [hBempty]; simp
            rw [hsumB] at hBq
            have hne0 : c0 ≠ 0 := (G_four_cover a b eA_ne_zero eB_ne_zero eA_ne_eB).1
            exact hne0 hBq.symm
        have hz2 : z2 ∈ B := by
          by_contra hz2notB
          by_cases hz1B : z1 ∈ B
          · have hBeq : B = {z1} := by
              apply Finset.Subset.antisymm
              · intro x hx
                rw [Finset.mem_singleton]
                have hxZ := hBsubZ hx
                rw [hZeq] at hxZ
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxZ
                rcases hxZ with h | h
                · exact h
                · exfalso; apply hz2notB; rw [← h]; exact hx
              · intro x hx
                rw [Finset.mem_singleton.mp hx]
                exact hz1B
            have hsumB : (∑ i ∈ B, q i) = a := by rw [hBeq]; simp [hqz1]
            rw [hsumB] at hBq
            have hne : a + b ≠ a := (G_four_cover a b eA_ne_zero eB_ne_zero eA_ne_eB).2.1
            have hBq' : a = a + b := by simpa [c0] using hBq
            exact hne hBq'.symm
          · have hBempty : B = ∅ := by
              apply Finset.subset_empty.mp
              intro x hx
              have hxZ := hBsubZ hx
              rw [hZeq] at hxZ
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxZ
              rcases hxZ with h | h
              · exfalso; exact hz1B (by rw [← h]; exact hx)
              · exfalso; exact hz2notB (by rw [← h]; exact hx)
            have hsumB : (∑ i ∈ B, q i) = 0 := by rw [hBempty]; simp
            rw [hsumB] at hBq
            have hne0 : c0 ≠ 0 := (G_four_cover a b eA_ne_zero eB_ne_zero eA_ne_eB).1
            exact hne0 hBq.symm
        apply Finset.Subset.antisymm hBsubZ
        intro x hx
        rw [hZeq] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hz1
        · exact hz2
      have huZ : u ∪ Z = s := by
        ext x
        simp only [Z, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (h | ⟨h, _⟩)
          · exact hsub h
          · exact h
        · intro hx
          by_cases hxu : x ∈ u
          · exact Or.inl hxu
          · exact Or.inr ⟨hx, hxu⟩
      rw [← hTsplit, hAeq, hB_eq, huZ]
    · have hAempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
      have hTeqB : T = B := by
        rw [← hTsplit, hAempty]
        simp
      have hTsubZ : T ⊆ Z := by
        intro x hx
        rw [hTeqB] at hx
        exact Finset.inter_subset_right hx
      exact False.elim (hZfree T hTsubZ hTne hsumTq)

end GoodReductions

section GoodK1
variable {ι : Type} [DecidableEq ι]

lemma phi_sum_q (φ : G → ZMod 2) (hφ0 : φ 0 = 0)
    (hφadd : ∀ g h : G, φ (g + h) = φ g + φ h)
    (A : Finset ι) (q : ι → G) :
    (∑ i ∈ A, φ (q i)) = φ (∑ i ∈ A, q i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [hφ0]
  | insert a₀ A ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hφadd, ih]

lemma good_k1_iff_binary (s u : Finset ι) (f : ι → ℤ)
    (hsub : u ⊆ s)
    (hout : ∀ i ∈ s, i ∉ u → f i = 0)
    (hsum : ∑ i ∈ u, f i = 0)
    (hu : u.Nonempty)
    (hk : (s \ u).card = 1) :
    (∃ q : ι → G, GoodQ s u f q) ↔
      (∃ b : ι → ZMod 2,
        (∑ i ∈ u, b i) = 0 ∧
        ∀ A ⊆ u, A.Nonempty → A ≠ u →
          (∑ i ∈ A, f i = 0) → (∑ i ∈ A, b i) = 1) := by
  classical
  let Z := s \ u
  have hZcard : Z.card = 1 := hk
  obtain ⟨z, hZeq⟩ := Finset.card_eq_one.mp hZcard
  have hzZ : z ∈ Z := by rw [hZeq]; simp
  have hzs : z ∈ s := (Finset.mem_sdiff.mp hzZ).1
  have hznotu : z ∉ u := (Finset.mem_sdiff.mp hzZ).2
  have hzf : f z = 0 := hout z hzs hznotu
  have hZsum : ∀ (g : ι → G), (∑ i ∈ Z, g i) = g z := by
    intro g; rw [hZeq]; simp
  have hZsumf : (∑ i ∈ Z, f i) = 0 := by
    rw [hZeq]; simp [hzf]
  have huZ : u ∪ Z = s := by
    ext x
    simp only [Z, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact hsub h
      · exact h
    · intro hx
      by_cases hxu : x ∈ u
      · exact Or.inl hxu
      · exact Or.inr ⟨hx, hxu⟩
  have hfs : (∑ i ∈ s, f i) = 0 := by
    rw [sum_s_eq_sum_u_add_sdiff s u hsub f, hsum, hZsumf]
    ring
  constructor
  · rintro ⟨q, hqpair, hqgood⟩
    have hqz_ne : q z ≠ 0 := by
      intro hqz0
      have hpairZ : (∑ i ∈ ({z} : Finset ι), (f i, q i)) = 0 := by
        rw [Finset.sum_singleton]
        exact Prod.ext hzf hqz0
      have hsubs : ({z} : Finset ι) ⊆ s := by
        intro x hx; rw [Finset.mem_singleton.mp hx]; exact hzs
      have hproper : ({z} : Finset ι) ≠ s := by
        intro hzsEq
        rcases hu with ⟨x, hxu⟩
        have hxZ : x ∈ ({z} : Finset ι) := by rw [hzsEq]; exact hsub hxu
        have hxz : x = z := Finset.mem_singleton.mp hxZ
        exact hznotu (by rw [← hxz]; exact hxu)
      exact hproper (hqgood {z} hsubs (by simp) hpairZ)
    obtain ⟨φ, hφ0, hφker, hφadd⟩ := G_exists_phi (q z) hqz_ne
    let b : ι → ZMod 2 := fun i => φ (q i)
    have hqu : (∑ i ∈ u, q i) = q z := by
      have hsum_s_q : (∑ i ∈ s, q i) = 0 :=
        (pair_sum_eq_zero_iff s f q).mp hqpair |>.2
      have hsplit := sum_s_eq_sum_u_add_sdiff s u hsub q
      rw [hsplit, hZsum q] at hsum_s_q
      have h2 : q z + (∑ i ∈ u, q i) = 0 := by
        rw [add_comm]; exact hsum_s_q
      calc
        (∑ i ∈ u, q i) = 0 + (∑ i ∈ u, q i) := (zero_add _).symm
        _ = (q z + q z) + (∑ i ∈ u, q i) := by rw [G_add_self (q z)]
        _ = q z + (q z + (∑ i ∈ u, q i)) := by rw [add_assoc]
        _ = q z + 0 := by rw [h2]
        _ = q z := add_zero _
    have hb0 : (∑ i ∈ u, b i) = 0 := by
      dsimp [b]
      rw [phi_sum_q φ hφ0 hφadd u q, hqu]
      exact (hφker (q z)).mpr (Or.inr rfl)
    refine ⟨b, hb0, ?_⟩
    intro A hAu hAne hAneu hAf
    have hAs : A ⊆ s := hAu.trans hsub
    have hqA_ne0 : (∑ i ∈ A, q i) ≠ 0 := by
      intro hqA0
      have hpairA : (∑ i ∈ A, (f i, q i)) = 0 :=
        (pair_sum_eq_zero_iff A f q).mpr ⟨hAf, hqA0⟩
      have hpropers : A ≠ s := by
        intro hAsEq
        have hzA : z ∈ A := by rw [hAsEq]; exact hzs
        exact hznotu (hAu hzA)
      exact hpropers (hqgood A hAs hAne hpairA)
    have hqA_z_ne0 : (∑ i ∈ A, q i) + q z ≠ 0 := by
      intro hsum0
      have hzNotA : z ∉ A := fun h => hznotu (hAu h)
      let T := A ∪ {z}
      have hAB : Disjoint A ({z} : Finset ι) := by
        rw [Finset.disjoint_left]
        intro x hxA hxz
        have hxz' : x = z := Finset.mem_singleton.mp hxz
        exact hzNotA (by rw [← hxz']; exact hxA)
      have hTs : T ⊆ s := by
        intro x hx
        rw [Finset.mem_union] at hx
        rcases hx with hxA | hxz
        · exact hAs hxA
        · rw [Finset.mem_singleton.mp hxz]; exact hzs
      have hTne : T.Nonempty := by
        rcases hAne with ⟨x, hx⟩
        exact ⟨x, by simp [T, hx]⟩
      have hTpair : (∑ i ∈ T, (f i, q i)) = 0 := by
        apply (pair_sum_eq_zero_iff T f q).mpr
        constructor
        · dsimp [T]
          rw [Finset.sum_union (f := f) hAB, Finset.sum_singleton, hAf, hzf]
          ring
        · dsimp [T]
          rw [Finset.sum_union (f := q) hAB, Finset.sum_singleton, hsum0]
      have hTproper : T ≠ s := by
        intro hTsEq
        have hexr : ∃ r, r ∈ u ∧ r ∉ A := by
          by_contra hno
          have hsubA : u ⊆ A := by
            intro r hr
            by_contra hrA
            exact hno ⟨r, hr, hrA⟩
          exact hAneu (Finset.Subset.antisymm hAu hsubA)
        obtain ⟨r, hru, hrA⟩ := hexr
        have hrT : r ∈ T := by rw [hTsEq]; exact hsub hru
        rw [Finset.mem_union] at hrT
        rcases hrT with hrA' | hrz
        · exact hrA hrA'
        · have hrz' : r = z := Finset.mem_singleton.mp hrz
          exact hznotu (by rw [← hrz']; exact hru)
      exact hTproper (hqgood T hTs hTne hTpair)
    have hφqA_ne0 : φ (∑ i ∈ A, q i) ≠ 0 := by
      intro h0
      rcases (hφker (∑ i ∈ A, q i)).mp h0 with hx0 | hxz
      · exact hqA_ne0 hx0
      · exact hqA_z_ne0 (by rw [hxz]; exact G_add_self (q z))
    have hφqA_one : φ (∑ i ∈ A, q i) = 1 :=
      ZMod2_eq_one_of_ne_zero hφqA_ne0
    dsimp [b]
    rw [phi_sum_q φ hφ0 hφadd A q]
    exact hφqA_one
  · rintro ⟨b, hb0, hbprop⟩
    obtain ⟨a, φ, w, ha, hφ0, hφker, hφadd, hφw⟩ := G_exists_phi_w
    obtain ⟨i0, hi0u⟩ := hu
    let q : ι → G := fun i =>
      if i = z then a
      else (if b i = 1 then w else 0) + (if i = i0 then a else 0)
    have hφqa : φ a = 0 := (hφker a).mpr (Or.inr rfl)
    have hqz : q z = a := by simp [q]
    have hq_u_eq : ∀ i ∈ u, q i =
        (if b i = 1 then w else 0) + (if i = i0 then a else 0) := by
      intro i hi
      have hiz : i ≠ z := fun h => hznotu (h ▸ hi)
      simp [q, hiz]
    have hφq_u : ∀ i ∈ u, φ (q i) = b i := by
      intro i hi
      rw [hq_u_eq i hi, hφadd]
      have hbase : φ (if b i = 1 then w else 0) = b i := by
        rcases ZMod2_eq_zero_or_one (b i) with h0 | h1
        · simp [h0, hφ0]
        · simp [h1, hφw]
      have hh : φ (if i = i0 then a else 0) = 0 := by
        by_cases hii : i = i0
        · simp [hii, hφqa]
        · simp [hii, hφ0]
      rw [hbase, hh, add_zero]
    have hqu : (∑ i ∈ u, q i) = a := by
      have hsum_b_ind := G_sum_indicator_even u b w
        (fun i => ZMod2_eq_zero_or_one (b i)) hb0
      have hcongr : (∑ i ∈ u, q i) =
          (∑ i ∈ u, (if b i = 1 then w else 0)) +
          (∑ i ∈ u, (if i = i0 then a else 0)) := by
        calc
          (∑ i ∈ u, q i) = ∑ i ∈ u,
              ((if b i = 1 then w else 0) + (if i = i0 then a else 0)) :=
            Finset.sum_congr rfl hq_u_eq
          _ = _ := Finset.sum_add_distrib
      rw [hcongr, hsum_b_ind]
      simp [hi0u]
    have hqs : (∑ i ∈ s, q i) = 0 := by
      rw [sum_s_eq_sum_u_add_sdiff s u hsub q, hqu, hZsum q, hqz]
      exact G_add_self a
    have hpairS : (∑ i ∈ s, (f i, q i)) = 0 :=
      (pair_sum_eq_zero_iff s f q).mpr ⟨hfs, hqs⟩
    refine ⟨q, hpairS, ?_⟩
    intro T hTs hTne hTpair
    have hsumTf : (∑ i ∈ T, f i) = 0 :=
      (pair_sum_eq_zero_iff T f q).mp hTpair |>.1
    have hsumTq : (∑ i ∈ T, q i) = 0 :=
      (pair_sum_eq_zero_iff T f q).mp hTpair |>.2
    by_cases hzT : z ∈ T
    · let A := T ∩ u
      have hAu : A ⊆ u := Finset.inter_subset_right
      have hzNotA : z ∉ A := fun h => hznotu (Finset.mem_inter.mp h).2
      have hTsplit : A ∪ {z} = T := by
        apply Finset.Subset.antisymm
        · intro x hx
          rw [Finset.mem_union] at hx
          rcases hx with hxA | hxz
          · exact (Finset.mem_inter.mp hxA).1
          · rw [Finset.mem_singleton.mp hxz]; exact hzT
        · intro x hx
          rw [Finset.mem_union]
          by_cases hxu : x ∈ u
          · exact Or.inl (Finset.mem_inter.mpr ⟨hx, hxu⟩)
          · right
            have hxZ : x ∈ Z := Finset.mem_sdiff.mpr ⟨hTs hx, hxu⟩
            rw [hZeq] at hxZ
            exact hxZ
      have hdisj : Disjoint A ({z} : Finset ι) := by
        rw [Finset.disjoint_left]
        intro x hxA hxz
        have hxz' : x = z := Finset.mem_singleton.mp hxz
        exact hzNotA (by rw [← hxz']; exact hxA)
      have hsumAf : (∑ i ∈ A, f i) = 0 := by
        have h := Finset.sum_union (f := f) hdisj
        rw [hTsplit, hsumTf, Finset.sum_singleton, hzf] at h
        omega
      have hsumAq : (∑ i ∈ A, q i) + a = 0 := by
        have h := Finset.sum_union (f := q) hdisj
        rw [hTsplit, hsumTq, Finset.sum_singleton, hqz] at h
        exact h.symm
      have hAq_eq : (∑ i ∈ A, q i) = a := by
        calc
          (∑ i ∈ A, q i) = 0 + (∑ i ∈ A, q i) := (zero_add _).symm
          _ = (a + a) + (∑ i ∈ A, q i) := by rw [G_add_self a]
          _ = a + (a + (∑ i ∈ A, q i)) := by rw [add_assoc]
          _ = a + (a + (∑ i ∈ A, q i)) := rfl
          _ = a + ((∑ i ∈ A, q i) + a) := by rw [add_comm a (∑ i ∈ A, q i)]
          _ = a + 0 := by rw [hsumAq]
          _ = a := add_zero a
      have hsumAb_eq_phi : (∑ i ∈ A, b i) = φ (∑ i ∈ A, q i) := by
        calc
          (∑ i ∈ A, b i) = ∑ i ∈ A, φ (q i) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact (hφq_u i (hAu hi)).symm
          _ = φ (∑ i ∈ A, q i) := phi_sum_q φ hφ0 hφadd A q
      have hsumAb_zero : (∑ i ∈ A, b i) = 0 := by
        rw [hsumAb_eq_phi, hAq_eq, hφqa]
      by_cases hAempty : A = ∅
      · have hqsumA0 : (∑ i ∈ A, q i) = 0 := by rw [hAempty]; simp
        rw [hqsumA0] at hAq_eq
        exact False.elim (ha hAq_eq.symm)
      · by_cases hAuEq : A = u
        · rw [← hTsplit, hAuEq]
          have huZz : u ∪ ({z} : Finset ι) = s := by rw [← hZeq]; exact huZ
          exact huZz
        · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
          have hAb1 : (∑ i ∈ A, b i) = 1 := hbprop A hAu hAne hAuEq hsumAf
          rw [hAb1] at hsumAb_zero
          exact absurd hsumAb_zero (by decide : (1 : ZMod 2) ≠ 0)
    · have hTsubu : T ⊆ u := by
        intro x hx
        have hxs := hTs hx
        by_contra hxu
        have hxZ : x ∈ Z := Finset.mem_sdiff.mpr ⟨hxs, hxu⟩
        rw [hZeq] at hxZ
        have hxz : x = z := Finset.mem_singleton.mp hxZ
        exact hzT (by rw [← hxz]; exact hx)
      have hTneqU : T ≠ u := by
        intro hTeq
        have hsum0 : (∑ i ∈ T, q i) = 0 := hsumTq
        rw [hTeq, hqu] at hsum0
        exact ha hsum0
      have hbsum1 : (∑ i ∈ T, b i) = 1 := hbprop T hTsubu hTne hTneqU hsumTf
      have hbsum0 : (∑ i ∈ T, b i) = 0 := by
        have hbT_phi : (∑ i ∈ T, b i) = φ (∑ i ∈ T, q i) := by
          calc
            (∑ i ∈ T, b i) = ∑ i ∈ T, φ (q i) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact (hφq_u i (hTsubu hi)).symm
            _ = φ (∑ i ∈ T, q i) := phi_sum_q φ hφ0 hφadd T q
        rw [hbT_phi, hsumTq, hφ0]
      rw [hbsum1] at hbsum0
      exact absurd hbsum0 (by decide : (1 : ZMod 2) ≠ 0)

end GoodK1

theorem mixed_iff {ι : Type} [DecidableEq ι]
    (s u : Finset ι) (f : ι → ℤ)
    (hs : s.Nonempty) (hsub : u ⊆ s)
    (hout : ∀ i ∈ s, i ∉ u → f i = 0)
    (hnz : ∀ i ∈ u, f i ≠ 0)
    (hle : ∀ i ∈ u, f i ≤ 2)
    (hsum : ∑ i ∈ u, f i = 0)
    (hu : u.Nonempty) (hk : (s \ u).Nonempty) :
    let good := ∃ q : ι → G,
      (∑ i ∈ s, (f i, q i)) = 0 ∧
      ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (f i, q i)) = 0 → t = s
    let n := (u.filter fun i => f i < 0).card
    let x := ((u.filter fun i => f i = 1).card : ℤ)
    let o := ∑ i ∈ u.filter (fun i => f i < 0), (-f i) % 2
    good ↔ 2*(n:ℤ) - max 0 (o - x) + 2*((s \ u).card : ℤ) ≤ 6 := by
  classical
  change (∃ q : ι → G, GoodQ s u f q) ↔
    2 * ((nCard u f : ℕ) : ℤ) -
      max 0 (oCnt u f - ((xCard u f : ℕ) : ℤ)) +
      2 * ((s \ u).card : ℤ) ≤ 6
  rw [oCnt_eq_card u f]
  by_cases hk1 : (s \ u).card = 1
  · have hgoodiff := good_k1_iff_binary s u f hsub hout hsum hu hk1
    have hbin := binary_system_iff u f hu hnz hle hsum
    constructor
    · intro hgood
      obtain ⟨q, hq⟩ := hgood
      have hsys := hgoodiff.mp ⟨q, hq⟩
      have hB4 := hbin.mp hsys
      rw [hk1]
      omega
    · intro hineq
      have hB4 : 2 * (nCard u f : ℤ) -
          max 0 ((oCard u f : ℤ) - (xCard u f : ℤ)) ≤ 4 := by
        rw [hk1] at hineq
        omega
      exact hgoodiff.mpr (hbin.mpr hB4)
  · by_cases hk2 : (s \ u).card = 2
    · have hgoodiff := good_k2_iff_atom s u f hsub hout hsum hu hk2
      have hatomiff := atom_iff_bound_two u f hu hnz hle hsum
      constructor
      · intro hgood
        obtain ⟨q, hq⟩ := hgood
        have hatom := hgoodiff.mp ⟨q, hq⟩
        have hB2 := hatomiff.mp hatom
        rw [hk2]
        omega
      · intro hineq
        have hB2 : 2 * (nCard u f : ℤ) -
            max 0 ((oCard u f : ℤ) - (xCard u f : ℤ)) ≤ 2 := by
          rw [hk2] at hineq
          omega
        exact hgoodiff.mpr (hatomiff.mpr hB2)
    · have hZge1 : 1 ≤ (s \ u).card := Finset.card_pos.mpr hk
      have hZge3 : 3 ≤ (s \ u).card := by omega
      constructor
      · intro hgood
        obtain ⟨q, hqpair, hqgood⟩ := hgood
        let Z := s \ u
        have hZfree : ∀ A ⊆ Z, A.Nonempty → (∑ i ∈ A, q i) ≠ 0 := by
          intro A hAZ hAne hAq
          have hAf : (∑ i ∈ A, f i) = 0 :=
            sum_zero_of_subset_sdiff s u f hout hAZ
          have hpairA : (∑ i ∈ A, (f i, q i)) = 0 :=
            (pair_sum_eq_zero_iff A f q).mpr ⟨hAf, hAq⟩
          have hAs : A ⊆ s := hAZ.trans Finset.sdiff_subset
          have hAneS : A ≠ s := by
            intro hAsEq
            rcases hu with ⟨x, hxu⟩
            have hxS : x ∈ s := hsub hxu
            have hxA : x ∈ A := by rw [hAsEq]; exact hxS
            have hxZ : x ∈ Z := hAZ hxA
            exact (Finset.mem_sdiff.mp hxZ).2 hxu
          exact hAneS (hqgood A hAs hAne hpairA)
        have hle2 := zero_sum_free_card_le_two Z q hZfree
        dsimp [Z] at hle2
        omega
      · intro hineq
        have hnpos : (1 : ℤ) ≤ (nCard u f : ℤ) := by
          exact_mod_cast nCard_pos u f hu hnz hsum
        have ho_le_n : (oCard u f : ℤ) ≤ (nCard u f : ℤ) := by
          exact_mod_cast oCard_le_nCard u f
        have hxnonneg : (0 : ℤ) ≤ (xCard u f : ℤ) := by
          exact_mod_cast Nat.zero_le (xCard u f)
        have hmax_le_n : max 0 ((oCard u f : ℤ) - (xCard u f : ℤ)) ≤
            (nCard u f : ℤ) := by
          apply max_le
          · omega
          · omega
        have hk3 : (3 : ℤ) ≤ ((s \ u).card : ℤ) := by
          exact_mod_cast hZge3
        have htoo : 6 < 2 * (nCard u f : ℤ) -
            max 0 ((oCard u f : ℤ) - (xCard u f : ℤ)) +
            2 * ((s \ u).card : ℤ) := by omega
        omega

end KLNMixed


namespace KLNPart2

abbrev G := Fin 2 → ZMod 2


lemma pos_sum_eq {ι : Type} [DecidableEq ι] (A : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ A, f i ≠ 0) (hle : ∀ i ∈ A, f i ≤ 2) :
    (∑ i ∈ A.filter (fun i => 0 < f i), f i) =
      2 * ((A.filter (fun i => 0 < f i)).card : ℤ) - ((A.filter (fun i => f i = 1)).card : ℤ) := by
  classical
  let Pos := A.filter (fun i => 0 < f i)
  let Ones := Pos.filter (fun i => f i = 1)
  let Rest := Pos.filter (fun i => ¬ f i = 1)
  have hOnesA : A.filter (fun i => f i = 1) = Ones := by
    ext i
    simp only [Ones, Pos, Finset.mem_filter]
    constructor
    · intro hi
      have hiA : i ∈ A := hi.1
      have hone : f i = 1 := hi.2
      exact ⟨⟨hiA, by omega⟩, hone⟩
    · intro hi
      rcases hi with ⟨⟨hiA, hpos⟩, hone⟩
      exact ⟨hiA, hone⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not Pos (fun i => f i = 1) (fun i => f i)
  have hOnesSum : (∑ i ∈ Ones, f i) = ((Ones.card : ℕ) : ℤ) := by
    have hval : ∀ i ∈ Ones, f i = (1 : ℤ) := by
      intro i hi
      simp only [Ones, Pos, Finset.mem_filter] at hi
      rcases hi with ⟨⟨hiA, hpos⟩, hone⟩
      exact hone
    rw [Finset.sum_congr rfl hval]
    rw [Finset.sum_const, nsmul_eq_mul]
    simp
  have hRestSum : (∑ i ∈ Rest, f i) = 2 * ((Rest.card : ℕ) : ℤ) := by
    have hval : ∀ i ∈ Rest, f i = (2 : ℤ) := by
      intro i hi
      simp only [Rest, Pos, Finset.mem_filter] at hi
      rcases hi with ⟨⟨hiA, hpos⟩, hne1⟩
      have hle2 : f i ≤ 2 := hle i hiA
      omega
    rw [Finset.sum_congr rfl hval]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard := Finset.card_filter_add_card_filter_not (s := Pos) (p := fun i => f i = 1)
  have hcardZ : ((Ones.card : ℕ) : ℤ) + ((Rest.card : ℕ) : ℤ) = ((Pos.card : ℕ) : ℤ) := by
    exact_mod_cast hcard
  have hsum' : (∑ i ∈ Ones, f i) + (∑ i ∈ Rest, f i) = ∑ i ∈ Pos, f i := hsplit
  rw [hOnesSum, hRestSum] at hsum'
  change ∑ i ∈ Pos, f i = 2 * ((Pos.card:ℕ):ℤ) - ((A.filter (fun i => f i = 1)).card : ℤ)
  rw [hOnesA]
  change ∑ i ∈ Pos, f i = 2 * ((Pos.card:ℕ):ℤ) - ((Ones.card:ℕ):ℤ)
  linarith

lemma neg_mag_sum_eq_pos_sum {ι : Type} [DecidableEq ι] (A : Finset ι) (f : ι → ℤ)
    (hnz : ∀ i ∈ A, f i ≠ 0) (hsum : (∑ i ∈ A, f i) = 0) :
    (∑ i ∈ A.filter (fun i => f i < 0), (-f i)) =
      (∑ i ∈ A.filter (fun i => 0 < f i), f i) := by
  classical
  let Pos := A.filter (fun i => 0 < f i)
  let Neg := A.filter (fun i => f i < 0)
  have hsplit := Finset.sum_filter_add_sum_filter_not A (fun i => 0 < f i) (fun i => f i)
  have hNegEq : A.filter (fun i => ¬ 0 < f i) = Neg := by
    ext i
    constructor
    · intro hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_filter]
      rcases hi with ⟨hiA, hnot⟩
      have hne := hnz i hiA
      exact ⟨hiA, by omega⟩
    · intro hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_filter]
      rcases hi with ⟨hiA, hlt⟩
      exact ⟨hiA, by omega⟩
  have hsumN : (∑ i ∈ Neg, f i) + (∑ i ∈ Pos, f i) = 0 := by
    have h := hsplit
    rw [hNegEq, hsum] at h
    linarith
  have hneg : (∑ i ∈ Neg, (-f i)) = - (∑ i ∈ Neg, f i) := by
    rw [Finset.sum_neg_distrib]
  rw [hneg]
  linarith


lemma sum_ge_card {ι : Type} [DecidableEq ι] (S : Finset ι) (h : ι → ℤ)
    (hge : ∀ i ∈ S, 1 ≤ h i) : ((S.card : ℕ) : ℤ) ≤ ∑ i ∈ S, h i := by
  have h1 : ∑ i ∈ S, (1 : ℤ) ≤ ∑ i ∈ S, h i := Finset.sum_le_sum hge
  simpa [Finset.sum_const, nsmul_eq_mul] using h1

lemma sum_le_card_mul {ι : Type} [DecidableEq ι] (S : Finset ι) (h : ι → ℤ) (r : ℤ)
    (hle : ∀ i ∈ S, h i ≤ r) : (∑ i ∈ S, h i) ≤ ((S.card : ℕ) : ℤ) * r := by
  have h1 : ∑ i ∈ S, h i ≤ ∑ i ∈ S, r := Finset.sum_le_sum hle
  have hc : ∑ i ∈ S, r = ((S.card : ℕ) : ℤ) * r := by
    rw [Finset.sum_const, nsmul_eq_mul]
  linarith

lemma sum_mod_le_card {ι : Type} [DecidableEq ι] (S : Finset ι) (a : ι → ℤ)
    (h01 : ∀ i ∈ S, a i = 0 ∨ a i = 1) : (∑ i ∈ S, a i) ≤ ((S.card : ℕ) : ℤ) := by
  have h1 : ∑ i ∈ S, a i ≤ ∑ i ∈ S, (1 : ℤ) := by
    apply Finset.sum_le_sum
    intro i hi
    rcases h01 i hi with h|h <;> omega
  simpa [Finset.sum_const, nsmul_eq_mul] using h1

lemma parity_bound_even (r a : ℤ) (hr : r % 2 = 0) (ha1 : 1 ≤ a) (har : a ≤ r) :
    a ≤ r - a % 2 := by
  have := Int.emod_two_eq_zero_or_one a
  rcases this with h|h <;> omega

lemma parity_bound_odd (r a : ℤ) (hr : r % 2 = 1) (ha1 : 1 ≤ a) (har : a ≤ r) :
    a ≤ r - 1 + a % 2 := by
  have := Int.emod_two_eq_zero_or_one a
  rcases this with h|h <;> omega

lemma sum_parity_bound_even {ι : Type} [DecidableEq ι] (S : Finset ι) (a : ι → ℤ) (r : ℤ)
    (hr : r % 2 = 0) (ha1 : ∀ i ∈ S, 1 ≤ a i) (har : ∀ i ∈ S, a i ≤ r) :
    (∑ i ∈ S, a i) ≤ ((S.card : ℕ) : ℤ) * r - ∑ i ∈ S, a i % 2 := by
  have hle : ∑ i ∈ S, a i ≤ ∑ i ∈ S, (r - a i % 2) := by
    apply Finset.sum_le_sum
    intro i hi
    exact parity_bound_even r (a i) hr (ha1 i hi) (har i hi)
  have hsplit : ∑ i ∈ S, (r - a i % 2) = ((S.card : ℕ) : ℤ) * r - ∑ i ∈ S, a i % 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

lemma sum_parity_bound_odd {ι : Type} [DecidableEq ι] (S : Finset ι) (a : ι → ℤ) (r : ℤ)
    (hr : r % 2 = 1) (ha1 : ∀ i ∈ S, 1 ≤ a i) (har : ∀ i ∈ S, a i ≤ r) :
    (∑ i ∈ S, a i) ≤ ((S.card : ℕ) : ℤ) * r - ((S.card : ℕ) : ℤ) + ∑ i ∈ S, a i % 2 := by
  have hle : ∑ i ∈ S, a i ≤ ∑ i ∈ S, (r - 1 + a i % 2) := by
    apply Finset.sum_le_sum
    intro i hi
    exact parity_bound_odd r (a i) hr (ha1 i hi) (har i hi)
  have hsplit : ∑ i ∈ S, (r - 1 + a i % 2) =
      ((S.card : ℕ) : ℤ) * r - ((S.card : ℕ) : ℤ) + ∑ i ∈ S, a i % 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const]
    simp
  linarith


def Wfun (r : ℤ) : ℤ := 5*r - 4 + 3*(r % 2)

lemma r_mod_two (r : ℤ) : r % 2 = 0 ∨ r % 2 = 1 := Int.emod_two_eq_zero_or_one r

lemma W_even (r : ℤ) (hr : 3 ≤ r) : Wfun r = 2 * (Wfun r / 2) := by
  unfold Wfun
  rcases r_mod_two r with h|h <;> rw [h] <;> omega

lemma W_ge_four_r (r : ℤ) (hr : 3 ≤ r) : 4*r ≤ Wfun r := by
  unfold Wfun
  rcases r_mod_two r with h|h <;> rw [h] <;> omega

lemma le_div_two_of_two_le (W a : ℤ) (hW : W = 2*(W/2)) (h : 2*a ≤ W) : a ≤ W/2 := by
  omega


lemma exists_subset_sum_window {κ : Type} [DecidableEq κ]
    (K : Finset κ) (w : κ → ℤ) (z : ℤ) (hz : 0 ≤ z)
    (hcap : ∀ k ∈ K, w k ≤ z + 1) :
    ∀ (x : ℤ), 0 ≤ x → x ≤ (∑ k ∈ K, w k) + z →
    ∃ L ⊆ K, (∑ k ∈ L, w k) ≤ x ∧ x ≤ (∑ k ∈ L, w k) + z := by
  classical
  induction K using Finset.induction_on with
  | empty =>
      intro x hx0 hx
      refine ⟨∅, subset_rfl, ?_, ?_⟩
      · simp; exact hx0
      · simp at hx ⊢; exact hx
  | @insert a K ha ih =>
      intro x hx0 hx
      have hcapK : ∀ k ∈ K, w k ≤ z + 1 := by
        intro k hk; exact hcap k (Finset.mem_insert_of_mem hk)
      have hcapA : w a ≤ z + 1 := hcap a (Finset.mem_insert_self a K)
      by_cases h : x ≤ (∑ k ∈ K, w k) + z
      · obtain ⟨L, hLK, hL1, hL2⟩ := ih hcapK x hx0 h
        exact ⟨L, hLK.trans (Finset.subset_insert _ _), hL1, hL2⟩
      · have hxgt : (∑ k ∈ K, w k) + z < x := by omega
        by_cases hxge : (∑ k ∈ insert a K, w k) ≤ x
        · refine ⟨insert a K, subset_rfl, hxge, ?_⟩
          simpa [Finset.sum_insert ha] using hx
        · exfalso
          have hxlt : x < (∑ k ∈ insert a K, w k) := by omega
          rw [Finset.sum_insert ha] at hxlt hxge
          have ha_pos : z + 1 ≤ w a := by omega
          have ha_le : w a ≤ z + 1 := hcapA
          have ha_eq : w a = z + 1 := by omega
          have : x < (∑ k ∈ K, w k) + z + 1 := by omega
          omega



lemma exists_atom_partition {ι : Type} [DecidableEq ι]
    (p : ι → ℤ × G) (s : Finset ι) (hs : (∑ i ∈ s, p i) = 0) :
    ∃ parts : Finset (Finset ι),
      s = parts.biUnion id ∧
      (∀ A ∈ parts, A.Nonempty ∧ A ⊆ s ∧ (∑ i ∈ A, p i) = 0 ∧
        ∀ B ⊆ A, B.Nonempty → B ≠ A → (∑ i ∈ B, p i) ≠ 0) ∧
      (↑parts : Set (Finset ι)).PairwiseDisjoint id := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hempty : s = ∅
    · subst hempty
      refine ⟨∅, ?_, ?_, ?_⟩
      · simp
      · intro A hA; simp at hA
      · intro x hx; simp at hx
    · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      let fam : Finset (Finset ι) := s.powerset.filter (fun A => A.Nonempty ∧ (∑ i ∈ A, p i) = 0)
      have hs_mem : s ∈ fam := by
        simp [fam, hsne, hs]
      have hfamne : fam.Nonempty := ⟨s, hs_mem⟩
      obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image fam (fun A => A.card) hfamne
      have hA_fam : A ∈ fam := hA_mem
      simp only [fam, Finset.mem_filter, Finset.mem_powerset] at hA_fam
      obtain ⟨hAsub, hAne, hAsum⟩ := hA_fam
      have hA_atom : ∀ B ⊆ A, B.Nonempty → B ≠ A → (∑ i ∈ B, p i) ≠ 0 := by
        intro B hBA hBne hBneA hBsum
        have hB_mem : B ∈ fam := by
          simp [fam, Finset.mem_powerset, Finset.mem_filter]
          exact ⟨hBA.trans hAsub, hBne, hBsum⟩
        have hle : A.card ≤ B.card := hA_min B hB_mem
        have hlt : B.card < A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBA, hBneA⟩)
        omega
      have hRsub : s \ A ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
        intro heq
        obtain ⟨a, ha⟩ := hAne
        have has : a ∈ s := hAsub ha
        have : a ∈ s \ A := by rw [heq]; exact has
        exact (Finset.mem_sdiff.mp this).2 ha
      have hRsum : (∑ i ∈ s \ A, p i) = 0 := by
        have h := Finset.sum_sdiff hAsub (f := p)
        -- ∑ R p + ∑ A p = ∑ s p
        rw [hAsum, hs] at h
        simpa using h
      obtain ⟨partsR, hpartsReq, hpartsRprops, hpartsRdisj⟩ := ih (s \ A) hRsub hRsum
      refine ⟨insert A partsR, ?_, ?_, ?_⟩
      · rw [Finset.biUnion_insert, id, ← hpartsReq]
        rw [Finset.union_comm]
        exact (Finset.sdiff_union_of_subset hAsub).symm
      · intro B hB
        rw [Finset.mem_insert] at hB
        rcases hB with rfl | hBR
        · exact ⟨hAne, hAsub, hAsum, hA_atom⟩
        · obtain ⟨hBne, hBsubR, hBsum, hBatom⟩ := hpartsRprops B hBR
          refine ⟨hBne, hBsubR.trans Finset.sdiff_subset, hBsum, ?_⟩
          intro C hCB hCne hCneB hCsum
          exact hBatom C hCB hCne hCneB hCsum
      · -- pairwise disjoint
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with rfl | hxR
        · rcases hy with rfl | hyR
          · exact absurd rfl hxy
          · change Disjoint x y
            rw [Finset.disjoint_left]
            intro z hzx hzy
            have hzR : z ∈ s \ x := (hpartsRprops y hyR).2.1 hzy
            exact (Finset.mem_sdiff.mp hzR).2 hzx
        · rcases hy with rfl | hyR
          · change Disjoint x y
            rw [Finset.disjoint_left]
            intro z hzx hzy
            have hzR : z ∈ s \ y := (hpartsRprops x hxR).2.1 hzx
            exact (Finset.mem_sdiff.mp hzR).2 hzy
          · have hdisj : (↑partsR : Set (Finset ι)).PairwiseDisjoint id := hpartsRdisj
            have hx' : x ∈ (↑partsR : Set (Finset ι)) := by simpa using hxR
            have hy' : y ∈ (↑partsR : Set (Finset ι)) := by simpa using hyR
            exact hdisj hx' hy' hxy


lemma scalar_bound
    (r U V T z a b x o P : ℤ)
    (hr : 3 ≤ r) (hz : 0 ≤ z) (hU : 0 ≤ U) (hV : 0 ≤ V) (hT : 0 ≤ T)
    (hM1 : U * (3*r) + V*3 + T * (3*r) ≤ z + 1)
    (hM2 : U * (Wfun r / 2) + V*5 + T * Wfun r ≤ z + 1)
    (hM3 : U * 3 + V*6 + T*6 ≤ z + 1)
    (hcond : b ≤ 3 ∨ a ≤ 3 ∨ (b = 4 ∧ x + 2 ≤ o) ∨ (b = 5 ∧ x = 0 ∧ o = 4))
    (hP0 : 0 ≤ P) (hx0 : 0 ≤ x)
    (h2a : P + x = 2*a)
    (haP : a ≤ P) (hbP : b ≤ P)
    (hP2a : P ≤ 2*a)
    (hPbr : P ≤ b*r)
    (hP_even : r % 2 = 0 → P ≤ b*r - o)
    (hP_odd : r % 2 = 1 → P ≤ b*r - b + o)
    (ho_le_b : o ≤ b)
    : a*U + b*V + T*P ≤ z + 1 := by
  rcases hcond with hb3 | ha3 | ⟨hb4,hxo⟩ | ⟨hb5,hx0,ho4⟩
  · -- b≤3
    have ha3r : a ≤ 3*r := by
      have : a ≤ P := haP
      have : P ≤ b*r := hPbr
      have : b*r ≤ 3*r := by nlinarith
      omega
    have hP3r : P ≤ 3*r := by nlinarith
    have hgain : a*U + b*V + T*P ≤ (3*r)*U + 3*V + T*(3*r) := by
      have h1 : a*U ≤ (3*r)*U := mul_le_mul_of_nonneg_right ha3r hU
      have h2 : b*V ≤ 3*V := mul_le_mul_of_nonneg_right hb3 hV
      have h3 : T*P ≤ T*(3*r) := mul_le_mul_of_nonneg_left hP3r hT
      nlinarith
    -- reorder M1 terms
    have hM1' : U*(3*r)+V*3+T*(3*r) = (3*r)*U + 3*V + T*(3*r) := by ring
    nlinarith
  · -- a≤3
    have hP6 : P ≤ 6 := by
      have : 2*a ≤ 2*3 := by nlinarith
      omega
    have hb6 : b ≤ 6 := by
      have : b ≤ P := hbP
      omega
    have hgain : a*U + b*V + T*P ≤ 3*U + 6*V + T*6 := by
      have h1 : a*U ≤ 3*U := mul_le_mul_of_nonneg_right ha3 hU
      have h2 : b*V ≤ 6*V := mul_le_mul_of_nonneg_right hb6 hV
      have h3 : T*P ≤ T*6 := mul_le_mul_of_nonneg_left hP6 hT
      nlinarith
    have hM3' : U*3 + V*6 + T*6 = 3*U + 6*V + T*6 := by ring
    nlinarith
  · -- b=4, x+2≤o
    subst b
    have ho4le : o ≤ 4 := ho_le_b
    have hx2 : x ≤ 2 := by omega
    have hP4r : P ≤ 4*r := by
      have := hPbr; nlinarith
    have hPx : P + x ≤ Wfun r := by
      rcases r_mod_two r with hrp | hrp
      · -- r even
        have hPe : P ≤ 4*r - o := by
          have := hP_even hrp; nlinarith
        have hW : Wfun r = 5*r - 4 := by unfold Wfun; rw [hrp]; ring
        have : 4*r - 2 ≤ 5*r - 4 := by omega
        nlinarith
      · -- r odd
        have hW : Wfun r = 5*r - 1 := by unfold Wfun; rw [hrp]; ring
        nlinarith
    have h2aW : 2*a ≤ Wfun r := by
      have := h2a; omega
    have haW : a ≤ Wfun r / 2 := by
      have hW := W_even r
      omega
    have hPW : P ≤ Wfun r := by omega
    have hgain : a*U + 4*V + T*P ≤ (Wfun r / 2)*U + 5*V + T*Wfun r := by
      have h1 : a*U ≤ (Wfun r / 2)*U := mul_le_mul_of_nonneg_right haW hU
      have h2 : 4*V ≤ 5*V := by nlinarith
      have h3 : T*P ≤ T*Wfun r := mul_le_mul_of_nonneg_left hPW hT
      nlinarith
    have hM2' : U*(Wfun r / 2)+V*5+T*Wfun r = (Wfun r/2)*U + 5*V + T*Wfun r := by ring
    nlinarith
  · -- b=5,x=0,o=4
    subst b
    subst x
    subst o
    have hPW : P ≤ Wfun r := by
      rcases r_mod_two r with hrp | hrp
      · have hPe : P ≤ 5*r - 4 := by
          have := hP_even; omega
        have hW : Wfun r = 5*r - 4 := by unfold Wfun; rw [hrp]; ring
        omega
      · have hPo : P ≤ 5*r - 1 := by
          have := hP_odd; omega
        have hW : Wfun r = 5*r - 1 := by unfold Wfun; rw [hrp]; ring
        omega
    have h2aP : 2*a = P := by
      have := h2a; omega
    have haW : a ≤ Wfun r / 2 := by
      have hW := W_even r
      omega
    have hgain : a*U + 5*V + T*P ≤ (Wfun r / 2)*U + 5*V + T*Wfun r := by
      have h1 : a*U ≤ (Wfun r / 2)*U := mul_le_mul_of_nonneg_right haW hU
      have h3 : T*P ≤ T*Wfun r := mul_le_mul_of_nonneg_left hPW hT
      nlinarith
    have hM2' : U*(Wfun r / 2)+V*5+T*Wfun r = (Wfun r/2)*U + 5*V + T*Wfun r := by ring
    nlinarith

lemma sum_pair_eq_zero_iff {ι : Type} (A : Finset ι) (f : ι → ℤ) (q : ι → G) :
    (∑ i ∈ A, (f i, q i)) = 0 ↔ (∑ i ∈ A, f i) = 0 ∧ (∑ i ∈ A, q i) = 0 := by
  rw [Prod.ext_iff]
  simp [Prod.fst_sum, Prod.snd_sum]

def GoodOn {ι : Type} (s : Finset ι) (f : ι → ℤ) (q : ι → G) : Prop :=
  (∑ i ∈ s, (f i, q i)) = 0 ∧
    ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (f i, q i)) = 0 → t = s

def NoZeroChar : Prop :=
  ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ),
    s.Nonempty → (∀ i ∈ s, f i ≠ 0) → (∀ i ∈ s, f i ≤ 2) →
    (∑ i ∈ s, f i) = 0 →
    ((∃ q : ι → G, GoodOn s f q) ↔
      let n := (s.filter fun i => f i < 0).card
      let m := (s.filter fun i => 0 < f i).card
      let x := ((s.filter fun i => f i = 1).card : ℤ)
      let o := ∑ i ∈ s.filter (fun i => f i < 0), (-f i) % 2
      n ≤ 3 ∨ m ≤ 3 ∨ (n = 4 ∧ x + 2 ≤ o) ∨ (n = 5 ∧ x = 0 ∧ o = 4))

lemma atom_gain_bound (hchar : NoZeroChar)
    {ι : Type} [DecidableEq ι] {r U V T z : ℤ}
    (hr : 3 ≤ r) (hz : 0 ≤ z) (hU : 0 ≤ U) (hV : 0 ≤ V) (hT : 0 ≤ T)
    (hM1 : U * (3*r) + V*3 + T * (3*r) ≤ z + 1)
    (hM2 : U * (Wfun r / 2) + V*5 + T * Wfun r ≤ z + 1)
    (hM3 : U * 3 + V*6 + T*6 ≤ z + 1)
    {A : Finset ι} {p : ι → ℤ × G} {g : ι → ℤ}
    (hAne : A.Nonempty)
    (hAsum : (∑ i ∈ A, p i) = 0)
    (hAatom : ∀ B ⊆ A, B.Nonempty → B ≠ A → (∑ i ∈ B, p i) ≠ 0)
    (hstep : ∀ i ∈ A, let v := p i;
      v.1 ≠ 0 ∧ -r ≤ v.1 ∧ v.1 ≤ 2 ∧ g i ≤ if 0 < v.1 then U + T * v.1 else V) :
    (∑ i ∈ A, g i) ≤ z + 1 := by
  classical
  let f : ι → ℤ := fun i => (p i).1
  let q : ι → G := fun i => (p i).2
  have hpeta : (fun i => (f i, q i)) = p := by funext i; rfl
  have hstep' : ∀ i ∈ A, f i ≠ 0 ∧ -r ≤ f i ∧ f i ≤ 2 ∧
      g i ≤ if 0 < f i then U + T * f i else V := by
    intro i hi
    have := hstep i hi
    simpa [f] using this
  have hnz : ∀ i ∈ A, f i ≠ 0 := fun i hi => (hstep' i hi).1
  have hle : ∀ i ∈ A, f i ≤ 2 := fun i hi => (hstep' i hi).2.2.1
  have hsumPair : (∑ i ∈ A, (f i, q i)) = 0 := by
    rw [hpeta]; exact hAsum
  have hsumf : (∑ i ∈ A, f i) = 0 := (sum_pair_eq_zero_iff A f q).mp hsumPair |>.1
  have hgood : GoodOn A f q := by
    refine ⟨hsumPair, ?_⟩
    intro B hBA hBne hBzero
    by_contra hBneA
    have : (∑ i ∈ B, p i) = 0 := by
      have h := hBzero
      rw [hpeta] at h
      exact h
    exact hAatom B hBA hBne hBneA this
  have hcond := (hchar A f hAne hnz hle hsumf).mp ⟨q, hgood⟩
  dsimp only at hcond
  let Pos : Finset ι := A.filter (fun i => 0 < f i)
  let Neg : Finset ι := A.filter (fun i => f i < 0)
  let OnesA : Finset ι := A.filter (fun i => f i = 1)
  let aZ : ℤ := ((Pos.card : ℕ) : ℤ)
  let bZ : ℤ := ((Neg.card : ℕ) : ℤ)
  let xZ : ℤ := ((OnesA.card : ℕ) : ℤ)
  let oZ : ℤ := ∑ i ∈ Neg, (-f i) % 2
  let P : ℤ := ∑ i ∈ Pos, f i
  have hcondZ : bZ ≤ 3 ∨ aZ ≤ 3 ∨ (bZ = 4 ∧ xZ + 2 ≤ oZ) ∨ (bZ = 5 ∧ xZ = 0 ∧ oZ = 4) := by
    rcases hcond with h | h | ⟨h1,h2⟩ | ⟨h1,h2,h3⟩
    · left
      have hnb : ((Neg.card : ℕ) : ℤ) ≤ 3 := by
        have : Neg.card ≤ 3 := by simpa [Neg] using h
        exact_mod_cast this
      exact hnb
    · right; left
      have haa : ((Pos.card : ℕ) : ℤ) ≤ 3 := by
        have : Pos.card ≤ 3 := by simpa [Pos] using h
        exact_mod_cast this
      exact haa
    · right; right; left
      have hn4 : ((Neg.card : ℕ) : ℤ) = 4 := by
        have : Neg.card = 4 := by simpa [Neg] using h1
        exact_mod_cast this
      have hx2 : xZ + 2 ≤ oZ := by simpa [xZ, oZ, OnesA, Neg] using h2
      refine ⟨hn4, hx2⟩
    · right; right; right
      have hn5 : ((Neg.card : ℕ) : ℤ) = 5 := by
        have : Neg.card = 5 := by simpa [Neg] using h1
        exact_mod_cast this
      have hx0 : xZ = 0 := by simpa [xZ, OnesA] using h2
      have ho4 : oZ = 4 := by simpa [oZ, Neg] using h3
      exact ⟨hn5, hx0, ho4⟩
  have hnotPos : A.filter (fun i => ¬ 0 < f i) = Neg := by
    ext i
    constructor
    · intro hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_filter]
      have hne := hnz i hi.1
      exact ⟨hi.1, by omega⟩
    · intro hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_filter]
      exact ⟨hi.1, by omega⟩
  have hsplitG := Finset.sum_filter_add_sum_filter_not A (fun i => 0 < f i) (fun i => g i)
  have hsplitG' : (∑ i ∈ Neg, g i) + (∑ i ∈ Pos, g i) = ∑ i ∈ A, g i := by
    have h := hsplitG
    rw [hnotPos] at h
    linarith
  have hposG : (∑ i ∈ Pos, g i) ≤ aZ*U + T*P := by
    have hle' : ∀ i ∈ Pos, g i ≤ U + T*f i := by
      intro i hi
      have hiA : i ∈ A := (Finset.mem_filter.mp hi).1
      have hpos : 0 < f i := (Finset.mem_filter.mp hi).2
      have hcap := (hstep' i hiA).2.2.2
      simp [hpos] at hcap
      exact hcap
    have h1 : ∑ i ∈ Pos, g i ≤ ∑ i ∈ Pos, (U + T*f i) := Finset.sum_le_sum hle'
    have h2 : ∑ i ∈ Pos, (U + T*f i) = aZ*U + T*P := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hmul : ∑ i ∈ Pos, T*f i = T * P := by
        change ∑ i ∈ Pos, T*f i = T * ∑ i ∈ Pos, f i
        rw [Finset.mul_sum]
      rw [hmul]
    rw [h2] at h1
    exact h1
  have hnegG : (∑ i ∈ Neg, g i) ≤ bZ*V := by
    have hle' : ∀ i ∈ Neg, g i ≤ V := by
      intro i hi
      have hiA : i ∈ A := (Finset.mem_filter.mp hi).1
      have hneg : f i < 0 := (Finset.mem_filter.mp hi).2
      have hcap := (hstep' i hiA).2.2.2
      have : ¬ 0 < f i := by omega
      simp [this] at hcap
      exact hcap
    have h1 : ∑ i ∈ Neg, g i ≤ ∑ i ∈ Neg, V := Finset.sum_le_sum hle'
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have hgain : (∑ i ∈ A, g i) ≤ aZ*U + bZ*V + T*P := by
    linarith
  have hP0 : 0 ≤ P := by
    change 0 ≤ ∑ i ∈ Pos, f i
    apply Finset.sum_nonneg
    intro i hi
    have hpos : 0 < f i := (Finset.mem_filter.mp hi).2
    omega
  have hx0 : 0 ≤ xZ := by
    change 0 ≤ ((OnesA.card : ℕ) : ℤ)
    positivity
  have hPeq : P = 2*aZ - xZ := by
    have h := pos_sum_eq A f hnz hle
    change (∑ i ∈ Pos, f i) = 2*((Pos.card:ℕ):ℤ) - ((A.filter (fun i => f i = 1)).card : ℤ) at h
    have hcard : A.filter (fun i => f i = 1) = OnesA := by rfl
    rw [hcard] at h
    exact h
  have h2a : P + xZ = 2*aZ := by omega
  have haP : aZ ≤ P := by
    change ((Pos.card : ℕ) : ℤ) ≤ ∑ i ∈ Pos, f i
    apply sum_ge_card
    intro i hi
    have hpos : 0 < f i := (Finset.mem_filter.mp hi).2
    omega
  have hPneg : P = ∑ i ∈ Neg, (-f i) := by
    have h := neg_mag_sum_eq_pos_sum A f hnz hsumf
    change P = ∑ i ∈ Neg, (-f i)
    simpa [P, Pos, Neg] using h.symm
  have hbP : bZ ≤ P := by
    rw [hPneg]
    apply sum_ge_card
    intro i hi
    have hneg : f i < 0 := (Finset.mem_filter.mp hi).2
    omega
  have hP2a : P ≤ 2*aZ := by omega
  have hPbr : P ≤ bZ*r := by
    rw [hPneg]
    have h := sum_le_card_mul Neg (fun i => -f i) r (by
      intro i hi
      have hiA : i ∈ A := (Finset.mem_filter.mp hi).1
      have hrle := (hstep' i hiA).2.1
      omega)
    change ∑ i ∈ Neg, (-f i) ≤ bZ * r at h
    exact h
  have hmag1 : ∀ i ∈ Neg, (1:ℤ) ≤ -f i := by
    intro i hi
    have hneg : f i < 0 := (Finset.mem_filter.mp hi).2
    omega
  have hmagr : ∀ i ∈ Neg, -f i ≤ r := by
    intro i hi
    have hiA : i ∈ A := (Finset.mem_filter.mp hi).1
    have hrle := (hstep' i hiA).2.1
    omega
  have hP_even : r % 2 = 0 → P ≤ bZ*r - oZ := by
    intro hrp
    rw [hPneg]
    have h := sum_parity_bound_even Neg (fun i => -f i) r hrp hmag1 hmagr
    change ∑ i ∈ Neg, (-f i) ≤ bZ * r - oZ
    simpa [oZ, bZ] using h
  have hP_odd : r % 2 = 1 → P ≤ bZ*r - bZ + oZ := by
    intro hrp
    rw [hPneg]
    have h := sum_parity_bound_odd Neg (fun i => -f i) r hrp hmag1 hmagr
    change ∑ i ∈ Neg, (-f i) ≤ bZ * r - bZ + oZ
    simpa [oZ, bZ] using h
  have ho_le_b : oZ ≤ bZ := by
    change (∑ i ∈ Neg, (-f i) % 2) ≤ ((Neg.card:ℕ):ℤ)
    apply sum_mod_le_card
    intro i hi
    exact Int.emod_two_eq_zero_or_one _
  have hscalar := scalar_bound r U V T z aZ bZ xZ oZ P hr hz hU hV hT hM1 hM2 hM3 hcondZ hP0 hx0 h2a haP hbP hP2a hPbr hP_even hP_odd ho_le_b
  linarith

lemma filling_suff (hchar : NoZeroChar)
    {r U V T z : ℤ}
    (hr : 3 ≤ r) (hz : 0 ≤ z) (hU : 0 ≤ U) (hV : 0 ≤ V) (hT : 0 ≤ T)
    (hM1 : U * (3*r) + V*3 + T * (3*r) ≤ z + 1)
    (hM2 : U * (Wfun r / 2) + V*5 + T * Wfun r ≤ z + 1)
    (hM3 : U * 3 + V*6 + T*6 ≤ z + 1)
    {ι : Type} [DecidableEq ι] (s : Finset ι)
    (p : ι → ℤ × G) (g : ι → ℤ)
    (hstep : ∀ i ∈ s, let v := p i;
      v.1 ≠ 0 ∧ -r ≤ v.1 ∧ v.1 ≤ 2 ∧ g i ≤ if 0 < v.1 then U + T * v.1 else V)
    (hsum : (∑ i ∈ s, p i) = 0)
    (x : ℤ) (hx0 : 0 ≤ x) (hx : x ≤ (∑ i ∈ s, g i) + z) :
    ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧
      x ≤ (∑ i ∈ t, g i) + z := by
  classical
  obtain ⟨parts, hbiUnion, hprops, hdisj⟩ := exists_atom_partition p s hsum
  have hcap : ∀ A ∈ parts, (∑ i ∈ A, g i) ≤ z + 1 := by
    intro A hA
    obtain ⟨hAne, hAsub, hAsum, hAatom⟩ := hprops A hA
    have hAatom' : ∀ B ⊆ A, B.Nonempty → B ≠ A → (∑ i ∈ B, p i) ≠ 0 := by
      intro B hBA hBne hBneA hBsum
      exact hAatom B hBA hBne hBneA hBsum
    have hstepA : ∀ i ∈ A, let v := p i;
        v.1 ≠ 0 ∧ -r ≤ v.1 ∧ v.1 ≤ 2 ∧ g i ≤ if 0 < v.1 then U + T * v.1 else V := by
      intro i hi; exact hstep i (hAsub hi)
    exact atom_gain_bound hchar hr hz hU hV hT hM1 hM2 hM3 hAne hAsum hAatom' hstepA
  have htotal : (∑ i ∈ s, g i) = ∑ A ∈ parts, ∑ i ∈ A, g i := by
    rw [hbiUnion, Finset.sum_biUnion hdisj]
    simp only [id]
  have hx' : x ≤ (∑ A ∈ parts, ∑ i ∈ A, g i) + z := by
    rw [← htotal]; exact hx
  obtain ⟨L, hLsub, hL1, hL2⟩ :=
    exists_subset_sum_window parts (fun A => ∑ i ∈ A, g i) z hz hcap x hx0 hx'
  have hLdisj : (↑L : Set (Finset ι)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    apply hdisj
    · simp only [Finset.mem_coe] at hA ⊢
      exact hLsub hA
    · simp only [Finset.mem_coe] at hB ⊢
      exact hLsub hB
    · exact hAB
  refine ⟨L.biUnion id, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hbiUnion]
    rw [Finset.mem_biUnion] at hi ⊢
    obtain ⟨A, hAL, hiA⟩ := hi
    exact ⟨A, hLsub hAL, hiA⟩
  · rw [Finset.sum_biUnion hLdisj]
    apply Finset.sum_eq_zero
    intro A hA
    exact (hprops A (hLsub hA)).2.2.1
  · rw [Finset.sum_biUnion hLdisj]
    exact hL1
  · rw [Finset.sum_biUnion hLdisj]
    exact hL2

lemma filter_univ_inl {α β : Type} [Fintype α] [Fintype β]
    (P : α ⊕ β → Prop) [DecidablePred P]
    (hα : ∀ a, P (Sum.inl a)) (hβ : ∀ b, ¬ P (Sum.inr b)) :
    Finset.univ.filter P =
      (Finset.univ : Finset α).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext x
  cases x with
  | inl a => simp [hα]
  | inr b => simp [hβ]

lemma filter_univ_inr {α β : Type} [Fintype α] [Fintype β]
    (P : α ⊕ β → Prop) [DecidablePred P]
    (hα : ∀ a, ¬ P (Sum.inl a)) (hβ : ∀ b, P (Sum.inr b)) :
    Finset.univ.filter P =
      (Finset.univ : Finset β).map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext x
  cases x with
  | inl a => simp [hα]
  | inr b => simp [hβ]

lemma filter_univ_empty {α : Type} [Fintype α]
    (P : α → Prop) [DecidablePred P] (h : ∀ a, ¬ P a) :
    Finset.univ.filter P = ∅ := by
  ext a; simp [h a]

lemma sum_univ_sum_const {α β : Type} [Fintype α] [Fintype β] (c d : ℤ) :
    (∑ x : α ⊕ β, (match x with | Sum.inl _ => c | Sum.inr _ => d)) =
      (Fintype.card α : ℤ) * c + (Fintype.card β : ℤ) * d := by
  rw [Fintype.sum_sum_type]
  simp [Finset.sum_const]

lemma not_fill_of_bound {ι : Type} [DecidableEq ι]
    (s : Finset ι) (p : ι → ℤ × G) (g : ι → ℤ) (z : ℤ) (hz : 0 ≤ z)
    (hmin : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, p i) = 0 → t = s)
    (hgt : z + 1 < (∑ i ∈ s, g i)) :
    ¬ (∀ x : ℤ, 0 ≤ x → x ≤ (∑ i ∈ s, g i) + z →
      ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧
        x ≤ (∑ i ∈ t, g i) + z) := by
  intro hfill
  have hx0 : 0 ≤ z + 1 := by omega
  have hxle : z + 1 ≤ (∑ i ∈ s, g i) + z := by omega
  obtain ⟨t, hts, ht0, htle, htge⟩ := hfill (z+1) hx0 hxle
  by_cases hte : t = ∅
  · subst t
    simp only [Finset.sum_empty, zero_add] at htge
    omega
  · have htne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr hte
    have hts_eq := hmin t hts htne ht0
    subst t
    omega

lemma fill_requires_M1 (hchar : NoZeroChar)
    {r U V T z : ℤ} (hr : 3 ≤ r) (hz : 0 ≤ z) (hU : 0 ≤ U) (hV : 0 ≤ V) (hT : 0 ≤ T)
    (hfill : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (p : ι → ℤ × G) (g : ι → ℤ),
      (∀ i ∈ s, let v := p i;
        v.1 ≠ 0 ∧ -r ≤ v.1 ∧ v.1 ≤ 2 ∧ g i ≤ if 0 < v.1 then U + T * v.1 else V) →
      (∑ i ∈ s, p i) = 0 →
      ∀ x : ℤ, 0 ≤ x → x ≤ (∑ i ∈ s, g i) + z →
      ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧
        x ≤ (∑ i ∈ t, g i) + z) :
    U * (3*r) + V*3 + T * (3*r) ≤ z + 1 := by
  classical
  by_contra hnot
  have hgtM : z + 1 < U * (3*r) + V*3 + T * (3*r) := by omega
  have h3r_nonneg : 0 ≤ 3*r := by omega
  let a : ℕ := (3*r).toNat
  have ha : (a : ℤ) = 3*r := by
    change (((3*r).toNat : ℕ) : ℤ) = 3*r
    rw [Int.toNat_of_nonneg h3r_nonneg]
  let ι := Fin a ⊕ Fin 3
  let f : ι → ℤ := fun x => match x with | Sum.inl _ => (1:ℤ) | Sum.inr _ => -r
  have hne : (Finset.univ : Finset ι).Nonempty := by
    refine ⟨Sum.inr (0 : Fin 3), Finset.mem_univ _⟩
  have hnz : ∀ i ∈ (Finset.univ : Finset ι), f i ≠ 0 := by
    intro i hi
    cases i with
    | inl j => simp [f]
    | inr j => simp [f]; omega
  have hle : ∀ i ∈ (Finset.univ : Finset ι), f i ≤ 2 := by
    intro i hi
    cases i with
    | inl j => simp [f]
    | inr j => simp [f]; omega
  have hsumf : (∑ i ∈ (Finset.univ : Finset ι), f i) = 0 := by
    change (∑ i : ι, f i) = 0
    rw [Fintype.sum_sum_type]
    simp [f, ha]
  have hnegcard : ((Finset.univ : Finset ι).filter (fun i => f i < 0)).card = 3 := by
    have hset : (Finset.univ : Finset ι).filter (fun i => f i < 0) =
        (Finset.univ : Finset (Fin 3)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      apply filter_univ_inr
      · intro a; simp [f]
      · intro b; simp [f]; omega
    rw [hset, Finset.card_map]
    simp
  have hcond : (let n := ((Finset.univ : Finset ι).filter fun i => f i < 0).card
      let m := ((Finset.univ : Finset ι).filter fun i => 0 < f i).card
      let x := (((Finset.univ : Finset ι).filter fun i => f i = 1).card : ℤ)
      let o := ∑ i ∈ (Finset.univ : Finset ι).filter (fun i => f i < 0), (-f i) % 2
      n ≤ 3 ∨ m ≤ 3 ∨ (n = 4 ∧ x + 2 ≤ o) ∨ (n = 5 ∧ x = 0 ∧ o = 4)) := by
    dsimp only
    left
    omega
  obtain ⟨q, hq⟩ := (hchar (Finset.univ : Finset ι) f hne hnz hle hsumf).mpr hcond
  let p : ι → ℤ × G := fun i => (f i, q i)
  let g : ι → ℤ := fun i => if 0 < f i then U + T * f i else V
  have hstep : ∀ i ∈ (Finset.univ : Finset ι), let v := p i;
      v.1 ≠ 0 ∧ -r ≤ v.1 ∧ v.1 ≤ 2 ∧ g i ≤ if 0 < v.1 then U + T * v.1 else V := by
    intro i hi
    dsimp only [p]
    constructor
    · exact hnz i hi
    constructor
    · cases i with
      | inl j => simp [f]; omega
      | inr j => simp [f]
    constructor
    · exact hle i hi
    · rfl
  have hsumP : (∑ i ∈ (Finset.univ : Finset ι), p i) = 0 := hq.1
  have hminP : ∀ t ⊆ (Finset.univ : Finset ι), t.Nonempty → (∑ i ∈ t, p i) = 0 → t = Finset.univ := by
    intro t ht htn htsum
    exact hq.2 t ht htn htsum
  have hgsum : (∑ i ∈ (Finset.univ : Finset ι), g i) =
      U * (3*r) + V*3 + T * (3*r) := by
    change (∑ i : ι, g i) = _
    rw [Fintype.sum_sum_type]
    have hrn : ¬ r < 0 := by omega
    simp [g, f, ha, hrn]
    ring
  have hfill_inst := hfill (Finset.univ : Finset ι) p g hstep hsumP
  have hfalse := not_fill_of_bound (Finset.univ : Finset ι) p g z hz hminP (by omega)
  exact hfalse hfill_inst

lemma fill_requires_M3 (hchar : NoZeroChar)
    {r U V T z : ℤ} (hr : 3 ≤ r) (hz : 0 ≤ z) (hU : 0 ≤ U) (hV : 0 ≤ V) (hT : 0 ≤ T)
    (hfill : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (p : ι → ℤ × G) (g : ι → ℤ),
      (∀ i ∈ s, let v := p i;
        v.1 ≠ 0 ∧ -r ≤ v.1 ∧ v.1 ≤ 2 ∧ g i ≤ if 0 < v.1 then U + T * v.1 else V) →
      (∑ i ∈ s, p i) = 0 →
      ∀ x : ℤ, 0 ≤ x → x ≤ (∑ i ∈ s, g i) + z →
      ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧
        x ≤ (∑ i ∈ t, g i) + z) :
    U * 3 + V*6 + T*6 ≤ z + 1 := by
  classical
  by_contra hnot
  have hgtM : z + 1 < U * 3 + V*6 + T*6 := by omega
  let ι := Fin 3 ⊕ Fin 6
  let f : ι → ℤ := fun x => match x with | Sum.inl _ => (2:ℤ) | Sum.inr _ => -1
  have hne : (Finset.univ : Finset ι).Nonempty := by
    refine ⟨Sum.inl (0 : Fin 3), Finset.mem_univ _⟩
  have hnz : ∀ i ∈ (Finset.univ : Finset ι), f i ≠ 0 := by
    intro i hi; cases i with
    | inl j => simp [f]
    | inr j => simp [f]
  have hle : ∀ i ∈ (Finset.univ : Finset ι), f i ≤ 2 := by
    intro i hi; cases i with
    | inl j => simp [f]
    | inr j => simp [f]
  have hsumf : (∑ i ∈ (Finset.univ : Finset ι), f i) = 0 := by
    change (∑ i : ι, f i) = 0
    rw [Fintype.sum_sum_type]
    simp [f]
  have hmcard : ((Finset.univ : Finset ι).filter (fun i => 0 < f i)).card = 3 := by
    have hset : (Finset.univ : Finset ι).filter (fun i => 0 < f i) =
        (Finset.univ : Finset (Fin 3)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      apply filter_univ_inl
      · intro a; simp [f]
      · intro b; simp [f]
    rw [hset, Finset.card_map]
    simp
  have hcond : (let n := ((Finset.univ : Finset ι).filter fun i => f i < 0).card
      let m := ((Finset.univ : Finset ι).filter fun i => 0 < f i).card
      let x := (((Finset.univ : Finset ι).filter fun i => f i = 1).card : ℤ)
      let o := ∑ i ∈ (Finset.univ : Finset ι).filter (fun i => f i < 0), (-f i) % 2
      n ≤ 3 ∨ m ≤ 3 ∨ (n = 4 ∧ x + 2 ≤ o) ∨ (n = 5 ∧ x = 0 ∧ o = 4)) := by
    dsimp only
    right; left
    omega
  obtain ⟨q, hq⟩ := (hchar (Finset.univ : Finset ι) f hne hnz hle hsumf).mpr hcond
  let p : ι → ℤ × G := fun i => (f i, q i)
  let g : ι → ℤ := fun i => if 0 < f i then U + T * f i else V
  have hstep : ∀ i ∈ (Finset.univ : Finset ι), let v := p i;
      v.1 ≠ 0 ∧ -r ≤ v.1 ∧ v.1 ≤ 2 ∧ g i ≤ if 0 < v.1 then U + T * v.1 else V := by
    intro i hi
    dsimp only [p]
    constructor
    · exact hnz i hi
    constructor
    · cases i with
      | inl j => simp [f]; omega
      | inr j => simp [f]; omega
    constructor
    · exact hle i hi
    · rfl
  have hsumP : (∑ i ∈ (Finset.univ : Finset ι), p i) = 0 := hq.1
  have hminP : ∀ t ⊆ (Finset.univ : Finset ι), t.Nonempty → (∑ i ∈ t, p i) = 0 → t = Finset.univ := by
    intro t ht htn htsum; exact hq.2 t ht htn htsum
  have hgsum : (∑ i ∈ (Finset.univ : Finset ι), g i) = U * 3 + V*6 + T*6 := by
    change (∑ i : ι, g i) = _
    rw [Fintype.sum_sum_type]
    simp [g, f]
    ring
  have hfill_inst := hfill (Finset.univ : Finset ι) p g hstep hsumP
  have hfalse := not_fill_of_bound (Finset.univ : Finset ι) p g z hz hminP (by omega)
  exact hfalse hfill_inst

lemma mag_pos (r : ℤ) (hr : 3 ≤ r) : 0 < r - 1 + (r % 2) ∧ 0 < r - (r % 2) := by
  rcases r_mod_two r with h | h <;> rw [h] <;> omega

lemma mag_le_r (r : ℤ) (hr : 3 ≤ r) : r - 1 + (r % 2) ≤ r ∧ r - (r % 2) ≤ r := by
  rcases r_mod_two r with h | h <;> rw [h] <;> omega

lemma mag_mod_sum (r : ℤ) (hr : 3 ≤ r) :
    (∑ j : Fin 5, (if j.val < 4 then r - 1 + (r % 2) else r - (r % 2)) % 2) = 4 := by
  rw [Fin.sum_univ_five]
  rcases r_mod_two r with h | h <;> simp [h] <;> omega

lemma triple2_sum_mag (r : ℤ) (hr : 3 ≤ r) :
    (∑ j : Fin 5, (if j.val < 4 then r - 1 + (r % 2) else r - (r % 2))) = Wfun r := by
  rw [Fin.sum_univ_five]
  rcases r_mod_two r with h | h <;>
    simp [h, Wfun] <;> omega

lemma fill_requires_M2 (hchar : NoZeroChar)
    {r U V T z : ℤ} (hr : 3 ≤ r) (hz : 0 ≤ z) (hU : 0 ≤ U) (hV : 0 ≤ V) (hT : 0 ≤ T)
    (hfill : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (p : ι → ℤ × G) (g : ι → ℤ),
      (∀ i ∈ s, let v := p i;
        v.1 ≠ 0 ∧ -r ≤ v.1 ∧ v.1 ≤ 2 ∧ g i ≤ if 0 < v.1 then U + T * v.1 else V) →
      (∑ i ∈ s, p i) = 0 →
      ∀ x : ℤ, 0 ≤ x → x ≤ (∑ i ∈ s, g i) + z →
      ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧
        x ≤ (∑ i ∈ t, g i) + z) :
    U * (Wfun r / 2) + V*5 + T * Wfun r ≤ z + 1 := by
  classical
  by_contra hnot
  have hgtM : z + 1 < U * (Wfun r / 2) + V*5 + T * Wfun r := by omega
  have hW_ge : 4*r ≤ Wfun r := W_ge_four_r r hr
  have hW_even := W_even r hr
  have hdiv_nonneg : 0 ≤ Wfun r / 2 := by omega
  let a : ℕ := (Wfun r / 2).toNat
  have ha : (a : ℤ) = Wfun r / 2 := by
    change (((Wfun r / 2).toNat : ℕ) : ℤ) = Wfun r / 2
    rw [Int.toNat_of_nonneg hdiv_nonneg]
  let ι := Fin 5 ⊕ Fin a
  let mag : Fin 5 → ℤ := fun j => if j.val < 4 then r - 1 + (r % 2) else r - (r % 2)
  let f : ι → ℤ := fun x => match x with | Sum.inl j => - mag j | Sum.inr _ => (2:ℤ)
  have hmagpos : ∀ j : Fin 5, 0 < mag j := by
    intro j
    simp only [mag]
    split_ifs <;> (have := mag_pos r hr; omega)
  have hmagler : ∀ j : Fin 5, mag j ≤ r := by
    intro j
    simp only [mag]
    split_ifs <;> (have := mag_le_r r hr; omega)
  have hne : (Finset.univ : Finset ι).Nonempty := by
    refine ⟨Sum.inl (0 : Fin 5), Finset.mem_univ _⟩
  have hnz : ∀ i ∈ (Finset.univ : Finset ι), f i ≠ 0 := by
    intro i hi
    cases i with
    | inl j => simp [f]; have := hmagpos j; omega
    | inr j => simp [f]
  have hle : ∀ i ∈ (Finset.univ : Finset ι), f i ≤ 2 := by
    intro i hi
    cases i with
    | inl j => simp [f]; have := hmagpos j; omega
    | inr j => simp [f]
  have hsum5 : (∑ j : Fin 5, mag j) = Wfun r := by
    change (∑ j : Fin 5, (if j.val < 4 then r - 1 + (r % 2) else r - (r % 2))) = Wfun r
    exact triple2_sum_mag r hr
  have hsumf : (∑ i ∈ (Finset.univ : Finset ι), f i) = 0 := by
    change (∑ i : ι, f i) = 0
    rw [Fintype.sum_sum_type]
    simp [f, hsum5, ha]
    linarith [hW_even]
  have hnegcard : ((Finset.univ : Finset ι).filter (fun i => f i < 0)).card = 5 := by
    have hset : (Finset.univ : Finset ι).filter (fun i => f i < 0) =
        (Finset.univ : Finset (Fin 5)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      apply filter_univ_inl
      · intro j; simp [f]; have := hmagpos j; omega
      · intro j; simp [f]
    rw [hset, Finset.card_map]
    simp
  have honescard : ((Finset.univ : Finset ι).filter (fun i => f i = 1)).card = 0 := by
    have hset : (Finset.univ : Finset ι).filter (fun i => f i = 1) = ∅ := by
      apply filter_univ_empty
      intro i
      cases i with
      | inl j => simp [f]; have := hmagpos j; omega
      | inr j => simp [f]
    rw [hset]; simp
  have hocard : (∑ i ∈ (Finset.univ : Finset ι).filter (fun i => f i < 0), (-f i) % 2) = 4 := by
    have hset : (Finset.univ : Finset ι).filter (fun i => f i < 0) =
        (Finset.univ : Finset (Fin 5)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      apply filter_univ_inl
      · intro j; simp [f]; have := hmagpos j; omega
      · intro j; simp [f]
    rw [hset, Finset.sum_map]
    have h := mag_mod_sum r hr
    simpa [f, mag] using h
  have hcond : (let n := ((Finset.univ : Finset ι).filter fun i => f i < 0).card
      let m := ((Finset.univ : Finset ι).filter fun i => 0 < f i).card
      let x := (((Finset.univ : Finset ι).filter fun i => f i = 1).card : ℤ)
      let o := ∑ i ∈ (Finset.univ : Finset ι).filter (fun i => f i < 0), (-f i) % 2
      n ≤ 3 ∨ m ≤ 3 ∨ (n = 4 ∧ x + 2 ≤ o) ∨ (n = 5 ∧ x = 0 ∧ o = 4)) := by
    dsimp only
    right; right; right
    refine ⟨hnegcard, ?_, hocard⟩
    rw [honescard]
    norm_num
  obtain ⟨q, hq⟩ := (hchar (Finset.univ : Finset ι) f hne hnz hle hsumf).mpr hcond
  let p : ι → ℤ × G := fun i => (f i, q i)
  let g : ι → ℤ := fun i => if 0 < f i then U + T * f i else V
  have hstep : ∀ i ∈ (Finset.univ : Finset ι), let v := p i;
      v.1 ≠ 0 ∧ -r ≤ v.1 ∧ v.1 ≤ 2 ∧ g i ≤ if 0 < v.1 then U + T * v.1 else V := by
    intro i hi
    dsimp only [p]
    constructor
    · exact hnz i hi
    constructor
    · cases i with
      | inl j => simp [f]; have := hmagler j; omega
      | inr j => simp [f]; omega
    constructor
    · exact hle i hi
    · rfl
  have hsumP : (∑ i ∈ (Finset.univ : Finset ι), p i) = 0 := hq.1
  have hminP : ∀ t ⊆ (Finset.univ : Finset ι), t.Nonempty → (∑ i ∈ t, p i) = 0 → t = Finset.univ := by
    intro t ht htn htsum; exact hq.2 t ht htn htsum
  have hgsum : (∑ i ∈ (Finset.univ : Finset ι), g i) =
      U * (Wfun r / 2) + V*5 + T * Wfun r := by
    change (∑ i : ι, g i) = _
    rw [Fintype.sum_sum_type]
    have hrn : ¬ r < 0 := by omega
    have hinl : (∑ j : Fin 5, g (Sum.inl j)) = 5 * V := by
      have hval : ∀ j : Fin 5, g (Sum.inl j) = V := by
        intro j
        simp [g, f]
        have := hmagpos j
        omega
      rw [Finset.sum_congr rfl (fun j _ => hval j)]
      simp
    have hinr : (∑ j : Fin a, g (Sum.inr j)) = (a : ℤ) * (U + T * 2) := by
      have hval : ∀ j : Fin a, g (Sum.inr j) = U + T * 2 := by
        intro j; simp [g, f]
      rw [Finset.sum_congr rfl (fun j _ => hval j)]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hinl, hinr, ha]
    have hTmul : T * Wfun r = T * (2 * (Wfun r / 2)) := by
      conv_lhs => rw [hW_even]
    rw [hTmul]
    ring
  have hfill_inst := hfill (Finset.univ : Finset ι) p g hstep hsumP
  have hfalse := not_fill_of_bound (Finset.univ : Finset ι) p g z hz hminP (by omega)
  exact hfalse hfill_inst

theorem part2_from_hchar (hchar : NoZeroChar) :
    ∀ r U V T z : ℤ, 3 ≤ r → 0 ≤ z → 0 ≤ U → 0 ≤ V → 0 ≤ T →
      let W := 5*r-4+3*(r % 2)
      (∀ (ι : Type) (s : Finset ι) (p : ι → ℤ × (Fin 2 → ZMod 2)) (g : ι → ℤ),
      (∀ i ∈ s, let v := p i;
                v.1 ≠ 0 ∧ -r ≤ v.1 ∧ v.1 ≤ 2 ∧ g i ≤ if 0 < v.1 then U+T*v.1 else V) →
        (∑ i ∈ s, p i) = 0 →
      ∀ x : ℤ, 0 ≤ x → x ≤ (∑ i ∈ s, g i)+z →
      ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧ x ≤ (∑ i ∈ t, g i)+z) ↔
      U*(3*r)+V*3+T*(3*r) ≤ z+1 ∧ U*(W/2)+V*5+T*W ≤ z+1 ∧ U*3+V*6+T*6 ≤ z+1 := by
  classical
  intro r U V T z hr hz hU hV hT
  dsimp only
  constructor
  · intro hfill
    have hfill' : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (p : ι → ℤ × G) (g : ι → ℤ),
      (∀ i ∈ s, let v := p i;
        v.1 ≠ 0 ∧ -r ≤ v.1 ∧ v.1 ≤ 2 ∧ g i ≤ if 0 < v.1 then U + T * v.1 else V) →
      (∑ i ∈ s, p i) = 0 →
      ∀ x : ℤ, 0 ≤ x → x ≤ (∑ i ∈ s, g i) + z →
      ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧
        x ≤ (∑ i ∈ t, g i) + z := by
        intro ι _ s p g hstep hsum x hx0 hx
        exact hfill ι s p g hstep hsum x hx0 hx
    have hM1 := fill_requires_M1 hchar hr hz hU hV hT hfill'
    have hM2 := fill_requires_M2 hchar hr hz hU hV hT hfill'
    have hM3 := fill_requires_M3 hchar hr hz hU hV hT hfill'
    exact ⟨hM1, hM2, hM3⟩
  · intro hM
    rcases hM with ⟨hM1, hM2, hM3⟩
    intro ι s p g hstep hsum x hx0 hx
    exact filling_suff hchar hr hz hU hV hT hM1 hM2 hM3 s p g hstep hsum x hx0 hx


end KLNPart2




theorem Conjectures.Goldbach.KleinLabelsAndFilling : (by
  classical
  exact (∀ (ι : Type) (s u : Finset ι) (f : ι → ℤ), s.Nonempty → u ⊆ s →
      (∀ i ∈ s, i ∉ u → f i = 0) → (∀ i ∈ u, f i ≠ 0) → (∀ i ∈ u, f i ≤ 2) →
      (∑ i ∈ u, f i) = 0 →
      let good := ∃ q : ι → Fin 2 → ZMod 2,
        (∑ i ∈ s, (f i, q i)) = 0 ∧ ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (f i, q i)) = 0 → t = s
      let n := (u.filter fun i => f i < 0).card
      let m := (u.filter fun i => 0 < f i).card
      let x := ((u.filter fun i => f i = 1).card:ℤ)
      let o := ∑ i ∈ u.filter (fun i => f i < 0), (-f i) % 2
      (u = ∅ → (good ↔ s.card ≤ 3)) ∧
      (u = s → (good ↔ n ≤ 3 ∨ m ≤ 3 ∨ (n = 4 ∧ x+2 ≤ o) ∨ (n = 5 ∧ x = 0 ∧ o = 4))) ∧
      (u.Nonempty → (s \ u).Nonempty → (good ↔ 2*(n:ℤ)-max 0 (o-x)+2*((s \ u).card:ℤ) ≤ 6))) ∧
    (∀ r U V T z : ℤ, 3 ≤ r → 0 ≤ z → 0 ≤ U → 0 ≤ V → 0 ≤ T →
      let W := 5*r-4+3*(r % 2)
      (∀ (ι : Type) (s : Finset ι) (p : ι → ℤ × (Fin 2 → ZMod 2)) (g : ι → ℤ),
      (∀ i ∈ s, let v := p i;
                v.1 ≠ 0 ∧ -r ≤ v.1 ∧ v.1 ≤ 2 ∧ g i ≤ if 0 < v.1 then U+T*v.1 else V) → (∑ i ∈ s, p i) = 0 →
      ∀ x : ℤ, 0 ≤ x → x ≤ (∑ i ∈ s, g i)+z →
      ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧ x ≤ (∑ i ∈ t, g i)+z) ↔
      U*(3*r)+V*3+T*(3*r) ≤ z+1 ∧ U*(W/2)+V*5+T*W ≤ z+1 ∧ U*3+V*6+T*6 ≤ z+1)) := by
  classical
  have nozero_char : KLNPart2.NoZeroChar := by
    intro ι _ s f hs hnz hle hsum
    constructor
    · rintro ⟨q, hgood⟩
      rcases hgood with ⟨hp, hm⟩
      exact KLNNec.nozero_nec s f q hs hnz hle hsum ⟨hp, hm⟩
    · intro hcond
      have h := KLNSuff.nozero_suff s f hs hnz hle hsum hcond
      rcases h with ⟨q, hq, hm⟩
      refine ⟨q, ?_⟩
      exact ⟨hq, hm⟩
  constructor
  · intro ι s u f hs hsub hout hnz hle hsum
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro hu0
      have hf0 : ∀ i ∈ s, f i = 0 := by
        intro i hi
        exact hout i hi (by simp [hu0])
      constructor
      · intro hg
        rcases hg with ⟨q, hp, hm⟩
        have hqsum : (∑ i ∈ s, q i) = 0 :=
          (KLNPart2.sum_pair_eq_zero_iff s f q).mp hp |>.2
        have hqmin : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, q i) = 0 → t = s := by
          intro t ht htn htq
          apply hm t ht htn
          rw [KLNPart2.sum_pair_eq_zero_iff]
          refine ⟨?_, htq⟩
          apply Finset.sum_eq_zero
          intro i hi
          exact hf0 i (ht hi)
        exact (KLNSuff.allzero_iff s hs).mp ⟨q, hqsum, hqmin⟩
      · intro hcard
        rcases (KLNSuff.allzero_iff s hs).mpr hcard with ⟨q, hqsum, hqmin⟩
        refine ⟨q, ?_, ?_⟩
        · rw [KLNPart2.sum_pair_eq_zero_iff]
          refine ⟨?_, hqsum⟩
          apply Finset.sum_eq_zero
          intro i hi
          exact hf0 i hi
        · intro t ht htn htp
          apply hqmin t ht htn
          exact (KLNPart2.sum_pair_eq_zero_iff t f q).mp htp |>.2
    · intro hus
      subst u
      constructor
      · intro hg
        rcases hg with ⟨q, hp, hm⟩
        exact KLNNec.nozero_nec s f q hs hnz hle hsum ⟨hp, hm⟩
      · intro hcond
        exact KLNSuff.nozero_suff s f hs hnz hle hsum hcond
    · intro hu hk
      exact KLNMixed.mixed_iff s u f hs hsub hout hnz hle hsum hu hk
  · exact KLNPart2.part2_from_hchar nozero_char

