import Mathlib

namespace ImageCorruptedLagsAux

private lemma count_step (p d0 n b : ℕ) (hp : 0 < p) (S : Finset ℕ)
    (hSL : (S \ (Finset.range n).image (fun k => d0 + k * p)).card ≤ b)
    (hcard : 1 + 2 * ((Finset.range n).image (fun k => d0 + k * p) \ S).card + 2 * b < n) :
    2 * b < (S.filter (fun d => d + p ∈ S)).card := by
  classical
  set f : ℕ → ℕ := fun k => d0 + k * p with hf
  set L : Finset ℕ := (Finset.range n).image f with hL
  have hLdef : L = (Finset.range n).image (fun k => d0 + k * p) := by rw [hL, hf]
  have hSL' : (S \ L).card ≤ b := by rwa [hLdef]
  have hcard' : 1 + 2 * (L \ S).card + 2 * b < n := by rwa [hLdef]
  have hf_inj : Function.Injective f := by
    intro a b hab
    simp only [hf] at hab
    have h1 : a * p = b * p := by omega
    exact Nat.mul_right_cancel hp h1
  have hf_succ (k : ℕ) : f (k + 1) = f k + p := by
    simp only [hf]; ring
  have hn : 2 ≤ n := by omega
  set A : Finset ℕ := (Finset.range (n - 1)).filter (fun k => f k ∈ S ∧ f (k + 1) ∈ S) with hA
  set B : Finset ℕ := (Finset.range (n - 1)).filter (fun k => ¬ (f k ∈ S ∧ f (k + 1) ∈ S)) with hB
  have hAB : A.card + B.card = n - 1 := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range (n - 1))
      (p := fun k => f k ∈ S ∧ f (k + 1) ∈ S)
    simp only [Finset.card_range] at h
    rw [hA, hB]
    convert h using 2
  set B1 : Finset ℕ := (Finset.range (n - 1)).filter (fun k => f k ∉ S) with hB1
  set B2 : Finset ℕ := (Finset.range (n - 1)).filter (fun k => f (k + 1) ∉ S) with hB2
  have hBsub : B ⊆ B1 ∪ B2 := by
    intro k hk
    simp only [hB, hB1, hB2, Finset.mem_filter, Finset.mem_union, Finset.mem_range] at hk ⊢
    tauto
  have hB1card : B1.card ≤ (L \ S).card := by
    have hmaps : Set.MapsTo (fun k => f k) ↑B1 ↑(L \ S) := by
      intro k hk
      simp only [hB1, Finset.mem_filter, Finset.mem_range, Finset.mem_coe] at hk
      obtain ⟨hklt, hkS⟩ := hk
      simp only [Finset.mem_coe, Finset.mem_sdiff]
      constructor
      · rw [hL]
        exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      · exact hkS
    have hinj : Set.InjOn (fun k => f k) ↑B1 := fun a _ b _ h => hf_inj h
    exact Finset.card_le_card_of_injOn _ hmaps hinj
  have hB2card : B2.card ≤ (L \ S).card := by
    have hmaps : Set.MapsTo (fun k => f (k+1)) ↑B2 ↑(L \ S) := by
      intro k hk
      simp only [hB2, Finset.mem_filter, Finset.mem_range, Finset.mem_coe] at hk
      obtain ⟨hklt, hkS⟩ := hk
      simp only [Finset.mem_coe, Finset.mem_sdiff]
      constructor
      · rw [hL]
        exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
      · exact hkS
    have hinj : Set.InjOn (fun k => f (k+1)) ↑B2 := by
      intro a _ b _ h
      exact Nat.succ.inj (hf_inj h)
    exact Finset.card_le_card_of_injOn _ hmaps hinj
  have hBle : B.card ≤ 2 * (L \ S).card := by
    calc B.card ≤ (B1 ∪ B2).card := Finset.card_le_card hBsub
      _ ≤ B1.card + B2.card := Finset.card_union_le _ _
      _ ≤ 2 * (L \ S).card := by omega
  have hAbig : 2 * b < A.card := by omega
  have hAle : A.card ≤ (S.filter (fun d => d + p ∈ S)).card := by
    have hmaps : Set.MapsTo (fun k => f k) ↑A ↑(S.filter (fun d => d + p ∈ S)) := by
      intro k hk
      simp only [hA, Finset.mem_filter, Finset.mem_range, Finset.mem_coe] at hk
      obtain ⟨hklt, hfkS, hfk1S⟩ := hk
      simp only [Finset.mem_coe, Finset.mem_filter]
      refine ⟨hfkS, ?_⟩
      show f k + p ∈ S
      rw [← hf_succ k]
      exact hfk1S
    have hinj : Set.InjOn (fun k => f k) ↑A := fun a _ b _ h => hf_inj h
    exact Finset.card_le_card_of_injOn _ hmaps hinj
  omega

private lemma count_nondiv (p d0 n b : ℕ) (hp : 0 < p) (S : Finset ℕ)
    (hSL : (S \ (Finset.range n).image (fun k => d0 + k * p)).card ≤ b)
    (j : ℕ) (hj : 0 < j) (hnd : ¬ p ∣ j) :
    (S.filter (fun d => d + j ∈ S)).card ≤ 2 * b := by
  classical
  set f : ℕ → ℕ := fun k => d0 + k * p with hf
  set L : Finset ℕ := (Finset.range n).image f with hL
  have hLdef : L = (Finset.range n).image (fun k => d0 + k * p) := by rw [hL, hf]
  have hSL' : (S \ L).card ≤ b := by rwa [hLdef]
  have hf_inj : Function.Injective f := by
    intro a b hab
    simp only [hf] at hab
    have h1 : a * p = b * p := by omega
    exact Nat.mul_right_cancel hp h1
  set E : Finset ℕ := S.filter (fun d => d + j ∈ S) with hE
  set F : Finset ℕ := S \ L with hF
  have hFcard : F.card ≤ b := by
    have : F = S \ L := hF
    rw [this]
    exact hSL'
  have hsub : E ⊆ F ∪ F.image (fun x => x - j) := by
    intro d hd
    simp only [hE, Finset.mem_filter] at hd
    obtain ⟨hdS, hdjS⟩ := hd
    by_cases hdF : d ∈ F
    · exact Finset.mem_union_left _ hdF
    · apply Finset.mem_union_right
      have hdL : d ∈ L := by
        by_contra hnot
        exact hdF (Finset.mem_sdiff.mpr ⟨hdS, hnot⟩)
      have hdjL : d + j ∉ L := by
        intro hmem
        rw [hL] at hdL hmem
        obtain ⟨k, hk, hfk⟩ := Finset.mem_image.mp hdL
        obtain ⟨k', hk', hfk'⟩ := Finset.mem_image.mp hmem
        have hfk'' : f k = f k' - j := by omega
        have hlt : k < k' := by
          by_contra hnot
          have hkle : k' ≤ k := by omega
          have hmul : k' * p ≤ k * p := Nat.mul_le_mul_right p hkle
          simp only [hf] at hfk hfk'
          omega
        have hk'e : k' = k + (k' - k) := by omega
        have hmul : (k' - k) * p = j := by
          simp only [hf] at hfk hfk'
          rw [hk'e] at hfk'
          have hexp : (k + (k' - k)) * p = k * p + (k' - k) * p := by ring
          rw [hexp] at hfk'
          omega
        exact hnd ⟨k' - k, by rw [← hmul, Nat.mul_comm]⟩
      have hdjF : d + j ∈ F := Finset.mem_sdiff.mpr ⟨hdjS, hdjL⟩
      exact Finset.mem_image.mpr ⟨d + j, hdjF, by omega⟩
  calc E.card ≤ (F ∪ F.image (fun x => x - j)).card := Finset.card_le_card hsub
    _ ≤ F.card + (F.image (fun x => x - j)).card := Finset.card_union_le _ _
    _ ≤ F.card + F.card := by
        have h := Finset.card_image_le (s := F) (f := fun x => x - j)
        omega
    _ ≤ 2 * b := by omega

end ImageCorruptedLagsAux

theorem Conjectures.Collatz.ImageCorruptedLags : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; ∀ t x y H b : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range H → (let L := (Finset.range H).filter (fun d => V (t + d) x = V t y); let c : ℕ → ℕ := fun j => (S.filter (fun d => d + j ∈ S)).card; (S \ L).card ≤ b → 1 + 2 * (L \ S).card + 2 * b < L.card → ∃ p : ℕ, 0 < p ∧ V p (V t y) = V t y ∧ (∀ j : ℕ, 0 < j → j < p → V j (V t y) ≠ V t y) ∧ 2 * b < c p ∧ (∀ j : ℕ, 0 < j → 2 * b < c j → p ∣ j)))) := by
  classical
  intro T V t x y H b S hS L c hSL hcard
  have V0 : ∀ x : ℕ, V 0 x = x := fun _ => rfl
  have Vs : ∀ k x : ℕ, V (k + 1) x = T (V k x) := fun _ _ => rfl
  have Vadd : ∀ a b x : ℕ, V (a + b) x = V a (V b x) := by
    intro a
    induction a with
    | zero =>
      intro b x
      rw [Nat.zero_add]
      exact (V0 (V b x)).symm
    | succ a ih =>
      intro b x
      have h1 : V (a + 1 + b) x = T (V (a + b) x) := by
        rw [show a + 1 + b = (a + b) + 1 from by omega]
      rw [h1, Vs, ih]
  set z : ℕ := V t y with hz
  have hLmem : ∀ d, d ∈ L ↔ d < H ∧ V (t + d) x = z := by
    intro d
    constructor
    · intro hd
      have h1 := Finset.mem_filter.mp hd
      exact ⟨Finset.mem_range.mp h1.1, by rw [hz]; exact h1.2⟩
    · rintro ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, by rw [hz] at h2; exact h2⟩
  have hn2 : 2 ≤ L.card := by omega
  have hLne : L.Nonempty := Finset.card_pos.mp (by omega : 0 < L.card)
  set d0 : ℕ := L.min' hLne with hd0
  have hd0mem : d0 ∈ L := Finset.min'_mem L hLne
  have hd0le : ∀ d ∈ L, d0 ≤ d := fun d hd => Finset.min'_le L d hd
  have hex_d1 : ∃ d1 ∈ L, d0 < d1 := by
    by_contra h
    have hle : ∀ d ∈ L, d ≤ d0 := by
      intro d hd
      by_contra hlt
      exact h ⟨d, hd, by omega⟩
    have hsub : L ⊆ {d0} := by
      intro d hd
      have h1 := hle d hd
      have h2 := hd0le d hd
      exact Finset.mem_singleton.mpr (le_antisymm h1 h2)
    have hc := Finset.card_le_card hsub
    simp at hc
    omega
  obtain ⟨d1, hd1L, hd1gt⟩ := hex_d1
  have key : ∀ d d', d ∈ L → d' ∈ L → d < d' → V (d' - d) z = z := by
    intro d d' hd hd' hlt
    have h1 : V (t + d') x = z := ((hLmem d').mp hd').2
    have h2 : V (t + d) x = z := ((hLmem d).mp hd).2
    have h3 : V (t + d') x = V (d' - d) (V (t + d) x) := by
      rw [← Vadd]
      congr 1
      omega
    rw [h3, h2] at h1
    exact h1
  have hper_exists : ∃ j, 0 < j ∧ V j z = z :=
    ⟨d1 - d0, by omega, key d0 d1 hd0mem hd1L hd1gt⟩
  set p : ℕ := Nat.find hper_exists with hpdef
  have hp_pos : 0 < p := (Nat.find_spec hper_exists).1
  have hp_z : V p z = z := (Nat.find_spec hper_exists).2
  have hp_min : ∀ j, 0 < j → j < p → V j z ≠ z := by
    intro j hj hjp hV
    exact Nat.find_min hper_exists hjp ⟨hj, hV⟩
  have hkp : ∀ k, V (k * p) z = z := by
    intro k
    induction k with
    | zero => simpa using V0 z
    | succ k ih =>
      have h : (k + 1) * p = k * p + p := by ring
      rw [h, Vadd, hp_z]
      exact ih
  have hperiod_dvd : ∀ j, 0 < j → V j z = z → p ∣ j := by
    intro j hj hVj
    have hjqr : j = (j / p) * p + j % p := by
      have h := Nat.div_add_mod j p
      rw [Nat.mul_comm p (j / p)] at h
      exact h.symm
    have hVr : V (j % p) z = z := by
      have h1 : j = (j % p) + (j / p) * p := by omega
      have h2 := hVj
      rw [h1, Vadd, hkp (j / p)] at h2
      exact h2
    have hr0 : j % p = 0 := by
      by_contra hne
      exact hp_min (j % p) (Nat.pos_of_ne_zero hne) (Nat.mod_lt j hp_pos) hVr
    refine ⟨j / p, ?_⟩
    calc j = (j / p) * p + j % p := hjqr
      _ = (j / p) * p := by rw [hr0, add_zero]
      _ = p * (j / p) := Nat.mul_comm _ _
  set f : ℕ → ℕ := fun k => d0 + k * p with hf
  have hf_inj : Function.Injective f := by
    intro a b hab
    simp only [hf] at hab
    have h1 : a * p = b * p := by omega
    exact Nat.mul_right_cancel hp_pos h1
  have hf_lt : ∀ a b, a < b → f a < f b := by
    intro a b hab
    simp only [hf]
    have h1 : a * p < b * p := Nat.mul_lt_mul_of_pos_right hab hp_pos
    omega
  have hL_rep : ∀ d ∈ L, ∃ k, d = f k := by
    intro d hd
    have hd0le' : d0 ≤ d := hd0le d hd
    by_cases heq : d = d0
    · exact ⟨0, by rw [heq, hf]; simp⟩
    · have hgt : d0 < d := lt_of_le_of_ne hd0le' (Ne.symm heq)
      have hVez : V (d - d0) z = z := key d0 d hd0mem hd hgt
      have hdd : 0 < d - d0 := by omega
      obtain ⟨c, hc⟩ := hperiod_dvd (d - d0) hdd hVez
      refine ⟨c, ?_⟩
      simp only [hf]
      have hd' : d = d0 + (d - d0) := by omega
      rw [hd', hc, Nat.mul_comm]
  have hf_mem : ∀ k, f k < H → f k ∈ L := by
    intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ?_⟩
    have htf : t + f k = k * p + (t + d0) := by simp only [hf]; omega
    have hd0v : V (t + d0) x = z := ((hLmem d0).mp hd0mem).2
    rw [htf, Vadd, hd0v]
    exact hkp k
  set K : Finset ℕ := (Finset.range H).filter (fun k => f k < H) with hK
  have himg : K.image f = L := by
    apply Finset.Subset.antisymm
    · intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      simp only [hK, Finset.mem_filter, Finset.mem_range] at hk
      exact hf_mem k hk.2
    · intro d hd
      obtain ⟨k, hk⟩ := hL_rep d hd
      have hfkH : f k < H := by
        rw [← hk]; exact ((hLmem d).mp hd).1
      have hkH : k < H := by
        have h1 : k ≤ k * p := Nat.le_mul_of_pos_right k hp_pos
        have h2 : k ≤ f k := by simp only [hf]; omega
        omega
      exact Finset.mem_image.mpr ⟨k, by simp only [hK, Finset.mem_filter, Finset.mem_range]; exact ⟨hkH, hfkH⟩, hk.symm⟩
  have hKcard : K.card = L.card := by
    have hcard' := Finset.card_image_of_injOn (s := K) (f := f) (fun a _ b _ h => hf_inj h)
    rw [himg] at hcard'
    exact hcard'.symm
  have hKrange : K = Finset.range L.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      simp only [hK, Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hkH, hfkH⟩ := hk
      have hdown : ∀ j, j < k → j ∈ K := by
        intro j hj
        have h1 : f j < f k := hf_lt j k hj
        have h2 : j ≤ f j := by
          simp only [hf]
          have := Nat.le_mul_of_pos_right j hp_pos
          omega
        simp only [hK, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega⟩
      have hsub : Finset.range (k + 1) ⊆ K := by
        intro j hj
        simp only [Finset.mem_range] at hj
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
        · exact hdown j hlt
        · rw [heq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkH, hfkH⟩
      have hcardle := Finset.card_le_card hsub
      rw [Finset.card_range, hKcard] at hcardle
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.card_range, hKcard]
  have hLeq : L = (Finset.range L.card).image f := by
    rw [← hKrange]
    exact himg.symm
  have hSL' : (S \ (Finset.range L.card).image f).card ≤ b := by
    rw [← hLeq]
    exact hSL
  have hcard' : 1 + 2 * ((Finset.range L.card).image f \ S).card + 2 * b < L.card := by
    rw [← hLeq]
    exact hcard
  have hSL'' : (S \ (Finset.range L.card).image (fun k => d0 + k * p)).card ≤ b := by
    simpa only [hf] using hSL'
  have hcard'' : 1 + 2 * ((Finset.range L.card).image (fun k => d0 + k * p) \ S).card + 2 * b < L.card := by
    simpa only [hf] using hcard'
  have hcp : 2 * b < c p := by
    have h := ImageCorruptedLagsAux.count_step p d0 L.card b hp_pos S hSL'' hcard''
    simpa [c] using h
  have hdiv : ∀ j : ℕ, 0 < j → 2 * b < c j → p ∣ j := by
    intro j hj hcj
    by_contra hnd
    have hle := ImageCorruptedLagsAux.count_nondiv p d0 L.card b hp_pos S hSL'' j hj hnd
    have hle' : c j ≤ 2 * b := by simpa [c] using hle
    omega
  refine ⟨p, hp_pos, hp_z, hp_min, hcp, hdiv⟩
