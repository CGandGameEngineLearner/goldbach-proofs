import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic

private lemma pair_card_mul_two {V : Type} [DecidableEq V] (A : Finset V) :
    2 * (A.powersetCard 2).card = A.card * (A.card - 1) := by
  rw [Finset.card_powersetCard, Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self A.card).two_dvd

private lemma sum_common_neighbors {V : Type} [DecidableEq V]
    (W : Finset V) (N : V → Finset V) (d : ℕ)
    (hreg : ∀ i ∈ W, N i ⊆ W ∧ i ∉ N i ∧ (N i).card = d)
    (hsym : ∀ i ∈ W, ∀ j ∈ N i, i ∈ N j) :
    ∑ i ∈ W, ∑ j ∈ W, (N i ∩ N j).card = W.card * d * d := by
  have hcard : ∀ i ∈ W, ∀ j ∈ W,
      (N i ∩ N j).card = ∑ k ∈ W, if k ∈ N i ∧ k ∈ N j then 1 else 0 := by
    intro i hi j _
    rw [← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl), mul_one]
    congr 1
    ext k
    simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨hki, hkj⟩
      exact ⟨(hreg i hi).1 hki, hki, hkj⟩
    · rintro ⟨_, hki, hkj⟩
      exact ⟨hki, hkj⟩
  calc
    ∑ i ∈ W, ∑ j ∈ W, (N i ∩ N j).card
        = ∑ i ∈ W, ∑ j ∈ W, ∑ k ∈ W, if k ∈ N i ∧ k ∈ N j then 1 else 0 := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
          exact hcard i hi j hj
    _ = ∑ i ∈ W, ∑ k ∈ W, ∑ j ∈ W, if k ∈ N i ∧ k ∈ N j then 1 else 0 := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k ∈ W, ∑ i ∈ W, ∑ j ∈ W, if k ∈ N i ∧ k ∈ N j then 1 else 0 := Finset.sum_comm
    _ = ∑ k ∈ W, ∑ i ∈ W, ∑ j ∈ W, if i ∈ N k ∧ j ∈ N k then 1 else 0 := by
          refine Finset.sum_congr rfl fun k hk =>
            Finset.sum_congr rfl fun i hi =>
              Finset.sum_congr rfl fun j hj => ?_
          have hiff : (k ∈ N i ∧ k ∈ N j) ↔ (i ∈ N k ∧ j ∈ N k) :=
            ⟨fun ⟨h1, h2⟩ => ⟨hsym i hi k h1, hsym j hj k h2⟩,
             fun ⟨h1, h2⟩ => ⟨hsym k hk i h1, hsym k hk j h2⟩⟩
          simp [hiff]
    _ = ∑ k ∈ W, (d * d) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hsub : N k ⊆ W := (hreg k hk).1
          have hdk : (N k).card = d := (hreg k hk).2.2
          have hfilt : W.filter (fun j => j ∈ N k) = N k := by
            ext j
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
          have hinner : ∀ i ∈ W,
              ∑ j ∈ W, (if i ∈ N k ∧ j ∈ N k then 1 else 0) = if i ∈ N k then d else 0 := by
            intro i _
            by_cases hik : i ∈ N k
            · simp only [hik, true_and, ↓reduceIte, ← Finset.sum_filter]
              rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one, hfilt, hdk]
            · simp [hik]
          calc
            ∑ i ∈ W, ∑ j ∈ W, (if i ∈ N k ∧ j ∈ N k then 1 else 0)
                = ∑ i ∈ W, (if i ∈ N k then d else 0) :=
                  Finset.sum_congr rfl hinner
            _ = (W.filter (fun i => i ∈ N k)).card * d := by
                  rw [← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl)]
            _ = d * d := by rw [hfilt, hdk]
    _ = W.card * d * d := by
          rw [Finset.sum_const_nat (fun _ _ => rfl), mul_assoc]

private lemma four_cycles_through_eq {V : Type} [DecidableEq V]
    (W : Finset V) (N : V → Finset V)
    (hreg : ∀ i ∈ W, N i ⊆ W ∧ i ∉ N i)
    (htri : ∀ i ∈ W, ∀ j ∈ N i, i ∈ N j ∧ Disjoint (N i) (N j))
    (i : V) (hi : i ∈ W) :
    (((W.powersetCard 4).filter fun S => ∀ x ∈ S, (N x ∩ S).card = 2).filter fun S => i ∈ S).card =
      ∑ j ∈ W.erase i, ((N i ∩ N j).powersetCard 2).card := by
  let C := (W.powersetCard 4).filter fun S => ∀ x ∈ S, (N x ∩ S).card = 2
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij
    (fun p _ => insert i (insert p.1 p.2))
    ?_ ?_ ?_
  · rintro ⟨j, T⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨hji, hjW⟩, hTsub, hTcard⟩
    have hTni : T ⊆ N i := fun x hx => (Finset.mem_inter.mp (hTsub hx)).1
    have hTnj : T ⊆ N j := fun x hx => (Finset.mem_inter.mp (hTsub hx)).2
    have hiT : i ∉ T := fun h => (hreg i hi).2 (hTni h)
    have hjT : j ∉ T := fun h => (hreg j hjW).2 (hTnj h)
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hj_not_ni : j ∉ N i := by
      intro hjni
      rcases hTne with ⟨k, hk⟩
      exact Finset.disjoint_left.mp (htri i hi j hjni).2 (hTni hk) (hTnj hk)
    have hi_not_nj : i ∉ N j := fun hinj => hj_not_ni (htri j hjW i hinj).1
    have hSsub : insert i (insert j T) ⊆ W := by
      intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxT
      · exact hi
      · exact hjW
      · exact (hreg i hi).1 (hTni hxT)
    have hScard : (insert i (insert j T)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hji.symm, hiT]),
          Finset.card_insert_of_notMem hjT, hTcard]
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
    refine ⟨⟨hSsub, hScard⟩, ?_⟩
    intro x hx
    rcases hx with hxi | hxj | hxT
    · rw [hxi]
      have hEq : N i ∩ insert i (insert j T) = T := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hy, hyi | hyj | hyT⟩
          · exact absurd (hyi ▸ hy) (hreg i hi).2
          · exact absurd (hyj ▸ hy) hj_not_ni
          · exact hyT
        · intro hyT
          exact ⟨hTni hyT, Or.inr (Or.inr hyT)⟩
      rw [hEq, hTcard]
    · rw [hxj]
      have hEq : N j ∩ insert i (insert j T) = T := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hy, hyi | hyj | hyT⟩
          · exact absurd (hyi ▸ hy) hi_not_nj
          · exact absurd (hyj ▸ hy) (hreg j hjW).2
          · exact hyT
        · intro hyT
          exact ⟨hTnj hyT, Or.inr (Or.inr hyT)⟩
      rw [hEq, hTcard]
    · have hxni : x ∈ N i := hTni hxT
      have hxnj : x ∈ N j := hTnj hxT
      have hEq : N x ∩ insert i (insert j T) = {i, j} := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hy, hyi | hyj | hyT⟩
          · exact Or.inl hyi
          · exact Or.inr hyj
          · exfalso
            exact Finset.disjoint_left.mp (htri i hi x hxni).2 (hTni hyT) hy
        · rintro (hyi | hyj)
          · exact ⟨hyi ▸ (htri i hi x hxni).1, Or.inl hyi⟩
          · exact ⟨hyj ▸ (htri j hjW x hxnj).1, Or.inr (Or.inl hyj)⟩
      rw [hEq, Finset.card_pair hji.symm]
  · rintro ⟨j₁, T₁⟩ hp₁ ⟨j₂, T₂⟩ hp₂ hEq
    simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_powersetCard] at hp₁ hp₂
    rcases hp₁ with ⟨⟨hj₁i, hj₁W⟩, hT₁sub, hT₁card⟩
    rcases hp₂ with ⟨⟨hj₂i, hj₂W⟩, hT₂sub, hT₂card⟩
    have hT₁ni : T₁ ⊆ N i := fun x hx => (Finset.mem_inter.mp (hT₁sub hx)).1
    have hT₁nj : T₁ ⊆ N j₁ := fun x hx => (Finset.mem_inter.mp (hT₁sub hx)).2
    have hT₂ni : T₂ ⊆ N i := fun x hx => (Finset.mem_inter.mp (hT₂sub hx)).1
    have hT₂nj : T₂ ⊆ N j₂ := fun x hx => (Finset.mem_inter.mp (hT₂sub hx)).2
    have hj₁_not_ni : j₁ ∉ N i := by
      intro h
      rcases Finset.card_pos.mp (by omega : 0 < T₁.card) with ⟨k, hk⟩
      exact Finset.disjoint_left.mp (htri i hi j₁ h).2 (hT₁ni hk) (hT₁nj hk)
    have hj₂_not_ni : j₂ ∉ N i := by
      intro h
      rcases Finset.card_pos.mp (by omega : 0 < T₂.card) with ⟨k, hk⟩
      exact Finset.disjoint_left.mp (htri i hi j₂ h).2 (hT₂ni hk) (hT₂nj hk)
    have hrec : ∀ j T, T ⊆ N i → j ∉ N i → N i ∩ insert i (insert j T) = T := by
      intro j T hTsub hjni
      ext y
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hy, hyi | hyj | hyT⟩
        · exact absurd (hyi ▸ hy) (hreg i hi).2
        · exact absurd (hyj ▸ hy) hjni
        · exact hyT
      · intro hyT
        exact ⟨hTsub hyT, Or.inr (Or.inr hyT)⟩
    have hT_eq : T₁ = T₂ := by
      calc
        T₁ = N i ∩ insert i (insert j₁ T₁) := (hrec j₁ T₁ hT₁ni hj₁_not_ni).symm
        _ = N i ∩ insert i (insert j₂ T₂) := by rw [hEq]
        _ = T₂ := hrec j₂ T₂ hT₂ni hj₂_not_ni
    have hj₁_not_T₂ : j₁ ∉ T₂ := by
      rw [← hT_eq]
      exact fun h => (hreg j₁ hj₁W).2 (hT₁nj h)
    have hj₁_mem : j₁ ∈ insert i (insert j₂ T₂) := by
      rw [← hEq]; simp
    have hj_eq : j₁ = j₂ := by
      simp only [Finset.mem_insert] at hj₁_mem
      rcases hj₁_mem with h | h | h
      · exact absurd h hj₁i
      · exact h
      · exact absurd h hj₁_not_T₂
    subst hj_eq
    subst hT_eq
    rfl
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS
    rcases hS with ⟨⟨⟨hSsub, hScard⟩, hdeg⟩, hiS⟩
    let T := N i ∩ S
    have hTcard : T.card = 2 := hdeg i hiS
    have hiT : i ∉ T := fun h => (hreg i hi).2 (Finset.mem_inter.mp h).1
    have hsub3 : insert i T ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact hiS
      · exact (Finset.mem_inter.mp hxT).2
    have hcard3 : (insert i T).card = 3 := by
      rw [Finset.card_insert_of_notMem hiT, hTcard]
    have hsdiff_card : (S \ insert i T).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card hsub3
      omega
    rcases Finset.card_eq_one.mp hsdiff_card with ⟨j, hjEq⟩
    have hj_sdiff : j ∈ S \ insert i T := by rw [hjEq]; simp
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hj_sdiff
    rcases hj_sdiff with ⟨hjS, hji, hjT⟩
    have hjW : j ∈ W := hSsub hjS
    have hj_not_ni : j ∉ N i := fun h => hjT (Finset.mem_inter.mpr ⟨h, hjS⟩)
    have hSequ : insert i (insert j T) = S := by
      ext x
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | rfl | hxT)
        · exact hiS
        · exact hjS
        · exact (Finset.mem_inter.mp hxT).2
      · intro hxS
        by_cases hx : x ∈ insert i T
        · rcases Finset.mem_insert.mp hx with rfl | hxT
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hxT)
        · have hx' : x ∈ S \ insert i T := Finset.mem_sdiff.mpr ⟨hxS, hx⟩
          rw [hjEq, Finset.mem_singleton] at hx'
          exact Or.inr (Or.inl hx')
    have hNjS_sub : N j ∩ S ⊆ T := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxnj, hxS⟩
      rw [← hSequ, Finset.mem_insert, Finset.mem_insert] at hxS
      rcases hxS with hxi | hxj | hxT
      · rw [hxi] at hxnj
        exact absurd (htri j hjW i hxnj).1 hj_not_ni
      · rw [hxj] at hxnj
        exact absurd hxnj (hreg j hjW).2
      · exact hxT
    have hNjS_eq : N j ∩ S = T :=
      Finset.eq_of_subset_of_card_le hNjS_sub (by rw [hdeg j hjS, hTcard])
    have hTsub : T ⊆ N i ∩ N j := by
      intro x hxT
      refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxT).1, ?_⟩
      rw [← hNjS_eq] at hxT
      exact (Finset.mem_inter.mp hxT).1
    refine ⟨⟨j, T⟩, ?_, hSequ⟩
    simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_powersetCard]
    exact ⟨⟨hji, hjW⟩, hTsub, hTcard⟩

theorem Conjectures.Erdos.Hgt2FourCycleDefect : (∀ (V : Type) [DecidableEq V] (W : Finset V) (N : V → Finset V) (d : ℕ),
  (∀ i ∈ W, N i ⊆ W ∧ i ∉ N i ∧ (N i).card=d) →
  (∀ i ∈ W, ∀ j ∈ N i, i ∈ N j ∧ Disjoint (N i) (N j)) →
  let C := (W.powersetCard 4).filter fun S => ∀ i ∈ S, (N i ∩ S).card=2
  let m := fun i j => (N i ∩ N j).card
  8*C.card + (∑ i ∈ W, ∑ j ∈ W, m i j * (d - m i j)) =
    W.card * d * (d-1)^2) := by
  intro V _ W N d hreg htri
  dsimp only
  set C := (W.powersetCard 4).filter fun S => ∀ i ∈ S, (N i ∩ S).card = 2
  set m : V → V → ℕ := fun i j => (N i ∩ N j).card
  by_cases hd : d = 0
  · subst hd
    have hC0 : C.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS hdeg
      rw [Finset.mem_powersetCard] at hS
      rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨i, hiS⟩
      have hiW : i ∈ W := hS.1 hiS
      have hNi0 : N i = ∅ := Finset.card_eq_zero.mp (hreg i hiW).2.2
      have := hdeg i hiS
      simp [hNi0] at this
    simp [hC0]
  · have hsum_m : ∑ i ∈ W, ∑ j ∈ W, m i j = W.card * d * d :=
      sum_common_neighbors W N d hreg (fun i hi j hj => (htri i hi j hj).1)
    have hsplit_term : ∀ i ∈ W, ∀ j ∈ W,
        m i j * (d - m i j) + m i j * (m i j - 1) = m i j * (d - 1) := by
      intro i hi j _
      have hle : m i j ≤ d := by
        calc
          (N i ∩ N j).card ≤ (N i).card := Finset.card_le_card Finset.inter_subset_left
          _ = d := (hreg i hi).2.2
      rw [← mul_add]
      by_cases hm0 : m i j = 0
      · simp [hm0]
      · congr 1
        omega
    have hsum_rel :
        (∑ i ∈ W, ∑ j ∈ W, m i j * (d - m i j)) +
          (∑ i ∈ W, ∑ j ∈ W, m i j * (m i j - 1)) = W.card * d * d * (d - 1) := by
      calc
        (∑ i ∈ W, ∑ j ∈ W, m i j * (d - m i j)) +
            (∑ i ∈ W, ∑ j ∈ W, m i j * (m i j - 1))
            = ∑ i ∈ W, ((∑ j ∈ W, m i j * (d - m i j)) +
                (∑ j ∈ W, m i j * (m i j - 1))) := (Finset.sum_add_distrib).symm
        _ = ∑ i ∈ W, ∑ j ∈ W, (m i j * (d - m i j) + m i j * (m i j - 1)) :=
              Finset.sum_congr rfl fun _ _ => (Finset.sum_add_distrib).symm
        _ = ∑ i ∈ W, ∑ j ∈ W, m i j * (d - 1) :=
              Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsplit_term i hi j hj
        _ = ∑ i ∈ W, (∑ j ∈ W, m i j) * (d - 1) :=
              Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm
        _ = (∑ i ∈ W, ∑ j ∈ W, m i j) * (d - 1) := (Finset.sum_mul ..).symm
        _ = W.card * d * d * (d - 1) := by rw [hsum_m]
    have hdiag_split :
        ∑ i ∈ W, ∑ j ∈ W, m i j * (m i j - 1) =
          (∑ i ∈ W, ∑ j ∈ W.erase i, m i j * (m i j - 1)) + W.card * (d * (d - 1)) := by
      calc
        ∑ i ∈ W, ∑ j ∈ W, m i j * (m i j - 1)
            = ∑ i ∈ W, ((∑ j ∈ W.erase i, m i j * (m i j - 1)) + d * (d - 1)) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have h := (Finset.sum_erase_add W (fun j => m i j * (m i j - 1)) hi).symm
              rw [h]
              congr 1
              have hmii : m i i = d := by
                show (N i ∩ N i).card = d
                rw [Finset.inter_self, (hreg i hi).2.2]
              rw [hmii]
        _ = (∑ i ∈ W, ∑ j ∈ W.erase i, m i j * (m i j - 1)) + ∑ _i ∈ W, d * (d - 1) :=
              Finset.sum_add_distrib
        _ = (∑ i ∈ W, ∑ j ∈ W.erase i, m i j * (m i j - 1)) + W.card * (d * (d - 1)) := by
              rw [Finset.sum_const_nat (fun _ _ => rfl)]
    have hfour_sum : 4 * C.card = ∑ i ∈ W, (C.filter fun S => i ∈ S).card := by
      have h1 : 4 * C.card = ∑ S ∈ C, S.card := by
        calc
          4 * C.card = C.card * 4 := mul_comm ..
          _ = ∑ _S ∈ C, 4 := (Finset.sum_const_nat (fun _ _ => rfl)).symm
          _ = ∑ S ∈ C, S.card := by
                refine Finset.sum_congr rfl fun S hS => ?_
                exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2.symm
      rw [h1]
      calc
        ∑ S ∈ C, S.card
            = ∑ S ∈ C, ∑ i ∈ W, if i ∈ S then 1 else 0 := by
              refine Finset.sum_congr rfl fun S hS => ?_
              have hSsub : S ⊆ W := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
              rw [← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl), mul_one]
              congr 1
              ext i; simp only [Finset.mem_filter]
              exact ⟨fun h => ⟨hSsub h, h⟩, fun h => h.2⟩
        _ = ∑ i ∈ W, ∑ S ∈ C, if i ∈ S then 1 else 0 := Finset.sum_comm
        _ = ∑ i ∈ W, (C.filter fun S => i ∈ S).card := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl), mul_one]
    have h8C : 8 * C.card = ∑ i ∈ W, ∑ j ∈ W.erase i, m i j * (m i j - 1) := by
      calc
        8 * C.card = 2 * (4 * C.card) := by omega
        _ = 2 * ∑ i ∈ W, (C.filter fun S => i ∈ S).card := by rw [hfour_sum]
        _ = ∑ i ∈ W, 2 * (C.filter fun S => i ∈ S).card := Finset.mul_sum ..
        _ = ∑ i ∈ W, 2 * ∑ j ∈ W.erase i, ((N i ∩ N j).powersetCard 2).card := by
              refine Finset.sum_congr rfl fun i hi => ?_
              congr 1
              exact four_cycles_through_eq W N (fun x hx => ⟨(hreg x hx).1, (hreg x hx).2.1⟩) htri i hi
        _ = ∑ i ∈ W, ∑ j ∈ W.erase i, m i j * (m i j - 1) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => pair_card_mul_two (N i ∩ N j)
    have hR : W.card * d * (d - 1) ^ 2 + W.card * (d * (d - 1)) = W.card * d * d * (d - 1) := by
      have hd1 : (d - 1) + 1 = d := Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)
      calc
        W.card * d * (d - 1) ^ 2 + W.card * (d * (d - 1))
            = W.card * d * (d - 1) * (d - 1) + W.card * d * (d - 1) * 1 := by
              rw [sq, mul_assoc (W.card * d), mul_one, mul_assoc W.card d (d - 1)]
        _ = W.card * d * (d - 1) * ((d - 1) + 1) := (mul_add ..).symm
        _ = W.card * d * (d - 1) * d := by rw [hd1]
        _ = W.card * d * d * (d - 1) := by
              rw [mul_assoc (W.card * d) (d - 1) d, mul_comm (d - 1) d,
                  ← mul_assoc (W.card * d) d (d - 1)]
    have h8C' : ∑ i ∈ W, ∑ j ∈ W, m i j * (m i j - 1) = 8 * C.card + W.card * (d * (d - 1)) := by
      rw [hdiag_split, ← h8C]
    rw [h8C', ← hR] at hsum_rel
    change 8 * C.card + ∑ i ∈ W, ∑ j ∈ W, m i j * (d - m i j) = W.card * d * (d - 1) ^ 2
    omega
