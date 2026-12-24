import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic

private lemma card_powersetCard_inter_eq {V : Type} [DecidableEq V]
    (W U S : Finset V) (m : ℕ) (hUW : U ⊆ W) (hSU : S ⊆ U) :
    ((W.powersetCard m).filter fun X => X ∩ U = S).card =
      if S.card ≤ m then (W \ U).card.choose (m - S.card) else 0 := by
  by_cases hm : S.card ≤ m
  · rw [ite_eq_left hm]
    have hEq : ((W.powersetCard m).filter fun X => X ∩ U = S) =
        ((W \ U).powersetCard (m - S.card)).image (fun T => S ∪ T) := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · rintro ⟨⟨hXW, hXcard⟩, hXU⟩
        refine ⟨X \ U, ⟨?_, ?_⟩, ?_⟩
        · intro v hv
          simp only [Finset.mem_sdiff] at hv ⊢
          exact ⟨hXW hv.1, hv.2⟩
        · have hdisj : Disjoint S (X \ U) := by
            rw [Finset.disjoint_left]
            intro v hvS hvXU
            exact (Finset.mem_sdiff.mp hvXU).2 (hSU hvS)
          have hUnion : S ∪ (X \ U) = X := by
            ext v
            simp only [Finset.mem_union, Finset.mem_sdiff, ← hXU, Finset.mem_inter]
            tauto
          have hadd : S.card + (X \ U).card = m := by
            rw [← Finset.card_union_of_disjoint hdisj, hUnion, hXcard]
          omega
        · ext v
          simp only [Finset.mem_union, Finset.mem_sdiff, ← hXU, Finset.mem_inter]
          tauto
      · rintro ⟨T, ⟨hTWU, hTcard⟩, rfl⟩
        have hdisj : Disjoint S T := by
          rw [Finset.disjoint_left]
          intro v hvS hvT
          exact (Finset.mem_sdiff.mp (hTWU hvT)).2 (hSU hvS)
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro v hv
          rcases Finset.mem_union.mp hv with hvS | hvT
          · exact hUW (hSU hvS)
          · exact (Finset.mem_sdiff.mp (hTWU hvT)).1
        · rw [Finset.card_union_of_disjoint hdisj, hTcard]
          omega
        · ext v
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hvS | hvT, hvU⟩
            · exact hvS
            · exact ((Finset.mem_sdiff.mp (hTWU hvT)).2 hvU).elim
          · intro hvS
            exact ⟨Or.inl hvS, hSU hvS⟩
    rw [hEq, Finset.card_image_of_injOn]
    · exact Finset.card_powersetCard (m - S.card) (W \ U)
    · intro T₁ hT₁ T₂ hT₂ hEqU
      have hT₁' : T₁ ⊆ W \ U := (Finset.mem_powersetCard.mp hT₁).1
      have hT₂' : T₂ ⊆ W \ U := (Finset.mem_powersetCard.mp hT₂).1
      ext v
      have hmem := Finset.ext_iff.mp hEqU v
      simp only [Finset.mem_union] at hmem
      constructor
      · intro hv
        have hvnotS : v ∉ S := fun hvS => (Finset.mem_sdiff.mp (hT₁' hv)).2 (hSU hvS)
        exact (hmem.mp (Or.inr hv)).resolve_left hvnotS
      · intro hv
        have hvnotS : v ∉ S := fun hvS => (Finset.mem_sdiff.mp (hT₂' hv)).2 (hSU hvS)
        exact (hmem.mpr (Or.inr hv)).resolve_left hvnotS
  · rw [ite_eq_right hm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro X hX hXU
    have hXcard : X.card = m := (Finset.mem_powersetCard.mp hX).2
    have hSX : S ⊆ X := by rw [← hXU]; exact Finset.inter_subset_left
    exact hm (hXcard ▸ Finset.card_le_card hSX)

private lemma card_pair_image_eq {V : Type} [DecidableEq V]
    (P Q : Finset V) (hPQ : Disjoint P Q) :
    ((P ×ˢ Q).image fun p => ({p.1, p.2} : Finset V)).card = P.card * Q.card := by
  rw [Finset.card_image_of_injOn, Finset.card_product]
  intro p hp q hq heq
  dsimp only at heq
  simp only [Finset.mem_coe, Finset.mem_product] at hp hq
  have hp1 : p.1 ∈ ({q.1, q.2} : Finset V) := by rw [← heq]; simp
  have hp2 : p.2 ∈ ({q.1, q.2} : Finset V) := by rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
  have h1 : p.1 = q.1 := hp1.resolve_right fun h =>
    Finset.disjoint_left.mp hPQ hp.1 (h ▸ hq.2)
  have h2 : p.2 = q.2 := hp2.resolve_left fun h =>
    Finset.disjoint_left.mp hPQ (h ▸ hq.1) hp.2
  exact Prod.ext h1 h2

private lemma card_triple_image_eq {V : Type} [DecidableEq V]
    (P Q R : Finset V) (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R) :
    ((P ×ˢ Q ×ˢ R).image fun p => ({p.1, p.2.1, p.2.2} : Finset V)).card =
      P.card * Q.card * R.card := by
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product, mul_assoc]
  intro p hp q hq heq
  dsimp only at heq
  simp only [Finset.mem_coe, Finset.mem_product] at hp hq
  have hp1 : p.1 ∈ ({q.1, q.2.1, q.2.2} : Finset V) := by rw [← heq]; simp
  have hp2 : p.2.1 ∈ ({q.1, q.2.1, q.2.2} : Finset V) := by rw [← heq]; simp
  have hp3 : p.2.2 ∈ ({q.1, q.2.1, q.2.2} : Finset V) := by rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2 hp3
  have h1 : p.1 = q.1 := by
    rcases hp1 with h | h | h
    · exact h
    · exact (Finset.disjoint_left.mp hPQ hp.1 (h ▸ hq.2.1)).elim
    · exact (Finset.disjoint_left.mp hPR hp.1 (h ▸ hq.2.2)).elim
  have h2 : p.2.1 = q.2.1 := by
    rcases hp2 with h | h | h
    · exact (Finset.disjoint_left.mp hPQ (h ▸ hq.1) hp.2.1).elim
    · exact h
    · exact (Finset.disjoint_left.mp hQR hp.2.1 (h ▸ hq.2.2)).elim
  have h3 : p.2.2 = q.2.2 := by
    rcases hp3 with h | h | h
    · exact (Finset.disjoint_left.mp hPR (h ▸ hq.1) hp.2.2).elim
    · exact (Finset.disjoint_left.mp hQR (h ▸ hq.2.1) hp.2.2).elim
    · exact h
  exact Prod.ext h1 (Prod.ext h2 h3)

private lemma sum_choose_of_card_eq {V : Type}
    (F : Finset (Finset V)) (k n m : ℕ) (hcard : ∀ S ∈ F, S.card = k) :
    ∑ S ∈ F, (if S.card ≤ m then n.choose (m - S.card) else 0) =
      if k ≤ m then F.card * n.choose (m - k) else 0 := by
  have hcongr : ∑ S ∈ F, (if S.card ≤ m then n.choose (m - S.card) else 0) =
      ∑ _S ∈ F, (if k ≤ m then n.choose (m - k) else 0) :=
    Finset.sum_congr rfl fun S hS => by rw [hcard S hS]
  rw [hcongr, Finset.sum_const]
  by_cases h : k ≤ m <;> simp [h]

private lemma valid_triple_eq_union {V : Type} [DecidableEq V] (A B C : Finset V) :
    (A ∪ B ∪ C).powerset.filter
        (fun S => (A ∩ S).card = 1 ∧ (B ∩ S).card = 1 ∧ (C ∩ S).card = 1) =
      ((A ∩ B ∩ C).image fun x => ({x} : Finset V)) ∪
      ((((A ∩ B) \ C) ×ˢ (C \ (A ∪ B))).image fun p => ({p.1, p.2} : Finset V)) ∪
      ((((A ∩ C) \ B) ×ˢ (B \ (A ∪ C))).image fun p => ({p.1, p.2} : Finset V)) ∪
      ((((B ∩ C) \ A) ×ˢ (A \ (B ∪ C))).image fun p => ({p.1, p.2} : Finset V)) ∪
      (((A \ (B ∪ C)) ×ˢ (B \ (A ∪ C)) ×ˢ (C \ (A ∪ B))).image
        fun p => ({p.1, p.2.1, p.2.2} : Finset V)) := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_image,
    Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hSU, hA1, hB1, hC1⟩
    obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp hA1
    obtain ⟨y, hyEq⟩ := Finset.card_eq_one.mp hB1
    obtain ⟨z, hzEq⟩ := Finset.card_eq_one.mp hC1
    have hxAS : x ∈ A ∩ S := by rw [hxEq]; simp
    have hyBS : y ∈ B ∩ S := by rw [hyEq]; simp
    have hzCS : z ∈ C ∩ S := by rw [hzEq]; simp
    have hxA : x ∈ A := (Finset.mem_inter.mp hxAS).1
    have hxS : x ∈ S := (Finset.mem_inter.mp hxAS).2
    have hyB : y ∈ B := (Finset.mem_inter.mp hyBS).1
    have hyS : y ∈ S := (Finset.mem_inter.mp hyBS).2
    have hzC : z ∈ C := (Finset.mem_inter.mp hzCS).1
    have hzS : z ∈ S := (Finset.mem_inter.mp hzCS).2
    have hmemA : ∀ v ∈ S, v ∈ A → v = x := fun v hvS hvA =>
      Finset.mem_singleton.mp (hxEq ▸ Finset.mem_inter.mpr ⟨hvA, hvS⟩)
    have hmemB : ∀ v ∈ S, v ∈ B → v = y := fun v hvS hvB =>
      Finset.mem_singleton.mp (hyEq ▸ Finset.mem_inter.mpr ⟨hvB, hvS⟩)
    have hmemC : ∀ v ∈ S, v ∈ C → v = z := fun v hvS hvC =>
      Finset.mem_singleton.mp (hzEq ▸ Finset.mem_inter.mpr ⟨hvC, hvS⟩)
    have hScover : ∀ v ∈ S, v = x ∨ v = y ∨ v = z := fun v hvS => by
      have hvU := hSU hvS
      simp only [Finset.mem_union] at hvU
      rcases hvU with (hvA | hvB) | hvC
      · exact Or.inl (hmemA v hvS hvA)
      · exact Or.inr (Or.inl (hmemB v hvS hvB))
      · exact Or.inr (Or.inr (hmemC v hvS hvC))
    by_cases hxy : x = y
    · by_cases hxz : x = z
      · left; left; left; left
        refine ⟨x, ⟨⟨hxA, hxy ▸ hyB⟩, hxz ▸ hzC⟩, ?_⟩
        ext v
        simp only [Finset.mem_singleton]
        constructor
        · rintro rfl; exact hxS
        · intro hvS
          rcases hScover v hvS with h | h | h
          · exact h
          · exact h.trans hxy.symm
          · exact h.trans hxz.symm
      · left; left; left; right
        refine ⟨(x, z), ⟨⟨⟨hxA, hxy ▸ hyB⟩, fun hxC => hxz (hmemC x hxS hxC)⟩,
          ⟨hzC, fun hzAB => by
            rcases hzAB with hzA | hzB
            · exact hxz (hmemA z hzS hzA).symm
            · exact hxz (hxy.trans (hmemB z hzS hzB).symm)⟩⟩, ?_⟩
        ext v
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl) <;> assumption
        · intro hvS
          rcases hScover v hvS with h | h | h
          · exact Or.inl h
          · exact Or.inl (h.trans hxy.symm)
          · exact Or.inr h
    · by_cases hxz : x = z
      · left; left; right
        refine ⟨(x, y), ⟨⟨⟨hxA, hxz ▸ hzC⟩, fun hxB => hxy (hmemB x hxS hxB)⟩,
          ⟨hyB, fun hyAC => by
            rcases hyAC with hyA | hyC
            · exact hxy (hmemA y hyS hyA).symm
            · exact hxy (hxz.trans (hmemC y hyS hyC).symm)⟩⟩, ?_⟩
        ext v
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl) <;> assumption
        · intro hvS
          rcases hScover v hvS with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hxz.symm)
      · by_cases hyz : y = z
        · left; right
          refine ⟨(y, x), ⟨⟨⟨hyB, hyz ▸ hzC⟩, fun hyA => hxy (hmemA y hyS hyA).symm⟩,
            ⟨hxA, fun hxBC => by
              rcases hxBC with hxB | hxC
              · exact hxy (hmemB x hxS hxB)
              · exact hxz (hmemC x hxS hxC)⟩⟩, ?_⟩
          ext v
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl) <;> assumption
          · intro hvS
            rcases hScover v hvS with h | h | h
            · exact Or.inr h
            · exact Or.inl h
            · exact Or.inl (h.trans hyz.symm)
        · right
          refine ⟨(x, y, z), ⟨⟨hxA, fun hxBC => by
              rcases hxBC with hxB | hxC
              · exact hxy (hmemB x hxS hxB)
              · exact hxz (hmemC x hxS hxC)⟩,
            ⟨hyB, fun hyAC => by
              rcases hyAC with hyA | hyC
              · exact hxy (hmemA y hyS hyA).symm
              · exact hyz (hmemC y hyS hyC)⟩,
            ⟨hzC, fun hzAB => by
              rcases hzAB with hzA | hzB
              · exact hxz (hmemA z hzS hzA).symm
              · exact hyz (hmemB z hzS hzB).symm⟩⟩, ?_⟩
          ext v
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl) <;> assumption
          · exact hScover v
  · rintro ((((⟨x, ⟨⟨hxA, hxB⟩, hxC⟩, rfl⟩ |
      ⟨⟨x, z⟩, ⟨⟨⟨hxA, hxB⟩, hxC⟩, ⟨hzC, hzAB⟩⟩, rfl⟩) |
      ⟨⟨x, y⟩, ⟨⟨⟨hxA, hxC⟩, hxB⟩, ⟨hyB, hyAC⟩⟩, rfl⟩) |
      ⟨⟨y, x⟩, ⟨⟨⟨hyB, hyC⟩, hyA⟩, ⟨hxA, hxBC⟩⟩, rfl⟩) |
      ⟨⟨x, y, z⟩, ⟨⟨hxA, hxBC⟩, ⟨hyB, hyAC⟩, ⟨hzC, hzAB⟩⟩, rfl⟩)
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro v hv; simp only [Finset.mem_singleton] at hv; subst hv; simp [hxA]
      · have : A ∩ {x} = {x} := by ext v; simp; rintro rfl; exact hxA
        simp [this]
      · have : B ∩ {x} = {x} := by ext v; simp; rintro rfl; exact hxB
        simp [this]
      · have : C ∩ {x} = {x} := by ext v; simp; rintro rfl; exact hxC
        simp [this]
    · have hzA : z ∉ A := fun h => hzAB (Or.inl h)
      have hzB : z ∉ B := fun h => hzAB (Or.inr h)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [hxA, hzC]
      · have : A ∩ {x, z} = {x} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hvA, rfl | rfl⟩
            · rfl
            · exact (hzA hvA).elim
          · rintro rfl; exact ⟨hxA, Or.inl rfl⟩
        simp [this]
      · have : B ∩ {x, z} = {x} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hvB, rfl | rfl⟩
            · rfl
            · exact (hzB hvB).elim
          · rintro rfl; exact ⟨hxB, Or.inl rfl⟩
        simp [this]
      · have : C ∩ {x, z} = {z} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hvC, rfl | rfl⟩
            · exact (hxC hvC).elim
            · rfl
          · rintro rfl; exact ⟨hzC, Or.inr rfl⟩
        simp [this]
    · have hyA : y ∉ A := fun h => hyAC (Or.inl h)
      have hyC : y ∉ C := fun h => hyAC (Or.inr h)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [hxA, hyB]
      · have : A ∩ {x, y} = {x} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hvA, rfl | rfl⟩
            · rfl
            · exact (hyA hvA).elim
          · rintro rfl; exact ⟨hxA, Or.inl rfl⟩
        simp [this]
      · have : B ∩ {x, y} = {y} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hvB, rfl | rfl⟩
            · exact (hxB hvB).elim
            · rfl
          · rintro rfl; exact ⟨hyB, Or.inr rfl⟩
        simp [this]
      · have : C ∩ {x, y} = {x} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hvC, rfl | rfl⟩
            · rfl
            · exact (hyC hvC).elim
          · rintro rfl; exact ⟨hxC, Or.inl rfl⟩
        simp [this]
    · have hxB : x ∉ B := fun h => hxBC (Or.inl h)
      have hxC : x ∉ C := fun h => hxBC (Or.inr h)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [hyB, hxA]
      · have : A ∩ {y, x} = {x} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hvA, rfl | rfl⟩
            · exact (hyA hvA).elim
            · rfl
          · rintro rfl; exact ⟨hxA, Or.inr rfl⟩
        simp [this]
      · have : B ∩ {y, x} = {y} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hvB, rfl | rfl⟩
            · rfl
            · exact (hxB hvB).elim
          · rintro rfl; exact ⟨hyB, Or.inl rfl⟩
        simp [this]
      · have : C ∩ {y, x} = {y} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hvC, rfl | rfl⟩
            · rfl
            · exact (hxC hvC).elim
          · rintro rfl; exact ⟨hyC, Or.inl rfl⟩
        simp [this]
    · have hxB : x ∉ B := fun h => hxBC (Or.inl h)
      have hxC : x ∉ C := fun h => hxBC (Or.inr h)
      have hyA : y ∉ A := fun h => hyAC (Or.inl h)
      have hyC : y ∉ C := fun h => hyAC (Or.inr h)
      have hzA : z ∉ A := fun h => hzAB (Or.inl h)
      have hzB : z ∉ B := fun h => hzAB (Or.inr h)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [hxA, hyB, hzC]
      · have : A ∩ {x, y, z} = {x} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hvA, rfl | rfl | rfl⟩
            · rfl
            · exact (hyA hvA).elim
            · exact (hzA hvA).elim
          · rintro rfl; exact ⟨hxA, Or.inl rfl⟩
        simp [this]
      · have : B ∩ {x, y, z} = {y} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hvB, rfl | rfl | rfl⟩
            · exact (hxB hvB).elim
            · rfl
            · exact (hzB hvB).elim
          · rintro rfl; exact ⟨hyB, Or.inr (Or.inl rfl)⟩
        simp [this]
      · have : C ∩ {x, y, z} = {z} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hvC, rfl | rfl | rfl⟩
            · exact (hxC hvC).elim
            · exact (hyC hvC).elim
            · rfl
          · rintro rfl; exact ⟨hzC, Or.inr (Or.inr rfl)⟩
        simp [this]

private lemma triple_one_hits_card {V : Type} [DecidableEq V]
    (W A B C : Finset V) (m : ℕ) (hA : A ⊆ W) (hB : B ⊆ W) (hC : C ⊆ W) :
    ((W.powersetCard m).filter fun X =>
        (A ∩ X).card = 1 ∧ (B ∩ X).card = 1 ∧ (C ∩ X).card = 1).card =
      let n := (W \ (A ∪ B ∪ C)).card
      let a := (A \ (B ∪ C)).card
      let b := (B \ (A ∪ C)).card
      let c := (C \ (A ∪ B)).card
      (if 1 ≤ m then (A ∩ B ∩ C).card * n.choose (m - 1) else 0) +
      (if 2 ≤ m then
        (((A ∩ B) \ C).card * c + ((A ∩ C) \ B).card * b + ((B ∩ C) \ A).card * a) *
          n.choose (m - 2) else 0) +
      (if 3 ≤ m then a * b * c * n.choose (m - 3) else 0) := by
  set U : Finset V := A ∪ B ∪ C
  set n : ℕ := (W \ U).card
  set Rab := (A ∩ B) \ C
  set Rac := (A ∩ C) \ B
  set Rbc := (B ∩ C) \ A
  set Ra := A \ (B ∪ C)
  set Rb := B \ (A ∪ C)
  set Rc := C \ (A ∪ B)
  set F1 : Finset (Finset V) := (A ∩ B ∩ C).image fun x => ({x} : Finset V)
  set F2ab : Finset (Finset V) := (Rab ×ˢ Rc).image fun p => ({p.1, p.2} : Finset V)
  set F2ac : Finset (Finset V) := (Rac ×ˢ Rb).image fun p => ({p.1, p.2} : Finset V)
  set F2bc : Finset (Finset V) := (Rbc ×ˢ Ra).image fun p => ({p.1, p.2} : Finset V)
  set F3 : Finset (Finset V) := (Ra ×ˢ Rb ×ˢ Rc).image fun p => ({p.1, p.2.1, p.2.2} : Finset V)
  set Valid : Finset (Finset V) :=
    U.powerset.filter fun S => (A ∩ S).card = 1 ∧ (B ∩ S).card = 1 ∧ (C ∩ S).card = 1
  have hUW : U ⊆ W := Finset.union_subset (Finset.union_subset hA hB) hC
  have hAU : A ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  have hBU : B ⊆ U := Finset.subset_union_right.trans Finset.subset_union_left
  have hCU : C ⊆ U := Finset.subset_union_right
  have hinter : ∀ (T : Finset V) (_ : T ⊆ U) (X : Finset V), T ∩ (X ∩ U) = T ∩ X :=
    fun T hTU X => by
      ext v
      simp only [Finset.mem_inter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hTU h1⟩⟩
  have hfib : ((W.powersetCard m).filter fun X =>
        (A ∩ X).card = 1 ∧ (B ∩ X).card = 1 ∧ (C ∩ X).card = 1).card =
      ∑ S ∈ Valid, (if S.card ≤ m then n.choose (m - S.card) else 0) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun X => X ∩ U) (t := Valid)]
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hS' := Finset.mem_filter.mp hS
      have hSU : S ⊆ U := Finset.mem_powerset.mp hS'.1
      have hfilt : ((W.powersetCard m).filter fun X =>
            (A ∩ X).card = 1 ∧ (B ∩ X).card = 1 ∧ (C ∩ X).card = 1).filter
            (fun X => X ∩ U = S) =
          (W.powersetCard m).filter fun X => X ∩ U = S := by
        ext X
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hX, _⟩, hXU⟩; exact ⟨hX, hXU⟩
        · rintro ⟨hX, hXU⟩
          have hAX : A ∩ X = A ∩ S := by rw [← hXU, hinter A hAU X]
          have hBX : B ∩ X = B ∩ S := by rw [← hXU, hinter B hBU X]
          have hCX : C ∩ X = C ∩ S := by rw [← hXU, hinter C hCU X]
          exact ⟨⟨hX, by rw [hAX, hBX, hCX]; exact hS'.2⟩, hXU⟩
      rw [hfilt, card_powersetCard_inter_eq W U S m hUW hSU]
    · intro X hX
      simp only [Finset.mem_coe, Valid, Finset.mem_filter, Finset.mem_powerset] at hX ⊢
      exact ⟨Finset.inter_subset_right,
        by rw [hinter A hAU X, hinter B hBU X, hinter C hCU X]; exact hX.2⟩
  have hcard1 : ∀ S ∈ F1, S.card = 1 := by
    rintro S hS; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS; simp
  have hcard2ab : ∀ S ∈ F2ab, S.card = 2 := by
    rintro S hS
    obtain ⟨⟨x, z⟩, hxz, rfl⟩ := Finset.mem_image.mp hS
    simp only [Finset.mem_product, Rab, Rc, Finset.mem_sdiff, Finset.mem_inter,
      Finset.mem_union] at hxz
    have hne : x ≠ z := fun h => hxz.1.2 (h ▸ hxz.2.1)
    exact Finset.card_pair hne
  have hcard2ac : ∀ S ∈ F2ac, S.card = 2 := by
    rintro S hS
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hS
    simp only [Finset.mem_product, Rac, Rb, Finset.mem_sdiff, Finset.mem_inter,
      Finset.mem_union] at hxy
    have hne : x ≠ y := fun h => hxy.1.2 (h ▸ hxy.2.1)
    exact Finset.card_pair hne
  have hcard2bc : ∀ S ∈ F2bc, S.card = 2 := by
    rintro S hS
    obtain ⟨⟨y, x⟩, hyx, rfl⟩ := Finset.mem_image.mp hS
    simp only [Finset.mem_product, Rbc, Ra, Finset.mem_sdiff, Finset.mem_inter,
      Finset.mem_union] at hyx
    have hne : y ≠ x := fun h => hyx.1.2 (h ▸ hyx.2.1)
    exact Finset.card_pair hne
  have hcard3 : ∀ S ∈ F3, S.card = 3 := by
    rintro S hS
    obtain ⟨⟨x, y, z⟩, hxyz, rfl⟩ := Finset.mem_image.mp hS
    simp only [Finset.mem_product, Ra, Rb, Rc, Finset.mem_sdiff, Finset.mem_union] at hxyz
    have hxy : x ≠ y := fun h => hxyz.1.2 (Or.inl (h ▸ hxyz.2.1.1))
    have hxz : x ≠ z := fun h => hxyz.1.2 (Or.inr (h ▸ hxyz.2.2.1))
    have hyz : y ≠ z := fun h => hxyz.2.1.2 (Or.inr (h ▸ hxyz.2.2.1))
    simp [hxy, hxz, hyz]
  have hd_ab_ac : Disjoint F2ab F2ac := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    obtain ⟨⟨x, z⟩, hxz, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨x', y'⟩, hxy', hEq⟩ := Finset.mem_image.mp h2
    simp only [Finset.mem_product, Rab, Rc, Rac, Rb, Finset.mem_sdiff, Finset.mem_inter,
      Finset.mem_union] at hxz hxy'
    have hx : x ∈ ({x', y'} : Finset V) := by rw [hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hxy'.1.2 hxz.1.1.2
    · exact hxy'.2.2 (Or.inl hxz.1.1.1)
  have hd_ab_bc : Disjoint F2ab F2bc := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    obtain ⟨⟨x, z⟩, hxz, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨y', x'⟩, hyx', hEq⟩ := Finset.mem_image.mp h2
    simp only [Finset.mem_product, Rab, Rc, Rbc, Ra, Finset.mem_sdiff, Finset.mem_inter,
      Finset.mem_union] at hxz hyx'
    have hx : x ∈ ({y', x'} : Finset V) := by rw [hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hyx'.1.2 hxz.1.1.1
    · exact hyx'.2.2 (Or.inl hxz.1.1.2)
  have hd_ac_bc : Disjoint F2ac F2bc := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨y', x'⟩, hyx', hEq⟩ := Finset.mem_image.mp h2
    simp only [Finset.mem_product, Rac, Rb, Rbc, Ra, Finset.mem_sdiff, Finset.mem_inter,
      Finset.mem_union] at hxy hyx'
    have hx : x ∈ ({y', x'} : Finset V) := by rw [hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hyx'.1.2 hxy.1.1.1
    · exact hyx'.2.2 (Or.inr hxy.1.1.2)
  have hd_1_2ab : Disjoint F1 F2ab :=
    Finset.disjoint_left.mpr fun S h1 h2 => by
      have := hcard1 S h1; have := hcard2ab S h2; omega
  have hd_1_2ac : Disjoint F1 F2ac :=
    Finset.disjoint_left.mpr fun S h1 h2 => by
      have := hcard1 S h1; have := hcard2ac S h2; omega
  have hd_1_2bc : Disjoint F1 F2bc :=
    Finset.disjoint_left.mpr fun S h1 h2 => by
      have := hcard1 S h1; have := hcard2bc S h2; omega
  have hd_12_3 : Disjoint (F1 ∪ F2ab ∪ F2ac ∪ F2bc) F3 := by
    rw [Finset.disjoint_left]
    intro S h12 h3
    have h3c := hcard3 S h3
    simp only [Finset.mem_union] at h12
    rcases h12 with ((h | h) | h) | h
    · have := hcard1 S h; omega
    · have := hcard2ab S h; omega
    · have := hcard2ac S h; omega
    · have := hcard2bc S h; omega
  have hF1_card : F1.card = (A ∩ B ∩ C).card :=
    Finset.card_image_of_injective _ Finset.singleton_injective
  have hF2ab_card : F2ab.card = Rab.card * Rc.card :=
    card_pair_image_eq Rab Rc <| Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hF2ac_card : F2ac.card = Rac.card * Rb.card :=
    card_pair_image_eq Rac Rb <| Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hF2bc_card : F2bc.card = Rbc.card * Ra.card :=
    card_pair_image_eq Rbc Ra <| Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hF3_card : F3.card = Ra.card * Rb.card * Rc.card :=
    card_triple_image_eq Ra Rb Rc
      (Finset.disjoint_left.mpr fun v h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp h2).1))
      (Finset.disjoint_left.mpr fun v h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp h2).1))
      (Finset.disjoint_left.mpr fun v h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp h2).1))
  rw [hfib, show Valid = F1 ∪ F2ab ∪ F2ac ∪ F2bc ∪ F3 from valid_triple_eq_union A B C]
  rw [Finset.sum_union hd_12_3]
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hd_1_2bc, hd_ab_bc⟩, hd_ac_bc⟩)]
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_1_2ac, hd_ab_ac⟩)]
  rw [Finset.sum_union hd_1_2ab]
  rw [sum_choose_of_card_eq F1 1 n m hcard1]
  rw [sum_choose_of_card_eq F2ab 2 n m hcard2ab]
  rw [sum_choose_of_card_eq F2ac 2 n m hcard2ac]
  rw [sum_choose_of_card_eq F2bc 2 n m hcard2bc]
  rw [sum_choose_of_card_eq F3 3 n m hcard3]
  rw [hF1_card, hF2ab_card, hF2ac_card, hF2bc_card, hF3_card]
  by_cases h2 : 2 ≤ m <;> simp [h2, add_mul, add_assoc, Rab, Rac, Rbc, Ra, Rb, Rc, n, U]

theorem Conjectures.Erdos.Hgt2TripleOneHits : (∀ (V I : Type) [DecidableEq V] (W : Finset V) (D : Finset I)
  (F : I → Finset V) (m : ℕ), (∀ i ∈ D, F i ⊆ W) →
  let hits := fun X : Finset V => (D.filter fun i => (F i ∩ X).card = 1).card
  let term := fun A B C : Finset V =>
    let n := (W \ (A ∪ B ∪ C)).card
    let a := (A \ (B ∪ C)).card
    let b := (B \ (A ∪ C)).card
    let c := (C \ (A ∪ B)).card
    (if 1 ≤ m then (A ∩ B ∩ C).card * n.choose (m-1) else 0) +
    (if 2 ≤ m then
      (((A ∩ B) \ C).card*c + ((A ∩ C) \ B).card*b + ((B ∩ C) \ A).card*a) *
        n.choose (m-2) else 0) +
    (if 3 ≤ m then a*b*c*n.choose (m-3) else 0)
  (∑ X ∈ W.powersetCard m, (hits X)^3) =
    ∑ i ∈ D, ∑ j ∈ D, ∑ k ∈ D, term (F i) (F j) (F k)) := by
  intro V I _ W D F m hFW
  dsimp only
  have hpow : ∀ X : Finset V,
      ((D.filter fun i => (F i ∩ X).card = 1).card) ^ 3 =
      ∑ i ∈ D, ∑ j ∈ D, ∑ k ∈ D,
        if (F i ∩ X).card = 1 ∧ (F j ∩ X).card = 1 ∧ (F k ∩ X).card = 1 then 1 else 0 := by
    intro X
    have h1 : (D.filter fun i => (F i ∩ X).card = 1).card =
        ∑ i ∈ D, if (F i ∩ X).card = 1 then 1 else 0 := by
      simp [Finset.sum_boole]
    rw [h1, pow_succ, pow_succ, pow_one, mul_assoc]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hi : (F i ∩ X).card = 1 <;>
      by_cases hj : (F j ∩ X).card = 1 <;>
      by_cases hk : (F k ∩ X).card = 1 <;>
      simp [hi, hj, hk]
  simp_rw [hpow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hfilt : (∑ X ∈ W.powersetCard m,
      if (F i ∩ X).card = 1 ∧ (F j ∩ X).card = 1 ∧ (F k ∩ X).card = 1 then 1 else 0) =
      ((W.powersetCard m).filter fun X =>
        (F i ∩ X).card = 1 ∧ (F j ∩ X).card = 1 ∧ (F k ∩ X).card = 1).card := by
    simp [Finset.sum_boole]
  rw [hfilt]
  exact triple_one_hits_card W (F i) (F j) (F k) m (hFW i hi) (hFW j hj) (hFW k hk)
