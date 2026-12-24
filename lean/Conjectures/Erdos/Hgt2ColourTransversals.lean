import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

private lemma indicator_forall_not {I : Type} [DecidableEq I] (A : Finset I) (q : I → Prop)
    [DecidablePred q] :
    (if ∀ i ∈ A, ¬q i then (1 : ℤ) else 0) =
      ∑ R ∈ A.powerset, (-1 : ℤ) ^ R.card * (if ∀ i ∈ R, q i then (1 : ℤ) else 0) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro R hR hR'
      rcases Finset.mem_image.mp hR' with ⟨R', -, rfl⟩
      exact ha (Finset.mem_powerset.mp hR (Finset.mem_insert_self a R'))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset I)) := by
      intro R₁ hR₁ R₂ hR₂ heq
      have h₁ : a ∉ R₁ := fun h => ha (Finset.mem_powerset.mp hR₁ h)
      have h₂ : a ∉ R₂ := fun h => ha (Finset.mem_powerset.mp hR₂ h)
      have := congrArg (fun t => t.erase a) heq
      simpa [Finset.erase_insert h₁, Finset.erase_insert h₂] using this
    rw [Finset.sum_union hdisj, Finset.sum_image hinj]
    by_cases hqa : q a
    · rw [ite_eq_right (fun h => h a (Finset.mem_insert_self a s) hqa), ← Finset.sum_add_distrib]
      symm
      apply Finset.sum_eq_zero
      intro R hR
      have hcard : (insert a R).card = R.card + 1 :=
        Finset.card_insert_of_notMem (fun h => ha (Finset.mem_powerset.mp hR h))
      have hiff : (∀ i ∈ insert a R, q i) ↔ ∀ i ∈ R, q i := by
        simp [hqa]
      simp only [hcard, hiff, pow_succ]
      ring
    · have hsecond :
          ∑ R ∈ s.powerset,
            (-1 : ℤ) ^ (insert a R).card * (if ∀ i ∈ insert a R, q i then (1 : ℤ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro R _
        simp [hqa]
      rw [hsecond, add_zero, ← ih]
      simp [hqa]

private lemma card_disjoint_avoiding {V : Type} [DecidableEq V]
    (W U T : Finset V) (hT : T ⊆ W) (a b : ℕ) :
    (((W.powersetCard a) ×ˢ (W.powersetCard b)).filter fun r =>
      Disjoint r.1 r.2 ∧ Disjoint U r.1 ∧ Disjoint T r.2).card =
    ∑ i ∈ Finset.range (a + 1), (T \ U).card.choose i *
      (W \ (U ∪ T)).card.choose (a - i) * ((W \ T).card - (a - i)).choose b := by
  have h1 :
      (((W.powersetCard a) ×ˢ (W.powersetCard b)).filter fun r =>
        Disjoint r.1 r.2 ∧ Disjoint U r.1 ∧ Disjoint T r.2).card =
      (((W \ U).powersetCard a).sigma fun X => ((W \ T) \ X).powersetCard b).card := by
    apply Finset.card_bij (fun r _ => ⟨r.1, r.2⟩)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.mem_sigma, Finset.subset_sdiff] at hr ⊢
      rcases hr with ⟨⟨⟨h1W, h1c⟩, ⟨h2W, h2c⟩⟩, hdisj, hU, hT'⟩
      exact ⟨⟨⟨h1W, hU.symm⟩, h1c⟩, ⟨⟨⟨h2W, hT'.symm⟩, hdisj.symm⟩, h2c⟩⟩
    · intro r₁ _ r₂ _ heq
      cases r₁; cases r₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      exact Prod.ext heq.1 heq.2
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_sdiff] at hp
      rcases hp with ⟨⟨⟨h1W, h1U⟩, h1c⟩, ⟨⟨⟨h2W, h2T⟩, h21⟩, h2c⟩⟩
      refine ⟨(p.1, p.2), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
      exact ⟨⟨⟨h1W, h1c⟩, ⟨h2W, h2c⟩⟩, h21.symm, h1U.symm, h2T.symm⟩
  rw [h1, Finset.card_sigma]
  simp_rw [Finset.card_powersetCard]
  let S := (Finset.range (a + 1)).sigma fun i =>
    (T \ U).powersetCard i ×ˢ (W \ (U ∪ T)).powersetCard (a - i)
  have h2 :
      ∑ p ∈ S, ((W \ T) \ (p.2.1 ∪ p.2.2)).card.choose b =
      ∑ X ∈ (W \ U).powersetCard a, ((W \ T) \ X).card.choose b := by
    apply Finset.sum_bij (fun p _ => p.2.1 ∪ p.2.2)
    · intro p hp
      simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
        Finset.mem_powersetCard] at hp ⊢
      rcases hp with ⟨hi, ⟨hX1, hX1c⟩, ⟨hX2, hX2c⟩⟩
      have hsub : p.2.1 ∪ p.2.2 ⊆ W \ U := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · have hxTU := Finset.mem_sdiff.mp (hX1 hx1)
          exact Finset.mem_sdiff.mpr ⟨hT hxTU.1, hxTU.2⟩
        · have hxWUT := Finset.mem_sdiff.mp (hX2 hx2)
          exact Finset.mem_sdiff.mpr ⟨hxWUT.1, fun h => hxWUT.2 (Finset.mem_union_left T h)⟩
      have hdisj : Disjoint p.2.1 p.2.2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hxTU := Finset.mem_sdiff.mp (hX1 hx1)
        have hxWUT := Finset.mem_sdiff.mp (hX2 hx2)
        exact hxWUT.2 (Finset.mem_union_right U hxTU.1)
      refine ⟨hsub, ?_⟩
      rw [Finset.card_union_of_disjoint hdisj, hX1c, hX2c]
      exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi)
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
        Finset.mem_powersetCard] at hp₁ hp₂
      rcases hp₁ with ⟨_, ⟨hX1, hX1c⟩, ⟨hX2, _⟩⟩
      rcases hp₂ with ⟨_, ⟨hY1, hY1c⟩, ⟨hY2, _⟩⟩
      have hinter1 : (p₁.2.1 ∪ p₁.2.2) ∩ T = p₁.2.1 := by
        ext x; constructor
        · intro hx
          rcases Finset.mem_inter.mp hx with ⟨hu, hxT⟩
          rcases Finset.mem_union.mp hu with hx1 | hx2
          · exact hx1
          · exact False.elim ((Finset.mem_sdiff.mp (hX2 hx2)).2 (Finset.mem_union_right U hxT))
        · intro hx1
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx1, (Finset.mem_sdiff.mp (hX1 hx1)).1⟩
      have hinter2 : (p₂.2.1 ∪ p₂.2.2) ∩ T = p₂.2.1 := by
        ext x; constructor
        · intro hx
          rcases Finset.mem_inter.mp hx with ⟨hu, hxT⟩
          rcases Finset.mem_union.mp hu with hx1 | hx2
          · exact hx1
          · exact False.elim ((Finset.mem_sdiff.mp (hY2 hx2)).2 (Finset.mem_union_right U hxT))
        · intro hx1
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx1, (Finset.mem_sdiff.mp (hY1 hx1)).1⟩
      have h1eq : p₁.2.1 = p₂.2.1 := by rw [← hinter1, ← hinter2, heq]
      have hsdiff1 : (p₁.2.1 ∪ p₁.2.2) \ T = p₁.2.2 := by
        ext x; constructor
        · intro hx
          rcases Finset.mem_sdiff.mp hx with ⟨hu, hxT⟩
          rcases Finset.mem_union.mp hu with hx1 | hx2
          · exact False.elim (hxT (Finset.mem_sdiff.mp (hX1 hx1)).1)
          · exact hx2
        · intro hx2
          exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_right _ hx2,
             fun hxT => (Finset.mem_sdiff.mp (hX2 hx2)).2 (Finset.mem_union_right U hxT)⟩
      have hsdiff2 : (p₂.2.1 ∪ p₂.2.2) \ T = p₂.2.2 := by
        ext x; constructor
        · intro hx
          rcases Finset.mem_sdiff.mp hx with ⟨hu, hxT⟩
          rcases Finset.mem_union.mp hu with hx1 | hx2
          · exact False.elim (hxT (Finset.mem_sdiff.mp (hY1 hx1)).1)
          · exact hx2
        · intro hx2
          exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_right _ hx2,
             fun hxT => (Finset.mem_sdiff.mp (hY2 hx2)).2 (Finset.mem_union_right U hxT)⟩
      have h2eq : p₁.2.2 = p₂.2.2 := by rw [← hsdiff1, ← hsdiff2, heq]
      have hieq : p₁.1 = p₂.1 := by rw [← hX1c, ← hY1c, h1eq]
      rcases p₁ with ⟨i₁, ⟨x₁, x₂⟩⟩
      rcases p₂ with ⟨i₂, ⟨y₁, y₂⟩⟩
      dsimp only at h1eq h2eq hieq
      subst hieq; subst h1eq; subst h2eq
      rfl
    · intro X hX
      simp only [Finset.mem_powersetCard] at hX
      rcases hX with ⟨hXsub, hXc⟩
      refine ⟨⟨(X ∩ T).card, (X ∩ T, X \ T)⟩, ?_, ?_⟩
      · simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
          Finset.mem_powersetCard]
        refine ⟨Nat.lt_succ_of_le ((Finset.card_le_card Finset.inter_subset_left).trans hXc.le),
          ⟨?_, trivial⟩, ⟨?_, ?_⟩⟩
        · intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxX, hxT⟩
          exact Finset.mem_sdiff.mpr ⟨hxT, (Finset.mem_sdiff.mp (hXsub hxX)).2⟩
        · intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxX, hxT⟩
          have hxWU := Finset.mem_sdiff.mp (hXsub hxX)
          refine Finset.mem_sdiff.mpr ⟨hxWU.1, ?_⟩
          intro hu
          rcases Finset.mem_union.mp hu with hU' | hT'
          · exact hxWU.2 hU'
          · exact hxT hT'
        · have hadd : (X \ T).card + (X ∩ T).card = a := by
            rw [Finset.card_sdiff_add_card_inter, hXc]
          exact Nat.eq_sub_of_add_eq hadd
      · ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
    · intro _ _
      rfl
  rw [← h2]
  have hterm :
      ∀ p ∈ S, ((W \ T) \ (p.2.1 ∪ p.2.2)).card.choose b =
        ((W \ T).card - (a - p.1)).choose b := by
    intro p hp
    simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      Finset.mem_powersetCard] at hp
    rcases hp with ⟨_, ⟨hX1, _⟩, ⟨hX2, hX2c⟩⟩
    have heq : (W \ T) \ (p.2.1 ∪ p.2.2) = (W \ T) \ p.2.2 := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
      constructor
      · rintro ⟨⟨hxW, hxT⟩, _, hnx2⟩
        exact ⟨⟨hxW, hxT⟩, hnx2⟩
      · rintro ⟨⟨hxW, hxT⟩, hnx2⟩
        exact ⟨⟨hxW, hxT⟩, fun hx1 => hxT (Finset.mem_sdiff.mp (hX1 hx1)).1, hnx2⟩
    have hX2sub : p.2.2 ⊆ W \ T := by
      intro x hx
      have hxWUT := Finset.mem_sdiff.mp (hX2 hx)
      exact Finset.mem_sdiff.mpr ⟨hxWUT.1, fun hxT => hxWUT.2 (Finset.mem_union_right U hxT)⟩
    have hadd : ((W \ T) \ p.2.2).card + p.2.2.card = (W \ T).card :=
      Finset.card_sdiff_add_card_eq_card hX2sub
    have hcard : ((W \ T) \ p.2.2).card = (W \ T).card - (a - p.1) := by
      rw [← hX2c]
      exact Nat.eq_sub_of_add_eq hadd
    rw [heq, hcard]
  rw [Finset.sum_congr rfl hterm]
  simp only [S, Finset.sum_sigma, Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
    Finset.card_product, Finset.card_powersetCard]

theorem Conjectures.Erdos.Hgt2ColourTransversals : (∀ (V I J : Type) [DecidableEq V] (W : Finset V) (A : Finset I) (B : Finset J)
  (F : I → Finset V) (G : J → Finset V) (a b : ℕ),
  (∀ i ∈ A, F i ⊆ W) → (∀ j ∈ B, G j ⊆ W) →
  let L := ((W.powersetCard a) ×ˢ (W.powersetCard b)).filter fun r =>
    Disjoint r.1 r.2 ∧ (∀ i ∈ A, ¬Disjoint (F i) r.1) ∧ (∀ j ∈ B, ¬Disjoint (G j) r.2)
  let free := fun U T : Finset V =>
    ∑ i ∈ Finset.range (a+1), (T \ U).card.choose i *
      (W \ (U ∪ T)).card.choose (a-i) * ((W \ T).card-(a-i)).choose b
  (L.card : ℤ) = ∑ R ∈ A.powerset, ∑ S ∈ B.powerset,
    (-1:ℤ)^(R.card+S.card) * free (R.biUnion F) (S.biUnion G)) := by
  intro V I J _ W A B F G a b hF hG
  classical
  dsimp only
  let P := ((W.powersetCard a) ×ˢ (W.powersetCard b)).filter fun r => Disjoint r.1 r.2
  have hL :
      ((((W.powersetCard a) ×ˢ (W.powersetCard b)).filter fun r =>
        Disjoint r.1 r.2 ∧ (∀ i ∈ A, ¬Disjoint (F i) r.1) ∧ (∀ j ∈ B, ¬Disjoint (G j) r.2)).card : ℤ) =
      ∑ r ∈ P,
        (if ∀ i ∈ A, ¬Disjoint (F i) r.1 then (1 : ℤ) else 0) *
        (if ∀ j ∈ B, ¬Disjoint (G j) r.2 then (1 : ℤ) else 0) := by
    have hfilt :
        (((W.powersetCard a) ×ˢ (W.powersetCard b)).filter fun r =>
          Disjoint r.1 r.2 ∧ (∀ i ∈ A, ¬Disjoint (F i) r.1) ∧ (∀ j ∈ B, ¬Disjoint (G j) r.2)) =
        P.filter fun r => (∀ i ∈ A, ¬Disjoint (F i) r.1) ∧ (∀ j ∈ B, ¬Disjoint (G j) r.2) := by
      ext r
      simp [P, and_assoc]
    rw [hfilt, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> simp_all
  rw [hL]
  have hpt :
      ∀ r ∈ P,
        (if ∀ i ∈ A, ¬Disjoint (F i) r.1 then (1 : ℤ) else 0) *
        (if ∀ j ∈ B, ¬Disjoint (G j) r.2 then (1 : ℤ) else 0) =
        ∑ R ∈ A.powerset, ∑ S ∈ B.powerset,
          (-1 : ℤ) ^ (R.card + S.card) *
            (if Disjoint (R.biUnion F) r.1 ∧ Disjoint (S.biUnion G) r.2 then (1 : ℤ) else 0) := by
    intro r _
    rw [indicator_forall_not A (fun i => Disjoint (F i) r.1),
        indicator_forall_not B (fun j => Disjoint (G j) r.2)]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro R _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [pow_add]
    have hd1 : (∀ i ∈ R, Disjoint (F i) r.1) ↔ Disjoint (R.biUnion F) r.1 :=
      (Finset.disjoint_biUnion_left R F r.1).symm
    have hd2 : (∀ j ∈ S, Disjoint (G j) r.2) ↔ Disjoint (S.biUnion G) r.2 :=
      (Finset.disjoint_biUnion_left S G r.2).symm
    simp only [hd1, hd2]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro R _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  rw [← Finset.mul_sum]
  congr 1
  have hT : S.biUnion G ⊆ W := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hjS, hxj⟩
    exact hG j (Finset.mem_powerset.mp hS hjS) hxj
  have hcount :
      ∑ r ∈ P, (if Disjoint (R.biUnion F) r.1 ∧ Disjoint (S.biUnion G) r.2 then (1 : ℤ) else 0) =
      ((((W.powersetCard a) ×ˢ (W.powersetCard b)).filter fun r =>
        Disjoint r.1 r.2 ∧ Disjoint (R.biUnion F) r.1 ∧ Disjoint (S.biUnion G) r.2).card : ℤ) := by
    have hfilt :
        (P.filter fun r => Disjoint (R.biUnion F) r.1 ∧ Disjoint (S.biUnion G) r.2) =
        ((W.powersetCard a) ×ˢ (W.powersetCard b)).filter fun r =>
          Disjoint r.1 r.2 ∧ Disjoint (R.biUnion F) r.1 ∧ Disjoint (S.biUnion G) r.2 := by
      ext r
      simp [P, and_assoc]
    rw [← hfilt, Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    symm
    exact Finset.sum_filter _ _
  rw [hcount, card_disjoint_avoiding W (R.biUnion F) (S.biUnion G) hT a b]
