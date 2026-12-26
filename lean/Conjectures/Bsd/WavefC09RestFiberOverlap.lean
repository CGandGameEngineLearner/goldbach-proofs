import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09RestFiberOverlap :
    (∀ {I K L J : Type} [Fintype I] [Fintype K] [Fintype L] [Fintype J] [DecidableEq J] (e : I ↪ K) (fn : L → J) (j : J), (∀ i, Conjectures.Bsd.LowerWaveFV1.Rest.split e (Sum.inl i) = e i) ∧ (∀ r : Conjectures.Bsd.LowerWaveFV1.Rest e, Conjectures.Bsd.LowerWaveFV1.Rest.split e (Sum.inr r) = r.1) ∧ (∀ i, (Conjectures.Bsd.LowerWaveFV1.Rest.split e).symm (e i) = Sum.inl i) ∧ (∀ r : Conjectures.Bsd.LowerWaveFV1.Rest e, (Conjectures.Bsd.LowerWaveFV1.Rest.split e).symm r.1 = Sum.inr r) ∧ (∀ r : Conjectures.Bsd.LowerWaveFV1.Rest e, Conjectures.Bsd.LowerWaveFV1.Rest.emb e r = r.1) ∧ Disjoint (Set.range e) (Set.range (Conjectures.Bsd.LowerWaveFV1.Rest.emb e)) ∧ Fintype.card (Conjectures.Bsd.LowerWaveFV1.Rest e) + Fintype.card I = Fintype.card K ∧ Conjectures.Bsd.LowerWaveFV1.Sky.fiberSize (id : J → J) j = 1 ∧ (∀ c : J, Conjectures.Bsd.LowerWaveFV1.Sky.fiberSize (fun _ : L => c) j = if j = c then Fintype.card L else 0) ∧ ∑ x, Conjectures.Bsd.LowerWaveFV1.Sky.fiberSize fn x = Fintype.card L ∧ (Conjectures.Bsd.LowerWaveFV1.Sky.fiberSize fn j = 0 ↔ j ∉ Set.range fn) ∧ (∀ σ : J ≃ J, Conjectures.Bsd.LowerWaveFV1.Sky.fiberSize (σ ∘ fn) (σ j) = Conjectures.Bsd.LowerWaveFV1.Sky.fiberSize fn j) ∧ ∀ {G : Conjectures.Bsd.SeedC07.QGroup} (P Q : Conjectures.Bsd.SeedC08.Profile G) (x : Conjectures.Bsd.SeedC07.Z G), Conjectures.Bsd.LowerWaveFV1.overlap 0 Q x = 0 ∧ Conjectures.Bsd.LowerWaveFV1.overlap P 0 x = 0 ∧ (∀ {B : Conjectures.Bsd.SeedC07.EvalBase} (R : Conjectures.Bsd.SeedC07.Rotation B G) (p : B.good), Conjectures.Bsd.LowerWaveFV1.savings R 0 Q p = 0 ∧ Conjectures.Bsd.LowerWaveFV1.savings R P 0 p = 0) ∧ ∀ {ι : Type} [DecidableEq ι] [Fintype ι] (k : ι → ℝ) (i : ι) (x y : ℝ), Conjectures.Bsd.LowerWaveFV1.atOne i x i = x ∧ (∀ a, a ≠ i → Conjectures.Bsd.LowerWaveFV1.atOne i x a = 0) ∧ Conjectures.Bsd.LowerWaveFV1.atOne i (x + y) = Conjectures.Bsd.LowerWaveFV1.atOne i x + Conjectures.Bsd.LowerWaveFV1.atOne i y ∧ ∑ a, Conjectures.Bsd.LowerWaveFV1.atOne i x a = x ∧ (∀ a, Conjectures.Bsd.LowerWaveFV1.vaug k x (Sum.inl a) = k a) ∧ Conjectures.Bsd.LowerWaveFV1.vaug k x (Sum.inr ()) = x ∧ ∀ a : {b // b ≠ i}, Conjectures.Bsd.LowerWaveFV1.verase k i a = k a.1) := by
  classical
  intro I K L J _ _ _ _ _ e fn j
  have hsplit_inl : ∀ i, Rest.split e (Sum.inl i) = e i := by
    intro i
    rfl
  have hsplit_inr : ∀ r : Rest e, Rest.split e (Sum.inr r) = r.1 := by
    intro r
    rfl
  refine ⟨hsplit_inl, hsplit_inr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro i
    apply (Rest.split e).injective
    rw [Equiv.apply_symm_apply, hsplit_inl]
  · intro r
    apply (Rest.split e).injective
    rw [Equiv.apply_symm_apply, hsplit_inr]
  · intro r
    rfl
  · rw [Set.disjoint_left]
    rintro k ⟨i, rfl⟩ ⟨r, hr⟩
    exact r.2 ⟨i, by rw [← hr]; rfl⟩
  · have h := Fintype.card_congr (Rest.split e)
    rw [Fintype.card_sum] at h
    omega
  · have he : {x : J // id x = j} ≃ Unit :=
      ⟨fun _ => (), fun _ => ⟨j, rfl⟩, fun ⟨x, hx⟩ => by
        simp only [id] at hx
        exact Subtype.ext hx.symm, fun u => by cases u; rfl⟩
    rw [Sky.fiberSize, Nat.card_congr he, Nat.card_eq_fintype_card]
    simp
  · intro c
    by_cases hjc : j = c
    · rw [if_pos hjc]
      have he : {x : L // (fun _ : L => c) x = j} ≃ L :=
        ⟨fun x => x.1, fun x => ⟨x, hjc.symm⟩, fun x => rfl, fun x => rfl⟩
      rw [Sky.fiberSize, Nat.card_congr he, Nat.card_eq_fintype_card]
    · rw [if_neg hjc]
      have : IsEmpty {x : L // (fun _ : L => c) x = j} :=
        ⟨fun x => hjc x.2.symm⟩
      simp [Sky.fiberSize]
  · have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset L)) (t := (Finset.univ : Finset J))
      (f := fn) (fun x _ => Finset.mem_univ (fn x))
    rw [Finset.card_univ] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro x _
    rw [Sky.fiberSize, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · constructor
    · intro h0
      rintro ⟨x, hx⟩
      have hne : Nonempty {x : L // fn x = j} := ⟨⟨x, hx⟩⟩
      rw [Sky.fiberSize] at h0
      haveI := hne
      have hpos : 0 < Nat.card {x : L // fn x = j} := Nat.card_pos
      omega
    · intro hj
      have : IsEmpty {x : L // fn x = j} :=
        ⟨fun x => hj ⟨x.1, x.2⟩⟩
      simp [Sky.fiberSize]
  · intro σ
    have he : {x : L // (σ ∘ fn) x = σ j} ≃ {x : L // fn x = j} :=
      ⟨fun x => ⟨x.1, σ.injective x.2⟩, fun x => ⟨x.1, by
        show σ (fn x.1) = σ j
        rw [x.2]⟩, fun x => rfl, fun x => rfl⟩
    rw [Sky.fiberSize, Sky.fiberSize, Nat.card_congr he]
  · intro G P Q x
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [overlap]
    · simp [overlap]
    · intro B R p
      constructor <;> simp [savings, overlap]
    · intro ι _ _ k i x y
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [atOne]
      · intro a ha
        simp [atOne, ha]
      · funext a
        by_cases ha : a = i
        · subst ha
          simp [atOne]
        · simp [atOne, ha]
      · rw [Finset.sum_eq_single i]
        · simp [atOne]
        · intro a _ ha
          simp [atOne, ha]
        · intro h
          exact (h (Finset.mem_univ i)).elim
      · intro a
        rfl
      · rfl
      · intro a
        rfl
