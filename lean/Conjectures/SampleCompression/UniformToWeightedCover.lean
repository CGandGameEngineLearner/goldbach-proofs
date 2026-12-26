import Conjectures.SampleCompression.UniformToWeightedCover.Result

theorem Conjectures.SampleCompression.UniformToWeightedCover : (by
  classical
  let Sample (X : Type) := Finset (X × Bool)
  let fits {X : Type} (f : X → Bool) (S : Sample X) : Prop :=
    ∀ x y, (x,y) ∈ S → f x = y
  let vc {X : Type} (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let valid {X : Type} (H : Set (X → Bool)) (m : ℕ) (S : Sample X) : Prop :=
    (∃ h ∈ H, fits h S) ∧ S.card = m
  let Table (X : Type) := Sample X → X → Bool
  let served {X : Type} (D : Table X) (k : ℕ) (S : Sample X) : Prop :=
    ∃ T : Sample X, T ⊆ S ∧ T.card = k ∧ fits (D T) S
  let PartialRecovery (C : ℕ) : Prop :=
    ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d m : ℕ),
      0 < d → vc H d → 2*(C*d) ≤ m →
      ∀ F : Finset (Sample X), (∀ S ∈ F, valid H m S) →
        ∃ D : Table X, F.card ≤ m.choose (C*d) * (F.filter (served D (C*d))).card
  let score {X : Type} (D : Table X) (z : ℝ) (S : Sample X) : ℝ :=
    ∑ T ∈ S.powerset, if fits (D T) S then z ^ T.card else 0
  let WeightedBound (C : ℕ) : Prop :=
    ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d m : ℕ),
      0 < d → vc H d → 16*(C*d) ≤ m →
      let x := (m : ℝ) / (C*d : ℕ)
      ∀ (w : Sample X → ℝ), (∀ S, 0 ≤ w S) → (∀ S, ¬valid H m S → w S = 0) →
        ∃ D : Table X, (1 / (Real.exp 1 * x^3))^(C*d) * (∑ S, w S) ≤
          ∑ S, w S * score D (1/x^2) S
  exact ∀ C : ℕ, 0 < C → PartialRecovery C → WeightedBound C) := by
  intro Sample fits vc valid Table served PartialRecovery score WeightedBound
  intro C hC hp X inst H d m hd hv hm x w hw hs
  have hh : SC32.partialR C := by
    intro Y u J e r he hj hr F hF
    obtain ⟨D,hD⟩ := hp Y J e r he hj hr F hF
    refine ⟨D,?_⟩
    convert hD using 3
    all_goals first | rfl | (ext S; simp only [@Finset.mem_filter]; try rfl)
  obtain ⟨D,hD⟩ := SC32.weighted hC hh X H d m hd hv hm w hw hs
  refine ⟨D,hD.trans_eq ?_⟩
  refine Finset.sum_congr rfl fun S _ => congrArg (fun q : ℝ => w S * q) ?_
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases h : SC32.fits (D T) S
  · have h' : fits (D T) S := h
    simp only [h,h',ite_true,x]
  · have h' : ¬ fits (D T) S := h
    simp only [h,h',ite_false]
