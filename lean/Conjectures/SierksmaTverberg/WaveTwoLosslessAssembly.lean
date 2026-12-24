import Mathlib
import Conjectures.SierksmaTverberg.LosslessParentAssembly
import Conjectures.SierksmaTverberg.CoincidentAndCollinearReductions
import Conjectures.SierksmaTverberg.PlanarThirteenFiveParts
import Conjectures.SierksmaTverberg.FoundationsClosureAndExtremals

set_option maxHeartbeats 1600000 in
theorem Conjectures.SierksmaTverberg.WaveTwoLosslessAssembly : (by
  let TverbergValid :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) →
        Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) → Prop) :=
    fun d r P F =>
      F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))
  let TverbergCount :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → ℕ) :=
    fun d r P =>
      Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) // TverbergValid d r P F}
  let TverbergMin : (ℕ → ℕ → ℕ) :=
    fun d r =>
      sInf {m : ℕ | ∃ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), TverbergCount d r P = m}
  let MixedConfig :
      (∀ (d r a b : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → Prop) :=
    fun d r a b P =>
      (∀ (t : Fin a), ∃ c : Fin d → ℝ,
        ∀ (u : Fin (r - 1)) (h : t.1 * (r - 1) + u.1 < (r - 1) * (d + 1) + 1),
          P ⟨t.1 * (r - 1) + u.1, h⟩ = c) ∧
      (∀ (s : Fin b), ∃ p0 v0 : Fin d → ℝ,
        ∀ (v : Fin (2 * (r - 1)))
          (h : (a + 2 * s.1) * (r - 1) + v.1 < (r - 1) * (d + 1) + 1),
          ∃ τ : ℝ, P ⟨(a + 2 * s.1) * (r - 1) + v.1, h⟩ = p0 + τ • v0)
  let MixedMin : (ℕ → ℕ → ℕ → ℕ → ℕ) :=
    fun d r a b =>
      sInf {m : ℕ | ∃ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
        MixedConfig d r a b P ∧ TverbergCount d r P = m}
  let HasKFlatSubset :
      (∀ (d r k : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → Prop) :=
    fun d r k P =>
      ∃ (e : Fin ((r - 1) * (k + 1) + 1) ↪ Fin ((r - 1) * (d + 1) + 1))
        (φ : (Fin k → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
        (P0 : Fin ((r - 1) * (k + 1) + 1) → (Fin k → ℝ)),
        ∀ i : Fin ((r - 1) * (k + 1) + 1), P (e i) = φ (P0 i)
  let FullConjecture : Prop :=
    ∀ (d r : ℕ), 1 ≤ d → 2 ≤ r →
      ∀ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
        (r - 1).factorial ^ d ≤ TverbergCount d r P
  let ThreePartsAllDim : Prop :=
    ∀ (d : ℕ), 4 ≤ d →
      ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ),
        2 ^ d ≤ TverbergCount d 3 P
  let KFlatMinBound : Prop :=
    ∀ (d r k : ℕ), 1 ≤ d → 2 ≤ r → k ≤ d →
      ∀ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
        HasKFlatSubset d r k P →
        r ^ ((r - 1) * (d - k)) * TverbergMin k r ≤ TverbergCount d r P
  let SpatialThreeThree : Prop :=
    ∀ P : Fin 9 → (Fin 3 → ℝ), 8 ≤ TverbergCount 3 3 P
  let FourDimThreeParts : Prop :=
    ∀ P : Fin 11 → (Fin 4 → ℝ), 16 ≤ TverbergCount 4 3 P
  exact
    (SpatialThreeThree → ThreePartsAllDim →
      ∀ (d : ℕ), 1 ≤ d →
        ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ),
          2 ^ d ≤ TverbergCount d 3 P) ∧
    (SpatialThreeThree → FourDimThreeParts →
      (∀ (d : ℕ), 5 ≤ d →
        ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ),
          2 ^ d ≤ TverbergCount d 3 P) →
      (∀ (d : ℕ), 1 ≤ d →
        ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ),
          2 ^ d ≤ TverbergCount d 3 P)) ∧
    (FourDimThreeParts →
      (∀ d : ℕ, 4 ≤ d → MixedMin d 3 (d - 4) 0 = 2 ^ d) ∧
      MixedMin 5 3 1 0 = 32 ∧ MixedMin 6 3 0 1 = 64) ∧
    (KFlatMinBound →
      ∀ (d : ℕ), 2 ≤ d →
        ∀ P : Fin ((5 - 1) * (d + 1) + 1) → (Fin d → ℝ),
          HasKFlatSubset d 5 2 P → 24 ^ d ≤ TverbergCount d 5 P) ∧
    (KFlatMinBound → 4 ≤ TverbergMin 2 4 →
      ∀ P : Fin 13 → (Fin 3 → ℝ),
        HasKFlatSubset 3 4 2 P → 216 ≤ TverbergCount 3 4 P) ∧
    (KFlatMinBound → FourDimThreeParts →
      ∀ (d : ℕ), 4 ≤ d →
        ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ),
          HasKFlatSubset d 3 4 P → 2 ^ d ≤ TverbergCount d 3 P) ∧
    ((FullConjecture → FourDimThreeParts) ∧ (ThreePartsAllDim → FourDimThreeParts))) := by
  classical
  have parent := Conjectures.SierksmaTverberg.LosslessParentAssembly
  have reductions := Conjectures.SierksmaTverberg.CoincidentAndCollinearReductions
  have plane := Conjectures.SierksmaTverberg.PlanarThirteenFiveParts
  have base := Conjectures.SierksmaTverberg.FoundationsClosureAndExtremals
  intro valid count minimum config mixed flat full high extend three four
  have minLower (d r a : ℕ)
      (ha : ∀ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), a ≤ count d r P) :
      a ≤ minimum d r := by
    refine le_csInf ⟨_, fun _ => 0, rfl⟩ ?_
    rintro m ⟨P,rfl⟩
    exact ha P
  have low4 (h : four) : minimum 4 3 = 16 := by
    apply le_antisymm _ (minLower 4 3 16 h)
    exact (base.2.2.2.2.2.1 4 3 (by decide) (by decide)).2.trans (by decide)
  have all3 := parent.2.2.2.2.1
  refine ⟨all3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h3 h4 h5
    apply all3 h3
    intro d hd
    by_cases e : d = 4
    · subst d
      exact h4
    · exact h5 d (by omega)
  · intro h4
    have eqn (d a b : ℕ) (hd : a + 2*b + 4 = d) : mixed d 3 a b = 2 ^ d := by
      have ht : mixed d 3 a b =
          2 ^ (a + 2*b) * minimum (d-a-2*b) 3 :=
        reductions.2.1 d 3 a b (by omega) (by decide) (by omega)
      rw [ht, show d-a-2*b = 4 by omega, low4 h4, ← hd, pow_add (2 : ℕ) (a + 2*b) 4] <;> rfl
    exact ⟨fun d hd => eqn d (d-4) 0 (by omega), eqn 5 1 0 rfl, eqn 6 0 1 rfl⟩
  · intro hf d hd P hp
    have h := hf d 5 2 (by omega) (by decide) hd P hp
    refine le_trans ?_ h
    have he : 24 ^ d = 24 ^ (d-2) * 576 := by
      conv => lhs; rw [← Nat.sub_add_cancel hd, pow_add]
      rfl
    rw [he, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 24 ≤ 5 ^ 4) _) (minLower 2 5 576 plane)
  · intro hf hmin P hp
    exact le_trans (by decide : 216 ≤ 4 ^ ((4-1)*(3-2)) * 4)
      ((Nat.mul_le_mul_left _ hmin).trans (hf 3 4 2 (by decide) (by decide) (by decide) P hp))
  · intro hf h4 d hd P hp
    have h : 3 ^ ((3-1)*(d-4)) * minimum 4 3 ≤ count d 3 P :=
      hf d 3 4 (by omega) (by decide) hd P hp
    refine le_trans ?_ h
    rw [low4 h4, pow_mul]
    conv => lhs; rw [← Nat.sub_add_cancel hd, pow_add]
    exact Nat.mul_le_mul_right 16 (Nat.pow_le_pow_left (by decide : 2 ≤ 3 ^ 2) _)
  · exact fun h => h 4 3 (by decide) (by decide)
  · exact fun h => h 4 le_rfl
