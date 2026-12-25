import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyVolTwoCoordinate :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], ∀ {ι : Type} [Fintype ι] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G} {x y : ι} (hne : x ≠ y), E'.Lsc → ∀ (k : ι → ℝ) {s t : ℝ}, 0 ≤ s → 0 ≤ t → S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne x s + Conjectures.Bsd.LowerWaveFV1.atOne y t) - S.vol E' k ≤ s * S.vol (E'.erase x) (Conjectures.Bsd.LowerWaveFV1.verase k x) + t * S.vol (E'.erase y) (Conjectures.Bsd.LowerWaveFV1.verase k y) + s * t * S.vol ((E'.erase x).erase (⟨y, Ne.symm hne⟩ : {i // i ≠ x})) (Conjectures.Bsd.LowerWaveFV1.verase (Conjectures.Bsd.LowerWaveFV1.verase k x) (⟨y, Ne.symm hne⟩ : {i // i ≠ x})) ∧ S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne x s + Conjectures.Bsd.LowerWaveFV1.atOne y t) - S.vol E' k ≤ t * S.vol (E'.erase y) (Conjectures.Bsd.LowerWaveFV1.verase k y) + s * S.vol (E'.erase x) (Conjectures.Bsd.LowerWaveFV1.verase k x) + t * s * S.vol ((E'.erase y).erase (⟨x, hne⟩ : {i // i ≠ y})) (Conjectures.Bsd.LowerWaveFV1.verase (Conjectures.Bsd.LowerWaveFV1.verase k y) (⟨x, hne⟩ : {i // i ≠ y})) ∧ 0 ≤ S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne x s + Conjectures.Bsd.LowerWaveFV1.atOne y t) - S.vol E' k) := by
  classical
  intro G a S _
  have key : ∀ {ι : Type} [Fintype ι]
      {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}
      {x y : ι} (hne : x ≠ y), E'.Lsc → ∀ (k : ι → ℝ) {s t : ℝ},
      0 ≤ s → 0 ≤ t →
      S.vol E' (k + atOne x s + atOne y t) - S.vol E' k ≤
        s * S.vol (E'.erase x) (verase k x) +
        t * S.vol (E'.erase y) (verase k y) +
        s * t * S.vol ((E'.erase x).erase (⟨y, Ne.symm hne⟩ : {i // i ≠ x}))
          (verase (verase k x) (⟨y, Ne.symm hne⟩ : {i // i ≠ x})) ∧
      0 ≤ S.vol E' (k + atOne x s + atOne y t) - S.vol E' k := by
    intro ι hι E' x y hne hE k s t hs ht
    have hcomm : k + atOne x s + atOne y t =
        (k + atOne y t) + atOne x s := by
      funext j
      simp only [Pi.add_apply]
      ring
    have hsec_y := (Sky.Basic.secant (S := S) hE k y ht).2
    have hsec_y0 := (Sky.Basic.secant (S := S) hE k y ht).1
    have hsec_x := (Sky.Basic.secant (S := S) hE (k + atOne y t) x hs).2
    have hsec_x0 := (Sky.Basic.secant (S := S) hE (k + atOne y t) x hs).1
    have herase_lsc : (E'.erase x).Lsc := fun i j => hE i.1 j.1
    have hverase : verase (k + atOne y t) x =
        verase k x + atOne (⟨y, Ne.symm hne⟩ : {i // i ≠ x}) t := by
      funext ⟨j, hj⟩
      by_cases hjy : j = y
      · subst hjy
        simp [verase, atOne]
      · simp [verase, atOne, hjy]
    have hsec_erase := (Sky.Basic.secant (S := S) herase_lsc (verase k x)
      (⟨y, Ne.symm hne⟩ : {i // i ≠ x}) ht).2
    rw [hverase] at hsec_x
    have hbound : s * S.vol (E'.erase x)
          (verase k x + atOne (⟨y, Ne.symm hne⟩ : {i // i ≠ x}) t) ≤
        s * S.vol (E'.erase x) (verase k x) +
        s * t * S.vol ((E'.erase x).erase (⟨y, Ne.symm hne⟩ : {i // i ≠ x}))
          (verase (verase k x) (⟨y, Ne.symm hne⟩ : {i // i ≠ x})) := by
      have h := mul_le_mul_of_nonneg_left
        (show S.vol (E'.erase x)
            (verase k x + atOne (⟨y, Ne.symm hne⟩ : {i // i ≠ x}) t) ≤
          S.vol (E'.erase x) (verase k x) +
          t * S.vol ((E'.erase x).erase (⟨y, Ne.symm hne⟩ : {i // i ≠ x}))
            (verase (verase k x) (⟨y, Ne.symm hne⟩ : {i // i ≠ x})) by
          linarith [hsec_erase]) hs
      have heq : s * (S.vol (E'.erase x) (verase k x) +
          t * S.vol ((E'.erase x).erase (⟨y, Ne.symm hne⟩ : {i // i ≠ x}))
            (verase (verase k x) (⟨y, Ne.symm hne⟩ : {i // i ≠ x}))) =
          s * S.vol (E'.erase x) (verase k x) +
          s * t * S.vol ((E'.erase x).erase (⟨y, Ne.symm hne⟩ : {i // i ≠ x}))
            (verase (verase k x) (⟨y, Ne.symm hne⟩ : {i // i ≠ x})) := by
        ring
      rwa [heq] at h
    rw [hcomm]
    constructor <;> linarith [hsec_y, hsec_y0, hsec_x, hsec_x0, hbound]
  intro ι hι E' x y hne hE k s t hs ht
  have h1 := key hne hE k hs ht
  have hcomm : k + atOne x s + atOne y t = k + atOne y t + atOne x s := by
    funext j
    simp only [Pi.add_apply]
    ring
  have h2 := key (Ne.symm hne) hE k ht hs
  rw [← hcomm] at h2
  exact ⟨h1.1, h2.1, h1.2⟩
