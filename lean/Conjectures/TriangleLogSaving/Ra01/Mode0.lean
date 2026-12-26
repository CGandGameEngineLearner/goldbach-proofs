import Conjectures.TriangleLogSaving.Ra01.Paths
import Conjectures.TriangleLogSaving.Ra01.Edge0
import Conjectures.TriangleLogSaving.Ra01.Edge1
import Conjectures.TriangleLogSaving.Ra01.Edge2
import Conjectures.TriangleLogSaving.Ra01.Edge3

namespace RAOne

open Finset PhaseRows JR11Code JG11 Conjectures.TriangleLogSaving.Rg01Aux
  Ra05Aux Ra05Graph Ra05Data Ra05Bridge
open scoped Classical

/- The two label families in Ra05Bridge cover the population disjointly.
The extra direction here decodes every accepted path. -/

lemma cell00 (p : ProdPerm) (j : Fin 16) :
    cherryGood (mkLab0 p) (emb0 j) ↔ atPath G0 p.1 (trip0 j) := by
  constructor
  · intro h
    exact (cherryGood_mkLab0_implies p ⟨j.val, by omega⟩ h).1 j.2
  · rintro ⟨h1,h2⟩
    have hd : ∀ x ∈ D, mkPerm0 p x ∈ D :=
      fun x hx => mem_range.mpr (mkPerm0_lt p x (mem_range.mp hx))
    have hq : ∀ x ∈ D, q (mkPerm0 p x) = fn (mkLab0 p) x :=
      fun x hx => (fn_labOf (mkPerm0 p) (mkPerm0_lt p) hx).symm
    apply good_of_small (mkLab0_enc p) hd hq (mkPerm0_inj p)
    have he : cherryExpectedClass (emb0 j).val = 0 := by
      simp only [cherryExpectedClass, emb0, Nat.blt_eq]
      rw [ite_eq_left (by omega)]
    obtain ⟨hx, hy, hz, _, _, cx, cy, cz, _⟩ := cherries_props (emb0 j)
    rw [he] at cx cy cz
    simp only [mkPerm0, dite_eq_left hx, dite_eq_left hy, dite_eq_left hz, cx, cy, cz, ↓reduceDIte]
    exact ⟨small0 h1, small0 h2⟩

lemma cell01 (p : ProdPerm) (j : Fin 8) :
    cherryGood (mkLab0 p) (emb1 j) ↔ atPath G1 p.2.1 (trip1 j) := by
  constructor
  · intro h
    have hx := (cherryGood_mkLab0_implies p ⟨16 + j.val, by omega⟩ h).2.1 ⟨by dsimp only; omega, by dsimp only; have := j.2; omega⟩
    have heq : (⟨16 + j.val - 16, by omega⟩ : Fin 8) = j := Fin.ext (by dsimp only; omega)
    simpa only [heq, atPath] using hx
  · rintro ⟨h1,h2⟩
    have hd : ∀ x ∈ D, mkPerm0 p x ∈ D :=
      fun x hx => mem_range.mpr (mkPerm0_lt p x (mem_range.mp hx))
    have hq : ∀ x ∈ D, q (mkPerm0 p x) = fn (mkLab0 p) x :=
      fun x hx => (fn_labOf (mkPerm0 p) (mkPerm0_lt p) hx).symm
    apply good_of_small (mkLab0_enc p) hd hq (mkPerm0_inj p)
    have he : cherryExpectedClass (emb1 j).val = 1 := by
      simp only [cherryExpectedClass, emb1, Nat.blt_eq]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    obtain ⟨hx, hy, hz, _, _, cx, cy, cz, _⟩ := cherries_props (emb1 j)
    rw [he] at cx cy cz
    simp only [mkPerm0, dite_eq_left hx, dite_eq_left hy, dite_eq_left hz, cx, cy, cz, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte]
    exact ⟨small1 h1, small1 h2⟩

lemma cell02 (p : ProdPerm) (j : Fin 8) :
    cherryGood (mkLab0 p) (emb2 j) ↔ atPath G2 p.2.2.1 (trip2 j) := by
  constructor
  · intro h
    have hx := (cherryGood_mkLab0_implies p ⟨24 + j.val, by omega⟩ h).2.2.1 ⟨by dsimp only; omega, by dsimp only; have := j.2; omega⟩
    have heq : (⟨24 + j.val - 24, by omega⟩ : Fin 8) = j := Fin.ext (by dsimp only; omega)
    simpa only [heq, atPath] using hx
  · rintro ⟨h1,h2⟩
    have hd : ∀ x ∈ D, mkPerm0 p x ∈ D :=
      fun x hx => mem_range.mpr (mkPerm0_lt p x (mem_range.mp hx))
    have hq : ∀ x ∈ D, q (mkPerm0 p x) = fn (mkLab0 p) x :=
      fun x hx => (fn_labOf (mkPerm0 p) (mkPerm0_lt p) hx).symm
    apply good_of_small (mkLab0_enc p) hd hq (mkPerm0_inj p)
    have he : cherryExpectedClass (emb2 j).val = 2 := by
      simp only [cherryExpectedClass, emb2, Nat.blt_eq]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    obtain ⟨hx, hy, hz, _, _, cx, cy, cz, _⟩ := cherries_props (emb2 j)
    rw [he] at cx cy cz
    simp only [mkPerm0, dite_eq_left hx, dite_eq_left hy, dite_eq_left hz, cx, cy, cz, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceDIte]
    exact ⟨small2 h1, small2 h2⟩

lemma cell03 (p : ProdPerm) (j : Fin 8) :
    cherryGood (mkLab0 p) (emb3 j) ↔ atPath G3 p.2.2.2 (trip3 j) := by
  constructor
  · intro h
    have hx := (cherryGood_mkLab0_implies p ⟨32 + j.val, by omega⟩ h).2.2.2 (by dsimp only; omega)
    have heq : (⟨32 + j.val - 32, by omega⟩ : Fin 8) = j := Fin.ext (by dsimp only; omega)
    simpa only [heq, atPath] using hx
  · rintro ⟨h1,h2⟩
    have hd : ∀ x ∈ D, mkPerm0 p x ∈ D :=
      fun x hx => mem_range.mpr (mkPerm0_lt p x (mem_range.mp hx))
    have hq : ∀ x ∈ D, q (mkPerm0 p x) = fn (mkLab0 p) x :=
      fun x hx => (fn_labOf (mkPerm0 p) (mkPerm0_lt p) hx).symm
    apply good_of_small (mkLab0_enc p) hd hq (mkPerm0_inj p)
    have he : cherryExpectedClass (emb3 j).val = 3 := by
      simp only [cherryExpectedClass, emb3, Nat.blt_eq]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨hx, hy, hz, _, _, cx, cy, cz, _⟩ := cherries_props (emb3 j)
    rw [he] at cx cy cz
    simp only [mkPerm0, dite_eq_left hx, dite_eq_left hy, dite_eq_left hz, cx, cy, cz, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceDIte]
    exact ⟨small3 h1, small3 h2⟩

noncomputable def ok0 : Finset ProdPerm :=
  pathSet G0 trip0 ×ˢ pathSet G1 trip1 ×ˢ pathSet G2 trip2 ×ˢ pathSet G3 trip3

lemma mem_ok0 (p : ProdPerm) :
    passAll (mkLab0 p) ↔ p ∈ ok0 := by
  rw [split_iff]
  simp only [ok0, mem_product, mem_pathSet, cell00, cell01, cell02, cell03]

end RAOne
