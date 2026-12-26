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

lemma cell10 (p : ProdPerm) (j : Fin 16) :
    cherryGood (mkLab1 p) (emb0 j) ↔ atPath G0 p.1 (trip0 j) := by
  constructor
  · intro h
    exact (cherryGood_mkLab1_implies p ⟨j.val, by omega⟩ h).1 j.2
  · rintro ⟨h1,h2⟩
    have hd : ∀ x ∈ D, mkPerm1 p x ∈ D :=
      fun x hx => mem_range.mpr (mkPerm1_lt p x (mem_range.mp hx))
    have hq : ∀ x ∈ D, q (mkPerm1 p x) = fn (mkLab1 p) x :=
      fun x hx => (fn_labOf (mkPerm1 p) (mkPerm1_lt p) hx).symm
    apply good_of_small (mkLab1_enc p) hd hq (mkPerm1_inj p)
    have he : cherryExpectedClass (emb0 j).val = 0 := by
      simp only [cherryExpectedClass, emb0, Nat.blt_eq]
      rw [ite_eq_left (by omega)]
    obtain ⟨hx, hy, hz, _, _, cx, cy, cz, _⟩ := cherries_props (emb0 j)
    rw [he] at cx cy cz
    simp only [mkPerm1, dite_eq_left hx, dite_eq_left hy, dite_eq_left hz, cx, cy, cz, ↓reduceDIte]
    exact ⟨small0 h1, small0 h2⟩

lemma cell11 (p : ProdPerm) (j : Fin 8) :
    cherryGood (mkLab1 p) (emb1 j) ↔ atPath G2 p.2.1 (trip1 j) := by
  constructor
  · intro h
    have hx := (cherryGood_mkLab1_implies p ⟨16 + j.val, by omega⟩ h).2.1 ⟨by dsimp only; omega, by dsimp only; have := j.2; omega⟩
    have heq : (⟨16 + j.val - 16, by omega⟩ : Fin 8) = j := Fin.ext (by dsimp only; omega)
    simpa only [heq, atPath] using hx
  · rintro ⟨h1,h2⟩
    have hd : ∀ x ∈ D, mkPerm1 p x ∈ D :=
      fun x hx => mem_range.mpr (mkPerm1_lt p x (mem_range.mp hx))
    have hq : ∀ x ∈ D, q (mkPerm1 p x) = fn (mkLab1 p) x :=
      fun x hx => (fn_labOf (mkPerm1 p) (mkPerm1_lt p) hx).symm
    apply good_of_small (mkLab1_enc p) hd hq (mkPerm1_inj p)
    have he : cherryExpectedClass (emb1 j).val = 1 := by
      simp only [cherryExpectedClass, emb1, Nat.blt_eq]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    obtain ⟨hx, hy, hz, _, _, cx, cy, cz, _⟩ := cherries_props (emb1 j)
    rw [he] at cx cy cz
    simp only [mkPerm1, dite_eq_left hx, dite_eq_left hy, dite_eq_left hz, cx, cy, cz, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte]
    exact ⟨small2 h1, small2 h2⟩

lemma cell12 (p : ProdPerm) (j : Fin 8) :
    cherryGood (mkLab1 p) (emb2 j) ↔ atPath G1 p.2.2.1 (trip2 j) := by
  constructor
  · intro h
    have hx := (cherryGood_mkLab1_implies p ⟨24 + j.val, by omega⟩ h).2.2.1 ⟨by dsimp only; omega, by dsimp only; have := j.2; omega⟩
    have heq : (⟨24 + j.val - 24, by omega⟩ : Fin 8) = j := Fin.ext (by dsimp only; omega)
    simpa only [heq, atPath] using hx
  · rintro ⟨h1,h2⟩
    have hd : ∀ x ∈ D, mkPerm1 p x ∈ D :=
      fun x hx => mem_range.mpr (mkPerm1_lt p x (mem_range.mp hx))
    have hq : ∀ x ∈ D, q (mkPerm1 p x) = fn (mkLab1 p) x :=
      fun x hx => (fn_labOf (mkPerm1 p) (mkPerm1_lt p) hx).symm
    apply good_of_small (mkLab1_enc p) hd hq (mkPerm1_inj p)
    have he : cherryExpectedClass (emb2 j).val = 2 := by
      simp only [cherryExpectedClass, emb2, Nat.blt_eq]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    obtain ⟨hx, hy, hz, _, _, cx, cy, cz, _⟩ := cherries_props (emb2 j)
    rw [he] at cx cy cz
    simp only [mkPerm1, dite_eq_left hx, dite_eq_left hy, dite_eq_left hz, cx, cy, cz, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceDIte]
    exact ⟨small1 h1, small1 h2⟩

lemma cell13 (p : ProdPerm) (j : Fin 8) :
    cherryGood (mkLab1 p) (emb3 j) ↔ atPath G3 p.2.2.2 (trip3 j) := by
  constructor
  · intro h
    have hx := (cherryGood_mkLab1_implies p ⟨32 + j.val, by omega⟩ h).2.2.2 (by dsimp only; omega)
    have heq : (⟨32 + j.val - 32, by omega⟩ : Fin 8) = j := Fin.ext (by dsimp only; omega)
    simpa only [heq, atPath] using hx
  · rintro ⟨h1,h2⟩
    have hd : ∀ x ∈ D, mkPerm1 p x ∈ D :=
      fun x hx => mem_range.mpr (mkPerm1_lt p x (mem_range.mp hx))
    have hq : ∀ x ∈ D, q (mkPerm1 p x) = fn (mkLab1 p) x :=
      fun x hx => (fn_labOf (mkPerm1 p) (mkPerm1_lt p) hx).symm
    apply good_of_small (mkLab1_enc p) hd hq (mkPerm1_inj p)
    have he : cherryExpectedClass (emb3 j).val = 3 := by
      simp only [cherryExpectedClass, emb3, Nat.blt_eq]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨hx, hy, hz, _, _, cx, cy, cz, _⟩ := cherries_props (emb3 j)
    rw [he] at cx cy cz
    simp only [mkPerm1, dite_eq_left hx, dite_eq_left hy, dite_eq_left hz, cx, cy, cz, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceDIte]
    exact ⟨small3 h1, small3 h2⟩

noncomputable def ok1 : Finset ProdPerm :=
  pathSet G0 trip0 ×ˢ pathSet G2 trip1 ×ˢ pathSet G1 trip2 ×ˢ pathSet G3 trip3

lemma mem_ok1 (p : ProdPerm) :
    passAll (mkLab1 p) ↔ p ∈ ok1 := by
  rw [split_iff]
  simp only [ok1, mem_product, mem_pathSet, cell10, cell11, cell12, cell13]

end RAOne
