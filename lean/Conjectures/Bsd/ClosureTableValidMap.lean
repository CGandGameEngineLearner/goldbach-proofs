import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

theorem Conjectures.Bsd.ClosureTableValidMap : (∀ {C D : Conjectures.Bsd.SeedC03.Sheet} (φ : C.Map D) {N : Conjectures.Bsd.SeedC03.Sheet.Net} {X : C.Table N}, X.Valid → (φ.table X).Valid) := by
  intro C D φ N X hx e
  have h := φ.arr_on (X.arr e)
  rwa [(hx e).src, (hx e).tgt] at h
