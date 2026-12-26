import Conjectures.TriangleLogSaving.Oz03.ZBase
namespace OZ03Ext

/- Reuse of the erasure proof by bfvx, goldbach-proofs
   98656dae187e2d16de2b341f10edbd4aa48af92e (Apache-2.0).
   Its required lemmas are bundled under separate names so this
   proof checks independently of the new registry entries. -/

def failMask (b k : ℕ) : ℕ :=
  if b = 0 ∧ k = 0 then 0x1000000000000000000 else
  if b = 0 ∧ k = 3 then 0x1000000000000000000 else
  if b = 0 ∧ k = 4 then 0x1000000000000000000 else
  if b = 0 ∧ k = 7 then 0x1000000000000000000 else
  if b = 0 ∧ k = 11 then 0x10000000000000000000000000 else
  if b = 0 ∧ k = 12 then 0x100000000000000000000000000000000000000 else
  if b = 0 ∧ k = 13 then 0x100000000000000000000000000000000000000 else
  if b = 0 ∧ k = 29 then 0x200000000000000000000000000 else
  if b = 0 ∧ k = 30 then 0x10000000000000000000000000 else
  if b = 0 ∧ k = 35 then 0x200000000000000000000000000 else
  if b = 0 ∧ k = 39 then 0x1000000000000000000 else
  if b = 0 ∧ k = 40 then 0x1000000000000000000 else
  if b = 1 ∧ k = 11 then 0x8001000000000000000000000000000 else
  if b = 1 ∧ k = 30 then 0x8001000000000000000000000000000 else
  if b = 2 ∧ k = 0 then 0x2000000000000000000000000000000 else
  if b = 2 ∧ k = 3 then 0x100000000000000100000000000 else
  if b = 2 ∧ k = 4 then 0x100000000000000100000000000 else
  if b = 2 ∧ k = 7 then 0x2000000000000000000000000000000 else
  if b = 2 ∧ k = 11 then 0x1000000000000000000000000000000 else
  if b = 2 ∧ k = 19 then 0x2000000000000000000000000000000 else
  if b = 2 ∧ k = 23 then 0x2000000000000000000000000000000 else
  if b = 2 ∧ k = 27 then 0x2000000000000000000000000000000 else
  if b = 2 ∧ k = 30 then 0x1000000000000000000000000000000 else
  if b = 2 ∧ k = 39 then 0x100000000000000100000000000 else
  if b = 2 ∧ k = 40 then 0x100000000000000100000000000 else
  0
end OZ03Ext
