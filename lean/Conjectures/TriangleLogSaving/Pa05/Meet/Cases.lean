import Conjectures.TriangleLogSaving.Pa05.Meet.Base
import Conjectures.TriangleLogSaving.Pa05.Dim.BasisIds

/- SPDX-License-Identifier: Apache-2.0
   Exceptional unordered pairs with the certified dimension of the sum.
   In each ordered representative the first index is smaller. -/
namespace CollisionSpan
open XFour Finset

def cases5 : Finset (ℕ × ℕ × ℕ) := {
  (0, 7, 31),
  (1, 26, 33),
  (2, 15, 31),
  (3, 4, 38),
  (3, 39, 38),
  (3, 40, 33),
  (4, 39, 33),
  (4, 40, 39),
  (5, 36, 31),
  (6, 22, 33),
  (8, 18, 33),
  (9, 25, 33),
  (10, 24, 33),
  (11, 30, 31),
  (12, 13, 32),
  (14, 23, 31),
  (16, 32, 32),
  (17, 38, 34),
  (19, 27, 33),
  (20, 34, 32),
  (21, 28, 33),
  (29, 35, 33),
  (31, 33, 33),
  (37, 41, 32),
  (39, 40, 38)}

def targets : Finset (ℕ × ℕ × ℕ) :=
  {(36,41,5),(33,41,6),(28,33,7),(27,33,8),(26,27,9)}

def cost (k : ℕ) : ℕ := (basisIds k).card
def commonCount (k l m : ℕ) := cost k + cost l - m

end CollisionSpan
