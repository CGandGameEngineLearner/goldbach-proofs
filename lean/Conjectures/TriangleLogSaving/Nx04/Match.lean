import Conjectures.TriangleLogSaving.Nx04.Inv

/- For each triangle use a matching of 56 disjoint coordinate pairs.
   The two inverse rows for a pair, together with a fixed linear
   combination of the four null rows, restrict to an invertible
   three-by-three matrix. The extremal triangle needs its own matching. -/
namespace XFour
open Finset
def rel (i : ℕ) : ℤ :=
  adj 171 i + 17 * adj 172 i + 169 * adj 173 i + 1729 * adj 174 i

def det (i j k x y : ℕ) : ℤ :=
  rel i * (adj x j * adj y k - adj x k * adj y j) -
  rel j * (adj x i * adj y k - adj x k * adj y i) +
  rel k * (adj x i * adj y j - adj x j * adj y i)

def basic : Finset (ℕ × ℕ) := {(72,84), (102,144), (151,114), (95,66), (165,52), (155,89), (152,77), (149,69), (54,60), (121,68), (50,163), (119,131), (147,128), (53,99), (160,127), (143,90), (164,169), (82,139), (167,91), (51,157), (57,122), (129,98), (104,115), (108,161), (134,148), (62,93), (88,137), (79,118), (87,125), (71,59), (80,142), (100,136), (116,145), (170,74), (70,158), (61,63), (78,86), (120,96), (117,153), (64,97), (56,106), (65,81), (135,126), (130,162), (132,75), (138,124), (83,76), (58,168), (55,113), (105,49), (150,101), (146,159), (141,109), (156,85), (67,140), (112,154)}
def special : Finset (ℕ × ℕ) := {(32,0), (34,1), (35,2), (49,3), (50,4), (51,5), (52,6), (53,7), (54,8), (56,9), (59,10), (60,11), (61,12), (62,13), (63,14), (64,15), (65,16), (66,17), (67,18), (68,19), (72,20), (74,21), (75,22), (83,23), (84,24), (85,25), (88,26), (110,27), (115,28), (118,29), (119,30), (121,31), (122,33), (124,36), (125,37), (128,38), (129,39), (130,40), (131,41), (132,42), (133,43), (136,44), (139,45), (140,46), (141,47), (154,48), (155,55), (156,57), (157,58), (162,69), (164,70), (165,71), (166,73), (168,76), (169,77), (170,78)}
def ties (i j k : ℕ) :=
  if i = 6 ∧ j = 17 ∧ k = 131 then special else basic

def root (i : ℕ) : Prop :=
  ∀ j ∈ nbr i, ∀ k ∈ nbr i ∩ nbr j, ∀ p ∈ ties i j k, det i j k p.1 p.2 ≠ 0
instance (i : ℕ) : Decidable (root i) := by unfold root; infer_instance
end XFour
