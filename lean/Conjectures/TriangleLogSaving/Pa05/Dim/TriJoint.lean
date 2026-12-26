import Conjectures.TriangleLogSaving.Pa05.Dim.TriJointCore

/- SPDX-License-Identifier: Apache-2.0
   Edges of a spanning tree in reverse discovery order.
   A record uses 8, 8, 6, 10, 8 bits for its two endpoints, the
   repair index, the support index and the eliminated coordinate. -/
namespace CollisionSpan
open XFour Finset
namespace Tree

def packed : ℕ := 0x141b847ca3ea842200041d842a98a86a8464a3a8aa846622a3ea847c64a86a849866a8aa84a30017e564650000d27c1da4a32a7c1f1fa32a7ca493a42a982c73a66a985353a66a98732ca42a98937ba5aaa349b4a9aaa37149a5aaa37b71a96aa39471a9aaa3b486a7eaa45f86a9eaa47272a9eaa4867ba4aa9338000da89348000de8494a001148715400269d947d86a7aa725e0013d1865982a5ea4a7878a5ea4a8288a46a7d3030a46a7d88a1a3aa782195a6ea785858a6ea789521a3aa78a1a0a56a824141a56a82a0001a66956a00279f957e89a76aa15b91a92aa1705ba76aa18970a92aa19179a4eaa03e3ea4eaa07987aa6aa08080aa6aa08796a8ea708a8aa8ea7096000ca38943002365917a92a62a795283a72a795a5aa72a798352a62a799292a6aa9655001a84966b001b88966e85a36a7a200009a67a3c20a36a7a85a2aa2a7a8b8baa2a7aa2a2a82a836300059f8b2f74a52aa24040a52aa274
def item (j : ℕ) := (packed >>> (40*j)) % (2^40)
def edge (j : ℕ) := endpoints (item j)
def tree : List (ℕ × ℕ) := [(0,116),(1,64),(2,47),(3,99),(4,162),(5,139),(6,133),(7,60),(8,32),(9,110),(10,107),(11,85),(12,146),(13,131),(14,90),(15,82),(16,122),(17,67),(18,150),(19,138),(20,135),(21,128),(22,121),(23,62),(24,145),(25,137),(26,112),(27,91),(28,126),(29,106),(30,160),(31,65),(32,161),(33,149),(34,88),(35,33),(36,136),(37,48),(38,130),(39,120),(40,89),(41,94),(42,125),(43,84),(44,74),(45,72),(46,56),(47,134),(48,114),(49,95),(50,180),(51,148),(52,123),(53,113),(54,73),(55,147),(56,115),(57,83),(58,44),(59,164),(60,31),(61,29),(62,101),(63,163),(64,152),(65,124),(66,102),(67,100),(68,42),(69,34),(70,132)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem pivots : triangular edge tree := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem accepted : ∀ a ∈ tree, valid (item a.1) := by decide +kernel

end Tree

theorem joint_lower (checks : ∀ k ∈ range 42, criterion k) :
    71 ≤ Module.finrank ℝ joint := by
  have hl := tri_lower joint Tree.edge Tree.tree Tree.pivots
    (fun x hx => Tree.trusted checks _ (Tree.accepted x hx))
  rwa [show Tree.tree.length = 71 by decide +kernel] at hl

end CollisionSpan
