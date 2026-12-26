import Conjectures.TriangleLogSaving.Pa05.Meet.TreeCore

/- SPDX-License-Identifier: Apache-2.0
   The common triangles involve 58 vertices in three components.
   A forest of 55 edges, ordered from leaves to roots, witnesses
   the generic lower bound simultaneously for every eligible pair. -/
namespace CollisionSpan
open XFour Finset
namespace Forest

def packed : ℕ := 0x28ca41f7ca31f07e928f847c22a3c89f2129f86a45fa9e1a91caa772a486a86621192a2a38466a85921262a26684a3a7a19c97a9093982ca65ce614e99539873a40b2624e967ba349a9ad28dc69649a37ba95c68e52a671a3b4a49ee4ce28d85207aa35e88216a8a27a8baa22dea8a9474a240a820e898e9440a274a818e8a0e9c79835aa716a0de693a0793ea6249e54a98527992a4cf9e6829a969255a69564a5a9582a041aa61e82029541a082aa602821ea38a9670a8dc25a2a9778824aa5d2a09e2a4a17091a9245c2868ea17821a6e55e1629b587895a7626856e9d5ba189a4620c1f6917d3088
def digits (a : ℕ) := (packed >>> (34*a)) % (2^34)
def fst (a : ℕ) := digits a % 256
def snd (a : ℕ) := (digits a >>> 8) % 256
def gone (a : ℕ) := (digits a >>> 16) % 256
def tag (a : ℕ) := digits a >>> 24
def edge (a : ℕ) : Finset ℕ := {fst a,snd a}
def tree : List (ℕ × ℕ) := [(0,136),(1,125),(2,137),(3,91),(4,149),(5,88),(6,33),(7,161),(8,145),(9,120),(10,74),(11,138),(12,112),(13,135),(14,130),(15,128),(16,65),(17,150),(18,85),(19,160),(20,146),(21,82),(22,62),(23,121),(24,90),(25,131),(26,116),(27,99),(28,64),(29,162),(30,139),(31,133),(32,122),(33,56),(34,180),(35,148),(36,123),(37,113),(38,73),(39,147),(40,115),(41,83),(42,44),(43,94),(44,163),(45,152),(46,102),(47,100),(48,134),(49,114),(50,95),(51,132),(52,34),(53,164),(54,124)]
def short : List (ℕ × ℕ) := [(652,31),(653,32),(654,33),(655,34),(656,44),(657,48),(658,56),(659,62),(660,64),(661,65),(662,73),(663,74),(664,82),(665,83),(666,85),(667,88),(668,90),(669,91),(670,94),(671,95),(672,99),(673,100),(674,102),(675,138),(676,112),(677,148),(678,113),(679,114),(680,122),(681,128)]

def valid (a : ℕ) : Prop :=
  tag a ∈ core ∧ S (tag a) = insert (gone a) (edge a) ∧
  gone a ≠ fst a ∧ gone a ≠ snd a ∧ fst a ≠ snd a
instance (a : ℕ) : Decidable (valid a) := by unfold valid; infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 75000000 in
lemma checked : triangular edge tree ∧ ∀ a ∈ tree, valid a.1 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
lemma checked_core : triangular S short ∧ ∀ a ∈ short, a.1 ∈ core := by decide +kernel

end Forest

theorem generic_lower (checks : ∀ k ∈ range 42, criterion k) (k l : ℕ)
    (hk : k ∈ range 42) (hl : l ∈ range 42)
    (distinct : ∀ n ∈ core, independentAt k l n) :
    55 ≤ Module.finrank ℝ (one k ⊔ one l : Submodule ℝ V) := by
  have good (a) (ha : a ∈ Forest.tree) : realizes (one k ⊔ one l) (Forest.edge a.1) := by
    obtain ⟨hn,he,zi,zj,ij⟩ := Forest.checked.2 a ha
    exact Forest.edge_real (checks k hk) (checks l hl) hn (distinct _ hn) he zi zj ij
  have r := tri_lower _ _ _ Forest.checked.1 good
  rwa [show Forest.tree.length = 55 by decide +kernel] at r

theorem core_lower (checks : ∀ k ∈ range 42, criterion k) (k : ℕ) (hk : k ∈ range 42) :
    30 ≤ Module.finrank ℝ (coreSpan k) := by
  have h := tri_lower (coreSpan k) S Forest.short Forest.checked_core.1
    (fun i hi => Forest.exists_core (checks k hk) (Forest.checked_core.2 i hi))
  rwa [show Forest.short.length = 30 by decide +kernel] at h

end CollisionSpan
