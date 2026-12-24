import Conjectures.TriangleLogSaving.Nx02.X2core
import Conjectures.TriangleLogSaving.Nx03.X3balance

namespace X2
open XFour Finset

abbrev Triple := ℕ × ℕ × ℕ

def support (t : Triple) : Finset ℕ := {t.1,t.2.1,t.2.2}

set_option maxRecDepth 8192 in
def triples : List Triple := [
  (30,36,167),
  (31,88,166),
  (35,119,165),
  (37,111,142),
  (38,119,156),
  (39,91,174),
  (40,117,157),
  (41,89,134),
  (43,112,149),
  (44,119,144),
  (44,125,127),
  (45,81,87),
  (45,109,150),
  (45,123,143),
  (46,114,132),
  (46,117,128),
  (47,79,132),
  (47,84,150),
  (47,89,169),
  (47,112,146),
  (48,83,149),
  (48,88,139),
  (49,81,135),
  (49,90,141),
  (49,114,151),
  (52,88,135),
  (52,123,128),
  (53,92,167),
  (53,114,139),
  (54,89,156),
  (55,124,166),
  (56,90,157),
  (56,125,146),
  (57,88,153),
  (57,119,131),
  (57,124,150),
  (58,116,167),
  (58,125,139),
  (59,123,149),
  (61,90,128),
  (69,80,141),
  (69,89,165),
  (69,113,144),
  (70,81,139),
  (70,111,136),
  (71,82,84),
  (71,91,133),
  (71,114,145),
  (73,90,132),
  (74,91,168),
  (74,112,135),
  (74,120,159),
  (74,124,144),
  (75,89,130),
  (75,121,166),
  (75,123,141),
  (76,88,127),
  (76,109,134),
  (76,126,147),
  (77,125,165),
  (78,117,145)]

def catalog : Finset (Finset ℕ) := (triples.map support).toFinset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem count : catalog.card = 61 := by decide +kernel

def valid (t : Triple) : Prop :=
  let i := t.1
  let j := t.2.1
  let k := t.2.2
  i ∈ I ∧ j ∈ I ∧ k ∈ I ∧ i < j ∧ j < k ∧ propair i j ∧ propair i k ∧ X3.can i j k = true

instance (t : Triple) : Decidable (valid t) := by unfold valid; dsimp only; infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem sound : ∀ t ∈ triples, valid t := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
def fit (i j k : ℕ) : Prop := propair i j → propair i k → (i,j,k) ∈ triples

instance (i j k : ℕ) : Decidable (fit i j k) := by unfold fit; infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
theorem full : ∀ i ∈ I, ∀ j ∈ nbr i, ∀ k ∈ nbr i ∩ nbr j, fit i j k := by decide +kernel

end X2
