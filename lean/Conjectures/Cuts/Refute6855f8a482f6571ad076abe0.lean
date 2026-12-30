import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Refine
import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Obstruction

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the “License”);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an “AS IS” BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
## A countably metacompact regular σ-discrete space failing the D property

Statement adapted from The Formal Conjectures Authors, Open Problems
in Topology II, Chapter 13, problem 340, revision 3bc39c3ca064.

The construction is original. Background and motivation include
A. V. Arhangel'skii and R. Z. Buzyakova, Addition theorems and
D-spaces, problem 25, and the van Douwen and Wicke example discussed
there. We attach limits over fresh positions in Cantor space.

A countable array with uncountably many positions of local unboundedness
in one column acquires a new limit point. Its column data can be
chosen to violate all the countably many systems of bounds represented
in its basic neighborhood. The countable selection in Capture extends
the limit property to arbitrary families of sets.

Closed discrete sets consequently satisfy a system of local bounds,
whose corresponding isolated point they cannot cover. For a countable
open cover, the same limit property applied to successive remainders
gives enough closed pieces to produce a point-finite refinement.
-/

open CylinderSpace in
theorem Conjectures.Cuts.Refute6855f8a482f6571ad076abe0 : ¬ (by
  classical
  exact
    ∀ (X : Type*) (_ : TopologicalSpace X), T3Space X → (∀ C : Set (Set X), ((∀ U ∈ C, IsOpen U) ∧ ⋃₀ C = Set.univ) → C.Countable → (∃ F : Set (Set X), ((∀ U ∈ F, IsOpen U) ∧ ⋃₀ F = Set.univ) ∧ (∀ U ∈ F, ∃ V ∈ C, U ⊆ V) ∧ ∀ x, {U ∈ F | x ∈ U}.Finite)) →
          (∃ s : ℕ → Set X, (⋃ n, s n) = Set.univ ∧ ∀ n, TopologicalSpace.MetrizableSpace (s n)) →
          (∀ N : (X) → Set (X), (∀ x, IsOpen (N x) ∧ x ∈ N x) →
        ∃ D : Set (X), IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ)) := by
  intro h
  let e := Equiv.ulift (α:=X)
  let _ := space complete e
  have d := realize complete e
  obtain ⟨D,c,s,p⟩ := h _ _ d.separation d.metacompact d.layers
    (fun x => basic (assemble stages) e x 0)
    (fun x => ⟨d.open_basic x 0,d.mem_basic x 0⟩)
  exact d.obstruction c s p
