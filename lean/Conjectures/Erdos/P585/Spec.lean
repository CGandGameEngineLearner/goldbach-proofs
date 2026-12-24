import Mathlib
import Conjectures.Erdos.P585.K44

/-!
# Shared Interface Specification for Erdos Problem 585 (`2612.05410v1`)

This file pins canonical shared definitions and exact theorem interfaces (`Prop_*`)
across Tracks B, C, and D so all Section 3-9 formalization modules compile in parallel
with zero interface drift and assemble directly into `Conjectures.Erdos.P585`.
-/

namespace Conjectures.Erdos.P585.Spec

open scoped BigOperators
open Conjectures.Erdos.P585

/-! ## Section 1: Shared Graph, Random-Walk, and Spectral Definitions -/

/-- One-step simple random-walk transition kernel `P(x, y)`. -/
noncomputable def rwStep {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) : ℝ :=
  if G.Adj x y then (1 : ℝ) / (G.degree x : ℝ) else 0

/-- `i`-step simple random-walk transition kernel `P^i(x, y)`. -/
noncomputable def rwPow {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → V → V → ℝ
  | 0, x, y => by
      classical
      exact if x = y then 1 else 0
  | n + 1, x, y => ∑ z : V, rwStep G x z * rwPow G n z y

/-- `i`-step random-walk mass from `x` into `B`: `P^i(x, B) = ∑_{y ∈ B} P^i(x, y)`. -/
noncomputable def rwMass {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : ℕ) (x : V) (B : Finset V) : ℝ :=
  ∑ y ∈ B, rwPow G i x y

/-- Uniform upper bound `β_i(B) ≤ β`, i.e. `∀ x, P^i(x, B) ≤ β`. -/
def rwMassLe {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : ℕ) (B : Finset V) (β : ℝ) : Prop :=
  ∀ x : V, rwMass G i x B ≤ β

/-- Spectral subspace `L = span { v : V → ℝ | ∃ μ, ν ≤ |μ| ∧ P v = μ v }` from Section 4. -/
def spectralSubspace {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ν : ℝ) : Submodule ℝ (V → ℝ) :=
  Submodule.span ℝ {v : V → ℝ | ∃ μ : ℝ, ν ≤ |μ| ∧ ∀ x : V, rwOp G v x = μ * v x}

/-- Girth strictly greater than `g`: every cycle has length `> g`. -/
def girthGt {V : Type} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ (u : V) (p : G.Walk u u), p.IsCycle → g < p.length

/-- Graph ball of radius `r` around `x` as a `Finset`. -/
noncomputable def ballFinset {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) (r : ℕ) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun y => G.Reachable x y ∧ G.dist x y ≤ r)

/-- A finite graph is Hamiltonian if it has a cycle visiting every vertex. -/
def IsHamiltonian {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ v : V, v ∈ c.support

/-- A spanning linear forest: acyclic with maximum degree at most `2`. -/
def IsLinearForest {V : Type} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] : Prop :=
  F.IsAcyclic ∧ ∀ v : V, F.degree v ≤ 2

/-- A perfect matching: every vertex has degree `1`. -/
def IsPerfectMatching {V : Type} [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj] : Prop :=
  ∀ v : V, M.degree v = 1

/-- Set of degree-1 endpoints of a linear forest `F`. -/
def endSet {V : Type} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] : Finset V :=
  Finset.univ.filter (fun v => F.degree v = 1)

/-- Set of vertices carrying at least one end label (`deg_F(v) < 2`, i.e. 0 or 1). -/
def activeEndSet {V : Type} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] : Finset V :=
  Finset.univ.filter (fun v => F.degree v < 2)

/-- Standard Section 6-9 scale parameters from equation (6.1) of `2612.05410v1`. -/
noncomputable def sec6_u (d : ℕ) (T : ℝ) : ℕ :=
  Nat.ceil ((10000 : ℝ) * (Real.log T / Real.log (d : ℝ)))

noncomputable def sec6_K (d : ℕ) (T : ℝ) : ℕ :=
  d ^ sec6_u d T

noncomputable def sec6_ell (d : ℕ) (T : ℝ) : ℕ :=
  100 * sec6_u d T

noncomputable def sec6_t1 (d : ℕ) (T : ℝ) : ℕ :=
  100000 * sec6_u d T

noncomputable def sec6_t2 (d : ℕ) (T : ℝ) : ℕ :=
  100 * sec6_t1 d T

/-- A finite graph `G` is `K_{4,4}`-free. -/
def IsK44Free {V : Type} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ A B : Finset V, Disjoint A B → A.card = 4 → B.card = 4 →
    ¬ (∀ a ∈ A, ∀ b ∈ B, G.Adj a b)

/-- A pairing of a finite set `A`: a fixed-point-free involution on `A`, represented as
a 1-regular graph on `A` (edges `s(a, b)` are the paired terminals). -/
def IsPairingOn {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (P : SimpleGraph V) [DecidableRel P.Adj] : Prop :=
  (∀ u v : V, P.Adj u v → u ∈ A ∧ v ∈ A) ∧
  (∀ u ∈ A, P.degree u = 1) ∧
  (∀ u ∉ A, P.degree u = 0)

/-- Disjointness of two simple graphs' edge sets. -/
def EdgeDisjoint {V : Type} (G₁ G₂ : SimpleGraph V) : Prop :=
  ∀ u v : V, ¬ (G₁.Adj u v ∧ G₂.Adj u v)

/-- Induced subgraph on a `Finset S` as a `SimpleGraph S`. -/
abbrev induceFinset {V : Type} (G : SimpleGraph V) (S : Finset V) : SimpleGraph S :=
  G.induce (S : Set V)

/-- Induced bipartite left/right parts on `S`. -/
abbrev induceLeft {V : Type} (L : Set V) (S : Finset V) : Set S :=
  (Subtype.val : S → V) ⁻¹' L

abbrev induceRight {V : Type} (R : Set V) (S : Finset V) : Set S :=
  (Subtype.val : S → V) ⁻¹' R

instance instDecidablePredInduceLeft {V : Type} (L : Set V) [DecidablePred (· ∈ L)] (S : Finset V) :
    DecidablePred (· ∈ induceLeft L S) :=
  fun x => inferInstanceAs (Decidable (x.1 ∈ L))

instance instDecidablePredInduceRight {V : Type} (R : Set V) [DecidablePred (· ∈ R)] (S : Finset V) :
    DecidablePred (· ∈ induceRight R S) :=
  fun x => inferInstanceAs (Decidable (x.1 ∈ R))

/-- Widen the block-size upper bound of a `BlockPartition` (`r₁ ≤ r₂`). -/
def widenBlockPartition {V : Type} {G : SimpleGraph V} {L R : Set V} {r₁ r₂ : ℕ}
    (bp : BlockPartition G L R r₁) (hle : r₁ ≤ r₂) : BlockPartition G L R r₂ where
  bipartite := bp.bipartite
  sameBlock := bp.sameBlock
  refl := bp.refl
  symm := bp.symm
  trans := bp.trans
  block_finite := bp.block_finite
  block_size_le := fun y hy x hx => le_trans (bp.block_size_le y hy x hx) hle

lemma widenBlockPartition_satisfiesCycleCond {V : Type} {G : SimpleGraph V} {L R : Set V}
    {r₁ r₂ g₀ : ℕ} (bp : BlockPartition G L R r₁) (hle : r₁ ≤ r₂)
    (h : bp.SatisfiesCycleCond g₀) :
    (widenBlockPartition bp hle).SatisfiesCycleCond g₀ :=
  h

/-! ## Section 2: External Interfaces (`E3` and `E4`) -/

/-- External `E3` (Janzer-Sudakov 2023 Thm 5.3 for `K_{4,4}`-free graphs):
average degree `≥ C_in * R^2 * log(log Δ + 2)` yields a `lam_out`-almost-regular
bipartite subgraph of average degree `≥ c_out * R / log R`. -/
def Prop_E3 : Prop :=
  ∃ (C_in c_out lam_out R₀ : ℝ),
    0 < C_in ∧ 0 < c_out ∧ 1 ≤ lam_out ∧ 2 ≤ R₀ ∧
    ∀ (R Δ : ℝ), R₀ ≤ R → 4 ≤ Δ →
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsK44Free G →
        (∀ v : V, (G.degree v : ℝ) ≤ Δ) →
        C_in * R ^ 2 * Real.log (Real.log Δ + 2) * (Fintype.card V : ℝ) ≤
          2 * (G.edgeFinset.card : ℝ) →
        ∃ (S : Finset V) (H : SimpleGraph S) (_ : DecidableRel H.Adj)
          (Ls Rs : Set S) (_ : DecidablePred (· ∈ Ls)) (_ : DecidablePred (· ∈ Rs)),
          S.Nonempty ∧
          (∀ u v : S, H.Adj u v → G.Adj u.1 v.1) ∧
          BipartiteParts H Ls Rs ∧
          let dH : ℝ := (2 * (H.edgeFinset.card : ℝ)) / (S.card : ℝ)
          c_out * R / Real.log R ≤ dH ∧
          ∀ u : S, (H.degree u : ℝ) ≤ lam_out * dH

/-- External `E4` (CJMM 2026 Thm 1.13, polynomial-strength form for bipartite graphs):
every `λ`-almost-regular bipartite graph of average degree `d ≥ d₀(λ)` contains a
nonempty `j`-regular bipartite subgraph for every integer `1 ≤ j ≤ c(λ) * d^θ`
(for a fixed absolute exponent `0 < θ ≤ 1`). -/
def Prop_E4 : Prop :=
  ∃ (θ : ℝ), 0 < θ ∧ θ ≤ 1 ∧
    ∀ (lam : ℝ), 1 ≤ lam →
      ∃ (c d₀ : ℝ), 0 < c ∧ 1 ≤ d₀ ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
          (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)] (d : ℝ) (j : ℕ),
          BipartiteParts G L R →
          d₀ ≤ d →
          d * (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) →
          (∀ v : V, (G.degree v : ℝ) ≤ lam * d) →
          1 ≤ j →
          (j : ℝ) ≤ c * d ^ θ →
          ∃ (S : Finset V) (H : SimpleGraph S) (_ : DecidableRel H.Adj)
            (Ls Rs : Set S) (_ : DecidablePred (· ∈ Ls)) (_ : DecidablePred (· ∈ Rs)),
            S.Nonempty ∧
            (∀ u v : S, H.Adj u v → G.Adj u.1 v.1) ∧
            BipartiteParts H Ls Rs ∧
            H.IsRegularOfDegree j

/-! ## Section 3: Track C Interfaces (Sections 4-5 and Proposition 2.1) -/

/-- Section 4 Lemma 4.1 (vertex sampling with general `p_x ∈ [p₀, 1]`, plus optional
uniform-density `p_x = θ` energy bounds and additional row bounds). -/
def Prop_Lemma41 : Prop :=
  ∀ (c_deg C_deg p₀ ν C_P : ℝ) (r : ℕ),
    0 < c_deg → c_deg ≤ C_deg → 0 < p₀ → p₀ ≤ 1 → 0 < ν → ν < p₀ / 4 → 0 < C_P → 1 ≤ r →
    ∃ (C_P' : ℝ), 0 < C_P' ∧
      ∀ (c_row C_row K_row : ℝ), 0 < c_row → c_row ≤ C_row → 0 ≤ K_row →
        ∃ (D₀ : ℝ), 16 ≤ D₀ ∧
          ∀ (D : ℝ), D₀ ≤ D →
            ∃ (M_g T₀ : ℝ), 0 < M_g ∧ 2 ≤ T₀ ∧
              ∀ (T : ℝ), T₀ ≤ T →
            ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
              (H : SimpleGraph V) [DecidableRel H.Adj]
              (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
              (bp : BlockPartition H L R r)
              (p : V → ℝ)
              (extraRows : Finset (Finset V)),
              (Fintype.card V : ℝ) ≤ Real.exp T →
              bp.SatisfiesCycleCond (Nat.ceil (M_g * Real.log T)) →
              (∀ x : V, c_deg * D ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ C_deg * D) →
              ConditionP H C_P T →
              (∀ x : V, p₀ ≤ p x ∧ p x ≤ 1) →
              (∀ A ∈ extraRows, c_row * D ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ C_row * D) →
              (∀ x : V, ((extraRows.filter (fun A => x ∈ A)).card : ℝ) ≤ K_row * D) →
              ∃ S : Finset V,
                S.Nonempty ∧
                (∀ x : V,
                  |(∑ y ∈ H.neighborFinset x ∩ S, (1 : ℝ) / p y) - (H.degree x : ℝ)| ≤
                    D ^ (-(1 / 16 : ℝ)) * (H.degree x : ℝ)) ∧
                ConditionP (induceFinset H S) C_P' T ∧
                (∀ θ : ℝ, (∀ x : V, p x = θ) →
                  (∀ A ∈ extraRows,
                    |(∑ _y ∈ A ∩ S, (1 : ℝ) / θ) - (A.card : ℝ)| ≤
                      D ^ (-(1 / 16 : ℝ)) * (A.card : ℝ)) ∧
                  (∀ g ∈ spectralSubspace H ν,
                    (∑ x ∈ S, localDirichlet H x g) ≤ 4 * θ * dirichletEnergy H g) ∧
                  (∀ g ∈ spectralSubspace H ν,
                    dirichletEnergy (induceFinset H S) (fun x => g x.1) ≤
                      2 * θ ^ 2 * dirichletEnergy H g))

/-- Section 5 Lemma 5.1 (deleting a sparse vertex set `Z` preserves `(P)` and bounds
majority-extension energy and `B ∩ S*`). -/
def Prop_Lemma51 : Prop :=
  ∀ (c_deg C_deg ν C_P : ℝ),
    0 < c_deg → c_deg ≤ C_deg → 0 < ν → ν < 1 / 4 → 0 < C_P →
    ∃ (η₀ C_P' C_ext : ℝ), 0 < η₀ ∧ η₀ < 1 / 4 ∧ 0 < C_P' ∧ 0 < C_ext ∧
      ∀ (D T η : ℝ), 1 ≤ D → 2 ≤ T → 0 < η → η ≤ η₀ →
        ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
          (H : SimpleGraph V) [DecidableRel H.Adj] (Z : Finset V),
          (∀ x : V, c_deg * D ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ C_deg * D) →
          ConditionP H C_P T →
          (∀ x : V, rwMass H 1 x Z ≤ η) →
          (∀ g ∈ spectralSubspace H ν,
            (∑ x ∈ Z, localDirichlet H x g) ≤ η * dirichletEnergy H g) →
          let W : Finset V := Finset.univ \ Z
          W.Nonempty ∧
          ConditionP (induceFinset H W) C_P' T ∧
          (∀ (S : Finset W), 2 * S.card ≤ W.card →
            ∃ Sstar : Finset V,
              (∀ w : W, w.1 ∈ Sstar ↔ w ∈ S) ∧
              let f : V → ℝ := fun v => if v ∈ Sstar then 1 else 0
              (∑ x ∈ Z, localDirichlet H x f) ≤ C_ext * η * dirichletEnergy H f ∧
              (∀ (B : Finset V) (i : ℕ),
                B ⊆ Z → rwMassLe H i B (ν ^ (2 * i) * T ^ (-4 : ℤ)) →
                D * ((B ∩ Sstar).card : ℝ) ≤ C_ext * (η + T ^ (-2 : ℤ)) * dirichletEnergy H f))

/-- Section 5 Lemma 5.3 (balancing: deleting vertices to obtain `(P)` and `(B)` with
`γ = C_53 * ρ * ln D`, losing `≤ 4ρ` in every neighborhood and extra row). -/
def Prop_Lemma53 : Prop :=
  ∀ (ν C_P : ℝ) (r : ℕ),
    0 < ν → ν < 1 / 4 → 0 < C_P → 1 ≤ r →
    ∃ (C_P' C_53 : ℝ), 0 < C_P' ∧ 0 < C_53 ∧
      ∀ (c_row C_row K_row : ℝ), 0 < c_row → c_row ≤ C_row → 0 ≤ K_row →
        ∃ (D₀ : ℝ), 64 ≤ D₀ ∧
          ∀ (D ρ : ℝ), D₀ ≤ D → D ^ (-(1 / 20 : ℝ)) ≤ ρ → ρ ≤ (Real.log D) ^ (-2 : ℤ) →
            ∃ (M_g T₀ : ℝ), 0 < M_g ∧ 2 ≤ T₀ ∧
              ∀ (T : ℝ), T₀ ≤ T →
            ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
              (H : SimpleGraph V) [DecidableRel H.Adj]
              (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
              (bp : BlockPartition H L R r)
              (extraRows : Finset (Finset V)),
              (Fintype.card V : ℝ) ≤ Real.exp T →
              bp.SatisfiesCycleCond (Nat.ceil (M_g * Real.log T)) →
              ConditionP H C_P T →
              (∀ x : V, |(H.degree x : ℝ) / D - 1| ≤ ρ / 2) →
              (∀ A ∈ extraRows, c_row * D ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ C_row * D) →
              (∀ x : V, ((extraRows.filter (fun A => x ∈ A)).card : ℝ) ≤ K_row * D) →
              ∃ (W : Finset V),
                W.Nonempty ∧
                ConditionP (induceFinset H W) C_P' T ∧
                ConditionB (induceFinset H W) (induceLeft L W) (induceRight R W)
                  D (C_53 * ρ * Real.log D) ∧
                (∀ x : V, ((H.neighborFinset x \ W).card : ℝ) ≤ 4 * ρ * (H.degree x : ℝ)) ∧
                (∀ A ∈ extraRows, ((A \ W).card : ℝ) ≤ 4 * ρ * (A.card : ℝ)) ∧
                (∀ g ∈ spectralSubspace H ν,
                  (∑ x ∈ Finset.univ \ W, localDirichlet H x g) ≤
                    8 * ρ * dirichletEnergy H g)

/-- Section 5 Lemma 5.4 (signing any edge subset `F ⊆ E(H)` splitting each block evenly
with degree bound, Dirichlet energy bound `(5.3)`, and cut discrepancy `(5.4)`). -/
def Prop_Lemma54 : Prop :=
  ∃ (C_54 : ℝ), 0 < C_54 ∧
    ∀ (ε C_P : ℝ), 0 < ε → 0 < C_P →
      ∃ (R_Dr : ℝ), 16 ≤ R_Dr ∧
        ∀ (D : ℝ) (r : ℕ), 1 ≤ r → R_Dr * (r : ℝ) ≤ D →
          ∃ (M_g T₀ : ℝ), 0 < M_g ∧ 2 ≤ T₀ ∧
            ∀ (T : ℝ), T₀ ≤ T →
              ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
                (H : SimpleGraph V) [DecidableRel H.Adj]
                (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
                (bp : BlockPartition H L R r)
                (F : SimpleGraph V) [DecidableRel F.Adj],
                F ≤ H →
                (Fintype.card V : ℝ) ≤ Real.exp T →
                bp.SatisfiesCycleCond (Nat.ceil (M_g * Real.log T)) →
                ConditionP H C_P T →
                (∀ x : V, D / 4 ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ 4 * D) →
                ∃ σ : V → V → ℝ,
                  (∀ u v : V, σ u v = σ v u) ∧
                  (∀ u v : V, F.Adj u v → σ u v = 1 ∨ σ u v = -1) ∧
                  (∀ u v : V, ¬ F.Adj u v → σ u v = 0) ∧
                  (∀ y ∈ R, ∀ x : V, H.Adj y x →
                    letI := Classical.decPred (fun z => bp.sameBlock y x z)
                    |∑ z ∈ (H.neighborFinset y).filter (fun z => bp.sameBlock y x z), σ y z| ≤ 1) ∧
                  (∀ x : V,
                    |∑ y ∈ H.neighborFinset x, σ x y| ≤ D ^ (-(1 / 20 : ℝ)) * (H.degree x : ℝ)) ∧
                  (∀ f : V → ℝ,
                    |(1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (f x - f y) ^ 2| ≤
                      ε * dirichletEnergy H f) ∧
                  (∀ S : Finset V,
                    |∑ x ∈ S, partSign L x * ∑ y ∈ H.neighborFinset x, σ x y| ≤
                      C_54 * D ^ (-(1 / 20 : ℝ)) * Real.log D *
                        ((cutLeftCount H L S : ℝ) + (cutRightCount H R S : ℝ)))

/-! ## Section 4: Track D Interfaces (Sections 6-9 and Theorem 1.2) -/

/-- Section 6 Lemma 6.2 (path covers (i) and (ii) on a spanning subgraph `J` with
edge-disjoint perfect matching `M`, inside host `H`). -/
def Prop_Lemma62 : Prop :=
  ∀ (c_J C_J C_P : ℝ), 0 < c_J → c_J ≤ C_J → 0 < C_P →
    ∃ (d₀ : ℕ), 16 ≤ d₀ ∧
      ∀ (d : ℕ), d₀ ≤ d →
        ∃ (M_g T₀ : ℝ), 0 < M_g ∧ 2 ≤ T₀ ∧
          ∀ (T : ℝ), T₀ ≤ T →
            ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
              (H : SimpleGraph V) [DecidableRel H.Adj]
              (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
              (U : Finset V) (M J : SimpleGraph U)
              [DecidableRel M.Adj] [DecidableRel J.Adj] (D_J : ℝ),
              BipartiteParts H L R →
              (Fintype.card V : ℝ) ≤ Real.exp T →
              girthGt H (Nat.ceil (M_g * Real.log T)) →
              ConditionP H C_P T →
              ConditionB H L R (d : ℝ) ((d : ℝ) ^ (-(1 / 40 : ℝ))) →
              U.Nonempty →
              M ≤ induceFinset H U →
              J ≤ induceFinset H U →
              EdgeDisjoint M J →
              IsPerfectMatching M →
              c_J * (d : ℝ) ≤ D_J → D_J ≤ C_J * (d : ℝ) →
              ConditionP J C_P T →
              ConditionB J (induceLeft L U) (induceRight R U) D_J (1 / 2) →
              -- Part (i): base paths with max length ≤ K^9, single-interval in 20ℓ-balls, β_ℓ(P₀) ≤ K^{-7}
              (∃ (F : SimpleGraph U) (_ : DecidableRel F.Adj),
                M ≤ F ∧ F ≤ M ⊔ J ∧ IsLinearForest F ∧
                (∀ x : U, (Finset.univ.filter (fun y : U => F.Reachable x y)).card ≤
                  (sec6_K d T) ^ 9) ∧
                (∀ (x : V) (u v : U),
                  u.1 ∈ ballFinset H x (20 * sec6_ell d T) →
                  v.1 ∈ ballFinset H x (20 * sec6_ell d T) →
                  F.Reachable u v →
                  ∀ (p : F.Walk u v), p.IsPath →
                    ∀ w ∈ p.support, w.1 ∈ ballFinset H x (20 * sec6_ell d T)) ∧
                rwMassLe H (sec6_ell d T) ((endSet F).map ⟨Subtype.val, Subtype.val_injective⟩)
                  (((sec6_K d T : ℝ)) ^ (-7 : ℤ))) ∧
              -- Part (ii): ends split into A₁, A₂ with |A_i ∩ B_H(x, 2 t_i)| ≤ d^{t_i / 4}
              (∃ (F : SimpleGraph U) (_ : DecidableRel F.Adj) (A₁ A₂ : Finset V),
                M ≤ F ∧ F ≤ M ⊔ J ∧ IsLinearForest F ∧
                ((endSet F).map ⟨Subtype.val, Subtype.val_injective⟩) ⊆ A₁ ∪ A₂ ∧
                (∀ x : V, ((A₁ ∩ ballFinset H x (2 * sec6_t1 d T)).card : ℝ) ≤
                  (d : ℝ) ^ ((sec6_t1 d T : ℝ) / 4)) ∧
                (∀ x : V, ((A₂ ∩ ballFinset H x (2 * sec6_t2 d T)).card : ℝ) ≤
                  (d : ℝ) ^ ((sec6_t2 d T : ℝ) / 4)))

/-- Section 7 Lemma 7.1 (disjoint connections outside `B` for any pairing of `A ⊆ B`
with `β_ℓ(A) ≤ K^{-5}`). -/
def Prop_Lemma71 : Prop :=
  ∀ (δ ν C_P : ℝ), 0 < δ → δ < 1 / 8 → 0 < ν → ν < δ / 100 → 0 < C_P →
    ∃ (η₀ : ℝ) (d₀ : ℕ), 0 < η₀ ∧ 16 ≤ d₀ ∧
      ∀ (d : ℕ), d₀ ≤ d →
        ∃ (M_g T₀ : ℝ), 0 < M_g ∧ 2 ≤ T₀ ∧
          ∀ (T : ℝ), T₀ ≤ T →
            ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
              (H : SimpleGraph V) [DecidableRel H.Adj]
              (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
              (B A : Finset V) (Pair : SimpleGraph V) [DecidableRel Pair.Adj],
              BipartiteParts H L R →
              (Fintype.card V : ℝ) ≤ Real.exp T →
              girthGt H (Nat.ceil (M_g * Real.log T)) →
              ConditionP H C_P T →
              ConditionB H L R (d : ℝ) ((d : ℝ) ^ (-(1 / 40 : ℝ))) →
              (∀ x : V, rwMass H 1 x B ≤ η₀) →
              (∀ g ∈ spectralSubspace H ν,
                (∑ x ∈ B, localDirichlet H x g) ≤ η₀ * dirichletEnergy H g) →
              A ⊆ B →
              rwMassLe H (sec6_ell d T) A (((sec6_K d T : ℝ)) ^ (-5 : ℤ)) →
              IsPairingOn A Pair →
              ∃ (Q : SimpleGraph V) (_ : DecidableRel Q.Adj) (Z : Finset V),
                Q ≤ H ∧
                Disjoint Z B ∧
                (∀ u v : V, Q.Adj u v → u ∈ A ∪ Z ∧ v ∈ A ∪ Z) ∧
                (∀ u v : V, Q.Adj u v → ¬ (u ∈ A ∧ v ∈ A)) ∧
                (∀ u ∈ A, Q.degree u = 1) ∧
                (∀ u ∈ Z, Q.degree u = 2) ∧
                (∀ u ∉ A ∪ Z, Q.degree u = 0) ∧
                (∀ u v : V, Pair.Adj u v → Q.Reachable u v) ∧
                Q.IsAcyclic ∧
                (∀ x : V, rwMass H 1 x Z ≤ δ) ∧
                rwMassLe H (sec6_ell d T) Z (T ^ (-10 : ℤ))

/-- Section 7 Lemma 7.2 (switches on `s - 1` disjoint even cycles of length `≥ 4` avoiding
`2s` terminals `P₀`, yielding a fixed pairing `Pair` on `P₀ ∪ C` such that replacing
`Pair` by any disjoint-interior path realization `Q` plus ANY outside pairing `P_out`
of `P₀` admits alternating matching choices on the cycles forming a connected 2-regular
graph on `V(Q) ∪ V(P_out)`). -/
def Prop_Lemma72 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (s : ℕ) (P₀ : Finset V)
    (Cyc : Fin (s - 1) → SimpleGraph V) [∀ i, DecidableRel (Cyc i).Adj]
    (CVert : Fin (s - 1) → Finset V),
    1 ≤ s →
    P₀.card = 2 * s →
    (∀ i, Disjoint (CVert i) P₀) →
    (∀ i j, i ≠ j → Disjoint (CVert i) (CVert j)) →
    (∀ i, Even (CVert i).card ∧ 4 ≤ (CVert i).card) →
    (∀ i, ∀ u v : V, (Cyc i).Adj u v → u ∈ CVert i ∧ v ∈ CVert i) →
    (∀ i, ∀ u ∈ CVert i, (Cyc i).degree u = 2) →
    (∀ i, ∀ u v : V, u ∈ CVert i → v ∈ CVert i → (Cyc i).Reachable u v) →
    let C : Finset V := Finset.univ.biUnion CVert
    ∃ (Pair : SimpleGraph V) (_ : DecidableRel Pair.Adj),
      IsPairingOn (P₀ ∪ C) Pair ∧
      ∀ (Q : SimpleGraph V) [DecidableRel Q.Adj] (Z : Finset V),
        Disjoint Z (P₀ ∪ C) →
        (∀ u v : V, Q.Adj u v → u ∈ (P₀ ∪ C) ∪ Z ∧ v ∈ (P₀ ∪ C) ∪ Z) →
        (∀ u v : V, Q.Adj u v → ¬ (u ∈ P₀ ∪ C ∧ v ∈ P₀ ∪ C)) →
        (∀ u ∈ P₀ ∪ C, Q.degree u = 1) →
        (∀ u ∈ Z, Q.degree u = 2) →
        (∀ u ∉ (P₀ ∪ C) ∪ Z, Q.degree u = 0) →
        (∀ u v : V, Pair.Adj u v → Q.Reachable u v) →
        Q.IsAcyclic →
        ∀ (F_out : SimpleGraph V) [DecidableRel F_out.Adj] (U_out : Finset V),
          P₀ ⊆ U_out →
          Disjoint U_out (C ∪ Z) →
          (∀ u v : V, F_out.Adj u v → u ∈ U_out ∧ v ∈ U_out) →
          (∀ u ∈ P₀, F_out.degree u = 1) →
          (∀ u ∈ U_out \ P₀, F_out.degree u = 2) →
          (∀ u ∉ U_out, F_out.degree u = 0) →
          F_out.IsAcyclic →
          ∃ (Sw : SimpleGraph V) (_ : DecidableRel Sw.Adj),
            (∀ u v : V, Sw.Adj u v → ∃ i, (Cyc i).Adj u v) ∧
            (∀ u ∈ C, Sw.degree u = 1) ∧
            (∀ u ∉ C, Sw.degree u = 0) ∧
            let Full := Q ⊔ F_out ⊔ Sw
            let V_all : Finset V := U_out ∪ C ∪ Z
            (∀ u v : V, Full.Adj u v → u ∈ V_all ∧ v ∈ V_all) ∧
            (∀ u ∈ V_all, Full.degree u = 2) ∧
            (∀ u v : V, u ∈ V_all → v ∈ V_all → Full.Reachable u v)

/-- Section 8 Lemma 8.1 (separating ends in `H[W]` via Posa rotations). -/
def Prop_Lemma81 : Prop :=
  ∃ (d₀ : ℕ), 16 ≤ d₀ ∧
    ∀ (d : ℕ), d₀ ≤ d →
      ∃ (M_g T₀ : ℝ), 0 < M_g ∧ 2 ≤ T₀ ∧
        ∀ (T : ℝ), T₀ ≤ T →
          ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
            (H : SimpleGraph V) [DecidableRel H.Adj]
            (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
            (W : Finset V)
            (F₀ : SimpleGraph W) [DecidableRel F₀.Adj] (A₁ A₂ : Finset V)
            (Rel : V → V → Prop) [DecidableRel Rel],
            BipartiteParts H L R →
            (Fintype.card V : ℝ) ≤ Real.exp T →
            girthGt H (Nat.ceil (M_g * Real.log T)) →
            ConditionB H L R (d : ℝ) ((d : ℝ) ^ (-(1 / 40 : ℝ))) →
            W.Nonempty →
            (∀ w : W, (d : ℝ) / 2 ≤ ((induceFinset H W).degree w : ℝ)) →
            F₀ ≤ induceFinset H W →
            IsLinearForest F₀ →
            ((endSet F₀).map ⟨Subtype.val, Subtype.val_injective⟩) ⊆ A₁ ∪ A₂ →
            (∀ w : W, F₀.degree w ≠ 0) →
            (∀ x : V, ((A₁ ∩ ballFinset H x (2 * sec6_t1 d T)).card : ℝ) ≤
              (d : ℝ) ^ ((sec6_t1 d T : ℝ) / 4)) →
            (∀ x : V, ((A₂ ∩ ballFinset H x (2 * sec6_t2 d T)).card : ℝ) ≤
              (d : ℝ) ^ ((sec6_t2 d T : ℝ) / 4)) →
            (∀ x : V, Rel x x) →
            (∀ x y : V, Rel x y → Rel y x) →
            (∀ x : V, (Finset.univ.filter (fun y => Rel x y)).card ≤ (sec6_K d T) ^ 2000) →
            ∃ (F : SimpleGraph W) (_ : DecidableRel F.Adj),
              F ≤ induceFinset H W ∧
              IsLinearForest F ∧
              (∀ w : W, F.degree w ≠ 0) ∧
              (∀ u v : W, u ≠ v → F.degree u = 1 → F.degree v = 1 → ¬ Rel u.1 v.1)

/-- Section 8 Lemma 8.2 (alternating connections attaching `W` to `U` with exact end set `P₀`). -/
def Prop_Lemma82 : Prop :=
  ∀ (c_J C_J C_P : ℝ), 0 < c_J → c_J ≤ C_J → 0 < C_P →
    ∃ (d₀ : ℕ), 16 ≤ d₀ ∧
      ∀ (d : ℕ), d₀ ≤ d →
        ∃ (M_g T₀ : ℝ), 0 < M_g ∧ 2 ≤ T₀ ∧
          ∀ (T : ℝ), T₀ ≤ T →
            ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
              (H : SimpleGraph V) [DecidableRel H.Adj]
              (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
              (U W : Finset V)
              (M P_base J : SimpleGraph U)
              [DecidableRel M.Adj] [DecidableRel P_base.Adj] [DecidableRel J.Adj] (D_J : ℝ)
              (F_W : SimpleGraph W) [DecidableRel F_W.Adj] (A₁ A₂ : Finset V),
              BipartiteParts H L R →
              (Fintype.card V : ℝ) ≤ Real.exp T →
              girthGt H (Nat.ceil (M_g * Real.log T)) →
              ConditionP H C_P T →
              ConditionB H L R (d : ℝ) ((d : ℝ) ^ (-(1 / 40 : ℝ))) →
              U.Nonempty →
              Disjoint U W →
              (W.filter (· ∈ L)).card = (W.filter (· ∈ R)).card →
              (∀ x ∉ U, ∃ y ∈ U, H.Adj x y) →
              M ≤ P_base →
              P_base ≤ induceFinset H U →
              J ≤ induceFinset H U →
              EdgeDisjoint P_base J →
              IsPerfectMatching M →
              IsLinearForest P_base →
              (∀ x : U, (Finset.univ.filter (fun y : U => P_base.Reachable x y)).card ≤
                (sec6_K d T) ^ 9) →
              (∀ (x : V) (u v : U),
                u.1 ∈ ballFinset H x (20 * sec6_ell d T) →
                v.1 ∈ ballFinset H x (20 * sec6_ell d T) →
                P_base.Reachable u v →
                ∀ (p : P_base.Walk u v), p.IsPath →
                  ∀ w ∈ p.support, w.1 ∈ ballFinset H x (20 * sec6_ell d T)) →
              c_J * (d : ℝ) ≤ D_J → D_J ≤ C_J * (d : ℝ) →
              ConditionP J C_P T →
              ConditionB J (induceLeft L U) (induceRight R U) D_J (1 / 2) →
              (∀ w : W, (d : ℝ) / 2 ≤ ((induceFinset H W).degree w : ℝ)) →
              F_W ≤ induceFinset H W →
              IsLinearForest F_W →
              (∀ w : W, F_W.degree w ≠ 0) →
              ((endSet F_W).map ⟨Subtype.val, Subtype.val_injective⟩) ⊆ A₁ ∪ A₂ →
              (∀ x : V, ((A₁ ∩ ballFinset H x (2 * sec6_t1 d T)).card : ℝ) ≤
                (d : ℝ) ^ ((sec6_t1 d T : ℝ) / 4)) →
              (∀ x : V, ((A₂ ∩ ballFinset H x (2 * sec6_t2 d T)).card : ℝ) ≤
                (d : ℝ) ^ ((sec6_t2 d T : ℝ) / 4)) →
              ∃ (F : SimpleGraph V) (_ : DecidableRel F.Adj),
                F ≤ H ∧
                (∀ u v : V, F.Adj u v → u ∈ U ∪ W ∧ v ∈ U ∪ W) ∧
                (∀ u ∈ (endSet P_base).map ⟨Subtype.val, Subtype.val_injective⟩, F.degree u = 1) ∧
                (∀ u ∈ (U ∪ W) \ ((endSet P_base).map ⟨Subtype.val, Subtype.val_injective⟩),
                  F.degree u = 2) ∧
                (∀ u ∉ U ∪ W, F.degree u = 0) ∧
                F.IsAcyclic

/-! ## Section 5: Top-Level Milestone Interfaces (`Theorem 1.2` and `Proposition 2.1`) -/

/-- Theorem 1.2 of `2612.05410v1`: Hamiltonicity criterion for bipartite graphs with
high girth, spectral gap `(P)`, and balanced weights `(B)` with error `d^{-1/40}`. -/
def Prop_Theorem12 : Prop :=
  ∃ (d₀ : ℕ), 16 ≤ d₀ ∧
    ∀ (d : ℕ), d₀ ≤ d → ∀ (C_P : ℝ), 0 < C_P →
      ∃ (M_g T₀ : ℝ), 0 < M_g ∧ 2 ≤ T₀ ∧
        ∀ (T : ℝ), T₀ ≤ T →
          ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
            (H : SimpleGraph V) [DecidableRel H.Adj]
            (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)],
            BipartiteParts H L R →
            (Fintype.card V : ℝ) ≤ Real.exp T →
            girthGt H (Nat.ceil (M_g * Real.log T)) →
            ConditionP H C_P T →
            ConditionB H L R (d : ℝ) ((d : ℝ) ^ (-(1 / 40 : ℝ))) →
            IsHamiltonian H

/-- Proposition 2.1 of `2612.05410v1` (specialized to `k = 2`, blocks of size at most `3`):
every nonempty `D*`-regular bipartite graph on `≤ e^T` vertices satisfying Condition (2.1)
with blocks of size `≤ 3` and `g₀ ≥ M_g ln T` contains two edge-disjoint cycles on a common
vertex set. -/
def Prop_Prop21 : Prop :=
  ∃ (Dstar : ℕ), 64 ≤ Dstar ∧
    ∃ (M_g T₀ : ℝ), 0 < M_g ∧ 2 ≤ T₀ ∧
      ∀ (T : ℝ), T₀ ≤ T →
        ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
          (G : SimpleGraph V) [DecidableRel G.Adj]
          (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
          (bp : BlockPartition G L R 3),
          (Fintype.card V : ℝ) ≤ Real.exp T →
          G.IsRegularOfDegree Dstar →
          bp.SatisfiesCycleCond (Nat.ceil (M_g * Real.log T)) →
          HasTwoEdgeDisjointCycles G

end Conjectures.Erdos.P585.Spec
