import Conjectures.Erdos.P388.Part045
import Conjectures.Erdos.P388.Part052
import Conjectures.Erdos.P388.Part079
import Conjectures.Erdos.P388.Part081
import Conjectures.Erdos.P388.Part082

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.ProjCertificate
section FileProjCertificate
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.WittGrid
open Consecutive.Detect Consecutive.Final

variable {α K : Type} [Field K]
  {A k l N p m b C₀ W₀ B B' L J e k₀ : ℕ}
  {len : Entry (Index L J) → ℕ}
  {c : Bool → ℝ} {v : Entry (Index L J) → ℝ}
  {δ U γ Δ g δ₀ ω rs qs R G : ℝ}
  {S : Set (Col len → ℤ)} {T : α → Col len → ℤ}

structure Supply (δ : ℝ) (m A b C₀ W₀ e k₀ : ℕ) : Prop where
  slots : 0 < m
  large : 100 ≤ A
  power : 2*b = A
  energy : 0 < C₀
  cap : 0 < e
  start : 0 < k₀
  packet : ∀ {k l : ℕ}, k₀ ≤ k → k₀ ≤ l →
    ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p],
      20*k < p → 20*l < p → e < p →
      ∃ (f : WP Bool (m+1) K) (P : MvPolynomial Bool K),
        Packet p b C₀ W₀ (k*e) (l*e) e (δ*k*A) (δ*l*A) (outer k) (outer l) f P

theorem supply_large (hδ : 0 < δ) :
    ∃ m A b C₀ W₀ e k₀, 10^6 ≤ m ∧ Supply δ m A b C₀ W₀ e k₀ := by
  obtain ⟨m,A,b,C₀,W₀,e,k₀,h1,h2,h3,h4,h5,_,h6,h7⟩ := moving_packet_large hδ
  exact ⟨m,A,b,C₀,W₀,e,k₀,h1,(show 0 < 10^6 by norm_num).trans_le h1,h2,h3,h4,h5,h6,h7⟩

theorem supply (hδ : 0 < δ) : ∃ m A b C₀ W₀ e k₀, Supply δ m A b C₀ W₀ e k₀ := by
  obtain ⟨m,A,b,C₀,W₀,e,k₀,h1,h2,h3,h4,h5,_,h6,h7⟩ := moving_packet hδ
  exact ⟨m,A,b,C₀,W₀,e,k₀,h1,h2,h3,h4,h5,h6,h7⟩

structure IntegerCenters (k l b B B' e N : ℕ) (len : Entry (Index L J) → ℕ)
    (S : Set (Col len → ℤ)) (T : α → Col len → ℤ) : Prop where
  mem : ∀ a, T a ∈ S
  valid : ∀ z ∈ S, (grid L J k l b B B' (movingLeading e k l N)).Valid (HighLabels.raw z) (readAll z)
  nonzero : ∀ a, eval (T a) (mZero len b (movingLeading e k l N)) ≠ 0
  shifts : ∃ (u : α → Bool → ℤ) (z : Bool → ℤ),
    (∀ a, |u a false| ≤ (k:ℤ) ∧ |u a true| ≤ (l:ℤ)) ∧
    ∀ a i, HighLabels.raw (T a) i = z i + u a i

structure Admissible (δ U γ Δ g δ₀ ω rs qs R G : ℝ) (A b W₀ e k₀ k l N B B' : ℕ)
    (len : Entry (Index L J) → ℕ) (c : Bool → ℝ) (v : Entry (Index L J) → ℝ) : Prop where
  largeX : k₀ ≤ k
  largeY : k₀ ≤ l
  longX : e < k
  longY : e < l
  length : 2*e*e+e+1 ≤ N
  tableX : coeffX e N*k < (L+1)*B
  tableY : coeffY e N*l < (J+1)*B'
  radix : 0 ≤ ω
  encoded : ∀ i, len i * ω ≤ v i
  rem : ∀ i, v (remSlot i) ≤ rs
  quo : ∀ i, v (quoSlot i) ≤ qs
  lowerX : δ₀ ≤ k*c false
  lowerY : δ₀ ≤ l*c true
  budget : MovingBudget A b k l e W₀ B B' (fiveCosts c v) (c false) (c true)
    δ U γ Δ (movingLeadingCost e k l N (c false) (c true)) g δ₀ ω rs qs R G

variable [Fintype α] [Fintype K] [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem Supply.realize (h : Supply δ m A b C₀ W₀ e k₀)
    (ha : Admissible δ U γ Δ g δ₀ ω rs qs R G A b W₀ e k₀ k l N B B' len c v)
    (hc : IntegerCenters k l b B B' e N len S T)
    (hk : 20*k < p) (hl : 20*l < p) (he : e < p)
    (hchar : charThreshold e k l ≤ p) (hcard : Fintype.card α < Fintype.card K)
    (hp : ∀ a, (eval (T a) (mZero len b (movingLeading e k l N))).natAbs < p) :
    let τ := movingLeadingCost e k l N (c false) (c true)
    let H := movingCap A e C₀ W₀ δ U G R
    1 ≤ H ∧ Δ+τ ≤ H ∧ b*v divSlot+τ ≤ Δ+τ+g ∧
      ∃ F J', Pair (weights len c ω) (witt p m K '' S) (fun a => witt p m K (T a))
        (liftPoly K (mZero len b (movingLeading e k l N))) (Δ+τ-8*g) H H H F J' := by
  obtain ⟨f,P,hf⟩ := h.packet (K:=K) ha.largeX ha.largeY hk hl he
  obtain ⟨u,z,hd,hs⟩ := hc.shifts
  have hz := movingLabels (m:=m) (K:=K) hc.mem hc.valid hc.nonzero hp u z hd hs
  have hw := movingWeights K v (c:=c) (fun i => ha.budget.nonneg (.coord i))
    ha.radix ha.encoded ha.rem ha.quo
    (le_refl ((coeffX e N*k:ℕ):ℝ)) (le_refl ((coeffY e N*l:ℕ):ℝ))
  have hδ : 0 ≤ δ₀ :=
    le_trans (mul_nonneg (by norm_num) ha.budget.saving.le) ha.budget.drop
  have hp' := leading_pair hf h.cap ha.longX ha.longY ha.length hchar hz hw
    ha.tableX ha.tableY hcard hδ ha.lowerX ha.lowerY
  rw [← lift_mZero] at hp'
  exact ha.budget.output (C:=C₀) hp'

end Consecutive.HighLabels
end
end
end FileProjCertificate

-- Runs.ProjDegree
section FileProjDegree
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Detect Consecutive.Final Consecutive.Elim

variable {α K : Type} [Field K]
  {A k l N p m b C₀ W₀ B B' L J e k₀ : ℕ}
  {len : Entry (Index L J) → ℕ}
  {c : Bool → ℝ} {v : Entry (Index L J) → ℝ}
  {δ U γ Δ g δ₀ ω rs qs R G : ℝ}

theorem direction_deg (c : Bool → ℝ) (ν : Direction e k l) :
    Deg c (ν.cost (c false) (c true)) (directionForm ν) := by
  unfold Direction.cost directionForm linear
  split
  next h =>
    rw [h, map_zero, zero_mul, zero_add]
    exact Deg.C_mul (Deg.X le_rfl) _
  split
  next h =>
    rw [h, map_zero, zero_mul, add_zero]
    exact Deg.C_mul (Deg.X le_rfl) _
  exact Deg.add (Deg.C_mul (Deg.X (le_max_left ..)) _) (Deg.C_mul (Deg.X (le_max_right ..)) _)

theorem leading_deg (hc : ∀ i, 0 ≤ c i) :
    Deg c (movingLeadingCost e k l N (c false) (c true)) (movingLeading e k l N) := by
  refine Deg.prod (fun ν _ => ?_)
  have h (j : ℕ) := (direction_deg c ν).add
    (Deg.C (r := (1 + (j:ℤ))) (ν.cost_nonneg (hc _) (hc _)))
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    Deg.prod (s:=Finset.range (lengths N ν))
      (d:=fun _ => ν.cost (c false) (c true)) (fun j _ => h j)

theorem leading_mZero_degree (hc : ∀ i, 0 ≤ c i) (hω : 0 ≤ ω)
    (hd : len divSlot * ω ≤ v divSlot) :
    Deg (weights len c ω) (b*v divSlot + movingLeadingCost e k l N (c false) (c true))
      (mZero len b (movingLeading e k l N)) :=
  ((readPoly_degree hω divSlot).mono hd |>.pow _).mul ((leading_deg hc).rename fun _ => le_rfl)

theorem Admissible.gamma_le_cap
    (ha : Admissible δ U γ Δ g δ₀ ω rs qs R G A b W₀ e k₀ k l N B B' len c v) (C : ℕ) :
    Δ + movingLeadingCost e k l N (c false) (c true) + g ≤ movingCap A e C W₀ δ U G R := by
  have h := ha.budget
  have h1 := h.rangeNonneg
  have h2 := h.boundNonneg
  have h3 := h.degree
  have h4 : 0 ≤ 2*δ*A*U + 84*(W₀:ℝ)*U + 3*W₀*R := by positivity
  unfold movingCap Final.cap
  linarith only [h.bound, h.small, h4, h1, Nat.cast_nonneg (α:=ℝ) e,
    Nat.cast_nonneg (α:=ℝ) C, Nat.cast_nonneg (α:=ℝ) W₀]

theorem Admissible.degree
    (ha : Admissible δ U γ Δ g δ₀ ω rs qs R G A b W₀ e k₀ k l N B B' len c v) :
    Deg (weights len c ω) (Δ + movingLeadingCost e k l N (c false) (c true) + g)
      (mZero len b (movingLeading e k l N)) := by
  have hc : ∀ i, 0 ≤ c i := fun i => ha.budget.nonneg (.coord i)
  refine (leading_mZero_degree hc ha.radix (ha.encoded divSlot)).mono ?_
  have hd : b * v divSlot ≤ Δ + 3*b*ω := ha.budget.encoded
  linarith only [hd,ha.budget.precision,ha.budget.saving]

end Consecutive.HighLabels
end
end
end FileProjDegree

-- Runs.TransportHigh
section FileTransportHigh
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open Real Filter OAI.NumberTheory.ABC

variable {Axis : Type} [Fintype Axis]

namespace Tuning

variable (R : Tuning Axis)

structure Band (R : Tuning Axis) (H : ℝ) (S : Finset ℕ) : Prop where
  ready : R.Ready H
  prime (p) (hp : p ∈ S) : Nat.Prime p
  lo (p) (hp : p ∈ S) : exp (3 * R.X) ≤ p
  hi (p) (hp : p ∈ S) : log p ≤ exp (-399 * R.X) * H

theorem bands {A : ℝ} (hA : 0 < A) :
    ∀ᶠ H : ℝ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ A * H < p ∧ (p : ℝ) ≤ 2 * A * H) → R.Band H S := by
  filter_upwards [R.ready, R.prime_range hA] with H hr hh
  intro S hp
  have h (p : ℕ) (h : p ∈ S) := hh p (hp p h).2.1 (hp p h).2.2
  exact ⟨hr, fun p h => (hp p h).1, fun p g => (h p g).1, fun p g => (h p g).2⟩

namespace Band

variable {R} {H : ℝ} {S : Finset ℕ} (b : R.Band H S)

abbrev params (Λ : Type) : ProbeParameters where
  σ := R.σ
  s := R.s
  s_lo := R.s_lo
  s_hi := R.s_hi
  K := R.K
  K_lo := R.K_lo
  n_lo := R.n_lo
  H := H
  H_lo := b.ready.large
  Target := Λ
  I := Option (↥S)
  star := none
  prime := HighLabels.prime S
  prime_prime _ hi := b.prime _ (HighLabels.prime_mem _ hi)
  prime_lo _ hi := b.lo _ (HighLabels.prime_mem _ hi)
  prime_hi _ hi := b.hi _ (HighLabels.prime_mem _ hi)

theorem room (Λ : Type) : Room (b.params Λ) Axis :=
  ⟨b.ready.target, b.ready.helper⟩

def signing (Λ : Type) : Signing (b.params Λ) Axis :=
  ⟨R.M, R.sign, R.moments⟩

theorem covers (Λ : Type) : ∀ p ∈ S, ∃ i, i ≠ (b.params Λ).star ∧ (b.params Λ).prime i = p :=
  fun p hp => ⟨some ⟨p,hp⟩, by exact Option.some_ne_none _, rfl⟩

end Band
end Tuning

open HighLabels NumberField

variable {ι Λ : Type} [Fintype ι] {a : Data ι} {len : Entry ι → ℕ}
    {d : ℕ} {X : Bool → ℕ} {u : Λ → Bool → ℤ} {θ : ℕ}
    {x : Λ → Col len → ℤ} {S : Finset ℕ} {H : ℝ} {R : Tuning (Col len)}

theorem integral_points (b : R.Band H S)
    (h : HighLabels.Family a len d X u θ x)
    (hp : ∀ p ∈ S, ¬ p ∣ d)
    (hx : ∀ l j, |(x l j : ℝ)| ≤ exp (2 * H / R.K))
    (hy : ∀ p ∈ S, ∀ l j, |(a.lift (p^R.s) (x l) j : ℝ)| ≤ exp (exp (-390 * R.X) * H)) :
    Integral (b.params Λ) (points a x S R.s) := by
  refine ⟨b.room _, hx, ?_, h.point_congr (s := R.s) (fun p g => ⟨b.prime _ g, hp p g⟩)⟩
  rintro (_|p) hi
  · exact (hi rfl).elim
  exact hy _ p.property

theorem high_readers (K : Type) [Field K] [CharZero K] (b : R.Band H S)
    (h : HighLabels.Family a len d X u θ x)
    (hp : ∀ p ∈ S, ¬ p ∣ d)
    (hx : ∀ l j, |(x l j : ℝ)| ≤ exp (2 * H / R.K))
    (hy : ∀ p ∈ S, ∀ l j, |(a.lift (p^R.s) (x l) j : ℝ)| ≤ exp (exp (-390 * R.X) * H)) :
    ∃ e : ℕ, ∀ᶠ T : ℕ in atTop,
      ∃ r : Readers (b.params Λ) T ((b.signing Λ).encode
        (fun i j => (points a x S R.s i j : 𝓞 K))) (integralMod K (b.params Λ)),
        Fintype.card r.b.D ≤ T ^ e :=
  (integral_points b h hp hx hy).readers K (b.signing Λ)

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportHigh
