import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Arith.Scl
import Conjectures.Erdos.P388.Part039
import Conjectures.Erdos.P388.Part040
import Conjectures.Erdos.P388.Part045
import Conjectures.Erdos.P388.Part105
import Conjectures.Erdos.P388.Part109
import Conjectures.Erdos.P388.Part110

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

-- Runs.TransportEmbed
section FileTransportEmbed
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Transport (red red_mul)
open OAI.NumberTheory.ABC.Witt (W)

variable {P : ProbeParameters} {L : ℝ} {T : ℕ} {Q : Families P.s P.s}
    {y : P.I → P.Target × Fin P.σ.n → ℤ}
    {K : Type} [Field K]

namespace Buffered

variable {b : Buffered P L T Q.onInt y}
    {i : P.I} {j : P.Target × Fin P.σ.n}
    {E : 𝓞 K → 𝓞 K → Prop}
    {F : Type} [Field F] {u : 𝓞 F}

theorem sent_map (f : F →+* K) (g : 𝓞 F →+* 𝓞 K)
    (hg : ∀ x, (g x : K) = f x)
    (h : b.Sent i j u (fun x y => E (g x) (g y))) :
    b.Sent i j (g u) E := by
  obtain ⟨U, hU, he⟩ := h
  unfold Ready at hU
  refine ⟨U.map g, ?_, ?_⟩
  · have H := Gamma.good_map f g hg hU
    have hc : g.comp (Int.castRingHom (𝓞 F)) = Int.castRingHom (𝓞 K) := Subsingleton.elim _ _
    unfold Ready
    simpa only [Function.comp_def, castMask, map_mul, map_central, ← Unitriangular.map_comp,
      hc] using! H
  intro r t
  have eq : (U * castMatrix F b.via).map g = U.map g * castMatrix K b.via := by
    rw [Matrix.map_mul]
    congr 1
    ext a c
    simp [castMatrix]
  rw [← eq, Matrix.map_apply]
  simpa only [map_intCast] using he r t

open Gamma Gamma.Correction

theorem sent_from_ride [CharZero F]
    (hi : i ≠ P.star)
    (f : F →+* K) (g : 𝓞 F →+* 𝓞 K)
    (hg : ∀ x, (g x : K) = f x)
    (φ : 𝓞 F →+* ZMod (P.prime i ^ P.prec T))
    (matchφ : ∀ x z, φ x = φ z → E (g x) (g z))
    {N B r m ν : ℕ} {h δ : ℝ}
    (hh : h ≤ allowance P T i / 2) (hd : δ ≤ error P / 2)
    (dv : Gamma.length P.s L N B r m ν ∣ Fintype.card b.D)
    (ride : let masks := expanded P.s L N B r m ν (Int.castRingHom (𝓞 F))
            FixedRide φ Q (central P.s (y i j : 𝓞 F) * masks ·)
              (central P.s u * masks ·) h δ) :
    b.Sent i j (g u) E := by
  apply sent_map f g hg
  let source : OAI.NumberTheory.ABC.Transport.Box P.s L → G P.s (𝓞 F) :=
    fun a => central P.s (y i j : 𝓞 F) * castMask F a.val
  let dest : OAI.NumberTheory.ABC.Transport.Box P.s L → G P.s (𝓞 F) :=
    fun a => central P.s u * castMask F a.val
  have t : FixedRide φ Q (source ∘ b.buffer) (dest ∘ b.buffer) h δ :=
    FixedRide.enlarge (x := source) (y := dest)
      (f := projection (s := P.s) (L := L) (N := N) (B := B) (r := r) (m := m) (ν := ν))
      ride projection_even b.buffer_even dv
  obtain ⟨V, hv, same⟩ := (t.mono hh hd).forward
  exact sent_middle hi φ matchφ (V := V) hv same

end Buffered
end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportEmbed

-- Runs.TransportFibre
section FileTransportFibre
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport
open Consecutive.Flat Consecutive.Fibre

variable {P : ProbeParameters} {L : ℝ} {T d W q : ℕ} {Q : Families P.s P.s}
    {K : Type} [Field K]

def Raw (d : ℕ) (i : P.I) [Fact (P.prime i).Prime] (t : ℤ) (v : 𝓞 K)
    (E : ℕ → 𝓞 K → 𝓞 K → Prop) : Prop :=
  ∃ (x c u k : ℤ) (z : ℤ_[P.prime i]) (r : Place (P.prime i) d P.s x c u k z)
    (f : GroupField z →+* K) (U : Polynomial ℤ),
    let g := RingOfIntegers.mapRingHom f
    let F := fibrePolynomial ℤ d c
    U.natDegree ≤ d ∧ (mass U : ℝ) ≤ exp (span P 390) ∧
    (P.prime i : ℤ)^P.s ∣ t - U.eval x ∧
    v = g (scaleAt F u k (P.prime i) P.s r.beta * atRoot U r.beta) ∧
    ∀ b w w', groupReduction z b w = groupReduction z b w' → E b (g w) (g w')

def Delivers (P : ProbeParameters) (d W : ℕ) (L : ℝ) (q T : ℕ) (Q : Families P.s P.s)
    (i : P.I) (t : ℤ) (v : 𝓞 K) (E : ℕ → 𝓞 K → 𝓞 K → Prop) (w : ℤ) : Prop :=
  |(w : ℝ)| ≤ exp (span P 388) ∧ (P.prime i : ℤ)^P.s ∣ t - w ∧
  ∀ (y : P.I → Column P → ℤ) (b : Buffered P L T Q.onInt y),
    Gamma.Network.extra P d W L q ∣ Fintype.card b.D →
    ∀ j, y i j = w → b.Sent i j v (E (P.prec T))

theorem Raw.proxy (C : Setup P) (w : Gamma.Network.Window P d W) (hL : span P 300 ≤ L)
    (str : Q.Strong (Gamma.fullFlag P.s) P.σ.a C.q)
    {i : P.I} [hl : Fact (P.prime i).Prime] (hi : i ≠ P.star)
    (hlo : exp (4 * P.X) * d ≤ P.prime i) (hhi : P.prime i ≤ W)
    {t : ℤ} {v : 𝓞 K} {E : ℕ → 𝓞 K → 𝓞 K → Prop}
    (a : Raw (P := P) d i t v E) :
    ∃ u, Delivers P d W L C.q C.T Q i t v E u := by
  obtain ⟨x, c, u, k, z, r, f, U, hd, hm, ht, hv, he⟩ := a
  obtain ⟨j₀, hb, hj, trip⟩ := Gamma.Network.middle C w hL str hi hlo hhi r hd hm
  refine ⟨j₀, hb, ?_, ?_⟩
  · have dv := dvd_trans (pow_dvd_pow (P.prime i : ℤ) (show P.s ≤ 2 * P.s by omega)) hj
    simpa only [sub_sub_sub_cancel_right] using dvd_sub ht dv
  intro y b hvd j hval
  obtain ⟨V, hg, hh⟩ := trip b.buffer b.buffer_even hvd
  rw [hv]
  apply Buffered.sent_map f (RingOfIntegers.mapRingHom f) (fun _ => rfl)
  refine Buffered.sent_middle hi (groupReduction z (P.prec C.T)) (he _) (V := V) ?_ hh
  unfold Buffered.Middle
  rw [hval]
  exact hg

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportFibre

-- Runs.TransportJoint
section FileTransportJoint
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport
open Consecutive.Flat Consecutive.Fibre

variable {P : ProbeParameters} {L : ℝ} {T d W q : ℕ} {Q : Families P.s P.s}
    {K : Type} [Field K]

structure Presented (P : ProbeParameters) (d W : ℕ)
    (t : Column P → ℤ) (v : P.I → Column P → 𝓞 K)
    (E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop) : Prop where
  window : Gamma.Network.Window P d W
  lo (i) (hi : i ≠ P.star) : exp (4 * P.X) * d ≤ P.prime i
  hi (i) (h : i ≠ P.star) : P.prime i ≤ W
  small (j) : |(t j : ℝ)| ≤ exp (3 * P.H / P.K)
  target (j) : v P.star j = (t j : 𝓞 K)
  helper (i) (hi : i ≠ P.star) [Fact (P.prime i).Prime] (j) :
    Raw (P := P) d i (t j) (v i j) (E i)

variable {t : Column P → ℤ} {v : P.I → Column P → 𝓞 K}
    {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}

theorem Presented.proxies (labels : Presented P d W t v E)
    (C : Setup P) (hL : span P 300 ≤ L)
    (str : Q.Strong (Gamma.fullFlag P.s) P.σ.a C.q) :
    ∃ y : P.I → Column P → ℤ, Small P y ∧ (∀ j, y P.star j = t j) ∧
      (∀ i, i ≠ P.star → ∀ j, Delivers P d W L C.q C.T Q i (t j) (v i j) (E i) (y i j)) := by
  have aux (i : P.I) (j : Column P) :
      ∃ z : ℤ, (i = P.star → z = t j) ∧
        (i ≠ P.star → Delivers P d W L C.q C.T Q i (t j) (v i j) (E i) z) := by
    by_cases hi : i = P.star
    · exact ⟨t j, fun _ => rfl, fun hn => (hn hi).elim⟩
    let _ : Fact (P.prime i).Prime := ⟨P.prime_prime i hi⟩
    obtain ⟨z, hz⟩ := Raw.proxy C labels.window hL str hi (labels.lo i hi)
      (labels.hi i hi) (labels.helper i hi j)
    exact ⟨z, fun h => (hi h).elim, fun _ => hz⟩
  choose y hs hu using aux
  refine ⟨y, ⟨?_, ?_, ?_⟩, fun j => hs _ j rfl, fun i hi j => hu i j hi⟩
  · intro j
    rw [hs _ j rfl]
    exact labels.small j
  · intro i hi j
    exact (hu i j hi).1
  · intro i hi j
    rw [hs _ j rfl]
    exact (hu i j hi).2.1

variable [CharZero K]

theorem simultaneous (P : ProbeParameters) (d W : ℕ) :
    ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ (T : ℕ) (Q : Families P.s P.s),
      P.σ.gamma * P.σ.n * q ≤ T → (T : ℝ) ≤ 2 * P.σ.gamma * P.σ.n * q →
      Q.Strong (Gamma.fullFlag P.s) P.σ.a q →
      ∀ (t : Column P → ℤ) (v : P.I → Column P → 𝓞 K) (E),
      Presented P d W t v E →
      ∃ (L : ℝ) (y : P.I → Column P → ℤ) (b : Buffered P L T Q.onInt y) (A : b.Family v),
        Fintype.card b.D ≤ q ^ e ∧
        ∀ i, i ≠ P.star → ∀ j r s, E i (P.prec T) (A.total i j r s) (A.total P.star j r s) := by
  obtain ⟨L, e, hl, _, hb⟩ := buffered_networks P
  have huge : ∀ᶠ q : ℕ in atTop, exp (P.H^2) ≤ q :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  refine ⟨2+e, ?_⟩
  filter_upwards [huge, hb, Gamma.Network.extra_poly P d W L] with q hq hq' hp
  intro T Q hlo hhi str t v E labels
  let C : Setup P := ⟨q, hq, T, hlo, hhi, Q.onInt, str.onInt⟩
  obtain ⟨y, hsm, hst, hs⟩ := labels.proxies C hl str
  obtain ⟨b, dv, hc⟩ := hq' T Q.onInt y _ (Gamma.Network.extra_pos C d W L) hlo hhi str.onInt hsm
  have ha : ∀ i, i ≠ P.star → ∀ j, b.Sent i j (v i j) (E i (P.prec T)) :=
    fun i hi j => (hs i hi j).2.2 y b dv j rfl
  obtain ⟨A, hA⟩ := Buffered.assemble (b := b) (z := v) (fun i => E i (P.prec T))
    (fun j => by rw [hst, labels.target]) ha
  refine ⟨L, y, b, A, ?_, hA⟩
  rw [pow_add]
  exact hc.trans (Nat.mul_le_mul_right _ hp)

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportJoint

-- Runs.TransportConstruct
section FileTransportConstruct
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport
open Consecutive.Flat Consecutive.Fibre

variable {P : ProbeParameters} {L : ℝ} {T d W q : ℕ} {Q : Families P.s P.s}
    {K : Type} [Field K]

variable [CharZero K]

theorem presented_readers {t : Column P → ℤ} {v : P.I → Column P → 𝓞 K}
    {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}
    (h : Presented P d W t v E) :
    ∃ e : ℕ, ∀ᶠ T : ℕ in atTop,
      ∃ r : Readers P T v E, Fintype.card r.b.D ≤ T ^ e := by
  obtain ⟨e, hs⟩ := simultaneous (K := K) P d W
  refine ⟨2 * e, ?_⟩
  filter_upwards [OAI.NumberTheory.ABC.Assembly.eventually_fit P.σ
    ((eventually_ge_atTop (P.s^3)).and hs)] with T hT
  obtain ⟨q, fit, hq, hs⟩ := hT
  obtain ⟨Q, str, grid⟩ := Decode.exists_readers (Gamma.fullFlag P.s) P.σ.a q hq
    P.σ.a_pos P.σ.a_le
  obtain ⟨L, y, b, A, hc, hA⟩ := hs T Q fit.lo fit.hi str t v E h
  refine ⟨⟨q, fit, Q, Gamma.fullFlag P.s, str, grid, L, y, b, A, hA⟩, ?_⟩
  rw [pow_mul]
  exact hc.trans (Nat.pow_le_pow_left fit.q_le _)

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportConstruct

-- Runs.TransportSigns
section FileTransportSigns
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport
open Consecutive.Flat Consecutive.Fibre

variable {P : ProbeParameters} {L : ℝ} {T d W q : ℕ} {Q : Families P.s P.s}
    {K : Type} [Field K]

open OAI.NumberTheory.ABC Polynomial

variable {Axis : Type} [Fintype Axis]

namespace Signing

variable (A : Signing P Axis)

def poly (j : Fin P.σ.n) (x : Axis → Polynomial ℤ) : Polynomial ℤ :=
  ∑ a, C (A.M j a) * x a

theorem degree {x : Axis → Polynomial ℤ} (hx : ∀ a, (x a).natDegree ≤ d)
    (j : Fin P.σ.n) : (A.poly j x).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a _
  apply natDegree_mul_le.trans
  rw [Polynomial.natDegree_C, zero_add]
  exact hx a

theorem poly_mass {x : Axis → Polynomial ℤ} (j : Fin P.σ.n) {r : ℝ}
    (hx : ∀ a, (mass (x a) : ℝ) ≤ exp r) :
    (mass (A.poly j x) : ℝ) ≤ Fintype.card Axis * exp r := by
  unfold poly
  apply (Nat.cast_le.mpr (mass_sum _ _)).trans
  rw [Nat.cast_sum]
  have hs : ∑ _a : Axis, exp r = Fintype.card Axis * exp r := by simp
  rw [← hs]
  refine Finset.sum_le_sum fun a _ => (Nat.cast_le.mpr (mass_mul _ _)).trans ?_
  rw [mass_C, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, ← Int.cast_abs, A.sign,
    Int.cast_one, one_mul]
  exact hx a

theorem poly_eval (j : Fin P.σ.n) (x : Axis → Polynomial ℤ) (u : ℤ) :
    (A.poly j x).eval u = A.total j (fun a => (x a).eval u) := by
  simp [poly, total, Polynomial.eval_finsetSum]

theorem poly_coord (j : Fin P.σ.n) (x : Axis → Polynomial ℤ)
    (F : Polynomial ℤ) (r t : ℤ) (ℓ s : ℕ)
    {R : Type} [CommRing R] (β : R) :
    coordinate F (A.poly j x) r t ℓ s β =
      ∑ a, (A.M j a : R) * coordinate F (x a) r t ℓ s β := by
  simp only [coordinate, atRoot, poly, Polynomial.map_sum, Polynomial.map_mul, map_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, eval_C, Int.coe_castRingHom, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Signing

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportSigns

-- Runs.TransportCoordinates
section FileTransportCoordinates
section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport
open Consecutive.Flat Consecutive.Fibre

variable {P : ProbeParameters} {L : ℝ} {T d W q : ℕ} {Q : Families P.s P.s}
    {K : Type} [Field K]

open Polynomial

variable {Axis : Type} [Fintype Axis]

def RawCoords (d : ℕ) (i : P.I) [Fact (P.prime i).Prime]
    (t : Axis → ℤ) (v : Axis → 𝓞 K) (E : ℕ → 𝓞 K → 𝓞 K → Prop) : Prop :=
  ∃ (x c u k : ℤ) (z : ℤ_[P.prime i]) (r : Place (P.prime i) d P.s x c u k z)
    (f : GroupField z →+* K) (U : Axis → Polynomial ℤ),
    let g := RingOfIntegers.mapRingHom f
    let F := fibrePolynomial ℤ d c
    (∀ a, (U a).natDegree ≤ d) ∧
    (∀ a, (mass (U a) : ℝ) ≤ exp (span P 391)) ∧
    (∀ a, (P.prime i : ℤ)^P.s ∣ t a - (U a).eval x) ∧
    (∀ a, v a = g (coordinate F (U a) u k (P.prime i) P.s r.beta)) ∧
    ∀ b w w', groupReduction z b w = groupReduction z b w' → E b (g w) (g w')

theorem RawCoords.signed (A : Signing P Axis) (room : Room P Axis)
    {i : P.I} [Fact (P.prime i).Prime]
    {t : Axis → ℤ} {v : Axis → 𝓞 K} {E : ℕ → 𝓞 K → 𝓞 K → Prop}
    (h : RawCoords (P := P) d i t v E) (j : Fin P.σ.n) :
    Raw (P := P) d i (A.total j t) (∑ a, (A.M j a : 𝓞 K) * v a) E := by
  obtain ⟨x, c, u, k, z, r, f, U, hd, hm, ht, hv, he⟩ := h
  refine ⟨x, c, u, k, z, r, f, A.poly j U, A.degree hd j,
    (A.poly_mass j hm).trans room.helper_fee, ?_, ?_, he⟩
  · rw [A.poly_eval]
    exact A.total_congr j ht
  · rw [← coordinate, A.poly_coord, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hv a, map_mul, map_intCast]

structure Coordinates (P : ProbeParameters) (d W : ℕ)
    (t : P.Target → Axis → ℤ) (v : P.I × P.Target → Axis → 𝓞 K)
    (E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop) : Prop where
  room : Room P Axis
  window : Gamma.Network.Window P d W
  lo (i) (hi : i ≠ P.star) : exp (4 * P.X) * d ≤ P.prime i
  hi (i) (h : i ≠ P.star) : P.prime i ≤ W
  small (l a) : |(t l a : ℝ)| ≤ exp (2 * P.H / P.K)
  target (l a) : v (P.star,l) a = (t l a : 𝓞 K)
  helper (i) (hi : i ≠ P.star) [Fact (P.prime i).Prime] (l) :
    RawCoords (P := P) d i (t l) (v (i,l)) (E i)

variable {t : P.Target → Axis → ℤ} {v : P.I × P.Target → Axis → 𝓞 K}
    {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}

theorem Coordinates.present (A : Signing P Axis)
    (h : Coordinates P d W t v E) :
    Presented P d W (fun j => A.total j.2 (t j.1)) (A.encode v) E := by
  refine ⟨h.window, h.lo, h.hi, fun j => (A.total_bound j.2 (h.small j.1)).trans
    h.room.target_fee, ?_, ?_⟩
  · intro j
    simp only [Signing.encode, h.target, A.total_cast]
  · intro i hi _ j
    exact (h.helper i hi j.1).signed A h.room j.2

theorem Coordinates.readers [CharZero K] (A : Signing P Axis)
    (h : Coordinates P d W t v E) :
    ∃ e : ℕ, ∀ᶠ T : ℕ in atTop,
      ∃ r : Readers P T (A.encode v) E, Fintype.card r.b.D ≤ T ^ e :=
  presented_readers (h.present A)

end Consecutive.IntegerProxy.PrimeTransport
end
end
end FileTransportCoordinates
