import Conjectures.Erdos.P388.Part045
import Conjectures.Erdos.P388.Part105
import Conjectures.Erdos.P388.Part106
import Conjectures.Erdos.P388.Part110
import Conjectures.Erdos.P388.Part111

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

-- Runs.GammaGroups
section FileGammaGroups
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField Real Filter Consecutive.Flat Consecutive.Fibre
  Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open OAI.NumberTheory.Transcendence.Arith (PPlace FinPlace)

variable {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    [primes : ∀ p : S, Fact p.val.Prime] {d s W : ℕ}

structure Groups (K : Type) [Field K] (S : Finset ℕ) [∀ p : S, Fact p.val.Prime]
    (d s : ℕ) where
  x : ℤ
  c : S → ℤ
  u : S → ℤ
  k : S → ℤ
  z : ∀ p : S, ℤ_[p.val]
  place (p : S) : Place p.val d s x (c p) (u p) (k p) (z p)
  split (p : S) : (fibrePolynomial K d (c p)).Splits

namespace Groups

variable (G : Groups K S d s)

abbrev Helpers := Σ p : S, ↥((G.place p).embeddings K)

theorem card_helpers : Fintype.card G.Helpers ≤ S.card * d := by
  classical
  unfold Helpers
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _p : S, d := Finset.sum_le_sum fun p _ =>
      by simpa only [Fintype.card_coe] using ((G.place p).embeddings_card (K := K))
    _ = _ := by simp

def prime : Option G.Helpers → ℕ
  | none => 2
  | some i => i.1.val

abbrev params (P : ProbeParameters) (hs : P.s = s)
    (lo : ∀ p : S, exp (4*P.X) * d ≤ p.val)
    (hi : ∀ p : S, p.val ≤ W) (w : Network.Window P d W) : ProbeParameters := by
  classical
  refine { P with
    s := s
    s_lo := hs ▸ P.s_lo
    s_hi := hs ▸ P.s_hi
    I := Option G.Helpers
    decI := Classical.decEq _
    star := none
    prime := G.prime
    prime_prime := ?_
    prime_lo := ?_
    prime_hi := ?_ }
  · rintro (_|i) h
    · exact (h rfl).elim
    · exact (primes i.1).out
  · rintro (_|i) h
    · exact (h rfl).elim
    · apply le_trans _ (lo i.1)
      have hX : 0 ≤ P.X := by unfold ProbeParameters.X OAI.NumberTheory.ABC.Scale.B; positivity
      exact (exp_le_exp.mpr (by linarith : 3 * P.X ≤ 4 * P.X)).trans
        (le_mul_of_one_le_right (exp_pos _).le (by exact_mod_cast w.positive))
  · rintro (_|i) h
    · exact (h rfl).elim
    · have hp : 0 < (i.1.val : ℝ) := Nat.cast_pos.mpr (primes i.1).out.pos
      apply le_trans _ w.budget
      exact (log_le_log hp (Nat.cast_le.mpr (hi i.1))).trans
        (le_mul_of_one_le_left (Real.log_natCast_nonneg W) (by exact_mod_cast w.positive))

def tests : Option G.Helpers → ℕ → 𝓞 K → 𝓞 K → Prop
  | none => fun _ => Eq
  | some i => TestsAt (G.z i.1) i.2.val

def root (i : G.Helpers) : 𝓞 K :=
  RingOfIntegers.mapRingHom i.2.val.toRingHom (G.place i.1).beta

theorem root_eq (i : G.Helpers) : atRoot (fibrePolynomial ℤ d (G.c i.1)) (G.root i) = 0 := by
  rw [root, ← map_atRoot, (G.place _).beta_root, map_zero]

variable {Axis Target : Type}

def labels (T : Target → Axis → ℤ) (U : S → Target → Axis → ℤ[X]) :
    Option G.Helpers × Target → Axis → 𝓞 K
  | (none, l), a => (T l a : 𝓞 K)
  | (some i, l), a => coordinate (fibrePolynomial ℤ d (G.c i.1)) (U i.1 l a)
      (G.u i.1) (G.k i.1) i.1.val s (G.root i)

end Groups

end Consecutive.Gamma
end
end
end FileGammaGroups

-- Runs.GammaReaders
section FileGammaReaders
section
noncomputable section

namespace Consecutive.Gamma.Groups

open Polynomial NumberField Real Filter Consecutive.Flat Consecutive.Fibre
  Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open OAI.NumberTheory.Transcendence.Arith (PPlace FinPlace)

variable {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    [primes : ∀ p : S, Fact p.val.Prime] {d s W b : ℕ}
    (G : Groups K S d s)

theorem select (w : FinPlace K) (hw : w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K)) < 1) :
    ∃ (i : G.Helpers) (v : PPlace K i.1.val) (ρ : Assigned (G.z i.1) v),
      v.val = w ∧ ρ.hom = i.2.val ∧
      w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K)) = w.abv ((i.1.val : K)^b) := by
  obtain ⟨hp, he⟩ := local_modulus w (fun p hp => (primes ⟨p,hp⟩).out) hw
  let p : S := ⟨w.resPrime.val, hp⟩
  let v : PPlace K p.val := ⟨w, rfl⟩
  obtain ⟨ρ, hρ⟩ := (G.place p).cover (G.split p) v
  exact ⟨⟨p, ⟨ρ.hom, hρ⟩⟩, v, ρ, rfl, rfl, he⟩

variable {Axis : Type} [Fintype Axis] (P : ProbeParameters) (hs : P.s = s)
    (lo : ∀ p : S, exp (4 * P.X) * d ≤ p.val) (hi : ∀ p : S, p.val ≤ W)
    (w : Network.Window P d W)
    (T : P.Target → Axis → ℤ) (U : S → P.Target → Axis → ℤ[X])
    (room : Room P Axis) (hT : ∀ l a, |(T l a : ℝ)| ≤ exp (2 * P.H / P.K))
    (hd : ∀ p l a, (U p l a).natDegree ≤ d)
    (hm : ∀ p l a, (mass (U p l a) : ℝ) ≤ exp (span P 391))
    (hr : ∀ p l a, (p.val : ℤ) ^ (2*s) ∣ (U p l a).eval G.x - T l a)

include room hT hd hm hr in
theorem coordinates :
    Coordinates (G.params P hs lo hi w) d W T (G.labels T U) G.tests := by
  refine ⟨⟨room.target, room.helper⟩, ⟨w.positive, w.large, w.budget⟩, ?_, ?_, hT, ?_, ?_⟩
  · rintro (_|i) h
    · exact (h rfl).elim
    · exact lo i.1
  · rintro (_|i) h
    · exact (h rfl).elim
    · exact hi i.1
  · intro l a
    rfl
  · rintro (_|i) h _ l
    · exact (h rfl).elim
    · let p := i.1
      refine ⟨G.x, G.c p, G.u p, G.k p, G.z p, G.place p,
        i.2.val.toRingHom, U p l, hd p l, hm p l, ?_, ?_, ?_⟩
      · intro a
        have dv := dvd_trans (pow_dvd_pow (p.val : ℤ) (show s ≤ 2*s by omega)) (hr p l a)
        exact (dvd_sub_comm.mp dv)
      · intro a
        rw [map_coordinate]
        rfl
      · intro b y z he
        exact tests_of_red i.2.val y z he

include room hT hd hm hr in

theorem readers (A : Signing (G.params P hs lo hi w) Axis) :
    let P' := G.params P hs lo hi w
    ∃ e : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ r : Readers P' n (A.encode (G.labels T U)) G.tests, Fintype.card r.b.D ≤ n^e ∧
      ∀ v : FinPlace K, v.abv ((↑(∏ p ∈ S, (p : ℤ)^(P.prec n)) : K)) < 1 →
      ∃ i : G.Helpers,
        (∀ j x y, v.abv (((r.A.total P'.star j x y : 𝓞 K) : K) -
          ((r.A.total (some i) j x y : 𝓞 K) : K)) ≤
          v.abv ((↑(∏ p ∈ S, (p : ℤ)^(P.prec n)) : K))) ∧
        (∀ l a, v.abv (((G.labels T U (some i,l) a : 𝓞 K) : K) - (T l a : K)) ≤
          v.abv ((i.1.val : K)^(2*s))) ∧
        v.abv ((↑(scaleAt (fibrePolynomial ℤ d (G.c i.1)) (G.u i.1) (G.k i.1)
          i.1.val s (G.root i)) : K)) = 1 := by
  intro P'
  obtain ⟨e, he⟩ := Coordinates.readers A (G.coordinates P hs lo hi w T U room hT hd hm hr)
  refine ⟨e, ?_⟩
  filter_upwards [he] with n hn
  obtain ⟨r, hsiz⟩ := hn
  refine ⟨r, hsiz, ?_⟩
  intro v hv
  obtain ⟨i, u, ρ, hu, hiρ, hprec⟩ := G.select v hv
  subst v
  have hroot : G.root i = ρ.integers (G.place i.1).beta := by
    unfold root Realization.integers
    rw [hiρ]
  refine ⟨i, ?_, ?_, ?_⟩
  · intro j x y
    rw [hprec]
    have h := r.cong (some i) (by exact Option.some_ne_none _) j x y
    exact h u ρ hiρ
  · intro l a
    rw [labels, hroot]
    exact Assigned.coordinate_congr ρ (G.place i.1) (hr i.1 l a)
  · rw [hroot]
    exact Assigned.scale_norm ρ (G.place i.1)

end Consecutive.Gamma.Groups
end
end
end FileGammaReaders

-- Runs.GammaAssembly
section FileGammaAssembly
section
noncomputable section

namespace Consecutive.Gamma.Groups

open Polynomial NumberField Real Filter Consecutive.Flat Consecutive.Fibre
  Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open OAI.NumberTheory.Transcendence.Arith (PPlace FinPlace)
open OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket (Families)

variable {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    [primes : ∀ p : S, Fact p.val.Prime] {d s B : ℕ}
    (G : Groups K S d s) {Axis Target : Type}

def scale (i : G.Helpers) : 𝓞 K :=
  scaleAt (fibrePolynomial ℤ d (G.c i.1)) (G.u i.1) (G.k i.1) i.1.val s (G.root i)

theorem scale_ne (i : G.Helpers) : G.scale i ≠ 0 := by
  have h := (G.place i.1).scale_ne_zero (atRoot_coe.mpr (G.root_eq i))
  intro hz
  apply h
  rw [RingOfIntegers.coe_eq_algebraMap, ← map_scaleAt]
  exact (congrArg _ hz).trans (map_zero _)

theorem labels_finite (T : Target → Axis → ℤ) (U : S → Target → Axis → ℤ[X])
    (i : Option G.Helpers × Target) (a : Axis) (w : FinPlace K) :
    w.abv ((G.labels T U i a : 𝓞 K) : K) ≤ 1 := w.abv_le_one _

theorem labels_arch (P : ProbeParameters) (hs : P.s = s) (hwin : Network.Window P d B)
    (hi : ∀ p : S, p.val ≤ B) (T : Target → Axis → ℤ) (U : S → Target → Axis → ℤ[X])
    (hd : ∀ p l a, (U p l a).natDegree ≤ d)
    (hm : ∀ p l a, (mass (U p l a) : ℝ) ≤ exp (span P 391))
    (v : InfinitePlace K) (i : G.Helpers) (l : Target) (a : Axis) :
    v ((G.labels T U (some i,l) a : 𝓞 K) : K) ≤ exp (span P 390) := by
  subst s
  rw [labels]
  exact Network.coordinate_arch hwin (hi i.1) (G.place i.1) (G.root_eq i)
    (hd i.1 l a) (hm i.1 l a) v

theorem specialize_scales [NeZero s] {u : 𝓞 K} (hu : u ^ 2 = -1)
    {R : ∀ p : ℕ, [Fact p.Prime] → (𝓞 K →+* W p s (ZMod p)) → Prop}
    (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p s (ZMod p)), R p φ) :
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (e : K →+* ℚ_[p]),
      let φ := wittReduction s e
      p % 4 = 1 ∧ (∀ i, IsUnit (φ (G.scale i))) ∧ R p φ :=
  Gamma.specialize hu G.scale G.scale_ne h

end Consecutive.Gamma.Groups
end
end
end FileGammaAssembly

-- Runs.GammaSimulation
section FileGammaSimulation
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField Real Filter Consecutive.Flat Consecutive.Fibre
  Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport

variable {S : Finset ℕ} {d s N x D : ℕ} {χ A H V B : ℝ}

theorem simulation_primes (hS : SimulationSet S χ A H V B x D d N s) :
    ∀ p : S, Fact p.val.Prime := fun p => ⟨(hS.primes p.val p.property).1⟩

theorem simulation_groups [∀ p : S, Fact p.val.Prime]
    (hS : SimulationSet S χ A H V B x D d N s) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (G : Groups K S d s),
      (∃ u : 𝓞 K, u ^ 2 = -1) ∧ G.x = (x : ℤ) ∧
      (∀ p : S, LocalData p.val d N s G.x (G.c p) (G.u p) (G.k p) (G.z p) V B) ∧
      Nonempty G.Helpers ∧ Fintype.card G.Helpers ≤ S.card * d := by
  classical
  choose a u k z h using fun p : S => hS.local_data p.val p.property
  obtain ⟨ℓ,hℓ⟩ := hS.nonempty
  let p : S := ⟨ℓ,hℓ⟩
  have hd := (h p).place.degree_pos
  obtain ⟨K, fld, nf, hneg, hspl, _, hne, _⟩ :=
    common_groups (ℓ := fun p : S => p.val) (a := a) (r := u) (t := k) (z := z)
      hd (fun p => (h p).place)
  let G : Groups K S d s := ⟨x, a, u, k, z, fun p => (h p).place, hspl⟩
  obtain ⟨φ,hφ⟩ := hne p
  exact ⟨K, fld, nf, G, hneg, rfl, h, ⟨⟨p, φ, hφ⟩⟩, G.card_helpers⟩

theorem simulation_window {ε c : ℝ} (χ : ℝ)
    (hε : 0 < ε) (hε' : ε < 1) (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ (P : ProbeParameters), P.X = χ → c * k * log k ≤ P.H →
      ∀ {S : Finset ℕ} {V B : ℝ} {x D N s : ℕ},
      SimulationSet S χ A P.H V B x D (fibreDegree ε k) N s →
      let d := fibreDegree ε k
      let W := ⌈2 * A * P.H⌉₊
      Network.Window P d W ∧ (∀ p : S, exp (4 * P.X) * d ≤ p.val) ∧
        (∀ p : S, p.val ≤ W) := by
  filter_upwards [Network.eventually_window χ hε hε' hA hc] with k hk
  intro P hχ hH S V B x D N s hS d W
  obtain ⟨win, hw⟩ := hk P hχ hH
  have bounds (p : S) := hw p.val (hS.primes p.val p.property).2.1
    (hS.primes p.val p.property).2.2.1
  exact ⟨win, fun p => (bounds p).1, fun p => (bounds p).2⟩

end Consecutive.Gamma
end
end
end FileGammaSimulation
