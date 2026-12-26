import Conjectures.Erdos.P388.Part034
import Conjectures.Erdos.P388.Part037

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

-- Runs.PriceRanks
section FilePriceRanks
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open OAI.NumberTheory.Transcendence.MatrixApprox
open Consecutive.Label Consecutive.Rank

variable {K G N X O α U δ H B V : Type} {n p : ℕ} [Field K] [NumberField K] [Fact p.Prime]
variable [Fintype O] [Fintype V] [Fintype H] [Fintype X] [Fintype B]
    [Fintype U] [Finite G] [Fintype N] [Finite α] [Finite δ]
    [Nonempty X] [Nonempty B] [DecidableEq B] [DecidableEq G]

variable {m : X → α} {l : X → δ} {f : α → Matrix V B (ZMod p)}
    {D : Readers n δ B V H (ZMod p)} {π : Matrix B V (ZMod p)}
    {β lam κ k Ns c : ℝ}

def Trial.of_tests (s : Stage) (x z σ : ℝ)
    (red : 𝓞 K →+* ZMod p) (Y Z : Block n G N X O α U δ H → 𝓞 K)
    {R : N → Fin n → Matrix X X (ZMod p)} {g : N → Fin n → δ → Matrix V B (ZMod p)}
    {W : N → Matrix (O × O) (U × U) (ZMod p)} {P : N → Matrix H O (ZMod p)}
    {R' : G → N → Fin n → Matrix X X (ZMod p)}
    {g' : G → N → Fin n → δ → Matrix V B (ZMod p)}
    {W' : G → N → Matrix (O × O) (U × U) (ZMod p)}
    {P' : G → N → Matrix H O (ZMod p)} {a b : ZMod p}
    {S : Finset G} (hne : S.Nonempty)
    (hY : red ∘ Y = a • stack (fun i => coupled m l (R' i) (W' i) (P' i)) S 0)
    (hZ : red ∘ Z = b • spike G (coupled m l R W P))
    (sc : Rank.Scale n β lam κ k) (hc : s.a * β * lam = 100*c)
    (hb : TagBound W n k Ns) (hb' : TagBound (chosen S W') n k Ns)
    (hs : HasSplit lam κ k
      (fun i j => Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j)))
    (hs' : HasSplit lam κ k
      (fun i j => Transport.discrepancy (f ∘ m)
        (chosen S g' i j ∘ l) (chosen S R' i j)))
    (hf : ∀ a, π * f a = 1) (hg : ∀ i j e, π * g i j e = 1)
    (hg' : ∀ i v j e, π * g' i v j e = 1)
    (hd : ∀ e i, Robust β (D e) π (fun j => g i j (e j)) (P i) (P i))
    (hd' : ∀ e i v, Robust β (D e) π (fun j => g' i v j (e j)) (P' i v) 0)
    (haspect : n * log (Nat.card V) ≤ n * log (Nat.card B) + σ) :
    Trial s Y Z x (log (Nat.card (Channels n X))) z (log Ns) σ (c * (n*k)) p where
  red := red
  F := Channels n B
  W := Channels n V
  f := feedPacket f
  d := readPacket D
  aspect := by rwa [log_channels, log_channels]
  old Q := test_helpers Q s x z hne hY sc hc hb' hs' hf hg' hd'
  fresh Q := test_target Q s x z hZ sc hc hb hs hf hg hd

end Consecutive.Price
end
end
end FilePriceRanks

-- Runs.PriceIntegral
section FilePriceIntegral
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open Consecutive.Label Consecutive.Rank
open OAI.NumberTheory.Transcendence.MatrixApprox

namespace Integral

variable {K F G N X O α U δ H : Type} {n : ℕ} [CommRing K] [Field F]
variable [Fintype O]

abbrev Entry (n : ℕ) (N X O α U δ H : Type) :=
  Col N (Channels n X) O × Leg (Channels n α) (Channels n X) U (Channels n δ) H

def block (m : X → α) (l : X → δ)
    (R : N → Fin n → Matrix X X K) (Z : Probe N O U H K) :
    Entry n N X O α U δ H → K :=
  group (fun x => m ∘ x) (fun y => l ∘ y) (fun i => piKronecker (R i)) Z

def probeMap (φ : K →+* F) (Z : Probe N O U H K) : Probe N O U H F :=
  fun i o u v h => φ (Z i o u v h)

omit [Fintype O] in
theorem block_map (φ : K →+* F) (m : X → α) (l : X → δ)
    (R : N → Fin n → Matrix X X K) (Z : Probe N O U H K) :
    φ ∘ block m l R Z =
      block m l (fun i j => (R i j).map φ) (probeMap φ Z) := by
  funext ⟨⟨i,y,o⟩,⟨a,x,u,v,e⟩,r⟩
  simp only [block, group, Function.comp_apply, piKronecker_apply, probeMap]
  split <;> simp [map_prod]

theorem map_couple (φ : K →+* F) (W : N → Matrix (O × O) (U × U) K)
    (P : N → Matrix H O K) :
    probeMap φ (couple W P) =
      couple (fun i => (W i).map φ) (fun i => (P i).map φ) := by
  funext i o u v h
  simp [probeMap, couple, map_sum]

theorem map_coupled (φ : K →+* F) (m : X → α) (l : X → δ)
    (R : N → Fin n → Matrix X X K) (W : N → Matrix (O × O) (U × U) K)
    (P : N → Matrix H O K) :
    φ ∘ block m l R (couple W P) =
      coupled m l (fun i j => (R i j).map φ)
        (fun i => (W i).map φ) (fun i => (P i).map φ) := by
  rw [block_map, map_couple]
  rfl

theorem couple_sub (W : N → Matrix (O × O) (U × U) K) (P Q : N → Matrix H O K) :
    couple W P - couple W Q = couple W (P - Q) := by
  funext i o u v h
  simp [couple, mul_sub, Finset.sum_sub_distrib]

theorem map_difference (φ : K →+* F) (m : X → α) (l : X → δ)
    (R : N → Fin n → Matrix X X K) (W : N → Matrix (O × O) (U × U) K)
    (P Q : N → Matrix H O K) :
    φ ∘ block m l R (couple W P - couple W Q) =
      coupled m l (fun i j => (R i j).map φ)
        (fun i => (W i).map φ) (fun i => (P i).map φ - (Q i).map φ) := by
  rw [couple_sub, map_coupled]
  simp only [Pi.sub_apply, Matrix.map_sub (hf := φ.map_sub)]

def helper [DecidableEq G] (S : Finset G)
    (u : G → Entry n N X O α U δ H → K) :
    Block n G N X O α U δ H → K
  | (some (some i), z) => if i ∈ S then u i z else 0
  | _ => 0

def target (G : Type) (u : Entry n N X O α U δ H → K) :
    Block n G N X O α U δ H → K
  | (some none, z) => u z
  | _ => 0

omit [Fintype O] in
theorem map_helper [DecidableEq G] (φ : K →+* F) (S : Finset G)
    (u : G → Entry n N X O α U δ H → K) :
    φ ∘ helper S u = stack (fun i => φ ∘ u i) S 0 := by
  funext x
  rcases x with ⟨_ | (_ | i), z⟩ <;> simp [helper, stack, apply_ite]
  by_cases hi : i ∈ S <;> simp [hi]

omit [Fintype O] in
theorem map_target (G : Type) (φ : K →+* F)
    (u : Entry n N X O α U δ H → K) :
    φ ∘ target G u = spike G (φ ∘ u) := by
  funext x
  rcases x with ⟨_ | (_ | i), z⟩ <;> simp [target, spike]

end Integral

end Consecutive.Price
end
end
end FilePriceIntegral

-- Runs.PriceArithmetic
section FilePriceArithmetic
section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open Consecutive.Label Consecutive.Rank
open OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Classical

namespace Integral

variable {K N X O α U δ H : Type} {n : ℕ} [Field K] [NumberField K]

def blockColumns [DecidableEq N] [DecidableEq X]
    (A : N → O → O → K) : Col N X O → Col N X O → K
  | (i,x,o),(j,y,v) => if i = j ∧ x = y then A i o v else 0

def applyCols [Fintype O] (A : N → O → O → K) (Z : Probe N O U H K) :
    Probe N O U H K := fun i o u v h => ∑ j, Z i j u v h * A i o j

omit [NumberField K] in
theorem block_columns [Fintype N] [Fintype X] [Fintype O] [DecidableEq N] [DecidableEq X]
    (m : X → α) (l : X → δ) (R : N → Fin n → Matrix X X K)
    (Z : Probe N O U H K) (A : N → O → O → K) :
    columns (blockColumns A) (block m l R Z) = block m l R (applyCols A Z) := by
  funext ⟨⟨i,y,o⟩,⟨a,x,u,v,e⟩,r⟩
  rw [columns, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem y (Finset.mem_univ y)]
    · simp only [block, group, applyCols, blockColumns, ↓reduceIte, and_self]
      split
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_assoc ..
      · simp
    · intro z _ hz
      simp [blockColumns, hz.symm]
  · intro j _ hj
    simp [blockColumns, hj.symm]

theorem product_congr (w : FinPlace K) (r : ℤ)
    (R T : Fin n → Matrix X X (𝓞 K))
    (h : ∀ j x y, w.abv ((R j x y : K) - T j x y) ≤ w.abv r)
    (x y : Channels n X) :
    w.abv (((piKronecker R x y : 𝓞 K) : K) - ((piKronecker T x y : 𝓞 K) : K)) ≤ w.abv r := by
  let f (j : Fin n) : K := R j (x j) (y j)
  let g (j : Fin n) : K := T j (x j) (y j)
  have hr : w.abv r ≤ 1 := by
    simpa using w.abv_le_one (r : 𝓞 K)
  have hy := tpow_congr w (T := f) (V := g) (w.abv.nonneg _) hr
    (fun j => w.abv_le_one _) (fun j => h j _ _) n id
  simpa only [piKronecker_apply, map_prod, tpow_apply, f, g, id_eq] using hy

theorem transfer_columns [Fintype N] [Fintype X] [Fintype O] [DecidableEq N] [DecidableEq X]
    (w : FinPlace K) (r : ℤ) (m : X → α) (l : X → δ)
    (R T : N → Fin n → Matrix X X (𝓞 K)) (Z Y : Probe N O U H (𝓞 K))
    (A : N → O → O → K)
    (hR : ∀ i j x y, w.abv ((R i j x y : K) - T i j x y) ≤ w.abv r)
    (hZ : ∀ i o u v h, w.abv ((Z i o u v h : K) -
      applyCols A (probeMap (algebraMap _ K) Y) i o u v h) ≤ w.abv r) :
    ∀ t, w.abv (((block m l R Z t : 𝓞 K) : K) -
      columns (blockColumns A) (algebraMap _ K ∘ block m l T Y) t) ≤ w.abv r := by
  rw [block_map, block_columns]
  rintro ⟨⟨i,y,o⟩,⟨a,x,u,v,e⟩,h⟩
  simp only [block, group]
  split
  · let J : K := applyCols A (probeMap (algebraMap _ K) Y) i o u v h
    have hT : piKronecker (fun j => (T i j).map (algebraMap _ K)) y x =
        ((piKronecker (T i) y x : 𝓞 K) : K) := by simp [piKronecker_apply, map_prod]
    rw [hT]
    let p : K := (piKronecker (R i) y x : 𝓞 K)
    let q : K := (piKronecker (T i) y x : 𝓞 K)
    let z : K := Z i o u v h
    change w.abv (p*z - q*J) ≤ _
    rw [show p*z - q*J = (p-q)*z + q*(z-J) by ring]
    have hu : IsNonarchimedean w.abv := Place.isNonarchimedean (.fin w) (by simp)
    refine (hu _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_right (w.abv.nonneg _) (w.abv_le_one _)).trans
        (product_congr w r (R i) (T i) (hR i) y x)
    · rw [map_mul]
      exact (mul_le_of_le_one_left (w.abv.nonneg _) (w.abv_le_one _)).trans (hZ i o u v h)
  · simp [w.abv.nonneg]

end Integral

end Consecutive.Price
end
end
end FilePriceArithmetic
