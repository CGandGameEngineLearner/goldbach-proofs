import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Cost.RestoreDecoder
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Decoder.Robust
import Conjectures.Erdos.P388.Part041
import Conjectures.Erdos.P388.Part042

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

-- Runs.DecodeRestore
section FileDecodeRestore
section
noncomputable section

namespace Consecutive.Decode

open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Decoder (central inflate)
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.Transcendence.MatrixApprox
open MvPolynomial Witt Polar
open scoped Kronecker

variable {d s p n q : ℕ} {B : Shape d s} [NeZero d] [NeZero s] [Fact p.Prime]
variable {σ ι Λ A Rw Col : Type} [Fintype σ] [Fintype Rw] [DecidableEq Λ] [DecidableEq Col]
variable {M : Fin n → σ → ℤ} {z : ι → σ → Witt.W p s (ZMod p)}
  {S : ι → A → Matrix Rw Col (ZMod p)} {first : A} {target : Λ → ι}
  {D degree radius β a : ℝ}

def packetCenter (d : ℕ) [NeZero d] (M : Fin n → σ → ℤ) (z : ι → σ → Witt.W p s (ZMod p))
    (mask : Fin n → Reduct d s p) (i : ι) (j : Fin n) : Reduct d s p :=
  mask j * central d (∑ x, (M j x : Witt.W p s (ZMod p)) * z i x)

def readBlock (q : ℕ) (o : Orbit p B) (g : Fin n → Reduct d s p) (radius : ℝ)
    (F : Matrix Col Rw (MvPolynomial (Fin n × Slot B) (ZMod p))) (U : Matrix Rw Col (ZMod p)) (Y : Matrix Col Col (ZMod p)) : Prop :=
  ∀ e e', Residual q o g radius
    ((F * U.map (C (σ := Fin n × Slot B))) e e' - C (Y e e'))

theorem simultaneous_transfer
    (pol : Polarization M p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hD : 0 ≤ D) (hd : degree ≤ D) (l : Λ)
    (hcert : SimCert z S first target degree radius)
    (o : Orbit p B) (mask : Fin n → Reduct d s p) :
    ∃ F : Matrix Col Rw (MvPolynomial (Fin n × Slot B) (ZMod p)),
      (∀ i a, readBlock q o (packetCenter d M z mask i) radius F (S i first - S i a) 0) ∧
      ∀ t, readBlock q o (packetCenter d M z mask (target t)) radius F (S (target t) first)
        (if l = t then 1 else 0) := by
  obtain ⟨T,hT,ht⟩ := exists_transfer o mask M pol
  obtain ⟨G,hdeg,hdiff,hid⟩ := hcert
  let F := G.submatrix (fun c => (l,c)) id
  have hdeg' : ∀ e r, Deg (wt p) D (F e r) := fun e r => (hdeg (l,e) r).mono hd
  refine ⟨F.map T, ?_, ?_⟩
  · intro i a e e'
    rw [← Decoder.transfer_entry hT]
    refine ht (z i) _ _ (Decoder.deg_entry hD F hdeg' _ _ _ _) ?_
    rw [Matrix.zero_apply, map_zero, sub_zero, Decoder.sub_probe, Matrix.sub_apply,
      Jet, sub_zero]
    exact hdiff i a (l,e) e'
  · intro t e e'
    rw [← Decoder.transfer_entry hT]
    refine ht (z (target t)) _ _ (Decoder.deg_entry hD F hdeg' _ _ _ _) ?_
    have hv := hid t (l,e) e'
    rw [Jet, sub_zero, show (F * (S (target t) first).map (C (σ := σ × Fin s))) e e' =
      (G * (S (target t) first).map (C (σ := σ × Fin s))) (l,e) e' from rfl]
    by_cases hlt : l = t
    · rw [ite_eq_left hlt, Matrix.one_apply, apply_ite C, map_zero, map_one]
      simpa only [Jet, Prod.mk.injEq, hlt, true_and] using hv
    · rw [ite_eq_right hlt, Matrix.zero_apply, map_zero]
      simpa only [Jet, Prod.mk.injEq, hlt, false_and, ↓reduceIte] using hv

variable [Fintype Col] {o : Orbit p B}

theorem one_block
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (pol : Polarization M p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hD : 0 ≤ D) (hd : degree ≤ D)
    (hr : (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ)^(s-1) ≤ radius)
    (hcert : SimCert z S first target degree radius) (l : Λ)
    (mask : Fin n → Reduct d s p) :
    ∃ R : Matrix ((Fin n → Aperture p B q a) × Rw)
        ((Fin n → Ambient p B q) × Rw) (ZMod p),
      (∀ i t, Cost.Restore.Robust β R (testProj p B q a)
        (fun j => fr.frame (packetCenter d M z mask i j))
        (S i first - S i t) 0) ∧
      ∀ t, Cost.Restore.Robust β R (testProj p B q a)
        (fun j => fr.frame (packetCenter d M z mask (target t) j))
        (S (target t) first) (if l = t then S (target l) first else 0) := by
  classical
  obtain ⟨F,hDiff,hRead⟩ := simultaneous_transfer pol hD hd l hcert o mask
  refine ⟨(1 ⊗ₖ S (target l) first) * inflate Subtype.val (Aperture.embed ha') F, ?_, ?_⟩
  · intro i t P J hJ hP
    rw [Matrix.mul_assoc, readJets fr ha ha' hr (packetCenter d M z mask i)
      F _ 0 P J hJ hP (hDiff i t), Matrix.kronecker_zero, Matrix.mul_zero,
      Matrix.kronecker_zero]
  · intro t P J hJ hP
    rw [Matrix.mul_assoc, readJets fr ha ha' hr (packetCenter d M z mask (target t))
      F _ _ P J hJ hP (hRead t), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    split
    · rw [Matrix.mul_one]
    · rw [Matrix.mul_zero]

variable [Fintype Λ]

def AllBlocks (β : ℝ) (P : Decoder.Packet (Reduct d s p) p)
    (M : Fin n → σ → ℤ) (z : ι → σ → Witt.W p s (ZMod p))
    (S : ι → A → Matrix Rw Col (ZMod p)) (first : A) (target : Λ → ι) : Prop :=
  ∀ mask : Fin n → Reduct d s p,
    ∃ R : Matrix ((Fin n → P.B) × Rw) ((Fin n → P.V) × Rw) (ZMod p),
      (∀ i t, Cost.Restore.Robust β R P.π
        (fun j => P.F (packetCenter d M z mask i j))
        (S i first - S i t) 0) ∧
      ∀ t, Cost.Restore.Robust β R P.π
        (fun j => P.F (packetCenter d M z mask (target t) j))
        (S (target t) first) (S (target t) first)

theorem all_blocks
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (pol : Polarization M p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hD : 0 ≤ D) (hd : degree ≤ D)
    (hr : (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ)^(s-1) ≤ radius)
    (hcert : SimCert z S first target degree radius) :
    AllBlocks β fr.packet M z S first target := by
  intro mask
  choose R hdiff hread using fun l : Λ => one_block fr ha ha' pol hD hd hr hcert l mask
  refine ⟨∑ l, R l, ?_, ?_⟩
  · intro i t g J hJ hg
    erw [Matrix.sum_mul, Matrix.kronecker_zero]
    refine Finset.sum_eq_zero fun l _ => ?_
    exact (hdiff l i t g J hJ hg).trans (Matrix.kronecker_zero _)
  · intro t g J hJ hg
    erw [Matrix.sum_mul]
    refine (Finset.sum_eq_single_of_mem t (Finset.mem_univ t) ?_).trans ?_
    · intro l _ hlt
      exact (hread l t g J hJ hg).trans (by rw [ite_eq_right hlt, Matrix.kronecker_zero]; rfl)
    · exact (hread t t g J hJ hg).trans (by rw [ite_eq_left rfl]; rfl)

def GridReader (P : Decoder.Packet (Reduct d s p) p) (a : ℝ) (q : ℕ) : Prop :=
  ∀ {n : ℕ} {σ ι Λ A Rw Col : Type}
    [Fintype σ] [Fintype Rw] [Fintype Col] [Fintype Λ] [DecidableEq Λ] [DecidableEq Col]
    {M : Fin n → σ → ℤ} {z : ι → σ → Witt.W p s (ZMod p)}
    {S : ι → A → Matrix Rw Col (ZMod p)} {first : A} {target : Λ → ι}
    {D degree radius β : ℝ},
    Polarization M p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)) →
    0 ≤ D → degree ≤ D →
    (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ)^(s-1) ≤ radius →
    SimCert z S first target degree radius →
    AllBlocks β P M z S first target

theorem gridReader (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    GridReader fr.packet a q := by
  intro n σ ι Λ A Rw Col _ _ _ _ _ _ M z S first target D degree radius β
  exact all_blocks fr ha ha'

theorem exists_readers (B : Shape d s) (a : ℝ) (q : ℕ) (hq : d^3 ≤ q)
    (ha : 0 < a) (ha' : a ≤ 1/4) :
    ∃ P : Families d s, P.Strong B a q ∧
      ∀ (p : ℕ) [Fact p.Prime], GridReader (P p) a q := by
  have both (p : ℕ) [Fact p.Prime] :
      ∃ P : Decoder.Packet (Reduct d s p) p, Supports B P a q ∧ GridReader P a q := by
    obtain ⟨o⟩ := NormalForm.nonempty_orbit p B
    obtain ⟨fr,hfr⟩ := frame_realize o q a hq ha ha'
    exact ⟨fr.packet,hfr,gridReader fr ha.le (ha'.trans (by norm_num))⟩
  exact ⟨fun p _ => (both p).choose, fun p _ => (both p).choose_spec.1,
    fun p _ => (both p).choose_spec.2⟩

end Consecutive.Decode
end
end
end FileDecodeRestore
