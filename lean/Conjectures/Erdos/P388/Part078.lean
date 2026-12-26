import Conjectures.Erdos.P388.Part000
import Conjectures.Erdos.P388.Part057
import Conjectures.Erdos.P388.Part058
import Conjectures.Erdos.P388.Part064
import Conjectures.Erdos.P388.Part077
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Polynomial.Pochhammer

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

-- Runs.WittPacket
section FileWittPacket
section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

variable {p m b C W₀ e D E k l : ℕ} [Fact p.Prime] {K : Type} [Field K]
  {dx dy : ℝ} {I J H T : Finset ℤ} {f : WP Bool (m+1) K}
  {B : MvPolynomial Bool K}

def marks (p m : ℕ) [Fact p.Prime] (K : Type) [Field K] (I J : Finset ℤ)
    (x : ↥I × ↥J) : Bool → W p (m+1) K :=
  point p (m+1) K x.1 x.2

def admissible (p : ℕ) (a : Bool × Fin (m+1) →₀ ℕ) : Prop :=
  weight (wt p) a ≤ 4 * (↑(m+1 : ℕ) : ℝ) * (p:ℝ)^m

structure Packet (p : ℕ) [Fact p.Prime] (b C W₀ D E e : ℕ) (dx dy : ℝ)
    (I J : Finset ℤ) (f : WP Bool (m+1) K) (B : MvPolynomial Bool K) : Prop where
  ne : f ≠ 0
  bounds : TwoBounds p dx dy C f
  contact : ∀ a, admissible p a → ∃ L, Contact (p:=p) b W₀ dx dy I J f a L
  projected : Projected p D E e f B

theorem TwoBounds.shifted {c : ℝ} (hf : TwoBounds p dx dy c f)
    (r : Bool → ℤ) (a : Bool × Fin (m+1) →₀ ℕ) :
    TwoBounds p dx dy c (atShift p r (invDeriv p a f)) := by
  refine ⟨fun v hv => ?_, ?_⟩
  · exact (((hf.deg v hv).invDeriv_scaled a).mono
      (sub_le_self _ (weight_nonneg (scaledWt_nonneg p hv) _))).shift_scaled hv _
  · exact ((hf.en.energy_invDeriv a).mono
      (sub_le_self _ (weight_nonneg (energy_nonneg p) _))).shift_energy _

variable [CharP K p]

theorem Witness.packet [PerfectRing K p] {a : ℕ}
    (hf : Witness b C dx dy (marks p m K I J) f)
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (hu : Set.InjOn (Int.cast : ℤ → K) ↑I) (hv : Set.InjOn (Int.cast : ℤ → K) ↑J)
    (hx : 0 ≤ dx) (hy : 0 ≤ dy) (hC : C ≤ a)
    (hx' : dx ≤ k * (a : ℝ)) (hy' : dy ≤ l * (a : ℝ))
    (hp : Projection.cap m a < p) :
    ∃ B, Packet p b C (CRT.bound m b C) (k * Projection.cap m a)
      (l * Projection.cap m a) (Projection.cap m a) dx dy I J f B := by
  obtain ⟨B,hB⟩ := hf.projected hC hx' hy' hp
  refine ⟨B, hf.ne, TwoBounds.of_rows hf.degX hf.degY hf.en, ?_, hB⟩
  exact fun _ ht => CRT.contact hI hJ hu hv hx hy
    ⟨hf.degX,hf.degY,hf.en⟩ (fun i hi j hj => hf.localOrder (⟨i,hi⟩,⟨j,hj⟩)) ht

theorem Packet.centered (h : Packet p b C W₀ D E e dx dy I J f B)
    (r : Bool → ℤ) (hH : H ⊆ I.image (r false + ·)) (hT : T ⊆ J.image (r true + ·))
    (a : Bool × Fin (m+1) →₀ ℕ) (ha : admissible p a) :
    TwoBounds p dx dy C (atShift p r (invDeriv p a f)) ∧
    ∃ L, Centered (p:=p) b W₀ (dx+2*W₀*I.card) (dy+2*W₀*J.card)
      H T (atShift p r (invDeriv p a f)) L := by
  obtain ⟨L,hL⟩ := h.contact a ha
  exact ⟨h.bounds.shifted r a,hL.center r hH hT⟩

theorem Packet.normalized (h : Packet p b C W₀ D E e dx dy I J f B)
    (r : Bool → ℤ) (hH : H ⊆ I.image (r false + ·)) (hT : T ⊆ J.image (r true + ·))
    (a : Bool × Fin (m+1) →₀ ℕ) (ha : admissible p a) (κ : Bool → W p (m+1) K) :
    TwoBounds p dx dy C (atShift p r (invDeriv p a f)) ∧
    ∃ L, SixContact b W₀ (dx+2*W₀*I.card) (dy+2*W₀*J.card)
      H T κ (atShift p r (invDeriv p a f)) L := by
  obtain ⟨h',L,hL⟩ := h.centered r hH hT a ha
  exact ⟨h',_,hL.normalize κ⟩

end Consecutive.WittGrid
end
end
end FileWittPacket

-- Runs.WittMarks
section FileWittMarks
section
noncomputable section

namespace Consecutive.WittGrid
open Finset

def outer (k : ℕ) : Finset ℤ := Icc (-(10*k : ℤ)) (10*k)
def inner (k : ℕ) : Finset ℤ := Icc (-(2*k : ℤ)) (2*k)
def wide (k : ℕ) : Finset ℤ := Icc (-(6*k : ℤ)) (6*k)
def positive (l : ℕ) : Finset ℤ := Icc 1 l

variable {K : Type} [Field K] {k l p : ℕ} {i : ℤ}

theorem outer_nonempty (k : ℕ) : (outer k).Nonempty :=
  ⟨0,mem_Icc.mpr (by omega)⟩

theorem positive_nonempty (hl : 0 < l) : (positive l).Nonempty :=
  ⟨1,mem_Icc.mpr (by omega)⟩

@[simp] theorem outer_card (k : ℕ) : (outer k).card = 20*k+1 := by
  rw [outer,Int.card_Icc]
  omega

@[simp] theorem positive_card (l : ℕ) : (positive l).card = l := by
  rw [positive,Int.card_Icc]
  omega

theorem outer_le (hk : 0 < k) : (outer k).card ≤ 21*k := by
  rw [outer_card]
  omega

theorem wide_iff : i ∈ wide k ↔ -(6*k : ℤ) ≤ i ∧ i ≤ 6*k := mem_Icc

theorem inner_cover (h : i ∈ wide k) : inner k ⊆ (outer k).image (i + ·) := by
  rw [wide_iff] at h
  intro a ha
  rw [inner, mem_Icc] at ha
  exact mem_image.mpr ⟨a-i, mem_Icc.mpr (by omega), by omega⟩

theorem positive_cover (l : ℕ) : positive l ⊆ (positive l).image (0 + ·) := by
  intro i hi
  exact mem_image.mpr ⟨i,hi,zero_add i⟩

variable [CharP K p]

theorem outer_inj (hp : 20*k < p) : Set.InjOn (Int.cast : ℤ → K) ↑(outer k) := by
  intro i hi j hj he
  have hu := mem_Icc.mp (show i ∈ outer k from hi)
  have hv := mem_Icc.mp (show j ∈ outer k from hj)
  have h : i + 10*(k : ℤ) = j + 10*(k : ℤ) := by
    apply CharP.intCast_injOn_Ico K p
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · simp only [Int.cast_add, he]
  exact add_right_cancel h

theorem positive_inj (hp : l < p) : Set.InjOn (Int.cast : ℤ → K) ↑(positive l) := by
  intro i hi j hj he
  have hu := mem_Icc.mp (show i ∈ positive l from hi)
  have hv := mem_Icc.mp (show j ∈ positive l from hj)
  exact CharP.intCast_injOn_Ico K p ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ he

end Consecutive.WittGrid
end
end
end FileWittMarks

-- Runs.WittFixedIndex
section FileWittFixedIndex
section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Five Six Consecutive.Elim
open scoped Polynomial

variable {p m s k z n b C₀ W₀ D e : ℕ} [Fact p.Prime] {K : Type} [Field K]
  {dx dy : ℝ}

abbrev Indices (m : ℕ) := Finset (Bool × Fin (m+1) →₀ ℕ)
abbrev FixedIndex (k : ℕ) (S : Indices m) := ↥(wide k) × ↥S
abbrev ShortIndex (k z : ℕ) (S : Indices m) := Fin (k+z) × ↥S

def embed {S : Indices m} (hz : z ≤ k) (i : ShortIndex k z S) : FixedIndex k S :=
  (⟨i.1.val,wide_iff.mpr (by have hi := i.1.isLt; omega)⟩, i.2)

def onSix (p : ℕ) [Fact p.Prime] : WP Bool s K →ₐ[K] WP Six s K :=
  waeval (p:=p) (fun j => wx (five (coord j)))

def horizontal (j : ℤ) (i : Bool) : ℤ := if i then 0 else j

def fixedFamily (p : ℕ) [Fact p.Prime] (k : ℕ) (S : Indices m)
    (f : WP Bool (m+1) K) (j : FixedIndex k S) : WP Bool (m+1) K :=
  atShift p (horizontal j.1.val) (invDeriv p j.2.val f)

theorem fixedFamily_embed {S : Indices m} (hz : z ≤ k)
    (f : WP Bool (m+1) K) (i : ShortIndex k z S) :
    fixedFamily p k S f (embed hz i) =
      atShift p (fixedShift i.1.val) (invDeriv p i.2.val f) := rfl

structure FixedSystem (b C₀ W₀ D e n l : ℕ) (dx dy : ℝ) (hz : z ≤ k)
    (κ : Bool → W p (m+1) K) (t : K[X]) (S : Indices m)
    (g : FixedIndex k S → WP Bool (m+1) K)
    (L : FixedIndex k S → WP Six (m+1) K)
    (R : ShortIndex k z S → WP Bool (m+1) K) (V : MvPolynomial Bool K) : Prop where
  inputs : ∀ j, TwoBounds p dx dy C₀ (g j)
  contact : ∀ j, SixContact b W₀
    (dx+2*W₀*(outer k).card) (dy+2*W₀*(positive l).card)
    (inner k) (positive l) κ (g j) (L j)
  multipliers : ∀ i, TwoBounds p (↑(n+k+z*D+D : ℕ)) (↑(z+z : ℕ)) e (R i)
  error : ∀ v : Bool → ℝ, (∀ i, 0 ≤ v i) →
    Deg v (max (↑(n-k : ℕ) * v false + z * v true)
      (n * v false + ↑(z-1 : ℕ) * v true)) V
  relation : toBases p m (atX t * X true ^ z + V) = ∑ i, R i * g (embed hz i)
  reach : ∀ {α : Type} (T : α → Six → W p (m+1) K) (δ : α → ℤ)
    (X₀ Y₀ : W p (m+1) K),
    (∀ a, -(k : ℤ) ≤ δ a ∧ δ a ≤ k) →
    (∀ a, T a (five (coord false)) = X₀ + δ a) →
    (∀ a, T a (five (coord true)) = Y₀) →
    ∀ a b i, waeval (T a) (onSix p (g (embed hz i))) ≠ 0 →
      ∃ j, waeval (T b) (onSix p (g j)) ≠ 0

end Consecutive.WittGrid
end
end
end FileWittFixedIndex

-- Runs.WittFixedSystem
section FileWittFixedSystem
section
noncomputable section

namespace Consecutive.WittGrid
open MvPolynomial OAI.NumberTheory.ABC.Witt
open Five Six Consecutive.Elim
open scoped Polynomial

variable {p m k l z n b C₀ W₀ D e : ℕ} [Fact p.Prime] {K : Type} [Field K]
  {dx dy : ℝ} {f : WP Bool (m+1) K} {B : MvPolynomial Bool K}

theorem onSix_eval (T : Six → W p (m+1) K) (g : WP Bool (m+1) K) :
    waeval T (onSix p g) = waeval (fun i => T (five (coord i))) g := by
  simp [onSix,algHom_waeval]

theorem fixed_reach {S : Indices m} (hz : z ≤ k) (f : WP Bool (m+1) K)
    {α : Type} (T : α → Six → W p (m+1) K) (δ : α → ℤ)
    (X₀ Y₀ : W p (m+1) K) (hd : ∀ a, -(k : ℤ) ≤ δ a ∧ δ a ≤ k)
    (hx : ∀ a, T a (five (coord false)) = X₀ + δ a)
    (hy : ∀ a, T a (five (coord true)) = Y₀)
    (a b : α) (i : ShortIndex k z S)
    (hn : waeval (T a) (onSix p (fixedFamily p k S f (embed hz i))) ≠ 0) :
    ∃ j, waeval (T b) (onSix p (fixedFamily p k S f j)) ≠ 0 := by
  let j := (i.1.val : ℤ) + δ a - δ b
  have hj : j ∈ wide k := by
    have ha := hd a
    have hb := hd b
    have hi := i.1.isLt
    rw [wide_iff]
    unfold j
    omega
  refine ⟨(⟨j,hj⟩,i.2), ?_⟩
  rw [onSix_eval, fixedFamily_embed, atShift, waeval_shift_self] at hn
  rw [onSix_eval, fixedFamily, atShift, waeval_shift_self]
  apply ne_of_eq_of_ne _ hn
  apply waeval_congr
  intro r
  cases r
  · simp only [Pi.add_apply,horizontal, Bool.false_eq_true, ite_false, fixedShift_x,hx,j,
      Int.cast_sub,Int.cast_add]
    ring
  · simp [horizontal,hy]

theorem Packet.fixed_system [CharP K p]
    (h : Packet p b C₀ W₀ D z e dx dy (outer k) (positive l) f B)
    (hp : D < p) (hk : 0 < k) (hkp : k ≤ p) (hz : z ≤ k)
    (hn : (z+1)*D + k ≤ n) (t : K[X]) (ht : t.natDegree ≤ n)
    (κ : Bool → W p (m+1) K) :
    ∃ S : Indices m, ∃ g L R V,
      FixedSystem b C₀ W₀ D e n l dx dy hz κ t S g L R V := by
  obtain ⟨VX,VY,S,R,hx,hy,h0,herr,hS,hR,he⟩ := h.projected.fixed_sum hp hk hkp hn t ht
  let G := fixedFamily p k S f
  have hG (j : FixedIndex k S) :
      TwoBounds p dx dy C₀ (G j) ∧
      ∃ L, SixContact b W₀ (dx+2*W₀*(outer k).card) (dy+2*W₀*(positive l).card)
        (inner k) (positive l) κ (G j) L :=
    h.normalized (horizontal j.1.val) (inner_cover j.1.property) (positive_cover l)
      j.2.val (hS j.2.val j.2.property) κ
  choose L hL using fun j => (hG j).2
  refine ⟨S,G,L,R,fixedError t VX VY z,fun j => (hG j).1, hL,hR,herr,?_,?_⟩
  · exact he
  · exact fun T δ X₀ Y₀ => fixed_reach hz f T δ X₀ Y₀

end Consecutive.WittGrid
end
end
end FileWittFixedSystem

-- Runs.WittUniform
section FileWittUniform
section
noncomputable section

namespace Consecutive.WittGrid
open MvPolynomial OAI.NumberTheory.ABC.Witt

theorem cap_positive (m a : ℕ) (h : 0 < a) : 0 < Projection.cap m a := by
  unfold Projection.cap Projection.constant
  exact Nat.mul_pos (Nat.succ_pos _) (h.trans_le (Projection.le_limit ..))

theorem fixed_packet_large {l : ℕ} (hl : 0 < l) :
    ∃ m A b C W₀ a : ℕ, 10^6 ≤ m ∧ 100 ≤ A ∧ 10*b = 9*A ∧ 0 < C ∧ 0 < a ∧
      100*((m+1+2)*(4*(m+1)+1)) < A ∧
      ∀ {k : ℕ}, 51 ≤ k →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p],
       20*k < p → l < p → a < p →
       ∃ (f : WP Bool (m+1) K) (B : MvPolynomial Bool K),
         Packet p b C W₀ (k*a) a a (0.03*k*A) (1.20*A) (outer k) (positive l) f B := by
  obtain ⟨m,A,b,C,hm,hA,hb,hC,hloss,h⟩ := fixed_grid_large l
  let c := C+2*A
  let a := Projection.cap m c
  have ha : 0 < a := cap_positive _ _ (by unfold c; omega)
  refine ⟨m,A,b,C,CRT.bound m b C,a,hm,hA,hb,hC,ha,hloss,?_⟩
  intro k hk p _ K _ _ _ hp hpl hpa
  have hi : Fintype.card (↥(outer k) × ↥(positive l)) ≤ 21*k*l := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, positive_card]
    exact Nat.mul_le_mul_right _ (outer_le (by omega))
  obtain ⟨f,hf⟩ := h hk hi (marks p m K (outer k) (positive l))
  have hX : 0.03*k*A ≤ k*(c:ℝ) := by
    have hC' : (0:ℝ) ≤ k*(C:ℝ) := by positivity
    have hA' : (0:ℝ) ≤ k*(A:ℝ) := by positivity
    unfold c
    push_cast
    linarith only [hC',hA']
  have hY : 1.20*A ≤ (1:ℕ)*(c:ℝ) := by
    unfold c
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) C, Nat.cast_nonneg (α:=ℝ) A]
  obtain ⟨B,hB⟩ := hf.packet (outer_nonempty k) (positive_nonempty hl)
    (outer_inj hp) (positive_inj hpl) (by positivity) (by positivity)
    (show C ≤ c by unfold c; omega) hX hY hpa
  rw [one_mul] at hB
  exact ⟨f,B,hB⟩

theorem moving_packet_large {δ : ℝ} (hδ : 0 < δ) :
    ∃ m A b C W₀ a k₀ : ℕ, 10^6 ≤ m ∧ 100 ≤ A ∧ 2*b = A ∧ 0 < C ∧ 0 < a ∧
      100*((m+1+2)*(4*(m+1)+1)) < A ∧ 0 < k₀ ∧
      ∀ {k l : ℕ}, k₀ ≤ k → k₀ ≤ l →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p],
       20*k < p → 20*l < p → a < p →
       ∃ (f : WP Bool (m+1) K) (B : MvPolynomial Bool K),
         Packet p b C W₀ (k*a) (l*a) a (δ*k*A) (δ*l*A) (outer k) (outer l) f B := by
  obtain ⟨m,A,b,C,k₀,hm,hA,hb,hC,hloss,h⟩ := growing_grid_large 21 hδ
  obtain ⟨u,hu⟩ := exists_nat_gt (δ*A)
  let c := C+u
  let a := Projection.cap m c
  have ha : 0 < a := cap_positive _ _ (by unfold c; omega)
  refine ⟨m,A,b,C,CRT.bound m b C,a,k₀+1,hm,hA,hb,hC,ha,hloss,Nat.succ_pos _,?_⟩
  intro k l hk hl p _ K _ _ _ hp hpl hpa
  have hi : Fintype.card (↥(outer k) × ↥(outer l)) ≤ (21*k)*(21*l) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    exact Nat.mul_le_mul (outer_le (by omega)) (outer_le (by omega))
  obtain ⟨f,hf⟩ := h (by omega : k₀ ≤ k) (by omega : k₀ ≤ l) hi
    (marks p m K (outer k) (outer l))
  have hside (j : ℕ) : δ*j*A ≤ j*(c:ℝ) := by
    rw [mul_comm δ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu.le.trans (Nat.cast_le.mpr (Nat.le_add_left ..)))
      (Nat.cast_nonneg _)
  obtain ⟨B,hB⟩ := hf.packet (outer_nonempty k) (outer_nonempty l)
    (outer_inj hp) (outer_inj hpl) (by positivity) (by positivity)
    (show C ≤ c by unfold c; omega) (hside k) (hside l) hpa
  exact ⟨f,B,hB⟩

theorem fixed_detector_large {l : ℕ} (hl : 0 < l) :
    ∃ m A b C W₀ a : ℕ, 10^6 ≤ m ∧ 100 ≤ A ∧ 10*b = 9*A ∧ 0 < C ∧ 0 < a ∧
      ∀ {k : ℕ}, 51 ≤ k → ∀ hz : a ≤ k,
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p],
        20*k < p → l < p → k*a < p →
        ∀ {n : ℕ}, (a+1)*(k*a)+k ≤ n →
        ∀ (t : Polynomial K), t.natDegree ≤ n →
        ∀ (κ : Bool → W p (m+1) K),
        ∃ S : Indices m, ∃ g L R V,
          FixedSystem b C W₀ (k*a) a n l (0.03*k*A) (1.20*A) hz κ t S g L R V := by
  obtain ⟨m,A,b,C,W₀,a,hm,hA,hb,hC,ha,_,h⟩ := fixed_packet_large hl
  refine ⟨m,A,b,C,W₀,a,hm,hA,hb,hC,ha,?_⟩
  intro k hk hz p _ K _ _ _ hp hpl hka n hn t ht κ
  obtain ⟨f,B,hB⟩ := h (K:=K) hk hp hpl (by omega)
  exact hB.fixed_system hka (by omega) (by omega) hz hn t ht κ

theorem fixed_packet {l : ℕ} (hl : 0 < l) :
    ∃ m A b C W₀ a : ℕ, 0 < m ∧ 100 ≤ A ∧ 10*b = 9*A ∧ 0 < C ∧ 0 < a ∧
      100*((m+1+2)*(4*(m+1)+1)) < A ∧
      ∀ {k : ℕ}, 51 ≤ k →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p],
       20*k < p → l < p → a < p →
       ∃ (f : WP Bool (m+1) K) (B : MvPolynomial Bool K),
         Packet p b C W₀ (k*a) a a (0.03*k*A) (1.20*A) (outer k) (positive l) f B := by
  obtain ⟨m,A,b,C,W₀,a,hm,h⟩ := fixed_packet_large hl
  exact ⟨m,A,b,C,W₀,a,(show 0 < 10^6 by norm_num).trans_le hm,h⟩

theorem moving_packet {δ : ℝ} (hδ : 0 < δ) :
    ∃ m A b C W₀ a k₀ : ℕ, 0 < m ∧ 100 ≤ A ∧ 2*b = A ∧ 0 < C ∧ 0 < a ∧
      100*((m+1+2)*(4*(m+1)+1)) < A ∧ 0 < k₀ ∧
      ∀ {k l : ℕ}, k₀ ≤ k → k₀ ≤ l →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p],
       20*k < p → 20*l < p → a < p →
       ∃ (f : WP Bool (m+1) K) (B : MvPolynomial Bool K),
         Packet p b C W₀ (k*a) (l*a) a (δ*k*A) (δ*l*A) (outer k) (outer l) f B := by
  obtain ⟨m,A,b,C,W₀,a,k₀,hm,h⟩ := moving_packet_large hδ
  exact ⟨m,A,b,C,W₀,a,k₀,(show 0 < 10^6 by norm_num).trans_le hm,h⟩

theorem fixed_detector {l : ℕ} (hl : 0 < l) :
    ∃ m A b C W₀ a : ℕ, 0 < m ∧ 100 ≤ A ∧ 10*b = 9*A ∧ 0 < C ∧ 0 < a ∧
      ∀ {k : ℕ}, 51 ≤ k → ∀ hz : a ≤ k,
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p],
        20*k < p → l < p → k*a < p →
        ∀ {n : ℕ}, (a+1)*(k*a)+k ≤ n →
        ∀ (t : Polynomial K), t.natDegree ≤ n →
        ∀ (κ : Bool → W p (m+1) K),
        ∃ S : Indices m, ∃ g L R V,
          FixedSystem b C W₀ (k*a) a n l (0.03*k*A) (1.20*A) hz κ t S g L R V := by
  obtain ⟨m,A,b,C,W₀,a,hm,h⟩ := fixed_detector_large hl
  exact ⟨m,A,b,C,W₀,a,(show 0 < 10^6 by norm_num).trans_le hm,h⟩

end Consecutive.WittGrid
end
end
end FileWittUniform

-- Runs.WittMoving
section FileWittMoving
section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Five

variable {p m s k l D E b C₀ W₀ e : ℕ} [Fact p.Prime] {K : Type} [Field K]
  {dx dy rx ry : ℝ} {ι : Type} [Fintype ι] {o : ι → Bool → ℤ}
  {S : Indices m} {f : WP Bool (m+1) K}

abbrev MovingIndex (k l : ℕ) (S : Indices m) := (↥(wide k) × ↥(wide l)) × ↥S

def bounded (k l : ℕ) (o : ι → Bool → ℤ) : Prop :=
  ∀ i, |o i false| ≤ 4 * (k:ℤ) ∧ |o i true| ≤ 4 * (l:ℤ)

def movingEmbed (h : bounded k l o) (i : ι × ↥S) : MovingIndex k l S :=
  ((⟨o i.1 false,wide_iff.mpr (by have := abs_le.mp (h i.1).1; omega)⟩,
    ⟨o i.1 true,wide_iff.mpr (by have := abs_le.mp (h i.1).2; omega)⟩), i.2)

def onFive (p : ℕ) [Fact p.Prime] : WP Bool s K →ₐ[K] WP Five s K :=
  waeval (p:=p) (fun j => wx (coord j))

def pairShift (u v : ℤ) (i : Bool) : ℤ := if i then v else u

def movingFamily (p : ℕ) [Fact p.Prime] (k l : ℕ) (S : Indices m)
    (f : WP Bool (m+1) K) (j : MovingIndex k l S) : WP Bool (m+1) K :=
  atShift p (pairShift j.1.1.val j.1.2.val) (invDeriv p j.2.val f)

omit [Fintype ι] in
theorem movingFamily_embed (h : bounded k l o) (f : WP Bool (m+1) K) (i : ι × ↥S) :
    movingFamily p k l S f (movingEmbed h i) =
      atShift p (o i.1) (invDeriv p i.2.val f) := by
  have hr : pairShift (o i.1 false) (o i.1 true) = o i.1 := by
    funext j; cases j <;> rfl
  simp only [movingFamily,movingEmbed,hr]

theorem onFive_eval (T : Five → W p (m+1) K) (g : WP Bool (m+1) K) :
    waeval T (onFive p g) = waeval (fun i => T (coord i)) g := by
  simp [onFive,algHom_waeval]

omit [Fintype ι] in
theorem moving_reach (h : bounded k l o) (f : WP Bool (m+1) K)
    {α : Type} (T : α → Five → W p (m+1) K) (δ : α → Bool → ℤ)
    (z : Bool → W p (m+1) K)
    (hd : ∀ a, |δ a false| ≤ (k:ℤ) ∧ |δ a true| ≤ (l:ℤ))
    (hx : ∀ a j, T a (coord j) = z j + δ a j)
    (a b : α) (i : ι × ↥S)
    (hn : waeval (T a) (onFive p (movingFamily p k l S f (movingEmbed h i))) ≠ 0) :
    ∃ j, waeval (T b) (onFive p (movingFamily p k l S f j)) ≠ 0 := by
  let r : Bool → ℤ := fun j => o i.1 j + δ a j - δ b j
  have h₁ : r false ∈ wide k := by
    have ha := abs_le.mp (hd a).1
    have hb := abs_le.mp (hd b).1
    have hi := abs_le.mp (h i.1).1
    rw [wide_iff]
    unfold r
    omega
  have h₂ : r true ∈ wide l := by
    have ha := abs_le.mp (hd a).2
    have hb := abs_le.mp (hd b).2
    have hi := abs_le.mp (h i.1).2
    rw [wide_iff]
    unfold r
    omega
  refine ⟨((⟨r false,h₁⟩,⟨r true,h₂⟩),i.2), ?_⟩
  rw [onFive_eval, movingFamily_embed, atShift, waeval_shift_self] at hn
  rw [onFive_eval, movingFamily, atShift, waeval_shift_self]
  apply ne_of_eq_of_ne _ hn
  apply waeval_congr
  intro j
  cases j <;> simp [pairShift,hx,r] <;> ring

structure MovingSystem (b C₀ W₀ e : ℕ) (dx dy rx ry : ℝ) (h : bounded k l o)
    (F V : MvPolynomial Bool K) (S : Indices m)
    (g : MovingIndex k l S → WP Bool (m+1) K)
    (L : MovingIndex k l S → WP Five (m+1) K)
    (R : ι × ↥S → WP Bool (m+1) K) : Prop where
  inputs : ∀ j, TwoBounds p dx dy C₀ (g j)
  contact : ∀ j, Centered (p:=p) b W₀
    (dx+2*W₀*(outer k).card) (dy+2*W₀*(outer l).card)
    (inner k) (inner l) (g j) (L j)
  multipliers : ∀ i, TwoBounds p rx ry e (R i)
  relation : toBases p m (F + V) = ∑ i, R i * g (movingEmbed h i)
  reach : ∀ {α : Type} (T : α → Five → W p (m+1) K) (δ : α → Bool → ℤ)
    (z : Bool → W p (m+1) K),
    (∀ a, |δ a false| ≤ (k:ℤ) ∧ |δ a true| ≤ (l:ℤ)) →
    (∀ a j, T a (coord j) = z j + δ a j) →
    ∀ a b i, waeval (T a) (onFive p (g (movingEmbed h i))) ≠ 0 →
      ∃ j, waeval (T b) (onFive p (g j)) ≠ 0

theorem Packet.moving_system [CharP K p] {B F V : MvPolynomial Bool K}
    (h : Packet p b C₀ W₀ D E e dx dy (outer k) (outer l) f B)
    (ho : bounded k l o)
    {R : ι × ↥S → WP Bool (m+1) K}
    (hS : ∀ a ∈ S, admissible p a)
    (hR : ∀ i, TwoBounds p rx ry e (R i))
    (he : toBases p m (F+V) = ∑ i, R i * atShift p (o i.1) (invDeriv p i.2.val f)) :
    ∃ g L, MovingSystem (p:=p) b C₀ W₀ e dx dy rx ry ho F V S g L R := by
  let G := movingFamily p k l S f
  have hG (j : MovingIndex k l S) :
      TwoBounds p dx dy C₀ (G j) ∧
      ∃ L, Centered (p:=p) b W₀ (dx+2*W₀*(outer k).card) (dy+2*W₀*(outer l).card)
        (inner k) (inner l) (G j) L :=
    h.centered (pairShift j.1.1.val j.1.2.val)
      (inner_cover j.1.1.property) (inner_cover j.1.2.property)
      j.2.val (hS j.2.val j.2.property)
  choose L hL using fun j => (hG j).2
  refine ⟨G,L,fun j => (hG j).1,hL,hR,?_,?_⟩
  · simpa only [G,movingFamily_embed] using he
  · exact fun T δ z => moving_reach ho f T δ z

end Consecutive.WittGrid
end
end
end FileWittMoving

-- Runs.WittTarget
section FileWittTarget
section
noncomputable section

namespace Consecutive.WittGrid
open OAI.NumberTheory.ABC.Witt Five Six
open Consecutive.Detect Consecutive.Ratio

variable {R K : Type} [CommRing R] [Field K] {p m k l x y x' b B : ℕ}

theorem positive_cast (R : Type) [CommRing R] (x l : ℕ) :
    block (positive l) (x : R) = (P x l : R) := by
  have h : positive l = (Finset.Icc 1 l).image (Nat.cast : ℕ → ℤ) := by
    ext i
    simp only [positive, Finset.mem_Icc, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨i.toNat, by omega, by omega⟩
    · rintro ⟨i,h,rfl⟩
      omega
  rw [block,h,Finset.prod_image (Nat.cast_injective.injOn), P]
  simp only [Int.cast_natCast, Nat.cast_prod, Nat.cast_add]

theorem inner_image (k : ℕ) :
    (inner k).image ((↑(2*k+1 : ℕ) : ℤ) + ·) = positive (4*k+1) := by
  ext i
  simp only [inner,positive,Finset.mem_Icc,Finset.mem_image]
  constructor
  · rintro ⟨j,h,rfl⟩
    omega
  · intro hi
    exact ⟨i-↑(2*k+1 : ℕ), by omega, by omega⟩

theorem inner_cast (R : Type) [CommRing R] {x' k : ℕ} (h : 2*k+1 ≤ x') :
    block (inner k) (x' : R) = ((4*k+1).factorial : R) * (binom (x'-(2*k+1)) (4*k+1) : R) := by
  have hprod := block_translate (R:=R) ((x'-(2*k+1) : ℕ):R) (inner_image k).ge
  rw [inner_image, Finset.sdiff_self, positive_cast] at hprod
  rw [Int.cast_natCast, ← Nat.cast_add, Nat.sub_add_cancel h] at hprod
  have hP := P_eq_ascFactorial (x'-(2*k+1)) (4*k+1)
  rw [← factorial_mul_binom] at hP
  rw [hprod,hP,Nat.cast_mul]
  simp [block]

def centerDiv (x k b : ℕ) := strip (binom x k) b

def centerUnit (k : ℕ) := (4*k+1).lcmUpto ^ 2

def coordinates (X Y D R S U : ℕ) : Six → ℕ
  | five (coord i) => if i then Y else X
  | five common => D
  | five (aux i) => if i then S else R
  | unit => U

def center (x y k l b B x' : ℕ) : Six → ℕ :=
  coordinates x' y (centerDiv x k b)
    (centerUnit k * (B * binom (x'-(2*k+1)) (4*k+1)) / centerDiv x k b)
    (centerUnit k * P y l / centerDiv x k b) (centerUnit k)

theorem center_X (x y k l b B x' : ℕ) :
    center x y k l b B x' (five (coord false)) = x' := rfl

theorem center_Y (x y k l b B x' : ℕ) :
    center x y k l b B x' (five (coord true)) = y := rfl

theorem center_common (x y k l b B x' : ℕ) :
    center x y k l b B x' (five common) = centerDiv x k b := rfl

theorem center_unit (x y k l b B x' : ℕ) :
    center x y k l b B x' unit = centerUnit k := rfl

theorem center_eqs (h1 : x' ≤ x+k) (h2 : x ≤ x'+k) (h3 : 2*k+1 ≤ x')
    (hd : binom x k ∣ b * P y l) (B : ℕ) :
    centerDiv x k b * center x y k l b B x' (five (aux false)) =
      centerUnit k * (B * binom (x'-(2*k+1)) (4*k+1)) ∧
    centerDiv x k b * center x y k l b B x' (five (aux true)) =
      centerUnit k * P y l := by
  have h := normalized_center_both h1 h2 h3 hd B
  exact ⟨Nat.mul_div_cancel' h.1, Nat.mul_div_cancel' h.2⟩

variable [Fact p.Prime]

def target (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (x y k l b B : ℕ) (u : ℤ) (a : Six) : W p (m+1) K :=
  (center x y k l b B ((x:ℤ)+u).toNat a : W p (m+1) K)

theorem target_X {u : ℤ} (hu : -(k:ℤ) ≤ u) (hx : k ≤ x) :
    target p m K x y k l b B u (five (coord false)) = (x : W p (m+1) K) + u := by
  rw [target, center_X, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ (x:ℤ)+u),
    Int.cast_add, Int.cast_natCast]

theorem target_Y (u : ℤ) :
    target p m K x y k l b B u (five (coord true)) = y := rfl

theorem target_common (u : ℤ) :
    target p m K x y k l b B u (five common) = centerDiv x k b := rfl

theorem target_unit (u : ℤ) :
    target p m K x y k l b B u unit = centerUnit k := rfl

theorem center_normalized (h1 : x' ≤ x+k) (h2 : x ≤ x'+k) (h3 : 2*k+1 ≤ x')
    (hd : binom x k ∣ b * P y l) (hu : (centerUnit k : K) ≠ 0)
    (κ : Bool → W p (m+1) K)
    (hx : κ false * B = (4*k+1).factorial) (hy : κ true = 1) :
    Normalized (inner k) (positive l) κ
      (fun a => (center x y k l b B x' a : W p (m+1) K)) := by
  obtain ⟨hR,hS⟩ := center_eqs h1 h2 h3 hd B
  refine ⟨?_,?_,?_⟩ <;> dsimp only
  · rw [center_unit,map_natCast]
    exact hu
  · rw [center_unit,center_X,center_common,inner_cast _ h3,mul_left_comm (centerDiv x k b : W p (m+1) K),
      ← Nat.cast_mul (centerDiv x k b),hR,Nat.cast_mul,Nat.cast_mul]
    rw [← hx]
    ring
  · rw [center_unit,center_Y,center_common,positive_cast,hy,one_mul, ← Nat.cast_mul,
      ← Nat.cast_mul,hS]

theorem target_normalized {u : ℤ} (hu : -(k:ℤ) ≤ u ∧ u ≤ k) (hx : 3*k+1 ≤ x)
    (hd : binom x k ∣ b * P y l) (hU : (centerUnit k : K) ≠ 0)
    (κ : Bool → W p (m+1) K)
    (hκ : κ false * B = (4*k+1).factorial) (hκ' : κ true = 1) :
    Normalized (inner k) (positive l) κ (target p m K x y k l b B u) := by
  exact center_normalized (x':=((x:ℤ)+u).toNat) (by omega) (by omega) (by omega)
    hd hU κ hκ hκ'

theorem exists_scale (p m k B : ℕ) (K : Type) [Field K] [Fact p.Prime] [CharP K p]
    (hB : (B : K) ≠ 0) :
    ∃ κ : Bool → W p (m+1) K, κ false * B = (4*k+1).factorial ∧ κ true = 1 := by
  have hunit : IsUnit (B : W p (m+1) K) := by
    rw [W.isUnit_iff,map_natCast]
    exact isUnit_iff_ne_zero.mpr hB
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hunit
  exact ⟨fun i => if i then 1 else (4*k+1).factorial * a, by
    change (4*k+1).factorial * a * B = ((4*k+1).factorial : W p (m+1) K)
    rw [mul_assoc,mul_comm a,ha,mul_one],rfl⟩

end Consecutive.WittGrid
end
end
end FileWittTarget

-- Runs.WittBinomial
section FileWittBinomial
section
noncomputable section

namespace Consecutive.WittGrid
open Polynomial
open Consecutive.Detect

variable {K : Type} [Field K] {p B j n : ℕ}

def normalScale (K : Type) [Field K] (B n : ℕ) : K :=
  if n = 0 then 1 else (B : K) / n.factorial

def scaledN (K : Type) [Field K] (B n : ℕ) : K[X] :=
  C (normalScale K B n) * ascPochhammer K n

def scaledT (K : Type) [Field K] (B n : ℕ) : K[X] :=
  taylor 1 (scaledN K B n)

@[simp] theorem scaledN_zero (K : Type) [Field K] (B : ℕ) : scaledN K B 0 = 1 := by
  simp [scaledN,normalScale]

@[simp] theorem scaledT_zero (K : Type) [Field K] (B : ℕ) : scaledT K B 0 = 1 := by
  simp [scaledT]

variable [Fact p.Prime] [CharP K p]

theorem factorial_nonzero (K : Type) [Field K] [CharP K p] (hn : n < p) :
    (n.factorial : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p, (Fact.out : p.Prime).dvd_factorial]
  exact hn.not_ge

theorem normalScale_ne (hB : (B : K) ≠ 0) (hn : n < p) :
    normalScale K B n ≠ 0 := by
  unfold normalScale
  split
  · exact one_ne_zero
  · exact div_ne_zero hB (factorial_nonzero K hn)

theorem scaledN_degree (hB : (B : K) ≠ 0) (hn : n < p) :
    (scaledN K B n).degree = n := by
  rw [scaledN,degree_C_mul (normalScale_ne hB hn),
    degree_eq_natDegree (monic_ascPochhammer K n).ne_zero,ascPochhammer_natDegree]

theorem scaledT_degree (hB : (B : K) ≠ 0) (hn : n < p) :
    (scaledT K B n).degree = n := by
  rw [scaledT,degree_taylor,scaledN_degree hB hn]

theorem scaledN_natDegree (hB : (B : K) ≠ 0) (hn : n < p) :
    (scaledN K B n).natDegree = n := natDegree_eq_of_degree_eq_some (scaledN_degree hB hn)

theorem scaledT_natDegree (hB : (B : K) ≠ 0) (hn : n < p) :
    (scaledT K B n).natDegree = n := natDegree_eq_of_degree_eq_some (scaledT_degree hB hn)

theorem scaledN_eval_add_one (K : Type) [Field K] [CharP K p] (B x : ℕ)
    (hj : j < p) (hj' : 0 < j) :
    (scaledN K B j).eval (x+1 : K) = B * (binom x j : K) := by
  rw [scaledN,eval_mul,eval_C,normalScale,ite_eq_right hj'.ne',← Nat.cast_add_one,
    ascPochhammer_nat_eq_natCast_ascFactorial,← factorial_mul_binom,Nat.cast_mul,
    ← mul_assoc,div_mul_cancel₀ _ (factorial_nonzero K hj)]

theorem scaledN_eval (K : Type) [Field K] [CharP K p] (B : ℕ)
    {x : ℕ} (hx : 0 < x) (hj : j < p) (hj' : 0 < j) :
    (scaledN K B j).eval (x:K) = B * (binom (x-1) j : K) := by
  simpa only [← Nat.cast_add_one, Nat.sub_add_cancel hx] using
    scaledN_eval_add_one K B (x-1) hj hj'

theorem scaledT_eval (K : Type) [Field K] [CharP K p] (B x : ℕ)
    (hn : n < p) (hn' : 0 < n) :
    (scaledT K B n).eval (x:K) = B * (binom x n : K) := by
  rw [scaledT,taylor_eval,scaledN_eval_add_one K B x hn hn']

theorem scaledN_split (hB : (B : K) ≠ 0) (hj : j < p) (n : ℕ) :
    ∃ q : K[X], q.natDegree ≤ n ∧ scaledN K B (j+n) = scaledN K B j * q := by
  refine ⟨C (normalScale K B (j+n) / normalScale K B j) *
    taylor (j:K) (ascPochhammer K n), ?_,?_⟩
  · exact (natDegree_C_mul_le ..).trans (by simp)
  rw [scaledN,scaledN,← ascPochhammer_mul,taylor_apply, C_eq_natCast]
  have h : C (normalScale K B (j+n)) = C (normalScale K B j) *
      C (normalScale K B (j+n) / normalScale K B j) := by
    rw [← map_mul,mul_div_cancel₀ _ (normalScale_ne hB hj)]
  rw [h]
  ring

end Consecutive.WittGrid
end
end
end FileWittBinomial

-- Runs.WittEvaluate
section FileWittEvaluate
section
noncomputable section

namespace Consecutive.WittGrid
open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.Elim
open Five Six Consecutive.Detect Consecutive.Ratio
open scoped Polynomial

variable {p m k l x y b a n B : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem nonzero_dvd_factorial (K : Type) [Field K] [CharP K p]
    {j d : ℕ} (hd : d ∣ j.factorial) (hp : j < p) : (d : K) ≠ 0 := by
  intro h
  obtain ⟨c,hc⟩ := hd
  apply factorial_nonzero K hp
  rw [hc,Nat.cast_mul,h,zero_mul]

theorem binom_ne (K : Type) [Field K] [CharP K p] (hp : x+n < p) : (binom x n : K) ≠ 0 :=
  nonzero_dvd_factorial K ((Chebyshev.choose_dvd_lcmUpto (by omega : n ≤ x+n)).trans
    (Nat.lcmUpto_dvd_factorial _)) hp

theorem div_ne (K : Type) [Field K] [CharP K p] (b : ℕ) (hp : x+k < p) :
    (centerDiv x k b : K) ≠ 0 :=
  nonzero_dvd_factorial K ((strip_dvd ..).trans
    ((Chebyshev.choose_dvd_lcmUpto (by omega : k ≤ x+k)).trans (Nat.lcmUpto_dvd_factorial _))) hp

theorem unit_ne (K : Type) [Field K] [CharP K p] (hp : 4*k+1 < p) : (centerUnit k : K) ≠ 0 := by
  rw [centerUnit,Nat.cast_pow]
  exact pow_ne_zero _ (nonzero_dvd_factorial K (Nat.lcmUpto_dvd_factorial _) hp)

theorem target_base_pow (k m l x y b B : ℕ) (u : ℤ) (j : Six) :
    waeval (target p m K x y k l b B u) (X (j,0) ^ (p^m) : WP Six (m+1) K) =
      (center x y k l b B ((x:ℤ)+u).toNat j : K) := by
  rw [map_pow,waeval_X,← W.base_apply,target,map_natCast]
  exact map_natCast (iterateFrobenius K p m) _

theorem target_power (k m l x y b B : ℕ) (u : ℤ) (j : Six) (a : ℕ) :
    waeval (target p m K x y k l b B u) (X (j,0) ^ (a*p^m) : WP Six (m+1) K) =
      (center x y k l b B ((x:ℤ)+u).toNat j : K)^a := by
  rw [mul_comm a,pow_mul,map_pow,target_base_pow]

theorem target_var (k m l x y b B : ℕ) (u : ℤ) (j : Bool) :
    waeval (target p m K x y k l b B u) (onSix p (toBases p m (X j : MvPolynomial Bool K))) =
      (center x y k l b B ((x:ℤ)+u).toNat (five (coord j)) : K) := by
  rw [toBases_X,map_pow,onSix,waeval_X,slot_wx,target_base_pow]

theorem target_poly (k m l x y b B : ℕ) (u : ℤ) (t : K[X]) :
    waeval (target p m K x y k l b B u) (onSix p (toBases p m (atX t))) =
      t.eval (((x:ℤ)+u).toNat : K) := by
  rw [atX,← Polynomial.aeval_algHom_apply,← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply,target_var,center_X,Polynomial.coe_aeval_eq_eval]

theorem target_leading (k m l x y b B a : ℕ) (u : ℤ) (hn : n < p) (hn' : 0 < n) :
    waeval (target p m K x y k l b B u)
      (onSix p (toBases p m (atX (scaledT K B n) * X true ^ a))) =
      B * (binom ((x:ℤ)+u).toNat n : K) * (y : K)^a := by
  rw [map_mul,map_mul,map_mul,target_poly,scaledT_eval K _ _ hn hn',
    map_pow,map_pow,map_pow,target_var,center_Y]

theorem target_nonvanishing {u : ℤ} (hu : u ≤ k) (hx : 3*k+1 ≤ x) (hy : 0 < y)
    (hB : 0 < B) (hn : 0 < n) (hp : x+k+n < p) (hpy : y < p) (hpB : B < p)
    (l m b a w d : ℕ) :
    waeval (target p m K x y k l b B u)
      (X (unit,0) ^ (w*p^m) : WP Six (m+1) K) ≠ 0 ∧
    waeval (target p m K x y k l b B u)
      (X (five common,0) ^ (d*p^m) *
       onSix p (toBases p m (atX (scaledT K B n) * X true ^ a))) ≠ 0 := by
  have huv : (centerUnit k : K) ≠ 0 := unit_ne K (by omega : 4*k+1 < p)
  have hd : (centerDiv x k b : K) ≠ 0 := div_ne K b (by omega : x+k < p)
  have ht : (binom ((x:ℤ)+u).toNat n : K) ≠ 0 :=
    binom_ne K (by omega : ((x:ℤ)+u).toNat + n < p)
  have hB' : (B : K) ≠ 0 := nonzero_dvd_factorial K (Nat.dvd_factorial hB le_rfl) hpB
  have hy' : (y : K) ≠ 0 := nonzero_dvd_factorial K (Nat.dvd_factorial hy le_rfl) hpy
  rw [target_power,center_unit,map_mul,target_power,center_common,
    target_leading _ _ _ _ _ _ _ _ _ (by omega : n < p) hn]
  exact ⟨pow_ne_zero _ huv, mul_ne_zero (pow_ne_zero _ hd)
    (mul_ne_zero (mul_ne_zero hB' ht) (pow_ne_zero _ hy'))⟩

end Consecutive.WittGrid
end
end
end FileWittEvaluate
