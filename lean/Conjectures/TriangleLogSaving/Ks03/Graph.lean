import Mathlib
import Conjectures.TriangleLogSaving.Kb01
import Conjectures.TriangleLogSaving.Ks03.Fan
import Conjectures.TriangleLogSaving.Ks03.Balance
import Conjectures.TriangleLogSaving.Ks03.Certificate

namespace LiftGraph
open Finset Extra Balance
open JRSeven (D)
open PrefixRank (N)

def countHits (G : Finset ℕ) (x : ℕ) := (G.filter fun i => (rb i).testBit x).card
def thin (G : Finset ℕ) := countHits G 15 < 2 ∧ ∀ x ∈ D, countHits G x ≤ 2
instance (G) : Decidable (thin G) := by unfold thin;infer_instance
def cert (i j k l : ℕ) :=
  let G := ({i,j,k,l} : Finset ℕ)
  (LiftFan.test G && decide (valid (ticket i j k l) G)) ||
    (decide (thin G) && InteriorRank.checkRow i j k l false false false 11)

def adjacent (i j : ℕ) := decide (i < j ∧ label i ≠ label j ∧ rb i &&& rb j ≠ 0)
def further (xs : List ℕ) (i : ℕ) := xs.filter (adjacent i)
def verts := List.range 175

def explore (i : ℕ) : Bool :=
  let first := further verts i
  first.all fun j =>
    let second := further first j
    second.all fun k =>
      let third := further second k
      third.all fun l => (further third l).isEmpty && cert i j k l

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem stage0 : ∀ i : Fin 1, explore (0+i.val) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem stage1 : ∀ i : Fin 3, explore (1+i.val) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem stage4 : ∀ i : Fin 3, explore (4+i.val) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem stage7 : ∀ i : Fin 8, explore (7+i.val) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem stage15 : ∀ i : Fin 21, explore (15+i.val) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem stage36 : ∀ i : Fin 48, explore (36+i.val) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem stage84 : ∀ i : Fin 49, explore (84+i.val) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem stage133 : ∀ i : Fin 42, explore (133+i.val) = true := by decide +kernel

theorem complete_scan (i : ℕ) (hi : i ∈ range N) : explore i = true := by
  have hi' : i < 175 := mem_range.mp hi
  by_cases h0 : i < 1
  · have h : explore (0 + (i - 0)) = true := stage0 ⟨i-0,by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 4
  · have h : explore (1 + (i - 1)) = true := stage1 ⟨i-1,by omega⟩
    rwa [show 1 + (i - 1) = i by omega] at h
  by_cases h4 : i < 7
  · have h : explore (4 + (i - 4)) = true := stage4 ⟨i-4,by omega⟩
    rwa [show 4 + (i - 4) = i by omega] at h
  by_cases h7 : i < 15
  · have h : explore (7 + (i - 7)) = true := stage7 ⟨i-7,by omega⟩
    rwa [show 7 + (i - 7) = i by omega] at h
  by_cases h15 : i < 36
  · have h : explore (15 + (i - 15)) = true := stage15 ⟨i-15,by omega⟩
    rwa [show 15 + (i - 15) = i by omega] at h
  by_cases h36 : i < 84
  · have h : explore (36 + (i - 36)) = true := stage36 ⟨i-36,by omega⟩
    rwa [show 36 + (i - 36) = i by omega] at h
  by_cases h84 : i < 133
  · have h : explore (84 + (i - 84)) = true := stage84 ⟨i-84,by omega⟩
    rwa [show 84 + (i - 84) = i by omega] at h
  by_cases h133 : i < 175
  · have h : explore (133 + (i - 133)) = true := stage133 ⟨i-133,by omega⟩
    rwa [show 133 + (i - 133) = i by omega] at h
  omega


def Fits (S : Finset ℕ) (xs : List ℕ) := ∀ a ∈ S, a ∈ xs

theorem peel {G S : Finset ℕ} {xs : List ℕ} {n : ℕ}
    (graph : ∀ i ∈ G, ∀ j ∈ G, i < j → adjacent i j = true)
    (h : S ⊆ G) (fit : Fits S xs) (size : n+1 ≤ S.card) :
    ∃ i ∈ G, i ∈ xs ∧ ∃ T : Finset ℕ, S = insert i T ∧ T ⊆ G ∧
      Fits T (further xs i) ∧ n ≤ T.card := by
  have ne : S.Nonempty := card_pos.mp (by omega)
  let i := S.min' ne
  have hi : i ∈ S := S.min'_mem ne
  refine ⟨i,h hi,fit i hi,S.erase i,(insert_erase hi).symm,(erase_subset _ _).trans h,?_,?_⟩
  · intro j hj
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    exact List.mem_filter.mpr ⟨fit j hj,graph i (h hi) j (h hj)
      (lt_of_le_of_ne (S.min'_le j hj) hn.symm)⟩
  · rw [card_erase_of_mem hi]
    omega

theorem four_rows {G : Finset ℕ} (hs : G ⊆ range N) 
    (graph : ∀ i ∈ G, ∀ j ∈ G, i < j → adjacent i j = true)
    (size : 4 ≤ G.card) :
    ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ G = {i,j,k,l} ∧ cert i j k l = true := by
  have f : Fits G verts := fun _ h => List.mem_range.mpr (mem_range.mp (hs h))
  obtain ⟨i,hi,_,S,es,hs',fs,cs⟩ := peel (n := 3) graph (Subset.rfl : G ⊆ G) f size
  obtain ⟨j,hj,mj,T,et,ht,ft,ct⟩ := peel graph hs' fs cs
  obtain ⟨k,hk,mk,U,eu,hu,fu,cu⟩ := peel graph ht ft ct
  obtain ⟨l,hl,ml,V,ev,_,fv,_⟩ := peel graph hu fu cu
  have p := complete_scan i (hs hi)
  unfold explore at p
  have pass := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp p _ mj) _ mk) _ ml
  rw [Bool.and_eq_true] at pass
  have v0 : V = ∅ := eq_empty_of_forall_notMem fun x hx => by
    have z := fv x hx
    rw [List.isEmpty_iff.mp pass.1] at z
    exact List.not_mem_nil z

  have lt {a b xs} (h : b ∈ further xs a) : a < b :=
    (of_decide_eq_true (List.mem_filter.mp h).2).1
  refine ⟨i,j,k,l,lt mj,lt mk,lt ml,?_,pass.2⟩
  rw [es,et,eu,ev,v0]
  rfl

end LiftGraph
