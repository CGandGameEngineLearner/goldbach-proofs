import Conjectures.Bsd.ClosureGridBootstrap

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Original Grid 3e69fed5; actual accepted Fin 3 bootstrap transported through Knot. -/
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open scoped Classical

inductive Knot
  | L | R | M
  deriving DecidableEq

instance : Fintype Knot :=
  ⟨{Knot.L, Knot.R, Knot.M}, by intro k; cases k <;> simp⟩

open Knot

def coord (t : ℝ) : Knot → ℝ
  | L => 0
  | R => 1
  | M => t

lemma coord_mem {t : ℝ} (ht : t ∈ Set.Icc 0 1) (k : Knot) : coord t k ∈ Set.Icc 0 1 := by
  cases k
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ht

abbrev Grid (J : Type) := J → Knot

variable {J : Type} {t b : ℝ}

def shave (t : ℝ) (f : Grid J → ℝ) (j : J) (c : ℝ) (k : Knot) (z : Grid J) : ℝ :=
  min (f z) (f (Function.update z j k) + (coord t (z j) - coord t k) * c)

/-- If a predicate propagates by joining any two opposite shaves
(at one slope in one coordinate) then it propagates from center-height
control to interpolated-endpoint-height control. -/
theorem bootstrap [Fintype J] (ht : t ∈ Set.Ioo 0 1)
    (Good : (Grid J → ℝ) → Prop)
    (base : ∀ f, f (fun _ => M) < b → Good f)
    (split : ∀ f j c, Good (shave t f j c L) → Good (shave t f j c R) → Good f)
    (f : Grid J → ℝ)
    (hf : (1-t) * f (fun _ => L) + t * f (fun _ => R) < b) :
    Good f := by
  classical
  let e : Knot ≃ Fin 3 := {
    toFun := fun | .L => 0 | .R => 1 | .M => 2
    invFun := fun i => if i = 0 then L else if i = 1 then R else M
    left_inv := by intro k; cases k <;> decide
    right_inv := by intro k; fin_cases k <;> decide }
  have eL : e L = 0 := rfl
  have eR : e R = 1 := rfl
  have eM : e M = 2 := rfl
  have qL : e.symm 0 = L := by rw [←eL,Equiv.symm_apply_apply]
  have qR : e.symm 1 = R := by rw [←eR,Equiv.symm_apply_apply]
  let toF (F : (J → Fin 3) → ℝ) : Grid J → ℝ := fun z => F (fun i => e (z i))
  let fromF (F : Grid J → ℝ) : (J → Fin 3) → ℝ := fun z => F (fun i => e.symm (z i))
  let coord' (k : Fin 3) : ℝ := if k = 0 then 0 else if k = 1 then 1 else t
  let shave' (F : (J → Fin 3) → ℝ) (j : J) (c : ℝ) (k : Fin 3) (z : J → Fin 3) :=
    min (F z) (F (fun i => if i = j then k else z i) + (coord' (z j)-coord' k)*c)
  have hcoord (k : Knot) : coord' (e k) = coord t k := by cases k <;> rfl
  have hu (z : Grid J) (j : J) (k : Knot) :
      (fun i : J => if i = j then e k else e (z i)) =
        fun i => e (Function.update z j k i) := by
    funext i
    by_cases hi : i = j
    · subst i; simp
    · simp [hi,Function.update_of_ne]
  have hshave (F : (J → Fin 3) → ℝ) (j : J) (c : ℝ) (k : Knot) :
      toF (shave' F j c (e k)) = shave t (toF F) j c k := by
    funext z
    change min (F (fun i => e (z i)))
        (F (fun i => if i = j then e k else e (z i)) + (coord' (e (z j))-coord' (e k))*c) =
      min (F (fun i => e (z i)))
        (F (fun i => e (Function.update z j k i)) + (coord t (z j)-coord t k)*c)
    rw [hu z j k,hcoord (z j),hcoord k]
  let G (F : (J → Fin 3) → ℝ) : Prop := Good (toF F)
  have hbase (F : (J → Fin 3) → ℝ) (h : F (fun _ : J => (2:Fin 3)) < b) : G F := by
    apply base
    change F (fun _ : J => e M) < b
    simpa only [eM] using h
  have hsplits (F : (J → Fin 3) → ℝ) (j : J) (c : ℝ)
      (h0 : G (shave' F j c 0)) (h1 : G (shave' F j c 1)) : G F := by
    have e0 := hshave F j c L
    rw [eL] at e0
    have e1 := hshave F j c R
    rw [eR] at e1
    exact split (toF F) j c (Eq.mp (congrArg Good e0) h0) (Eq.mp (congrArg Good e1) h1)
  have hf' : (1-t)*fromF f (fun _ => 0)+t*fromF f (fun _ => 1) < b := by
    change (1-t)*f (fun _ => e.symm 0)+t*f (fun _ => e.symm 1) < b
    rw [qL,qR]
    exact hf
  have hG : G (fromF f) := Conjectures.Bsd.ClosureGridBootstrap
    (J:=J) (t:=t) (b:=b) ht G hbase hsplits (fromF f) hf'
  change Good (fun z => f (fun i => e.symm (e (z i)))) at hG
  simpa only [Equiv.symm_apply_apply] using hG
end OAI.NumberTheory.RankCircuits.Geo
