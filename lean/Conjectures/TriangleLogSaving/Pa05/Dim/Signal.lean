import Conjectures.TriangleLogSaving.Pa05.Dim.Data
import Mathlib.LinearAlgebra.Span.Basic

/- SPDX-License-Identifier: Apache-2.0
   The old signed readings define an injective linear map on the
   171 real signal coordinates. Its action on generators and on the
   full submodule transports both individual and joint dimensions. -/
namespace CollisionSpan
open XFour Finset
open scoped Classical
noncomputable section

def signal (G : Finset (Finset ℕ)) : Submodule ℝ W :=
  Submodule.span ℝ {d : W | ∃ x y, pos x ∧ pos y ∧ equalOn G x y ∧
    ∀ i : Fin 171, d i = x i.val - y i.val}

def signalJoint : Submodule ℝ W :=
  Submodule.span ℝ {d : W | ∃ k ∈ range 42, d ∈ signal (insert (fix k) M)}

def extendSignal (a : W) (i : ℕ) : ℝ :=
  if h : i < 171 then a ⟨i,h⟩ else 0

lemma extendSignal_apply (a : W) (i : ℕ) (hi : i < 171) :
    extendSignal a i = a ⟨i,hi⟩ :=
  dite_eq_left hi

def readings : W →ₗ[ℝ] V where
  toFun x i := sc (extendSignal x) (r i.val)
  map_add' := by
    intro x y
    funext i
    change sc (extendSignal (x+y)) (r i.val) =
      sc (extendSignal x) (r i.val) + sc (extendSignal y) (r i.val)
    unfold sc
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have lt : j < 171 := mem_range.mp hj
    rw [extendSignal_apply _ _ lt,extendSignal_apply _ _ lt,extendSignal_apply _ _ lt,Pi.add_apply]
    split <;> ring
  map_smul' := by
    intro c x
    funext i
    change sc (extendSignal (c • x)) (r i.val) = c * sc (extendSignal x) (r i.val)
    unfold sc
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have lt : j < 171 := mem_range.mp hj
    rw [extendSignal_apply _ _ lt,extendSignal_apply _ _ lt,Pi.smul_apply,smul_eq_mul]
    split <;> ring

lemma readings_inj : Function.Injective readings := by
  intro x y eq
  have hz (j : ℕ) (hj : j ∈ I) : sc (extendSignal (x-y)) (r j) = 0 := by
    have h : readings (x-y) = 0 := by rw [map_sub,eq,sub_self]
    exact congrFun h ⟨j,mem_range.mp hj⟩
  funext i
  have d := XFour.inject _ hz i.val (mem_range.mpr i.isLt)
  rw [extendSignal_apply _ _ i.isLt] at d
  exact sub_eq_zero.mp d

lemma readings_generator {d : W} {x y : ℕ → ℝ}
    (h : ∀ i : Fin 171, d i = x i.val - y i.val) :
    readings d = obs x y := by
  funext i
  change sc (extendSignal d) (r i.val) = sc x (r i.val) - sc y (r i.val)
  unfold sc
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have lt : j < 171 := mem_range.mp hj
  rw [extendSignal_apply _ _ lt,h]
  split <;> ring

theorem readings_map (G : Finset (Finset ℕ)) :
    (signal G).map readings = space G := by
  rw [signal,Submodule.map_span,space]
  apply congrArg (Submodule.span ℝ)
  ext a
  constructor
  · rintro ⟨d,⟨x,y,hx,hy,same,hd⟩,rfl⟩
    exact ⟨x,y,hx,hy,same,readings_generator hd⟩
  · rintro ⟨x,y,hx,hy,same,rfl⟩
    exact ⟨(fun i => x i.val - y i.val),⟨x,y,hx,hy,same,fun _ => rfl⟩,
      readings_generator (fun _ => rfl)⟩

theorem readings_joint : signalJoint.map readings = joint := by
  rw [signalJoint,Submodule.map_span,joint]
  apply congrArg (Submodule.span ℝ)
  ext a
  constructor
  · rintro ⟨d,⟨k,hk,h⟩,rfl⟩
    refine ⟨k,hk,?_⟩
    rw [one,←readings_map]
    exact Submodule.mem_map.mpr ⟨d,h,rfl⟩
  · rintro ⟨k,hk,h⟩
    rw [one,←readings_map] at h
    obtain ⟨d,hd,eq⟩ := Submodule.mem_map.mp h
    exact ⟨d,⟨k,hk,hd⟩,eq⟩

theorem signal_rank (G : Finset (Finset ℕ)) :
    Module.finrank ℝ (signal G) = Module.finrank ℝ (space G) := by
  rw [← readings_map]
  exact (Submodule.equivMapOfInjective readings readings_inj _).finrank_eq

theorem signal_joint_rank :
    Module.finrank ℝ signalJoint = Module.finrank ℝ joint := by
  rw [← readings_joint]
  exact (Submodule.equivMapOfInjective readings readings_inj _).finrank_eq

end
end CollisionSpan
