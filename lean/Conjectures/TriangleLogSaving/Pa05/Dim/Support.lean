import Conjectures.TriangleLogSaving.Pa05.Dim.Shape
import Conjectures.TriangleLogSaving.Pa05.Dim.Tri

/- SPDX-License-Identifier: Apache-2.0
   Each signed readout difference vanishes off a fixed envelope and
   satisfies two global linear relations. -/
namespace CollisionSpan
open XFour Finset
open scoped Classical
noncomputable section

def get (z : V) (i : ℕ) : ℝ := if h : i < 181 then z ⟨i,h⟩ else 0

def supported (T : Finset ℕ) (z : V) : Prop := ∀ i ∈ I, i ∉ T → get z i = 0
def ann (p : ℕ → ℤ) (z : V) : Prop := ∑ i ∈ I, (p i : ℝ) * get z i = 0

lemma get_eval (z : V) (i : ℕ) (hi : i < 181) : get z i = z ⟨i,hi⟩ := by
  rw [get,dite_eq_left hi]

lemma eval_obs (x y : ℕ → ℝ) (i : ℕ) (hi : i ∈ I) :
    get (obs x y) i = sc (x-y) (r i) := by
  rw [get_eval _ i (mem_range.mp hi),difference]
  rfl

lemma support_span {T : Finset ℕ} {A : Set V} (h : ∀ z ∈ A, supported T z) :
    ∀ z ∈ Submodule.span ℝ A, supported T z := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero =>
    intro i hi _
    rw [get_eval _ _ (mem_range.mp hi)]
    rfl
  | add a b _ _ pa pb =>
    intro i hi h'
    have eq := mem_range.mp hi
    have u := pa i hi h'
    have v := pb i hi h'
    rw [get_eval _ _ eq] at u v ⊢
    rw [Pi.add_apply,u,v,add_zero]
  | smul t a _ pa =>
    intro i hi h'
    have eq := mem_range.mp hi
    have u := pa i hi h'
    rw [get_eval _ _ eq] at u ⊢
    rw [Pi.smul_apply,u,smul_zero]

lemma base_ann {p : ℕ → ℤ} {n : ℤ} (hh : Up.neutral p n) (z : V) (hz : z ∈ space M) : ann p z := by
  induction hz using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x,y,_,_,_,rfl⟩ := (show dir M a from ha)
    exact (sum_congr rfl (fun i hi => congrArg (fun v => (p i : ℝ) * v)
      (eval_obs x y i hi))).trans (Up.annihilate p n hh _)
  | zero =>
    apply sum_eq_zero
    intro i hi
    rw [get_eval _ _ (mem_range.mp hi), Pi.zero_apply,mul_zero]
  | add a b _ _ x y =>
    unfold ann at *
    calc
      _ = (∑ i ∈ I, (p i : ℝ) * get a i) + ∑ i ∈ I, (p i : ℝ) * get b i := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        simp only [get_eval _ i (mem_range.mp hi),Pi.add_apply,mul_add]
      _ = 0 := by rw [x,y,add_zero]
  | smul t a _ x =>
    unfold ann at *
    calc
      _ = t * (∑ i ∈ I, (p i : ℝ) * get a i) := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        simp only [get_eval _ i (mem_range.mp hi),Pi.smul_apply,smul_eq_mul]
        ring
      _ = 0 := by rw [x,mul_zero]

lemma old_eq0 {x y : ℕ → ℝ} (h : ∀ i ∈ D, x i = y i) : obs x y = 0 := by
  funext j
  apply sub_eq_zero.mpr
  unfold sc
  exact sum_congr rfl fun i hi => by rw [h i hi]

lemma wide_obs (x y : ℕ → ℝ) (a : pos x) (b : pos y) (sq : equalOn M x y) :
    supported wide (obs x y) := by
  intro i hi h
  rw [get_eval _ _ (mem_range.mp hi)]
  apply sub_eq_zero.mpr
  by_cases eq : ∀ j ∈ D, x j = y j
  · exact sub_eq_zero.mp (congrFun (old_eq0 eq) ⟨i,mem_range.mp hi⟩)
  by_contra dif
  have mem := insideTable x y a b (fun j hj => sq _ (mem_image_of_mem r hj)) eq
  obtain ⟨n,hn,hs⟩ := mem_image.mp mem
  have fit := allWide n hn
  rw [hs] at fit
  exact h (fit (mem_filter.mpr ⟨hi,dif⟩))

theorem wide_space : ∀ z ∈ space M, supported wide z := by
  refine support_span ?_
  intro z h
  obtain ⟨x,y,a,b,sq,rfl⟩ := (show dir M z from h)
  exact wide_obs x y a b sq

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem mass_equal (x y : ℕ → ℝ) (a : pos x) (b : pos y) (sq : equalOn M x y) :
    (∑ i ∈ D, x i) = ∑ i ∈ D, y i := by
  have eq := readout weightCheck.1 weightCheck.2.1 (x-y)
  have zero : ∑ i ∈ I, (massWeights i : ℝ) * sc (x-y) (r i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    by_cases h : i ∈ wide
    · rw [weightCheck.2.2 i h,Int.cast_zero,zero_mul]
    · rw [← eval_obs x y i hi,wide_obs x y a b sq i hi h,mul_zero]
  rw [zero,eq_comm,mul_eq_zero] at eq
  have z := eq.resolve_left (by norm_num)
  simpa only [sc,notMem_empty,ite_false,Pi.sub_apply,sum_sub_distrib,sub_eq_zero] using z

lemma to_old (G : Finset (Finset ℕ)) (sub : M ⊆ G) : space G ≤ space M := by
  apply Submodule.span_mono
  intro z h
  obtain ⟨x,y,a,b,sq,rfl⟩ := (show dir G z from h)
  exact ⟨x,y,a,b,fun U hu => sq U (sub hu),rfl⟩

lemma joint_old : joint ≤ space M := by
  apply Submodule.span_le.mpr
  intro z h
  obtain ⟨k,_,hk⟩ := (show ∃ k ∈ range 42, z ∈ one k from h)
  exact to_old _ (subset_insert _ _) hk

end
end CollisionSpan
