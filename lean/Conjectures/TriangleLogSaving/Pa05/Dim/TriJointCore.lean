import Conjectures.TriangleLogSaving.Pa05.Dim.Tri
import Conjectures.TriangleLogSaving.Pa05.Dim.Response

/- SPDX-License-Identifier: Apache-2.0
   Direct two-point supports and elimination on a three-point support.
   Eliminating the entry at z leaves two nonzero coordinates whenever
   both corresponding minors are nonzero. -/
namespace CollisionSpan
open XFour Finset
namespace Tree

def endpoint1 (a : ℕ) := a % 256
def endpoint2 (a : ℕ) := (a >>> 8) % 256
def repair (a : ℕ) := (a >>> 16) % 64
def index (a : ℕ) := (a >>> 22) % 1024
def removed (a : ℕ) := (a >>> 32) % 256
def endpoints (a : ℕ) : Finset ℕ := {endpoint1 a,endpoint2 a}

def minor (n z x : ℕ) : ℤ :=
  valAt 41 n z * valAt 40 n x - valAt 40 n z * valAt 41 n x

def valid (a : ℕ) : Prop :=
  let n := index a
  let k := repair a
  let z := removed a
  let E := endpoints a
  if k < 42 then n ∈ lit k ∧ S n = E
  else n ∈ lit 40 ∧ n ∈ lit 41 ∧ S n = insert z E ∧ ∀ i ∈ E, minor n z i ≠ 0

instance (a : ℕ) : Decidable (valid a) := by unfold valid; infer_instance

lemma contained {k n : ℕ} (checks : ∀ j ∈ range 42, criterion j)
    (hk : k < 42) (hn : n ∈ lit k) : vector k n ∈ joint := by
  apply Submodule.subset_span
  exact ⟨k,mem_range.mpr hk,in_space (checks k (mem_range.mpr hk)) hn⟩

lemma direct {k n : ℕ} (checks : ∀ j ∈ range 42, criterion j)
    (hk : k < 42) (hn : n ∈ lit k) : realizes joint (S n) := by
  refine ⟨vector k n,contained checks hk hn,?_⟩
  intro i
  have h := (checks k (mem_range.mpr hk)).2.2.2.1 n hn
  by_cases hi : i.val ∈ S n
  · have nz := h.2.1.2.1 i.val hi
    simp only [vector,seed,hi,ite_true,ne_eq,Int.cast_eq_zero,nz,not_false_eq_true]
  · simp [vector,seed,hi]

lemma eliminate {n z : ℕ} {E : Finset ℕ} (checks : ∀ j ∈ range 42, criterion j)
    (a : n ∈ lit 40) (b : n ∈ lit 41) (he : S n = insert z E)
    (nz : ∀ i ∈ E, minor n z i ≠ 0) : realizes joint E := by
  let v := (valAt 41 n z : ℝ) • vector 40 n - (valAt 40 n z : ℝ) • vector 41 n
  have hv : v ∈ joint :=
    joint.sub_mem (joint.smul_mem _ (contained checks (by decide) a))
      (joint.smul_mem _ (contained checks (by decide) b))
  refine ⟨v,hv,?_⟩
  intro i
  by_cases hi : i.val ∈ E
  · have hx : i.val ∈ S n := he.symm ▸ mem_insert_of_mem hi
    have eq : v i = (minor n z i.val : ℝ) := by
      simp only [v,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,vector,seed,hx,ite_true,minor,
        Int.cast_sub,Int.cast_mul]
    rw [eq]
    simpa only [hi,iff_true] using (show (minor n z i.val : ℝ) ≠ 0 by exact_mod_cast nz i.val hi)
  · have eq : v i = 0 := by
      by_cases hx : i.val ∈ S n
      · have hiz : i.val = z := (mem_insert.mp (he ▸ hx)).resolve_right hi
        simp only [v,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,vector,seed,hx,ite_true]
        rw [hiz]
        ring
      · simp [v,vector,seed,hx]
    simp [hi,eq]

theorem trusted (checks : ∀ j ∈ range 42, criterion j) (a : ℕ) (ha : valid a) :
    realizes joint (endpoints a) := by
  unfold valid at ha
  dsimp only at ha
  split at ha
  · rename_i hk
    rw [← ha.2]
    exact direct checks hk ha.1
  · exact eliminate checks ha.1 ha.2.1 ha.2.2.1 ha.2.2.2

end Tree
end CollisionSpan
