import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Operators

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Kernel.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Restricting shifts to the kernels of earlier differential operators. -/
noncomputable section
namespace OGP.Dw.Family
open R40.PAdic R44 Rows Polynomial Module Finset
variable {f : Family} {p : ℕ} [Fact p.Prime] (D : Scale p) (m : f.G → ℕ)
  (S : Set f.V) (i : f.I)

theorem assembled_old (b : ∀ t, ax i t ∉ S)
    {x : f.Store p} (a : ∀ j k, slice i x j k ∈ old D m S) : x ∈ old D m S := by
  rw [old_iff]
  intro v e
  have h : ∀ t, v ≠ ax i t := fun t hv => b t (hv ▸ e)
  apply slice_injective i
  funext j k
  rw [slice,slice,put_comm D m i h,map_zero]
  exact (old_iff D m S _).mp (a _ _) v e

theorem ga_root (e : m f.root = 1) :
    factor m f.root = f.R := by simp only [factor,e,f.initial,ite_true,Nat.cast_one,map_one,one_mul]

theorem inverse_old (e : m f.root = 1) (a : ga f.root ∈ S) (x : f.Store p)
    (v : x ∈ old D m S) :
    plug (f.baseS p) f.R (step p (ga f.root) x) = x := by
  have h := (old_iff D m S _).mp v _ a
  rw [gauss_eq,ga_root m e,sub_eq_zero] at h
  exact h.symm

def A : End ℂ_[p] (prior D m S i) := (f.baseS p).restrict (prior_step D m S i outer_none)
def J : End ℂ_[p] (prior D m S i) :=
  (step p (ga f.root)).restrict (prior_step D m S i (outer_ga f.root))

theorem of_A (x : prior D m S i) :
    (prior D m S i).subtype (A D m S i x) = f.baseS p ((prior D m S i).subtype x) := rfl

theorem J_right (e : m f.root = 1) (a : ga f.root ∈ S) :
    plug (A D m S i) f.R * J D m S i = 1 := by
  apply LinearMap.ext
  intro x
  apply (prior D m S i).subtype_injective
  rw [mul_apply_eq_comp,one_apply_eq_self,plug_pass _ (of_A D m S i)]
  exact inverse_old D m S e a x.val x.property.1

theorem J_left (e : m f.root = 1) (a : ga f.root ∈ S) :
    J D m S i * plug (A D m S i) f.R = 1 := by
  apply LinearMap.ext
  intro x
  have q : ∀ y, J D m S i (A D m S i y) = A D m S i (J D m S i y) :=
    fun y => Subtype.ext (step_step (ga f.root) none y.val)
  rw [mul_apply_eq_comp,plug_pass _ q,← mul_apply_eq_comp,J_right D m S i e a]

def normed (D : Scale p) (r n : ℕ) (x : f.Store p) :=
  ∀ w, ‖x w‖ ≤ base D ^ (n+r*mass w)

def tame (D : Scale p) (r : ℕ) (x : f.Store p) := ∃ n, normed D r n x

theorem normed_mono {r t n l : ℕ} {x : f.Store p} (b : normed D r n x)
    (d : r ≤ t) (e : n ≤ l) : normed D t l x := fun w =>
  (b w).trans (pow_le_pow_right₀ (base_large D).le
    (Nat.add_le_add e (Nat.mul_le_mul_right _ d)))

def gauge (r : ℕ) : Gauge D (prior D m S i) where
  ok n x := normed D r n x.val
  zero n w := by
    change ‖(0:ℂ_[p])‖ ≤ _
    rw [norm_zero]
    exact pow_nonneg (base_pos _).le _
  mono e h := normed_mono D h le_rfl e
  plus := by
    intro k x y h t w
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h w) (t w))
  scale := by
    intro k s x c b h w
    change ‖c * x.val w‖ ≤ _
    rw [norm_mul,show k+s+r*mass w = s+(k+r*mass w) by omega,pow_add]
    exact mul_le_mul b (h w) (norm_nonneg _) (pow_nonneg (base_pos D).le _)

theorem normed_step {r n : ℕ} {x : f.Store p} (a : normed D r n x) (v : f.V) :
    normed D r (n+r) (step p v x) := by
  intro w
  have e := a (bump v w)
  rw [mass_bump,Nat.mul_succ,show n+(r*mass w+r)=n+r+r*mass w by omega] at e
  exact e

theorem cost_A (r : ℕ) : (gauge D m S i r).HasCost (A D m S i) r :=
  fun {_ _} h => normed_step D h none
theorem cost_J (r : ℕ) : (gauge D m S i r).HasCost (J D m S i) r :=
  fun {_ _} h => normed_step D h (ga f.root)

def readPair {x : f.Store p} (e : ∀ t, ax i t ∉ S) (a : x ∈ old D m S) :
    Array2 (prior D m S i) := fun j k => ⟨slice i x j k, slice_prior D m S i e a j k⟩

def insertPair (X : Array2 (prior D m S i)) :=
  assemble i (applyAll (prior D m S i).subtype X)

theorem insert_read {x : f.Store p} (e : ∀ t, ax i t ∉ S) (a : x ∈ old D m S) :
    insertPair D m S i (readPair D m S i e a) = x := assembled i _

theorem read_insert (X : Array2 (prior D m S i)) :
    slice i (insertPair D m S i X) = applyAll (prior D m S i).subtype X := by
  funext j k w
  change (insertPair D m S i X) (put i j k w) = _
  rw [insertPair,assemble,put_j,put_k]
  exact congrFun (((prior_iff D m S i _).mp (X j k).property).2 j k) w

theorem insert_mem (e : ∀ t, ax i t ∉ S) (X : Array2 (prior D m S i)) :
    insertPair D m S i X ∈ old D m S := by
  apply assembled_old D m S i e
  intro j k
  rw [read_insert]
  exact (X j k).property.1

theorem read_size {r n : ℕ} {x : f.Store p} (e : ∀ t, ax i t ∉ S) (a : x ∈ old D m S)
    (d : normed D r n x) : (gauge D m S i r).Table r r n (readPair D m S i e a) := by
  intro j k w
  apply (d (put i j k w)).trans
  apply pow_le_pow_right₀ (base_large D).le
  have l : mass (put i j k w) ≤ mass w + j + k := by have := mass_put i j k w; omega
  have r' := Nat.mul_le_mul_left r l
  rw [Nat.mul_add,Nat.mul_add] at r'
  omega

theorem insert_size {r t n : ℕ} {X : Array2 (prior D m S i)} (a : r ≤ t)
    (b : (gauge D m S i r).Table t t n X) : normed D t n (insertPair D m S i X) := by
  intro w
  let j := w (ax i true)
  let k := w (ax i false)
  have y := b j k (put i 0 0 w)
  have z : (X j k).val (put i 0 0 w) = (X j k).val w :=
    congrFun (((prior_iff D m S i _).mp (X j k).property).2 0 0) w
  rw [z] at y
  apply y.trans
  apply pow_le_pow_right₀ (base_large D).le
  have m : mass (put i 0 0 w) + j + k = mass w := mass_put i 0 0 w
  have v := Nat.mul_le_mul_right (mass (put i 0 0 w)) a
  have e := congrArg (t * ·) m
  simp only [Nat.mul_add] at e
  omega
end OGP.Dw.Family
