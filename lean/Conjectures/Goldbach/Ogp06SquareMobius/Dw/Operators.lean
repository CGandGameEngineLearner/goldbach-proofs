import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Family

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Operators.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Relative operators after scaling by the Gaussian coefficients. -/
noncomputable section
namespace OGP.Dw.Family
open R40.PAdic Rows Polynomial Module Finset
variable {f : Family} {p : ℕ} [Fact p.Prime] (D : Scale p) (m : f.G → ℕ)

def factor (g : f.G) := C (m g : ℤ) * (if f.active g then f.R else (1:ℤ[X]))

def gaussOp (p : ℕ) [Fact p.Prime] (g : f.G) : End ℂ_[p] (f.Store p) :=
  1 - plug (f.baseS p) (factor m g) * step p (ga g)

def onPair (i : f.I) (t : Bool) :=
  blockOp D (f.baseS p) (f.pair i).P (f.pair i).odd t

def pairOp (i : f.I) (t : Bool) : End ℂ_[p] (f.Store p) where
  toFun x := assemble i (onPair D i t (slice i x))
  map_add' x y := by
    have a : slice i (x+y) = slice i x + slice i y := rfl
    rw [a,map_add]
    rfl
  map_smul' c x := by
    have a : slice i (c • x) = c • slice i x := rfl
    rw [a,map_smul]
    rfl

def delta : f.V → End ℂ_[p] (f.Store p)
  | none => 0
  | some (.inl g) => gaussOp m p g
  | some (.inr (i,t)) => pairOp D i t

theorem gauss_eq (g : f.G) (x : f.Store p) :
    delta D m (ga g) x = x - plug (f.baseS p) (factor m g) (step p (ga g) x) := rfl

theorem pair_eq (i : f.I) (t : Bool) (x : f.Store p) :
    delta D m (ax i t) x = assemble i (onPair D i t (slice i x)) := rfl

theorem gauss_comm (g : f.G) (F : End ℂ_[p] (f.Store p))
    (e : ∀ x, F (f.baseS p x) = f.baseS p (F x))
    (d : ∀ x, F (step p (ga g) x) = step p (ga g) (F x)) (x : f.Store p) :
    F (delta D m (ga g) x) = delta D m (ga g) (F x) := by
  rw [gauss_eq,map_sub,plug_pass F e,d,gauss_eq]

theorem pair_comm (i : f.I) (t : Bool) (φ : f.Addr → f.Addr)
    (e : ∀ x, pull p φ (f.baseS p x) = f.baseS p (pull p φ x))
    (a : ∀ w z, φ w (ax i z) = w (ax i z))
    (b : ∀ j k w, φ (put i j k w) = put i j k (φ w)) (x : f.Store p) :
    pull p φ (delta D m (ax i t) x) = delta D m (ax i t) (pull p φ x) := by
  have h : applyAll (pull p φ) (slice i x) = slice i (pull p φ x) := by
    funext j k w
    exact congrArg x (b j k w).symm
  funext w
  rw [pair_eq,pair_eq,pull_at,assemble,assemble,a,a]
  have r := block_pass D (pull p φ) e (f.pair i).P (f.pair i).odd t (slice i x)
    (w (ax i true)) (w (ax i false))
  rw [h] at r
  exact congrFun r w

def outer (v : f.V) := ∀ (i : f.I) (t : Bool), ax i t ≠ v
theorem outer_none : outer (f:=f) none := by simp [outer,ax]
theorem outer_ga (g : f.G) : outer (ga g) := by simp [outer,ga,ax]

theorem outer_comm {v : f.V} (a : outer v) (u : f.V) (x : f.Store p) :
    step p v (delta D m u x) = delta D m u (step p v x) := by
  rcases u with _|g|⟨i,t⟩
  · rw [delta,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  · exact gauss_comm D m g (step p v) (step_step _ _) (step_step _ _) x
  exact pair_comm D m i t (bump v) (step_step _ _)
    (fun w z => bump_else (a i z) w)
    (bump_put (fun z => Ne.symm (a i z))) x

theorem put_comm (i : f.I) {u : f.V} (e : ∀ t, u ≠ ax i t) (j k : ℕ) (x : f.Store p) :
    pull p (put i j k) (delta D m u x) = delta D m u (pull p (put i j k) x) := by
  have d : ∀ x : f.Store p, pull p (put i j k) (f.baseS p x) = f.baseS p (pull p (put i j k) x) :=
    pull_step (fun t => Ne.symm (outer_none i t)) j k
  rcases u with _|g|⟨a,t⟩
  · rw [delta,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  · exact gauss_comm D m g _ d (pull_step (fun b => Ne.symm (outer_ga g i b)) _ _) x
  have b : a ≠ i := by rintro rfl; exact e t rfl
  exact pair_comm D m a t _ d (fun w z => put_else (fun l => by simp [ax,b]) _ _ w)
    (fun m n => put_swap (Ne.symm b) j k m n) x

theorem slice_diff (i : f.I) (t : Bool) (x : f.Store p) :
    slice i (delta D m (ax i t) x) = onPair D i t (slice i x) := by
  funext j k w
  change delta D m (ax i t) x (put i j k w) = _
  rw [pair_eq,assemble,put_j,put_k]
  let F := pull p (put i j k)
  have comm : ∀ y, F (f.baseS p y) = f.baseS p (F y) :=
    pull_step (fun z => Ne.symm (outer_none i z)) j k
  have h : applyAll F (slice i x) = slice i x := by
    funext a b v
    exact congrArg x (put_put i a b j k v)
  have r := block_pass D F comm (f.pair i).P (f.pair i).odd t (slice i x) j k
  rw [h] at r
  exact congrFun r w

def old (S : Set f.V) : Submodule ℂ_[p] (f.Store p) := ⨅ v ∈ S, LinearMap.ker (delta D m v)

theorem old_iff (S : Set f.V) (x : f.Store p) :
    x ∈ old D m S ↔ ∀ v ∈ S, delta D m v x = 0 := by
  simp only [old,Submodule.mem_iInf,LinearMap.mem_ker]

theorem old_step (S : Set f.V) {v : f.V} (a : outer v) (x : f.Store p) (h : x ∈ old D m S) :
    step p v x ∈ old D m S := by
  rw [old_iff] at h ⊢
  intro u e
  rw [← outer_comm D m a,h u e,map_zero]

def prior (S : Set f.V) (i : f.I) : Submodule ℂ_[p] (f.Store p) :=
  old D m S ⊓ ⨅ j, ⨅ k, LinearMap.ker (pull p (put i j k) - 1)

theorem prior_iff (S : Set f.V) (i : f.I) (x : f.Store p) :
    x ∈ prior D m S i ↔ x ∈ old D m S ∧ ∀ j k, pull p (put i j k) x = x := by
  simp only [prior,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,
    one_apply_eq_self,sub_eq_zero]

theorem prior_step (S : Set f.V) (i : f.I) {v : f.V} (a : outer v) (x : f.Store p)
    (h : x ∈ prior D m S i) : step p v x ∈ prior D m S i := by
  rw [prior_iff] at h ⊢
  refine ⟨old_step D m S a _ h.1,fun j k => ?_⟩
  rw [pull_step (fun z => Ne.symm (a i z)),h.2]

theorem slice_prior (S : Set f.V) (i : f.I) (b : ∀ t, ax i t ∉ S)
    {x : f.Store p} (h : x ∈ old D m S) (j k : ℕ) : slice i x j k ∈ prior D m S i := by
  rw [prior_iff]
  constructor
  · rw [old_iff] at h ⊢
    intro v e
    have a : ∀ t, v ≠ ax i t := fun t hv => b t (hv ▸ e)
    rw [slice,← put_comm D m i a,h _ e,map_zero]
  intro j' k'
  funext w
  exact congrArg x (put_put _ _ _ _ _ _)

end OGP.Dw.Family
