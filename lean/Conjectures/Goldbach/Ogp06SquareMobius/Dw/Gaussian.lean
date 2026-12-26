import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Leading

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Gaussian.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Elimination of Gaussian factors, including the first parameter polynomial. -/
noncomputable section
namespace OGP.Dw.Family
open R40.PAdic R44 Rows Polynomial Module Finset
variable {f : Family} {p : ℕ} [Fact p.Prime] (D : Scale p) (m : f.G → ℕ)
  (S : Set f.V) (g : f.G)

theorem replace_bump {u v : f.V} (e : u ≠ v) (j : ℕ) (w : f.Addr) :
    bump v (replaceAt u j w) = replaceAt u j (bump v w) := by
  rw [bump,replaceAt,Function.update_of_ne e.symm,bump,replaceAt]
  exact Function.update_comm e _ _ _

theorem replace_put (i : f.I) (l j k : ℕ) (w : f.Addr) :
    replaceAt (ga g) l (put i j k w) = put i j k (replaceAt (ga g) l w) := by
  unfold replaceAt put
  rw [← Function.update_comm (show ga g ≠ ax i false by simp [ga,ax]),
    ← Function.update_comm (show ga g ≠ ax i true by simp [ga,ax])]

def cut (p : ℕ) [Fact p.Prime] (g : f.G) (j : ℕ) := pull p (replaceAt (ga g) j)
theorem cut_step {v : f.V} (e : ga g ≠ v) (j : ℕ) (x : f.Store p) :
    cut p g j (step p v x) = step p v (cut p g j x) := by
  funext w
  exact congrArg x (replace_bump e _ _)

theorem cut_comm {v : f.V} (e : ga g ≠ v) (j : ℕ) (x : f.Store p) :
    cut p g j (delta D m v x) = delta D m v (cut p g j x) := by
  have s := cut_step (p:=p) g (v:=none) (by simp [ga]) j
  rcases v with _|b|⟨i,t⟩
  · rw [delta,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  · exact gauss_comm D m b _ s (cut_step g e j) x
  exact pair_comm D m i t _ s (fun w z => Function.update_of_ne (outer_ga g i z) _ _)
    (replace_put g i j) x

theorem cut_old (d : ga g ∉ S) {x : f.Store p} (u : x ∈ old D m S) (l : ℕ) :
    cut p g l x ∈ old D m S := by
  rw [old_iff] at u ⊢
  intro v e
  rw [← cut_comm D m g (show ga g ≠ v from fun b => d (b.symm ▸ e)),u _ e,map_zero]

theorem cut_eq {x y : f.Store p} (a : ∀ j, cut p g j x = cut p g j y) : x = y := by
  funext w
  have e := congrFun (a (w (ga g))) w
  change x (replaceAt (ga g) (w (ga g)) w) = y (replaceAt (ga g) (w (ga g)) w) at e
  rwa [replace_id] at e

def splice (Y : ℕ → f.Store p) : f.Store p := fun w => Y (w (ga g)) (replaceAt (ga g) 0 w)

theorem cut_splice (Y : ℕ → f.Store p) (j : ℕ) :
    cut p g j (splice g Y) = cut p g 0 (Y j) := by
  funext w
  simp only [cut,pull_at,splice,replace_self,replace_twice]

theorem cut_succ (x : f.Store p) (j : ℕ) :
    cut p g j (step p (ga g) x) = cut p g (j+1) x := by
  funext w
  simp only [cut,step,pull_at,bump,replace_self]
  exact congrArg x (replace_twice _ _ _ _)

theorem splice_old (d : ga g ∉ S) {Y : ℕ → f.Store p} (u : ∀ j, Y j ∈ old D m S) :
    splice g Y ∈ old D m S := by
  rw [old_iff]
  intro v e
  apply cut_eq g
  intro j
  rw [cut_comm D m g (show ga g ≠ v from fun b => d (b.symm ▸ e)),cut_splice,map_zero]
  exact (old_iff D m S _).mp (cut_old D m S g d (u _) 0) v e

variable {r n : ℕ}
theorem cut_size {x : f.Store p} (h : normed D r n x) (j : ℕ) :
    normed D r (n+r*j) (cut p g j x) := by
  intro w
  apply (h (replaceAt (ga g) j w)).trans
  apply pow_le_pow_right₀ (base_large D).le
  have h₀ : mass (replaceAt (ga g) j w) ≤ mass w+j := by
    unfold replaceAt
    have := mass_update (ga g) j w
    omega
  have y := Nat.mul_le_mul_left r h₀
  rw [Nat.mul_add] at y
  omega

theorem splice_size {Y : ℕ → f.Store p} (u : ∀ j, normed D r (n+r*j) (Y j)) :
    normed D r n (splice g Y) := by
  intro w
  have h := u (w (ga g)) (replaceAt (ga g) 0 w)
  have e := mass_replace (ga g) (w (ga g)) w
  rw [replace_id] at e
  rw [Nat.add_assoc,← Nat.mul_add,add_comm (w (ga g)),← e] at h
  exact h

def RightInv (r : ℕ) :=
  ∀ n, ∀ x ∈ old D m S, normed D r n x → ∃ y ∈ old D m S,
    normed D r (n+r) y ∧ plug (f.baseS p) (factor m g) y = x

theorem gaussian (d : ga g ∉ S) (right : RightInv D m S g r) :
    Lifts D m S (ga g) r r := by
  intro x u h
  obtain ⟨n,h⟩ := h
  let State (j : ℕ) := {y : f.Store p // y ∈ old D m S ∧ normed D r (n+r*j) y}
  have next (j : ℕ) (y : State j) : ∃ z : State (j+1),
      plug (f.baseS p) (factor m g) z.val = y.val - cut p g j x := by
    have v := cut_size D g h j
    have b : normed D r (n+r*j) (y.val - cut p g j x) :=
      fun w => by
        rw [Pi.sub_apply,sub_eq_add_neg]
        apply (IsUltrametricDist.norm_add_le_max _ _).trans
        rw [norm_neg]
        exact max_le (y.property.2 w) (v w)
    obtain ⟨z,a,t,g⟩ := right _ _ ((old D m S).sub_mem y.property.1 (cut_old D m S g d u _)) b
    exact ⟨⟨z,a,by rw [Nat.mul_succ,← Nat.add_assoc];exact t⟩,g⟩
  have h₀ : normed (f:=f) D r (n+r*0) 0 := fun w => by
    rw [Pi.zero_apply,norm_zero]
    exact pow_nonneg (base_pos _).le _
  let Y : (j : ℕ) → State j :=
    Nat.rec ⟨0,(old D m S).zero_mem,h₀⟩ (fun j y => (next j y).choose)
  let Z (j : ℕ) := (Y j).val
  refine ⟨splice g Z,splice_old D m S g d (fun j => (Y j).property.1),
    ⟨n,splice_size D g (fun j => (Y j).property.2)⟩,?_⟩
  rw [gauss_eq]
  apply cut_eq g
  intro j
  have comm (j : ℕ) := cut_step (p:=p) g (v:=none) (by simp [ga]) j
  have a : plug (f.baseS p) (factor m g) (Z (j+1)) = Z j - cut p g j x :=
    (next j (Y j)).choose_spec
  have w : cut p g 0 (cut p g j x) = cut p g j x :=
    funext fun v => congrArg x (replace_twice _ _ _ _)
  rw [map_sub,cut_splice,plug_pass _ (comm j),cut_succ,cut_splice,← plug_pass _ (comm 0),
    a,map_sub,w,sub_sub_cancel]
end OGP.Dw.Family
