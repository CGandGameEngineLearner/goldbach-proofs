import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Gaussian

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Eliminate.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Eliminate every direction except the base parameter. -/
noncomputable section
namespace OGP.Dw.Family
open R40.PAdic R44 Rows Polynomial Module Finset
variable {f : Family} {p : ℕ} [Fact p.Prime] (D : Scale p) (m : f.G → ℕ)
  {S : Set f.V} {v : f.V} {r t : ℕ}

theorem Lifts.weaken (a : Lifts D m S v r r) (e : r ≤ t) : Lifts D m S v r t := by
  intro x u h
  obtain ⟨y,k,⟨n,b⟩,l⟩ := a x u h
  exact ⟨y,k,⟨n,normed_mono D b e le_rfl⟩,l⟩

theorem first_gauss (e : m f.root = 1) (u : ‖(f.R.leadingCoeff : ℂ_[p])‖ = 1) :
    Lifts D m ∅ (ga f.root) r r := by
  apply gaussian D m _ _ (Set.notMem_empty _)
  intro n x _ h
  obtain ⟨y,b,g⟩ := solve_parameter D _ u h
  rw [ga_root m e]
  exact ⟨y,(old_iff D m _ _).mpr (by simp),normed_mono D b le_rfl (Nat.le_add_right _ _),g⟩

theorem plug_C (a : ℤ) (x : f.Store p) :
    plug (f.baseS p) (C a) x = (a : ℂ_[p]) • x := by
  rw [plug,eval₂RingHom'_apply,eval₂_C,Int.coe_castRingHom,intCast_apply_eq_smul,
    Int.cast_smul_eq_zsmul]

theorem next_gauss (e : m f.root = 1) (a : ga f.root ∈ S) (g : f.G) (d : ga g ∉ S)
    (u : ‖(m g : ℂ_[p])‖ = 1) : Lifts D m S (ga g) r r := by
  have z : (m g : ℂ_[p]) ≠ 0 := norm_ne_zero_iff.mp (u ▸ one_ne_zero)
  apply gaussian D m S g d
  intro n x k h
  let Q := if f.active g then f.R else (1:ℤ[X])
  have b : ∃ y ∈ old D m S, normed D r (n+r) y ∧ plug (f.baseS p) Q y = x := by
    unfold Q
    split
    · exact ⟨_,old_step D m S (outer_ga f.root) x k,normed_step D h _,
        inverse_old D m S e a x k⟩
    rw [map_one]
    exact ⟨x,k,normed_mono D h le_rfl (Nat.le_add_right _ _),rfl⟩
  obtain ⟨y,w,b,t⟩ := b
  refine ⟨(m g : ℂ_[p])⁻¹ • y,(old D m S).smul_mem _ w,?_,?_⟩
  · intro w
    rw [Pi.smul_apply,norm_smul,norm_inv,u,inv_one,one_mul]
    exact b w
  rw [factor,map_mul,mul_apply_eq_comp,plug_C,Int.cast_natCast,map_smul,smul_inv_smul₀ z]
  exact t

def budget (f : Family) (r : ℕ) := r + ∑ i, (f.pair i).price r r
theorem price_fits (i : f.I) : (f.pair i).price r r ≤ budget f r :=
  (single_le_sum (f:=fun i => (f.pair i).price r r) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    (Nat.le_add_left _ _)

def other (f : Family) : Set f.V := {v | v ≠ none}
theorem all_other (f : Family) : insert none (other f) = Set.univ := by
  ext v
  simp [other,eq_or_ne]

theorem elimination (r : ℕ) (hp : 2 < p) (e : m f.root = 1)
    (u : ‖(f.R.leadingCoeff : ℂ_[p])‖ = 1) (w : ∀ g, ‖(m g : ℂ_[p])‖ = 1)
    (pass : Set f.V → Prop) (start : pass ∅)
    (next : ∀ S v, v ∉ S → Lifts D m S v r (budget f r) → pass S → pass (insert v S)) :
    pass (other f) := by
  classical
  have c : r ≤ budget f r := Nat.le_add_right _ _
  let G (s : Finset f.G) : Set f.V := ga '' (s : Set f.G)
  have gin (s : Finset f.G) (g : f.G) : ga g ∈ G s ↔ g ∈ s := by simp [G,ga]
  have gg (s : Finset f.G) (d : f.root ∉ s) : pass (insert (ga f.root) (G s)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show G ∅ = ∅ by simp [G]]
      exact next _ _ (Set.notMem_empty _) (Lifts.weaken D m (first_gauss D m e u) c) start
    | @insert g s h ih =>
      have b : ga g ∉ insert (ga f.root) (G s) := by
        simp only [Set.mem_insert_iff,gin]
        exact not_or.mpr ⟨fun k => d (mem_insert.mpr (Or.inl
          (show g=f.root by simpa [ga] using k).symm)),h⟩
      have q : G (insert g s) = insert (ga g) (G s) := by simp [G]
      rw [q,Set.insert_comm]
      exact next _ _ b (Lifts.weaken D m
        (next_gauss D m e (Set.mem_insert _ _) g b (w g)) c)
        (ih (fun l => d (mem_insert_of_mem l)))
  have base : pass (G univ) := by
    have h := gg (univ.erase f.root) (notMem_erase _ _)
    have q : insert (ga f.root) (G (univ.erase f.root)) = G univ := by
      rw [show insert (ga f.root) (G (univ.erase f.root)) =
          G (insert f.root (univ.erase f.root)) by simp only [G,coe_insert,Set.image_insert_eq],insert_erase (mem_univ _)]
    rwa [q] at h
  let T (s : Finset f.I) : Set f.V :=
    G univ ∪ {v | ∃ i ∈ s, ∃ t, v = ax i t}
  have turn (s : Finset f.I) : pass (T s) := by
    induction s using Finset.induction_on with
    | empty => simpa [T] using base
    | @insert i s h ih =>
      have b : ∀ t, ax i t ∉ T s := by simp [T,G,ax,ga,h]
      have p₀ : ga f.root ∈ T s := Or.inl ((gin _ _).mpr (mem_univ _))
      have g := next _ _ (b true) (pair_u D m (T s) i b hp (price_fits _)) ih
      have v : ax i false ∉ insert (ax i true) (T s) :=
        fun j => b false ((Set.mem_insert_iff.mp j).resolve_left (by simp [ax]))
      have d : T (insert i s) = insert (ax i false) (insert (ax i true) (T s)) := by
        ext u
        simp only [T,Set.mem_union,Set.mem_ofPred_eq,mem_insert,Set.mem_insert_iff,
          Bool.exists_bool,or_and_right,exists_or,exists_eq_left]
        rw [or_left_comm,or_assoc]
      rw [d]
      exact next _ _ v (pair_y D m _ i b hp e p₀ (price_fits _)) g
  have eq : other f = T univ := by
    ext x
    rcases x with _|g|⟨i,t⟩
    · simp [other,T,G,ax,ga]
    · simp [other,T,G,ax,ga]
    cases t <;> simp [other,T,G,ax,ga]
  rw [eq]
  exact turn _
end OGP.Dw.Family
