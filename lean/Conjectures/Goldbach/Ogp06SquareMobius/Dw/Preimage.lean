import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Weights
import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Target

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Preimage.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Apply the bounded inverses to the Dwork chart, one face at a time. -/
noncomputable section
namespace OGP.Dw.Family
open R40.PAdic R44 R47 R51 Finset
variable {f : Family} {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (m : f.G → ℕ)
  (h : Room (spec m) p)

def Formula (v : f.V) := ∀ (x : Tile (spec m) → ℂ_[p]) (b : f.faces)
    (w : f.Addr), b v = false →
    direct (powers m) v D.pi (read x (setAt v true b)) (encode b w) =
      weight D b w * delta D m v (table m D x (setAt v true b)) w

variable (C : f.chart m p) {v : f.V} {S : Set f.V}

theorem diff_table_off (x : Board (spec m) p) {b : f.faces} (e : b v = true) :
    arrays D m C (R47.diff C D v x) b = 0 := by
  funext w
  rw [arrays,table,diff_get]
  rw [show (stamp m b w).face v = true from e,ite_eq_left rfl,mul_zero]
  rfl

theorem diff_table_on (x : Board (spec m) p) {b : f.faces} (e : b v = false)
    (a : Formula D m v) :
    arrays D m C (R47.diff C D v x) b =
      delta D m v (arrays D m C x (setAt v true b)) := by
  funext w
  rw [arrays,table,diff_get]
  rw [show (stamp m b w).face v = false from e,ite_eq_right (by decide)]
  have k := a ((C.space D).get x) b w e
  exact (congrArg ((weight D b w)⁻¹ * ·) k).trans
    (inv_mul_cancel_left₀ (weight_ne D b w) _)

theorem fixed_iff (B : f.faces → Prop) (b : ∀ e, B e → allOn S e)
    (a : ∀ v ∈ S, Formula D m v) (x : Board (spec m) p) :
    x ∈ fixed D C S B ↔
      (∀ e, ¬ B e → arrays D m C x e = 0) ∧ (∀ e, arrays D m C x e ∈ old D m S) := by
  rw [fixed,R50.stay_iff,arrays_marked]
  refine and_congr_right fun g => ⟨fun t e => ?_,fun t v k => ?_⟩
  · rw [old_iff]
    intro v h
    cases u : e v
    · have j : ¬ B e := fun d => Bool.false_ne_true (u.symm.trans (b e d v h))
      rw [g e j,map_zero]
    have q := diff_table_on D m C x (set_self v false e) (a v h)
    rw [t v h,arrays_zero,set_twice,set_no u] at q
    exact q.symm
  apply arrays_ext D m C
  intro e
  rw [arrays_zero]
  cases d : e v
  · rw [diff_table_on D m C x d (a v k)]
    exact (old_iff D m S _).mp (t _) v k
  exact diff_table_off _ _ _ _ d

theorem tame_zero (r : ℕ) : tame D r (0 : f.Store p) := by
  refine ⟨0,fun w => ?_⟩
  rw [Pi.zero_apply,norm_zero]
  exact pow_nonneg (base_pos _).le _

theorem lifts_pre (e : v ∉ S) (a : ∀ j ∈ S, Formula D m j) (c : Formula D m v)
    (b : output f + slope f ≤ h.a) (l : Lifts D m S v (input f) (output f)) :
    Pre D h S v := by
  intro y g
  let Y := arrays D m (curveChart h.fine) y
  obtain ⟨g₁,g₂⟩ := (fixed_iff D m (curveChart h.fine) (lowOn S v) (fun _ z => z.1) a y).mp g
  have solv (d : f.faces) :
      ∃ z ∈ old D m S, tame D (output f) z ∧ delta D m v z = Y d ∧ (¬lowOn S v d → z = 0) := by
    by_cases t : lowOn S v d
    · obtain ⟨z,s,u,w⟩ := l _ (g₂ d) (fine_tame D m h y d)
      exact ⟨z,s,u,w,fun j => False.elim (j t)⟩
    exact ⟨0,(old D m S).zero_mem,tame_zero D _,(map_zero _).trans (g₁ d t).symm,fun _ => rfl⟩
  choose Z z₁ z₂ z₃ z₄ using solv
  let X (d : f.faces) := if d v then Z (setAt v false d) else 0
  have t (d) : tame D (output f) (X d) := by
    unfold X
    split
    · exact z₂ _
    exact tame_zero D _
  obtain ⟨x,r⟩ := tame_wide D m h b t
  refine ⟨x,?_,?_⟩
  · apply (fixed_iff D m (loose h) (highOn S v) (fun _ z => z.1) a x).mpr
    constructor
    · intro d k
      rw [r]; unfold X
      split
      next u =>
        apply z₄
        intro z
        have j := ((low_add v S e _).mp z).2
        rw [set_twice,set_no u] at j
        exact k j
      rfl
    intro d
    rw [r]; unfold X
    split
    · exact z₁ _
    exact (old D m S).zero_mem
  apply arrays_ext D m (loose h)
  intro d
  have r' : arrays D m (loose h) (relax D h y) d = Y d :=
    congrArg (fun z => table m D z d) (relaxed D h y)
  rw [r']
  cases u : d v
  · rw [diff_table_on D m (loose h) x u c,r]; unfold X; rw [set_self,ite_eq_left rfl,set_twice,set_no u,z₃]
  rw [diff_table_off D m (loose h) x u]
  exact (g₁ d (fun q => Bool.false_ne_true (q.2.symm.trans u))).symm

theorem clear (q : threshold f ≤ p) (init : m f.root = 1)
    (u : ‖(f.R.leadingCoeff : ℂ_[p])‖ = 1) (w : ∀ g, ‖(m g : ℂ_[p])‖ = 1)
    (a : ∀ v : f.V, v ≠ none → Formula D m v) :
    Cleared D (room m q) (other f) := by
  have l : 2 < p := lt_of_lt_of_le (by decide) (large m (room m q))
  have b : output f + slope f ≤ (room m q).a := by
    change _ ≤ 192 + output f + slope f
    omega
  have step : ∀ (s : Set f.V) v, v ∉ s →
      Lifts D m s v (input f) (output f) →
      (none ∉ insert v s → Cleared D (room m q) s) →
      (none ∉ insert v s → Cleared D (room m q) (insert v s)) := by
    intro s v e t c z
    have h : ∀ i ∈ insert v s, Formula D m i :=
      fun i g => a i (fun m => z (m ▸ g))
    exact Cleared.more _ _ (c z) e (lifts_pre _ _ _ e
      (fun i k => h i (Set.mem_insert_of_mem _ k)) (h v (Set.mem_insert _ _)) b t)
  have d := elimination D m (input f) l init u w
    (fun s => none ∉ s → Cleared D (room m q) s) (fun _ => cleared_empty _ _)
    (fun s v e t c => step s v e t (fun z => c (fun y => z (Set.mem_insert_of_mem _ y))))
  exact d (fun k => k rfl)
end OGP.Dw.Family
