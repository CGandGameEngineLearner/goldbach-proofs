import Conjectures.Bsd.ClosureDotPort02.NSASequencesPure

/- SPDX-License-Identifier: Apache-2.0
   The continuum saturation on bounded natural-valued domains, from
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   NSA/StrongSat ec7592bce13be6529e889af197eb9b3985b97b09,
   lines 15–81. Use the actual Source.after and Source.fresh fields,
   the accepted RootCount, and direct bounded-history germ representations.
   No continuum hypothesis or additional saturation premise is used. -/

noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Filter ShelfModel GermKit Transfer

universe u v

/-- Mixed-stage evaluation of a represented ordinary predicate. -/
theorem represented₂_full {A : Type u} {B : Type v}
    (f : A → B → Prop) {j k : Stage} {x : Hy A} {y : Hy B}
    {a : Sample → A} {b : Sample → B} (ha : Rep j x a) (hb : Rep k y b) :
    Truth (Lift.map₂ f x y) ↔
      ∀ᶠ w in full, f (a (trim j w)) (b (trim k w)) := by
  unfold Truth Lift.map₂
  rw [Equiv.apply_symm_apply,rep_hy.mp ha,rep_hy.mp hb]
  change Germ.LiftPred id (Germ.map₂ f
    (↑(a ∘ trim j) : Germ full A) (↑(b ∘ trim k) : Germ full B)) ↔ _
  rw [Germ.map₂_coe]
  exact Germ.liftPred_coe

def tinyHorizon : Hy ℕ := Lift.map rootCount idx

theorem tinyHorizon_rep : Rep .first tinyHorizon (fun s => rootCount s.idx) :=
  Lift.rep_map rootCount (rep_germ .first Sample.idx)

def tinyNatBelow (x : Hy ℕ) : Prop :=
  Truth (Lift.map₂ (fun a b : ℕ => a < b) x tinyHorizon)

def satNatMem (p : Hy (Set ℕ)) (x : Hy ℕ) : Prop :=
  Truth (Lift.map₂ (fun n U => n ∈ U) x p)

/-- Finitely satisfiable represented predicates indexed by the actual
    continuum request set have a common natural value below the root horizon. -/
theorem strong_sat_nat (P : Requests → Hy (Set ℕ))
    (h : ∀ a : Finset Requests, ∃ x : Hy ℕ, tinyNatBelow x ∧
      ∀ k ∈ a, satNatMem (P k) x) :
    ∃ x : Hy ℕ, tinyNatBelow x ∧ ∀ k, satNatMem (P k) x := by
  classical
  choose J A rep using fun k => exists_rep_hy (P k)
  let cond (w : World) (k : Requests) : Set ℕ := A k (trim (J k) w)
  obtain ⟨i,hi⟩ := source.after fun k => (J k).coord
  have cond_eq (s : Plane.Sample) (x y : Outer) (e : ∀ j < i, x j = y j) :
      cond ⟨s,x⟩ = cond ⟨s,y⟩ :=
    funext fun k => congrArg _ (trim_congr (J k) _ _ _ fun j hj => e j (hj.trans_lt (hi k)))
  let Sat (n : ℕ) (C : Requests → Set ℕ) (a : Finset Requests) (v : ℕ) :=
    v < rootCount n ∧ ∀ k ∈ a, v ∈ C k
  let pick (n : ℕ) (C : Requests → Set ℕ) (a : Finset Requests) : ℕ :=
    if e : ∃ v, Sat n C a v then e.choose else 0
  let z (w : World) := pick w.idx (cond w) (w.outer i)
  have sz (w : World) : z w < rootCount w.idx := by
    unfold z pick
    split
    · rename_i e
      exact e.choose_spec.1
    · exact rootCount_pos _
  let j : Stage :=
    ⟨.first,z,i,fun _ => 1,fun w => by simpa using sz w,fun s x y e => by
      change pick s.idx _ (x i) = pick s.idx _ (y i)
      rw [cond_eq s x y (fun _ h => e _ h.le),e i le_rfl]⟩
  refine ⟨germ j Sample.z,?_,fun k => ?_⟩
  · exact (represented₂_full (fun a b : ℕ => a < b)
      (rep_germ j Sample.z) tinyHorizon_rep).mpr (Filter.Eventually.of_forall sz)
  · have win : ∀ᶠ w in full, ∃ v, Sat w.idx (cond w) (w.outer i) v := by
      refine source.fresh i
        (fun a x => ∀ᶠ s in Plane.full, ∃ v, Sat s.idx (cond ⟨s,x⟩) a v) ?_ ∅ ?_
      · intro a x y e
        simp only [fun s => cond_eq s x y e]
      intro a _
      change ∀ᶠ w in full, ∃ v, Sat w.idx (cond w) a v
      obtain ⟨x,l,u⟩ := h a
      obtain ⟨jx,b,r⟩ := exists_rep_hy x
      have conc : ∀ᶠ w in full, ∀ k' ∈ a, b (trim jx w) ∈ cond w k' := by
        refine (eventually_all_finite a.finite_toSet).mpr fun k' g => ?_
        exact (represented₂_full (fun n (p : Set ℕ) => n ∈ p) r (rep k')).mp (u k' g)
      have hlt : ∀ᶠ w in full, b (trim jx w) < rootCount w.idx :=
        (represented₂_full (fun a b : ℕ => a < b) r tinyHorizon_rep).mp l
      filter_upwards [hlt,conc] with w h g
      exact ⟨_,h,g⟩
    have sees : ∀ᶠ w in full, k ∈ w.outer i :=
      source.fresh i (fun a _ => ∀ᶠ _ in Plane.full, k ∈ a)
        (fun _ _ _ _ => .rfl) {k}
        (fun _ g => .of_forall fun _ => .of_forall fun _ => g (Finset.mem_singleton_self _))
    apply (represented₂_full (fun n (p : Set ℕ) => n ∈ p)
      (rep_germ j Sample.z) (rep k)).mpr
    filter_upwards [win,sees] with w e g
    change z w ∈ cond w k
    simp only [z,pick,dite_eq_left e]
    exact e.choose_spec.2 k g

end OAI.NumberTheory.RankCircuits.NSA
