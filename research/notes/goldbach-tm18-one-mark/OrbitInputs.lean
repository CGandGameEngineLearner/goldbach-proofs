import Relaxed
import Conjectures.Goldbach.TmEighteenPairOutputEncodingInjective
import Conjectures.Goldbach.TmOrbitIntersection

/-!
Apply Alkaid910's orbit-intersection theorem to the one-mark machine.
The input hypotheses also hold for both output conventions of Spec.
The finite example at the end has a separate terminal-time proof.
-/
namespace Mark18
open Conjectures.Goldbach

def OrbitInputs (T : Machine 18) (e : Fin 18) (H : ℕ → Config 18) : Prop :=
  (∀ p q a b : ℕ, 1 ≤ p → 2 ≤ q → 1 ≤ a → 2 ≤ b →
    pair e p q = pair e a b → p = a ∧ q = b) ∧
  Function.Injective H ∧
  (∀ n, step T (H n) = none) ∧
  (∀ q, 2 ≤ q → reaches T (pair e 1 q) (H (q+1))) ∧
  pairRules T e

theorem Spec.orbit_inputs {T : Machine 18} {c : Config 18}
    {e s : Fin 18} {b : Bool} {m : ℕ} (h : Spec T c e s b m) :
    OrbitInputs T e (terminal b s) := by
  refine ⟨fun p q u v _ _ _ _ =>
    (TmEighteenPairOutputEncodingInjective 0 e s p q u v 0 0).1.mp, ?_,
    h.stop_all, h.finish, h.pairs⟩
  intro i j eq
  cases b
  · exact (TmEighteenPairOutputEncodingInjective 0 e s 0 0 0 0 i j).2.1.mp eq
  · change tagged s i = tagged s j at eq
    have atCell (k : ℤ) := congrArg (fun d : Config 18 => d.2 k) eq
    have a := atCell i
    have d := atCell j
    simp only [tagged,decide_eq_decide] at a d
    omega

theorem marked_orbit_inputs : OrbitInputs table entry (tagged stop) :=
  marked_spec.orbit_inputs

def Meet (T : Machine 18) (x y : Config 18) (u v : ℕ) :=
  ∃ z, run T x u = some z ∧ run T y v = some z

theorem OrbitInputs.classify {T : Machine 18} {e : Fin 18} {H : ℕ → Config 18}
    (h : OrbitInputs T e H) (p q a b : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hb : 2 ≤ b) :
    let x := pair e p q
    let y := pair e a b
    let M := max (p+q) (a+b)
    let meets := ∃ u v, Meet T x y u v
    (meets ↔ (p+q) % 2 = (a+b) % 2 ∧
      ∀ n ≤ M, Intersection.block p q n ↔ Intersection.block a b n) ∧
    (meets → ∃ (target : Config 18) (u v m n : ℕ),
      (Intersection.block p q M → target = H M) ∧
      (¬ Intersection.block p q M → target = pair e M 2) ∧
      run T x m = some target ∧ run T y n = some target ∧
      Meet T x y u v ∧ (∀ j k, Meet T x y j k ↔
        ∃ d : ℕ, j = u+d ∧ k = v+d ∧ (run T x j).isSome = true) ∧
      ∀ j k : ℕ, Meet T x y j k → j+n = k+m) := by
  obtain ⟨pinj,hinj,halt,one,next⟩ := h
  have res := TmOrbitIntersection (Config 18) (step T) (pair e) H pinj hinj halt one next
    p q a b hp hq ha hb
  refine ⟨res.1,fun meet => ?_⟩
  obtain ⟨u,v,m,n,left,right,rest⟩ := res.2 meet
  refine ⟨_,u,v,m,n,?_,?_,left,right,rest⟩
  · exact fun e => ite_eq_left e
  · exact fun e => ite_eq_right e

theorem marked_intersection (p q a b : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hb : 2 ≤ b) :
    (∃ u v, Meet table (pair entry p q) (pair entry a b) u v) ↔
    (p+q) % 2 = (a+b) % 2 ∧
      ∀ n ≤ max (p+q) (a+b), Intersection.block p q n ↔ Intersection.block a b n :=
  (marked_orbit_inputs.classify p q a b hp hq ha hb).1

-- Two observations of a merger at incompatible relative times rule out a
-- candidate table, without a halt assumption or any bound on future time.
theorem OrbitInputs.time_difference {T : Machine 18} {e : Fin 18} {H : ℕ → Config 18}
    (h : OrbitInputs T e H) (p q a b : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hb : 2 ≤ b) {i j k l : ℕ}
    (first : Meet T (pair e p q) (pair e a b) i j)
    (second : Meet T (pair e p q) (pair e a b) k l) :
    i+l = j+k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,fixed⟩ := (h.classify p q a b hp hq ha hb).2 ⟨i,j,first⟩
  have h1 := fixed i j first
  have h2 := fixed k l second
  omega

-- A concrete meeting before two specified terminal observations determines
-- their final configurations and the difference of the two running times.
theorem meet_before_stop {M : Machine 18} {x y z u v : Config 18} {j k m n : ℕ}
    (hx : run M x j = some z) (hy : run M y k = some z)
    (fx : run M x m = some u) (tx : step M u = none)
    (fy : run M y n = some v) (ty : step M v = none) :
    u = v ∧ j+n = k+m := by
  have tail {w d : Config 18} {a t : ℕ}
      (hw : run M w a = some z) (hd : run M w t = some d) (ht : step M d = none) :
      a ≤ t ∧ run M z (t-a) = some d := by
    have add (p q : ℕ) : run M w (p+q) = (run M w p).bind (fun r => run M r q) :=
      (TmEighteenRunAddAndReachesTrans M).1 w p q
    have le : a ≤ t := by
      by_contra bad
      have adv := add t (a-t)
      rw [show t+(a-t)=a by omega, hw, hd, Option.bind_some] at adv
      have nil : run M d (a-t) = none :=
        (TmEighteenHaltingAbsorptionAndUniqueness M).1 d (a-t) ht (by omega)
      rw [nil] at adv
      contradiction
    have adv := add a (t-a)
    rw [show a+(t-a)=t by omega, hw, hd, Option.bind_some] at adv
    exact ⟨le,adv.symm⟩
  obtain ⟨jx,xx⟩ := tail hx fx tx
  obtain ⟨ky,yy⟩ := tail hy fy ty
  obtain ⟨eq,uv⟩ :=
    (TmEighteenHaltingAbsorptionAndUniqueness M).2 z u v (m-j) (n-k) xx tx yy ty
  exact ⟨uv,by omega⟩

-- The two splits of 5 have different forced outputs on the R machine.
-- No hypothesis on sums above 11 is needed.
theorem sum_five_disjoint (j k : ℕ) (z : Config 18)
    (x : run table (pair entry 1 4) j = some z) :
    run table (pair entry 2 3) k ≠ some z := by
  intro y
  have chain1 := (pair_rules 2 3 (by decide) (by decide)).1 ⟨by decide,by decide⟩
  have chain2 := (pair_rules 5 2 (by decide) (by decide)).1 ⟨by decide,by decide⟩
  have chain3 := (pair_rules 7 2 (by decide) (by decide)).1 ⟨by decide,by decide⟩
  have chain4 := sweep 9 2 8 (by decide) (by decide) (by decide) (by
    intro i hi
    interval_cases i <;> decide)
  obtain ⟨t,_,ht⟩ := chain chain1 (chain chain2 (chain chain3
    (chain chain4 (exact_difference 10).1)))
  have eq := (meet_before_stop x y (two_steps 4) (tagged_halt 5) ht (tagged_halt 11)).1
  exact (by decide : (5:ℕ) ≠ 11) (marked_orbit_inputs.2.1 eq)

end Mark18
