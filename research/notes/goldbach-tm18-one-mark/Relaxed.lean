import Applications

/-!
Allow a finite *proved* prefix and one fixed extra bit on output. The
correspondence with Goldbach holds for any such table and any initial
configuration. No bound on the running time of later stages is assumed.
-/
namespace Mark18
open Conjectures.Goldbach

def terminal (extra : Bool) (s : Fin 18) (n : ℕ) :=
  if extra then tagged s n else output s n

def Prefix (m : ℕ) := ∀ i : ℕ, 2 ≤ i → i < m → HasPair (2*i)

structure Spec (M : Machine 18) (c : Config 18) (e s : Fin 18) (extra : Bool) (m : ℕ) : Prop where
  distinct : e ≠ s
  lower : 2 ≤ m
  early : Prefix m
  start : reaches M c (pair e (2*m-2) 2)
  pairs : pairRules M e
  finish : ∀ q, 2 ≤ q → reaches M (pair e 1 q) (terminal extra s (q+1))
  off : (M s).1 = none

def BlankRelaxed : Prop :=
  ∃ (M : Machine 18) (e s : Fin 18) (extra : Bool) (m : ℕ),
    Spec M (blank 0) e s extra m

theorem least_failure (bad : ¬ Strong) : ∃ n, FirstFailure n := by
  classical
  have ex : ∃ n, 4 ≤ n ∧ Even n ∧ ¬ HasPair n := by
    by_contra h
    exact bad (fun n hn even => Classical.byContradiction fun hn' => h ⟨n,hn,even,hn'⟩)
  obtain ⟨hn,even,no⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex,hn,even,no,fun i hi ei lt =>
    Classical.byContradiction fun fail => Nat.find_min ex lt ⟨hi,ei,fail⟩⟩

namespace Spec

variable {M : Machine 18} {c : Config 18} {e s : Fin 18} {extra : Bool} {m : ℕ}
    (h : Spec M c e s extra m)
include h

theorem stop_all (n : ℕ) : step M (terminal extra s n) = none := by
  have ho := (TmEighteenHaltingRowAndOriginBits M 0 e s 1 2).2.2.2.mpr h.off
  cases extra
  · exact ho n
  · change ((M s).1).map _ = none
    rw [h.off]; rfl

theorem stage (k : ℕ) (pre : Prefix (m+k)) :
    ∃ t : ℕ, k < t ∧ run M c t = some (pair e (2*(m+k)-2) 2) := by
  have lo := h.lower
  induction k with
  | zero => exact h.start
  | succ k ih =>
    obtain ⟨u,hu,ru⟩ := ih (fun i hi lt => pre i hi (by omega))
    obtain ⟨v,hv,rv⟩ := TmEighteenPairRulesEvenStageAdvance M e h.pairs (m+k)
      (by omega) (pre (m+k) (by omega) (by omega))
    have add : run M c (u+v) = (run M c u).bind (fun d => run M d v) :=
      (TmEighteenRunAddAndReachesTrans M).1 c u v
    refine ⟨u+v,by omega,?_⟩
    rw [add,ru,show 2*(m+(k+1))-2 = 2*(m+k) by omega]
    exact rv

theorem first {n : ℕ} (bad : FirstFailure n) :
    reaches M c (terminal extra s n) := by
  obtain ⟨hn,⟨i,eq⟩,no,prev⟩ := bad
  have lo := h.lower
  have le : m ≤ i := by
    by_contra bad
    apply no
    rw [show n = 2*i by omega]
    exact h.early i (by omega) (by omega)
  have pre : Prefix (m+(i-m)) :=
    fun j hj lt => prev (2*j) (by omega) ⟨j,by omega⟩ (by omega)
  obtain ⟨t,ht,rt⟩ := h.stage (i-m) pre
  rw [show 2*(m+(i-m))-2 = n-2 by omega] at rt
  have sweep : reaches M (pair e (n-2) 2) (pair e (n-2-(n-3)) (2+(n-3))) :=
    TmEighteenPairRulesCompositeSweep M e h.pairs (n-2) 2 (n-3)
      (by omega) (by omega) (by decide) (by
        rintro j hj ⟨hp,hq⟩
        exact no ⟨_,_,hp,hq,by omega⟩)
  rw [show n-2-(n-3)=1 by omega,show 2+(n-3)=n-1 by omega] at sweep
  have exitPath := h.finish (n-1) (by omega)
  rw [show n-1+1=n by omega] at exitPath
  exact chain ⟨t,by omega,rt⟩ (chain sweep exitPath)

theorem sound : HaltsAt M c ↔ ¬ Strong := by
  constructor
  · rintro ⟨t,d,rt,stop⟩ goldbach
    obtain ⟨v,hv,rv⟩ := h.stage t (fun i hi _ => goldbach (2*i) (by omega) ⟨i,by omega⟩)
    have add : run M c (t+(v-t)) = (run M c t).bind (fun a => run M a (v-t)) :=
      (TmEighteenRunAddAndReachesTrans M).1 c t (v-t)
    have dead : run M d (v-t) = none :=
      (TmEighteenHaltingAbsorptionAndUniqueness M).1 d (v-t) stop (by omega)
    rw [show t+(v-t)=v by omega,rv,rt,Option.bind_some,dead] at add
    contradiction
  · intro bad
    obtain ⟨n,hn⟩ := least_failure bad
    obtain ⟨t,_,rt⟩ := h.first hn
    exact ⟨t,_,rt,h.stop_all n⟩

theorem stopped {t : ℕ} {d : Config 18} (rt : run M c t = some d) (dead : step M d = none) :
    ∃ n, FirstFailure n ∧ d = terminal extra s n := by
  obtain ⟨n,hn⟩ := least_failure (h.sound.mp ⟨t,d,rt,dead⟩)
  obtain ⟨u,_,ru⟩ := h.first hn
  exact ⟨n,hn,((TmEighteenHaltingAbsorptionAndUniqueness M).2 c d _ t u rt dead ru
    (h.stop_all n)).2⟩

end Spec

theorem marked_spec : Spec table mark entry stop true 5 := by
  refine ⟨by decide,by decide,?_,⟨435,by decide,boot⟩,pair_rules,
    fun q _ => (exact_difference q).1,rfl⟩
  intro i hi lt
  obtain ⟨a,b,ha,hb,hs⟩ := GoldbachMark.initialCases (i-2) (by omega)
  exact ⟨a,b,(prime_iff _).mp ha,(prime_iff _).mp hb,by omega⟩

theorem strict_included : Target → BlankRelaxed := by
  rintro ⟨M,e,s,ne,boot,pairs,finish,halt⟩
  exact ⟨M,e,s,false,2,ne,by decide,fun i hi lt => False.elim (by omega),boot,pairs,
    finish,(TmEighteenHaltingRowAndOriginBits M 0 e s 1 2).2.2.2.mp halt⟩

theorem relaxed_sound (h : BlankRelaxed) :
    ∃ M : Machine 18, HaltsAt M (blank 0) ↔ ¬ Strong := by
  obtain ⟨M,e,s,b,m,spec⟩ := h
  exact ⟨M,spec.sound⟩

theorem strict_sound (h : Target) :
    ∃ (M : Machine 18) (s : Fin 18), (HaltsAt M (blank 0) ↔ ¬ Strong) ∧
      ∀ n, FirstFailure n → reaches M (blank 0) (output s n) := by
  obtain ⟨M,e,s,ne,boot,pairs,finish,halt⟩ := h
  obtain ⟨iff,least⟩ := TmEighteenGoldbachHaltingAndLeastCounterexample M e s
    ne boot pairs finish halt
  refine ⟨M,s,iff,?_⟩
  rintro n ⟨hn,ev,no,early⟩
  exact least n hn ev (fun p q hp hq eq => no ⟨p,q,hp,hq,eq⟩) early

end Mark18
