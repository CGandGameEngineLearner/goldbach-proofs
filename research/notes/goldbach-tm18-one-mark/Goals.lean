import Assembly
import Relaxed

/-!
The desk statement, two standalone drafts and a restricted test case.
See verify.py for byte-for-byte checks against the parent SHA and proposal JSON.
The theorems below prove implications, not the existence claims.
-/
namespace Mark18.Proposals
open Shifted

def Parent : Prop := (by
  classical
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    let step := fun {k : ℕ} (M : Machine k) (c : Config k) =>
      let row := M c.1
      ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
        let displacement : ℤ := if right then 1 else -1
        (q, fun i =>
          let j := i + displacement
          if j = 0 then bit else c.2 j)
    let run := fun {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) =>
      Nat.rec (motive := fun _ => Option (Config k)) (some c)
        (fun _ previous => previous.bind (step M)) t
    let blank := fun {k : ℕ} (start : Fin k) => (start, fun _ : ℤ => false)
    let pair := fun {k : ℕ} (entry : Fin k) (p q : ℕ) =>
      (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
        ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
    let output := fun {k : ℕ} (stop : Fin k) (n : ℕ) =>
      (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
    let reaches := fun {k : ℕ} (M : Machine k) (c d : Config k) =>
      ∃ t : ℕ, 0 < t ∧ run M c t = some d
    let pairRules := fun {k : ℕ} (M : Machine k) (entry : Fin k) =>
      ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
        (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
        (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))
    ∃ (M : Machine 18) (entry stop : Fin 18),
      entry ≠ stop ∧
      reaches M (blank (0 : Fin 18)) (pair entry 2 2) ∧
      pairRules M entry ∧
      (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) ∧
      ∀ n : ℕ, step M (output stop n) = none)

def PrefixBlank : Prop := (by
  classical
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    let step := fun {k : ℕ} (M : Machine k) (c : Config k) =>
      let row := M c.1
      ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
        let displacement : ℤ := if right then 1 else -1
        (q, fun i =>
          let j := i + displacement
          if j = 0 then bit else c.2 j)
    let run := fun {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) =>
      Nat.rec (motive := fun _ => Option (Config k)) (some c)
        (fun _ previous => previous.bind (step M)) t
    let blank := fun {k : ℕ} (start : Fin k) => (start, fun _ : ℤ => false)
    let pair := fun {k : ℕ} (entry : Fin k) (p q : ℕ) =>
      (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
        ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
    let terminal := fun (b : Bool) (s : Fin 18) (n : ℕ) =>
      (s, fun i : ℤ => decide ((b = true ∧ i = -2) ∨ i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
    let reaches := fun {k : ℕ} (M : Machine k) (c d : Config k) =>
      ∃ t : ℕ, 0 < t ∧ run M c t = some d
    let pairRules := fun {k : ℕ} (M : Machine k) (entry : Fin k) =>
      ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
        (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
        (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))
    ∃ (M : Machine 18) (e s : Fin 18) (b : Bool) (m : ℕ),
      e ≠ s ∧ 2 ≤ m ∧
      (∀ i : ℕ, 2 ≤ i → i < m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2*i) ∧
      reaches M (blank 0) (pair e (2*m-2) 2) ∧
      pairRules M e ∧
      (∀ q : ℕ, 2 ≤ q → reaches M (pair e 1 q) (terminal b s (q+1))) ∧
      (M s).1 = none)

def SevenBlank : Prop := (by
  classical
  exact
    let Q := Fin 18
    let Z := Q × ℤ × (ℤ → Bool)
    let a := fun (b r : Bool) (s : Q) => some (b,r,s)
    let p := fun (k x z : ℕ) => if k = 0 then x+x else if k = 1 then z else x
    let q := fun (k x z : ℕ) => if k = 1 then x+x else z
    let head := fun (k x z : ℕ) => if k = 0 then x+2 else if k = 1 then z+x+4 else x+z+4
    let rep := fun (k x z : ℕ) =>
      (k = 0 ∧ 2 ≤ x ∧ x ≤ 4 ∧ z = 2) ∨
      (k = 1 ∧ 2 ≤ x ∧ x ≤ 3 ∧ z = 2) ∨
      (k = 2 ∧ x = 2 ∧ 2 ≤ z ∧ z ≤ 3)
    let grows := fun (k x z : ℕ) (t i : ℤ) =>
      let r : ℤ := p k x z
      i = (if k = 1 then r+3 else 2) ∨
      (((k = 0 ∧ x = 4) ∨ (k = 1 ∧ x = 3)) ∧
        i = (if k = 1 then r+x+5 else (x:ℤ)+3)) ∨
      ((k ≠ 2 ∨ z = 3) ∧ i = (if k = 1 then t+1 else r+3))
    let src := fun (w : Bool) (k : ℕ) (r s i : ℤ) =>
      if k = 0 then decide ((1 ≤ i ∧ i ≤ r) ∨ (r+2 ≤ i ∧ i ≤ r+s+2))
      else if i = r+1 ∨ (k = 2 ∧ i = r+s+3) then w
      else decide ((1 ≤ i ∧ i ≤ r) ∨ (r+3 ≤ i ∧ i ≤ r+s+2))
    let dst := fun (k : ℕ) (r s t i : ℤ) =>
      let m := if k = 2 then r+s else r-1
      let n := if k = 2 then 2 else s+1
      decide ((t ≤ i ∧ i ≤ t+m) ∨ (t+m+2 ≤ i ∧ i ≤ t+m+n+2))
    ∃ (w : Bool) (T : Q → Bool → Option (Bool × Bool × Q)) (s : Q),
      let tick := fun z : Z =>
        (T z.1 (z.2.2 z.2.1)).map fun (b,r,u) =>
          (u, z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
      let run := fun n : ℕ => Nat.rec (motive := fun _ => Option Z)
        (some (s,0,fun _ => false)) (fun _ z => z.bind tick) n
      T 0 false = a true true 0 ∧ T 0 true = a true true 10 ∧
      T 1 false = a false false 12 ∧ T 1 true = a false true 1 ∧
      T 2 false = a false true 13 ∧
      T 3 false = a w true 14 ∧ T 3 true = a false true 1 ∧
      T 4 false = none ∧ T 4 true = a true true 3 ∧
      T 5 false = a false true 5 ∧ T 5 true = a true false 12 ∧
      T 6 false = a false false 6 ∧ T 6 true = a true false 7 ∧
      T 7 false = a false false 7 ∧ T 7 true = a false false 8 ∧
      T 8 false = a false true 0 ∧ T 8 true = a true true 11 ∧
      T 9 true = a true true 4 ∧
      T 10 false = a true true 2 ∧ T 10 true = a true true 3 ∧
      T 11 false = a false true 11 ∧ T 11 true = a true true 5 ∧
      T 12 false = a true false 6 ∧ T 12 true = a true true 1 ∧
      T 13 false = a false true 13 ∧ T 13 true = a false true 1 ∧
      T 14 true = a false true 9 ∧
      (∀ k x z, rep k x z →
        let r : ℤ := p k x z
        let l : ℤ := q k x z
        ∃ (t : ℤ) (n : ℕ) (f : ℕ → Z), 0 ≤ t ∧ t ≤ 1 ∧
          f 0 = ((if k = 2 then 14 else 2 : Q), (head k x z : ℤ), src w k r l) ∧
          f n = ((14 : Q),t,dst k r l t) ∧
          (∀ j, j < n → tick (f j) = some (f (j+1))) ∧
          ∀ j, j < n → grows k x z t (f j).2.1 →
            0 < j ∧ (f (j-1)).2.1 + (f (j+1)).2.1 = 2*(f j).2.1 ∧
            (f (j+1)).1 = (f j).1) ∧
      ∃ (n : ℕ) (u : ℤ), 0 < n ∧ run n = some ((14 : Q),u,fun i : ℤ =>
        decide ((u ≤ i ∧ i ≤ u+2) ∨ (u+4 ≤ i ∧ i ≤ u+6))))

def ControllerBlank : Prop := (by
  classical
  exact
    let Q := Fin 18
    let Z := Q × ℤ × (ℤ → Bool)
    let a := fun (b r : Bool) (s : Q) => some (b,r,s)
    let p := fun (k x y z : ℕ) => if k = 0 then x+y else if k = 1 then z else x
    let q := fun (k x y z : ℕ) => if k = 1 then x+y else z
    let head := fun (k x z : ℕ) => if k = 0 then x+2 else if k = 1 then z+x+4 else x+z+4
    let src := fun (w : Bool) (k : ℕ) (r s i : ℤ) =>
      if k = 0 then decide ((1 ≤ i ∧ i ≤ r) ∨ (r+2 ≤ i ∧ i ≤ r+s+2))
      else if i = r+1 ∨ (k = 2 ∧ i = r+s+3) then w
      else decide ((1 ≤ i ∧ i ≤ r) ∨ (r+3 ≤ i ∧ i ≤ r+s+2))
    let dst := fun (k : ℕ) (r s t i : ℤ) =>
      let m := if k = 2 then r+s else r-1
      let n := if k = 2 then 2 else s+1
      decide ((t ≤ i ∧ i ≤ t+m) ∨ (t+m+2 ≤ i ∧ i ≤ t+m+n+2))
    ∃ (w : Bool) (T : Q → Bool → Option (Bool × Bool × Q)) (s : Q),
      let tick := fun z : Z =>
        (T z.1 (z.2.2 z.2.1)).map fun (b,r,u) =>
          (u, z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
      let run := fun n : ℕ => Nat.rec (motive := fun _ => Option Z)
        (some (s,0,fun _ => false)) (fun _ z => z.bind tick) n
      T 0 false = a true true 0 ∧ T 0 true = a true true 10 ∧
      T 1 false = a false false 12 ∧ T 1 true = a false true 1 ∧
      T 2 false = a false true 13 ∧
      T 3 false = a w true 14 ∧ T 3 true = a false true 1 ∧
      T 4 false = none ∧ T 4 true = a true true 3 ∧
      T 5 false = a false true 5 ∧ T 5 true = a true false 12 ∧
      T 6 false = a false false 6 ∧ T 6 true = a true false 7 ∧
      T 7 false = a false false 7 ∧ T 7 true = a false false 8 ∧
      T 8 false = a false true 0 ∧ T 8 true = a true true 11 ∧
      T 9 true = a true true 4 ∧
      T 10 false = a true true 2 ∧ T 10 true = a true true 3 ∧
      T 11 false = a false true 11 ∧ T 11 true = a true true 5 ∧
      T 12 false = a true false 6 ∧ T 12 true = a true true 1 ∧
      T 13 false = a false true 13 ∧ T 13 true = a false true 1 ∧
      T 14 true = a false true 9 ∧
      (∀ k x y z : ℕ, k ≤ 2 → 2 ≤ x → 2 ≤ y → 2 ≤ z →
        (k < 2 → y ≤ x) → (k = 2 → y = 2) →
        let r : ℤ := p k x y z
        let l : ℤ := q k x y z
        let initial := ((if k = 2 then 14 else 2 : Q), (head k x z : ℤ), src w k r l)
        ∃ (t : ℤ) (n : ℕ), Nat.rec (motive := fun _ => Option Z)
          (some initial) (fun _ c => c.bind tick) n = some (14,t,dst k r l t)) ∧
      ∃ (n : ℕ) (u : ℤ), 0 < n ∧ run n = some ((14 : Q),u,fun i : ℤ =>
        decide ((u ≤ i ∧ i ≤ u+2) ∨ (u+4 ≤ i ∧ i ≤ u+6))))

theorem parent_eq : Parent = Target := rfl

theorem prefix_eq : PrefixBlank ↔ BlankRelaxed := by
  have end_eq (b : Bool) (s : Fin 18) (n : ℕ) :
      (s,fun i : ℤ => decide ((b = true ∧ i = -2) ∨ i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ)))) =
        terminal b s n := by
    cases b <;> simp [terminal,tagged,output]
  constructor
  · rintro ⟨M,e,s,b,m,ne,lo,ok,boot,rules,finish,off⟩
    exact ⟨M,e,s,b,m,ne,lo,ok,boot,rules,fun q hq => by rw [← end_eq]; exact finish q hq,off⟩
  · rintro ⟨M,e,s,b,m,h⟩
    refine ⟨M,e,s,b,m,h.distinct,h.lower,h.early,h.start,h.pairs,?_,h.off⟩
    intro q hq
    have exitPath := h.finish q hq
    rw [← end_eq] at exitPath
    exact exitPath

theorem prefix_sound (h : PrefixBlank) :
    ∃ M : Machine 18, HaltsAt M (blank 0) ↔ ¬ Strong :=
  relaxed_sound (prefix_eq.mp h)

theorem parent_to_prefix (h : Parent) : PrefixBlank := prefix_eq.mpr (strict_included h)

theorem controller_to_parent : ControllerBlank → Parent := by
  rintro ⟨w,T,s,r0f,r0t,r1f,r1t,r2f,r3f,r3t,r4f,r4t,r5f,r5t,r6f,r6t,r7f,
    r7t,r8f,r8t,r9t,r10f,r10t,r11f,r11t,r12f,r12t,r13f,r13t,r14t,general,n,u,hn,boot⟩
  have rules : ShiftTrial.Rules T w :=
    ⟨r0f,r0t,r1f,r1t,r2f,r3f,r3t,r4t,r5f,r5t,r6f,r6t,r7f,
      r7t,r8f,r8t,r9t,r10f,r10t,r11f,r11t,r12f,r12t,r13f,r13t,r14t⟩
  have allPorts : General T w := by
    intro k x y z hk hx hy hz hxy hy2
    exact general k x y z hk hx hy hz hxy hy2
  refine assemble rules r4f allPorts (s := s) ⟨n,hn,?_⟩
  change run (rows T) (rel (s,0,fun _ => false)) n = _
  change ShiftTrial.run T (s,0,fun _ => false) n = some (14,u,fun i : ℤ =>
    decide ((u ≤ i ∧ i ≤ u+2) ∨ (u+4 ≤ i ∧ i ≤ u+6))) at boot
  rw [run_rel,boot,Option.map_some]
  apply congrArg some
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [rel,pair,decide_eq_decide]
  omega

theorem seven_to_controller : SevenBlank → ControllerBlank := by
  rintro ⟨w,T,s,r0f,r0t,r1f,r1t,r2f,r3f,r3t,r4f,r4t,r5f,r5t,r6f,r6t,r7f,
    r7t,r8f,r8t,r9t,r10f,r10t,r11f,r11t,r12f,r12t,r13f,r13t,r14t,seven,boot⟩
  refine ⟨w,T,s,r0f,r0t,r1f,r1t,r2f,r3f,r3t,r4f,r4t,r5f,r5t,r6f,r6t,r7f,
    r7t,r8f,r8t,r9t,r10f,r10t,r11f,r11t,r12f,r12t,r13f,r13t,r14t,?_,boot⟩
  have h : Seven T w := seven
  exact expand h

theorem seven_to_parent (h : SevenBlank) : Parent := controller_to_parent (seven_to_controller h)

end Mark18.Proposals
