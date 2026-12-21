import Shifted
import Conjectures.Goldbach.TmEighteenTwoStepHaltDispatchGadget

/-!
An independent partial controller for the shifted architecture. There
is no claim that the shifted slots can be mixed with the R machine.
The five composite paths take 21, 24, 27, 17 and 20 steps, respectively.
-/
namespace Mark18.Shifted.Five

def exampleTable : Tm := fun s b =>
  match s.val with
  | 0 => if b then some (true,true,10) else some (true,true,0)
  | 1 => if b then some (false,true,1) else some (false,false,12)
  | 2 => if b then some (true,true,15) else some (false,true,13)
  | 3 => if b then some (false,true,1) else some (true,true,14)
  | 4 => if b then some (true,true,3) else none
  | 5 => if b then some (true,false,12) else some (false,true,5)
  | 6 => if b then some (true,false,7) else some (false,false,6)
  | 7 => if b then some (false,false,8) else some (false,false,7)
  | 8 => if b then some (true,true,11) else some (false,true,0)
  | 9 => if b then some (true,true,4) else some (true,false,16)
  | 10 => if b then some (true,true,3) else some (true,true,2)
  | 11 => if b then some (true,true,5) else some (false,true,11)
  | 12 => if b then some (true,true,1) else some (true,false,6)
  | 13 => if b then some (false,true,1) else some (false,true,13)
  | 14 => if b then some (false,true,9) else some (false,true,14)
  | 15 => if b then some (true,true,15) else some (true,true,16)
  | 16 => if b then some (false,true,15) else some (false,false,17)
  | 17 => if b then some (true,false,17) else some (false,false,14)
  | _ => none

theorem rules : ShiftTrial.Rules exampleTable true := by constructor <;> rfl

abbrev Small := Q × ℤ × List ℤ

def showTape (c : Small) : Z := (c.1,c.2.1,fun i => decide (i ∈ c.2.2))

def advance (c : Small) : Option Small :=
  let h := c.2.1
  (exampleTable c.1 (decide (h ∈ c.2.2))).map fun a =>
    let rest := c.2.2.filter (fun i => i != h)
    (a.2.2,h + (if a.2.1 then 1 else -1 : ℤ),if a.1 then h::rest else rest)

theorem advance_eq (c : Small) :
    tick exampleTable (showTape c) = (advance c).map showTape := by
  unfold advance tick ShiftTrial.step
  simp only [showTape]
  cases exampleTable c.1 (decide (c.2.1 ∈ c.2.2)) with
  | none => rfl
  | some a =>
    rcases a with ⟨b,d,q⟩
    simp only [Option.map_some,Option.some.injEq]
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    by_cases h : i = c.2.1 <;> cases b <;> simp [showTape,h]

def pathAt (c : Small) : ℕ → Small
  | 0 => c
  | j+1 => (advance (pathAt c j)).getD c

local instance (k x z : ℕ) (t i : ℤ) : Decidable (grows k x z t i) := by
  unfold grows
  infer_instance

abbrev Safe (k x : ℕ) (c : Small) (n : ℕ) :=
  ∀ j : Fin n, (advance (pathAt c j.val)).isSome = true ∧
    (grows k x 2 1 (pathAt c j.val).2.1 →
      0 < j.val ∧ (pathAt c (j.val-1)).2.1 + (pathAt c (j.val+1)).2.1 =
        2*(pathAt c j.val).2.1 ∧ (pathAt c (j.val+1)).1 = (pathAt c j.val).1)

theorem certify (k x : ℕ) (c d : Small) (n : ℕ)
    (first : showTape c = port true k x x 2)
    (last : showTape d = dest k x x 2 1)
    (ok : Safe k x c n) (finish : pathAt c n = d) :
    path exampleTable true k x 2 := by
  refine ⟨1,n,fun j => showTape (pathAt c j),by decide,le_rfl,first,?_,?_,?_⟩
  · exact (congrArg showTape finish).trans last
  · intro j hj
    have hs := (ok ⟨j,hj⟩).1
    change (advance (pathAt c j)).isSome = true at hs
    change tick exampleTable (showTape (pathAt c j)) = some (showTape ((advance (pathAt c j)).getD c))
    rw [advance_eq]
    cases e : advance (pathAt c j) with
    | none => rw [e] at hs; contradiction
    | some a => rfl
  · intro j hj
    exact (ok ⟨j,hj⟩).2

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem sample02 : path exampleTable true 0 2 2 := by
  refine certify 0 2 (2,4,[1,2,3,4,6,7,8]) (14,1,[1,2,3,4,6,7,8,9]) 21 ?_ ?_ ?_ ?_
  · refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    apply Bool.eq_iff_iff.mpr
    simp [showTape,port,src,p,q]
    omega
  · refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    apply Bool.eq_iff_iff.mpr
    simp [showTape,dest,dst,p,q]
    omega
  · decide +kernel
  · decide +kernel

theorem sample03 : path exampleTable true 0 3 2 := by
  refine certify 0 3 (2,5,[1,2,3,4,5,6,8,9,10]) (14,1,[1,2,3,4,5,6,8,9,10,11]) 24 ?_ ?_ ?_ ?_
  · refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    apply Bool.eq_iff_iff.mpr
    simp [showTape,port,src,p,q]
    omega
  · refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    apply Bool.eq_iff_iff.mpr
    simp [showTape,dest,dst,p,q]
    omega
  · decide +kernel
  · decide +kernel

theorem sample04 : path exampleTable true 0 4 2 := by
  refine certify 0 4 (2,6,[1,2,3,4,5,6,7,8,10,11,12]) (14,1,[1,2,3,4,5,6,7,8,10,11,12,13]) 27 ?_ ?_ ?_ ?_
  · refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    apply Bool.eq_iff_iff.mpr
    simp [showTape,port,src,p,q]
    omega
  · refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    apply Bool.eq_iff_iff.mpr
    simp [showTape,dest,dst,p,q]
    omega
  · decide +kernel
  · decide +kernel

theorem sample12 : path exampleTable true 1 2 2 := by
  refine certify 1 2 (2,8,[1,2,3,5,6,7,8]) (14,1,[1,2,4,5,6,7,8,9]) 17 ?_ ?_ ?_ ?_
  · refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    apply Bool.eq_iff_iff.mpr
    simp [showTape,port,src,p,q]
    omega
  · refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    apply Bool.eq_iff_iff.mpr
    simp [showTape,dest,dst,p,q]
    omega
  · decide +kernel
  · decide +kernel

theorem sample13 : path exampleTable true 1 3 2 := by
  refine certify 1 3 (2,9,[1,2,3,5,6,7,8,9,10]) (14,1,[1,2,4,5,6,7,8,9,10,11]) 20 ?_ ?_ ?_ ?_
  · refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    apply Bool.eq_iff_iff.mpr
    simp [showTape,port,src,p,q]
    omega
  · refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    apply Bool.eq_iff_iff.mpr
    simp [showTape,dest,dst,p,q]
    omega
  · decide +kernel
  · decide +kernel

theorem five (k : ℕ) (hk : k ≠ 2) : GeneralAt exampleTable true k := by
  apply expand_one
  intro x z h
  unfold rep at h
  have eq : z = 2 := by omega
  subst z
  have h0 : k = 0 ∨ k = 1 := by omega
  rcases h0 with rfl|rfl
  · have sizes : x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases sizes with rfl|rfl|rfl
    · exact sample02
    · exact sample03
    · exact sample04
  · have sizes : x = 2 ∨ x = 3 := by omega
    rcases sizes with rfl|rfl
    · exact sample12
    · exact sample13

theorem nonprime (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (h : ¬ (a.Prime ∧ b.Prime)) :
    reaches (rows exampleTable) (pair 14 a b) (pair 14 (a-1) (b+1)) :=
  (checked_pairs rules rfl False five a b ha hb h).2 h

theorem exact_exit :
    (∀ q : ℕ, 2 ≤ q → reaches (rows exampleTable) (pair 14 1 q) (output 4 (q+1))) ∧
    (∀ n : ℕ, step (rows exampleTable) (output 4 n) = none) :=
  (Conjectures.Goldbach.TmEighteenTwoStepHaltDispatchGadget (rows exampleTable)
    14 9 4 rfl rfl rfl).2

-- A concrete failure: after eight steps on C(2,2), state O scans an
-- all-zero right half-line. O0 goes right forever. Before that time
-- the only possible returns to O are at 0 and 4, both reading 0 at +3.
theorem failure : ¬ pairRules (rows exampleTable) 14 := by
  let T := rows exampleTable
  let c := pair (14 : Q) 2 2
  intro h
  obtain ⟨t,_,ht⟩ := (h 2 2 (by decide) (by decide)).1 ⟨by decide,by decide⟩
  change run T c t = some (pair 14 4 2) at ht
  have hit := congrArg (Option.map Prod.fst) ht
  have gap := congrArg (fun v => v.map (fun z : Config 18 => z.2 3)) ht
  have cut : 8 ≤ t := by
    by_contra bad
    have cases' : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Bool.false_ne_true (Option.some.inj gap)
    · exact (by decide : (9 : Q) ≠ 14) (Option.some.inj hit)
    · exact (by decide : (4 : Q) ≠ 14) (Option.some.inj hit)
    · exact (by decide : (3 : Q) ≠ 14) (Option.some.inj hit)
    · exact Bool.false_ne_true (Option.some.inj gap)
    · exact (by decide : (9 : Q) ≠ 14) (Option.some.inj hit)
    · exact (by decide : (4 : Q) ≠ 14) (Option.some.inj hit)
    · exact (by decide : (3 : Q) ≠ 14) (Option.some.inj hit)
  have drift (n : ℕ) : ∃ d : Config 18, run T c (8+n) = some d ∧ d.1 = 14 ∧
      ∀ i : ℤ, 0 ≤ i → d.2 i = false := by
    induction n with
    | zero =>
      refine ⟨_,rfl,rfl,?_⟩
      intro i hi
      change (if i+1 = 0 then true else if i+1+1 = 0 then true else
        if i+1+1+1 = 0 then true else if i+1+1+1+1 = 0 then false else
        if i+1+1+1+1+1 = 0 then true else if i+1+1+1+1+1+1 = 0 then true else
        if i+1+1+1+1+1+1+1 = 0 then true else if i+1+1+1+1+1+1+1+1 = 0 then false else
        c.2 (i+1+1+1+1+1+1+1+1)) = false
      simp only [c,pair]
      split_ifs <;> first | rfl | omega | exact decide_eq_false (by omega)
    | succ n ih =>
      obtain ⟨⟨s,f⟩,hr,h14,hg⟩ := ih
      change s = 14 at h14
      subst s
      change ∀ i : ℤ, 0 ≤ i → f i = false at hg
      change ∃ d : Config 18, (run T c (8+n)).bind (step T) = some d ∧ _
      rw [hr,Option.bind_some]
      unfold step
      simp only [hg 0 (by decide),Bool.false_eq_true,ite_false]
      refine ⟨_,rfl,rfl,?_⟩
      intro i hi
      change (if i+1 = 0 then false else f (i+1)) = false
      rw [ite_eq_right (by omega),hg _ (by omega)]
  obtain ⟨d,hd,_,zeros⟩ := drift (t-8)
  rw [show 8+(t-8) = t by omega,ht] at hd
  rw [← Option.some.inj hd] at zeros
  exact Bool.false_ne_true (zeros 0 le_rfl).symm

end Mark18.Shifted.Five
