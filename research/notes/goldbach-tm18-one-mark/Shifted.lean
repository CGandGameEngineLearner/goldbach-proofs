import Templates

/-!
Join the verified shifted trial core to the controller ports, including the
second test at an arbitrary offset. The proof uses one and the same T for
both blocks and all three exits. No existence assumption is hidden here.
-/
namespace Mark18.Shifted
open Conjectures.Goldbach

def rows (T : Tm) : Machine 18 := fun s => (T s false,T s true)
def rel (z : Z) : Config 18 := (z.1,fun i => z.2.2 (i+z.2.1))
def travels (T : Tm) (c d : Config 18) := ∃ t, run (rows T) c t = some d

theorem step_rel (T : Tm) (z : Z) :
    step (rows T) (rel z) = (tick T z).map rel := by
  rcases z with ⟨s,h,f⟩
  have select (s : Q) (b : Bool) : (if b then (rows T s).2 else (rows T s).1) = T s b := by
    cases b <;> rfl
  unfold step
  dsimp only
  rw [select]
  change Option.map _ (T s (f (0+h))) = _
  unfold tick ShiftTrial.step
  dsimp only
  rw [zero_add]
  cases T s (f h) with
  | none => rfl
  | some a =>
    rcases a with ⟨b,r,q⟩
    simp only [Option.map_some,Option.some.injEq]
    refine Prod.ext rfl (funext fun i => ?_)
    change (if i+(if r then 1 else -1 : ℤ) = 0 then b
        else f (i+(if r then 1 else -1)+h)) =
      if i+(h+(if r then 1 else -1)) = h then b else f (i+(h+(if r then 1 else -1)))
    generalize (if r then 1 else -1 : ℤ) = d
    rw [show i + (h+d) = i+d+h by omega]
    simp

theorem run_rel (T : Tm) (z : Z) (n : ℕ) :
    run (rows T) (rel z) n = (ShiftTrial.run T z n).map rel := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (run (rows T) (rel z) n).bind (step (rows T)) =
      ((ShiftTrial.run T z n).bind (tick T)).map rel
    rw [ih]
    cases ShiftTrial.run T z n with
    | none => rfl
    | some d => exact step_rel T d

theorem append {T : Tm} {a b c : Config 18} (ab : reaches (rows T) a b)
    (bc : travels T b c) : reaches (rows T) a c := by
  obtain ⟨i,hi,ha⟩ := ab
  obtain ⟨j,hb⟩ := bc
  have add (n : ℕ) : run (rows T) a (i+n) = run (rows T) b n := by
    induction n with
    | zero => exact ha
    | succ n ih => exact congrArg (fun v => v.bind (step (rows T))) ih
  exact ⟨i+j,by omega,(add _).trans hb⟩

def checked (w : Bool) (r : ℤ) (n : ℕ) (f : Tape) : Tape := fun i =>
  if i = r then false else if n.Prime ∧ i = r + (n:ℤ)+1 then w else f i

def endHead (n : ℕ) := if n.Prime then n+2 else n-n/n.minFac+2
def endState (n : ℕ) : Q := if n.Prime then 14 else 2

theorem test {T : Tm} {w : Bool} (rules : ShiftTrial.Rules T w) (off : T 4 false = none)
    (n : ℕ) (hn : 2 ≤ n) (r : ℤ) (f : Tape)
    (fill : ∀ i : ℤ, r ≤ i → i ≤ r+n → f i = true) (gap : f (r+n+1) = false) :
    reaches (rows T) (rel (14,r,f))
      (rel (endState n,r + endHead n,checked w r n f)) := by
  let g : Tape := fun i => f (i+r)
  have hg (i : ℤ) (h1 : 0 ≤ i) (h2 : i ≤ n) : g i = true :=
    fill _ (by omega) (by omega)
  have hz : g ((n:ℤ)+1) = false := by
    unfold g
    rw [show (n:ℤ)+1+r = r+n+1 by omega,gap]
  obtain ⟨t,ht,_,he,_⟩ := TmShiftedTrialCore w T rules.r0f rules.r0t rules.r1f rules.r1t
    rules.r2f rules.r3f rules.r3t off rules.r4t rules.r5f rules.r5t rules.r6f rules.r6t
    rules.r7f rules.r7t rules.r8f rules.r8t rules.r9t rules.r10f rules.r10t rules.r11f
    rules.r11t rules.r12f rules.r12t rules.r13f rules.r13t rules.r14t n g (by omega) hg hz
  let finish : Tape := fun i => if i = 0 then false else if n.Prime ∧ i = (n:ℤ)+1 then w else g i
  have result : ShiftTrial.run T (14,0,g) t = some (endState n,(endHead n:ℤ),finish) := by
    change ShiftTrial.run T (14,0,g) t =
      some ((if n=1 then 4 else endState n), ((if n=1 then 2 else endHead n : ℕ):ℤ),finish) at he
    rw [ite_eq_right (show n ≠ 1 by omega),ite_eq_right (show n ≠ 1 by omega)] at he
    exact he
  have eq : rel (14,r,f) = rel (14,0,g) := by
    simp [rel,g]
  refine ⟨t,ht,?_⟩
  rw [eq,run_rel,result,Option.map_some]
  apply congrArg some
  refine Prod.ext rfl (funext fun i => ?_)
  change finish (i+endHead n) = checked w r n f (i+(r+endHead n))
  unfold finish checked g
  rw [show i+(r+(endHead n:ℤ)) = i+endHead n+r by omega]
  by_cases pr : n.Prime <;> simp [pr]; split_ifs <;> first | rfl | omega

theorem factor_size (n : ℕ) (hn : 2 ≤ n) (h : ¬ n.Prime) :
    2 ≤ n / n.minFac ∧ n / n.minFac ≤ n - n / n.minFac := by
  have ge := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have lo := Nat.minFac_le_div (by omega : 0 < n) h
  have hi := Nat.div_le_div_left (a := n) ge (by decide)
  omega

def startTape (a b : ℕ) := (pair (14 : Q) a b).2

theorem controller {T : Tm} {w : Bool} (k : ℕ) (h : GeneralAt T w k)
    (a b c : ℕ) (hk : k ≤ 2) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hba : k < 2 → b ≤ a) (hb2 : k = 2 → b = 2) :
    let r := p k a b c
    let s := q k a b c
    travels T (rel (port w k a b c))
      (if k = 2 then pair 14 (r+s) 2 else pair 14 (r-1) (s+1)) := by
  obtain ⟨t,n,hn⟩ := h a b c hk ha hb hc hba hb2
  intro r s
  refine ⟨n,?_⟩
  rw [run_rel,hn,Option.map_some]
  have hr : 1 ≤ r := by unfold r p; split_ifs <;> omega
  apply congrArg some
  change rel (14,t,dst k r s t) = _
  split
  · refine Prod.ext rfl (funext fun i => ?_)
    simp only [rel,dst,pair,ite_eq_left (by assumption : k=2),decide_eq_decide]
    omega
  · refine Prod.ext rfl (funext fun i => ?_)
    simp only [rel,dst,pair,ite_eq_right (by assumption : k≠2),decide_eq_decide]
    omega

theorem checked_pairs {T : Tm} {w : Bool} (rules : ShiftTrial.Rules T w) (off : T 4 false = none)
    (allow : Prop) (h : ∀ k, (k = 2 → allow) → GeneralAt T w k)
    (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (permit : a.Prime ∧ b.Prime → allow) :
    (a.Prime ∧ b.Prime → reaches (rows T) (pair 14 a b) (pair 14 (a+b) 2)) ∧
    (¬ (a.Prime ∧ b.Prime) → reaches (rows T) (pair 14 a b) (pair 14 (a-1) (b+1))) := by
  let f := startTape a b
  let g := checked w 0 a f
  let j := (a:ℤ)+2
  have one : reaches (rows T) (pair 14 a b) (rel (endState a,0 + (endHead a:ℤ),g)) := by
    have e : pair (14 : Q) a b = rel (14,0,f) := by simp [rel,f,startTape,pair]
    rw [e]
    exact test rules off a ha 0 f
      (by intro i hi hi'; simp only [f,startTape,pair,decide_eq_true_eq]; omega)
      (by simp only [f,startTape,pair,decide_eq_false_iff_not]; omega)
  by_cases ap : a.Prime
  · have e : rel (endState a,0 + (endHead a:ℤ),g) = rel (14,j,g) := by
      simp [endState,endHead,ap,j]
    rw [e] at one
    have two := test rules off b hb j g
      (by
        intro i hi hi'
        unfold g checked
        simp only [f,startTape,pair]
        unfold j at *
        split_ifs <;> first | omega | exact decide_eq_true (by omega))
      (by
        unfold g checked j
        simp only [f,startTape,pair]
        split_ifs <;> first | omega | exact decide_eq_false (by omega))
    obtain ⟨t,_,ht⟩ := two
    have both : reaches (rows T) (pair 14 a b) (rel (endState b,j+endHead b,checked w j b g)) :=
      append one ⟨t,ht⟩
    by_cases bp : b.Prime
    · have portEq : (endState b,j+(endHead b:ℤ),checked w j b g) = port w 2 a 2 b := by
        refine Prod.ext (by simp [endState,port,bp]) (Prod.ext ?_ (funext fun i => ?_))
        · simp [endHead,port,head,bp,j]; omega
        · cases w <;> simp [port,src,p,q,g,checked,j,f,startTape,pair,ap,bp] <;>
            first | omega | (apply Bool.eq_iff_iff.mpr; simp; omega)
      rw [portEq] at both
      refine ⟨fun _ => append both (controller 2
        (h 2 fun _ => permit ⟨ap,bp⟩) a 2 b (by decide) ha (by decide) hb
        (by omega) (by omega)), fun no => (no ⟨ap,bp⟩).elim⟩
    · let d := b / b.minFac
      obtain ⟨hd,hle⟩ := factor_size b hb bp
      have sz : b-d+d=b := by unfold d; omega
      have portEq : (endState b,j+(endHead b:ℤ),checked w j b g) = port w 1 (b-d) d a := by
        refine Prod.ext (by simp [endState,port,bp]) (Prod.ext ?_ (funext fun i => ?_))
        · simp [endHead,port,head,bp,j,d]; omega
        · cases w <;> simp [port,src,p,q,g,checked,j,f,startTape,pair,ap,bp,sz] <;>
            first | omega | (apply Bool.eq_iff_iff.mpr; simp; omega)
      rw [portEq] at both
      have right := controller 1 (h 1 (by simp)) (b-d) d a (by decide) (by omega) hd ha (by omega) (by omega)
      change travels T _ (pair 14 (a-1) (b-d+d+1)) at right
      rw [sz] at right
      exact ⟨fun yes => (bp yes.2).elim, fun _ => append both right⟩
  · let d := a / a.minFac
    obtain ⟨hd,hle⟩ := factor_size a ha ap
    have sz : a-d+d=a := by unfold d; omega
    have portEq : (endState a,0 + (endHead a:ℤ),g) = port w 0 (a-d) d b := by
      refine Prod.ext (by simp [endState,port,ap]) (Prod.ext ?_ (funext fun i => ?_))
      · simp [endHead,port,head,ap,d]
      · cases w <;> simp [port,src,p,q,g,checked,f,startTape,pair,ap,sz] <;>
          first | omega | (apply Bool.eq_iff_iff.mpr; simp; omega)
    rw [portEq] at one
    have left := controller 0 (h 0 (by simp)) (a-d) d b (by decide) (by omega) hd hb (by omega) (by omega)
    change travels T _ (pair 14 (a-d+d-1) (b+1)) at left
    rw [sz] at left
    exact ⟨fun yes => (ap yes.1).elim, fun _ => append one left⟩

theorem all_pairs {T : Tm} {w : Bool} (rules : ShiftTrial.Rules T w) (off : T 4 false = none)
    (h : General T w) : pairRules (rows T) 14 :=
  fun a b ha hb => checked_pairs rules off True (fun k _ => h k) a b ha hb (fun _ => trivial)

end Mark18.Shifted
