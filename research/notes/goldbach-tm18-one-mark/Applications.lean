import Bridge
import Conjectures.Goldbach.TmEighteenPairRulesCompositeSweep
import Conjectures.Goldbach.TmEighteenPairRulesEvenStageAdvance
import Conjectures.Goldbach.TmEighteenRunAddAndReachesTrans
import Conjectures.Goldbach.TmEighteenHaltingAbsorptionAndUniqueness
import Conjectures.Goldbach.TmEighteenGoldbachHaltingAndLeastCounterexample
import Conjectures.Goldbach.TmEighteenTwoStepHaltDispatchGadget
import Conjectures.Goldbach.TmEighteenHaltingRowAndOriginBits

/-!
The one-mark result with exactly the challenge's pairRules, positivity and
halting convention. All appearances of TmEighteen... refer to the published
desk lemmas at the pinned revision. No blank-tape hypothesis is assumed here.
-/
namespace Mark18
open Conjectures.Goldbach

def HasPair (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n
def Strong : Prop := ∀ n : ℕ, 4 ≤ n → Even n → HasPair n
def HaltsAt (T : Machine 18) (c : Config 18) : Prop :=
  ∃ t d, run T c t = some d ∧ step T d = none

def FirstFailure (n : ℕ) : Prop :=
  4 ≤ n ∧ Even n ∧ ¬ HasPair n ∧ ∀ i : ℕ, 4 ≤ i → Even i → i < n → HasPair i

theorem chain {T : Machine 18} {a b c : Config 18}
    (h : reaches T a b) (g : reaches T b c) : reaches T a c :=
  (TmEighteenRunAddAndReachesTrans T).2.2 a b c h g

theorem halts_iff_none (T : Machine 18) (c : Config 18) :
    HaltsAt T c ↔ ∃ t, run T c t = none := by
  constructor
  · rintro ⟨t,d,hd,h⟩
    exact ⟨t+1, by rw [run_succ,hd]; exact h⟩
  · rintro ⟨t,h⟩
    induction t with
    | zero => contradiction
    | succ t ih =>
      cases he : run T c t with
      | none => exact ih he
      | some d =>
        rw [run_succ,he] at h
        exact ⟨t,d,he,h⟩

theorem mark_halts : HaltsAt table mark ↔ ¬ Strong := by
  rw [halts_iff_none, ← view_seed]
  have h : (∃ t, run table (view GoldbachMark.seed) t = none) ↔
      GoldbachMark.Halts GoldbachMark.seed :=
    exists_congr fun t => by rw [run_view, Option.map_eq_none_iff]
  rw [h, ← not_iff_not, not_not, GoldbachMark.nonhalting_iff]
  constructor
  · intro hg n hn hev
    obtain ⟨m,hm⟩ := hev
    obtain ⟨p,q,hp,hq,hs⟩ := hg (m-2)
    exact ⟨p,q,(prime_iff _).mp hp,(prime_iff _).mp hq,by omega⟩
  · intro h k
    obtain ⟨p,q,hp,hq,hs⟩ := h (2*k+4) (by omega) ⟨k+2,by omega⟩
    exact ⟨p,q,(prime_iff _).mpr hp,(prime_iff _).mpr hq,hs⟩

theorem terminal_unique {T : Machine 18} {c x y : Config 18}
    (hx : reaches T c x) (tx : step T x = none)
    (hy : reaches T c y) (ty : step T y = none) : x = y := by
  obtain ⟨a,_,ha⟩ := hx
  obtain ⟨b,_,hb⟩ := hy
  exact ((TmEighteenHaltingAbsorptionAndUniqueness T).2 c x y a b ha tx hb ty).2

theorem exact_difference (q : ℕ) :
    reaches table (pair entry 1 q) (tagged stop (q+1)) ∧
    (∀ i : ℤ, (tagged stop (q+1)).2 i ≠ (output stop (q+1)).2 i ↔ i = -2) ∧
    ¬ reaches table (pair entry 1 q) (output stop (q+1)) := by
  have h : reaches table (pair entry 1 q) (tagged stop (q+1)) :=
    ⟨2,by decide,two_steps q⟩
  have d : ∀ i : ℤ, (tagged stop (q+1)).2 i ≠ (output stop (q+1)).2 i ↔ i = -2 := by
    intro i
    simp only [tagged,output,ne_eq,decide_eq_decide]
    omega
  refine ⟨h,d,fun g => ?_⟩
  have e := terminal_unique h (tagged_halt _) g (standard_halt _)
  exact (d (-2)).mpr rfl (congrArg (fun c : Config 18 => c.2 (-2)) e)

theorem sweep (p q k : ℕ) (hk : 1 ≤ k) (hp : k + 1 ≤ p) (hq : 2 ≤ q)
    (bad : ∀ j : ℕ, j < k → ¬ ((p-j).Prime ∧ (q+j).Prime)) :
    reaches table (pair entry p q) (pair entry (p-k) (q+k)) :=
  TmEighteenPairRulesCompositeSweep table entry pair_rules p q k hk hp hq bad

theorem advance (m : ℕ) (hm : 2 ≤ m) (ok : HasPair (2*m)) :
    reaches table (pair entry (2*m-2) 2) (pair entry (2*m) 2) :=
  TmEighteenPairRulesEvenStageAdvance table entry pair_rules m hm ok

theorem mark_stage (m : ℕ) (hm : 5 ≤ m)
    (ok : ∀ i, 5 ≤ i → i < m → HasPair (2*i)) :
    reaches table mark (pair entry (2*m-2) 2) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨435,by decide,boot⟩
  | succ m hm ih =>
    rw [show 2*(m+1)-2 = 2*m by omega]
    exact chain (ih fun i hi lt => ok i hi (by omega)) (advance m (by omega) (ok m hm (by omega)))

theorem first_failure {n : ℕ} (bad : FirstFailure n) :
    reaches table mark (tagged stop n) := by
  obtain ⟨large,⟨m,eq⟩,fails,prev⟩ := bad
  have hm : 5 ≤ m := by
    by_contra h
    obtain ⟨a,b,ha,hb,hs⟩ := GoldbachMark.initialCases (m - 2) (by omega)
    exact fails ⟨a,b,(prime_iff _).mp ha,(prime_iff _).mp hb,by omega⟩
  have start := mark_stage m hm (fun i hi lt => prev (2*i) (by omega) ⟨i,by omega⟩ (by omega))
  have pass := sweep (2*m-2) 2 (2*m-3) (by omega) (by omega) (by decide) (by
    rintro j hj ⟨hp,hq⟩
    exact fails ⟨_,_,hp,hq,by omega⟩)
  rw [show 2*m-2-(2*m-3) = 1 by omega, show 2+(2*m-3) = n-1 by omega] at pass
  have exitPath := (exact_difference (n-1)).1
  rw [show n - 1 + 1 = n by omega] at exitPath
  exact chain start (chain pass exitPath)

-- The conjecture is not used in the blank-start obstruction below.
theorem view_blank (s : GoldbachMark.State) :
    view (GoldbachMark.blank s) = blank (number s) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change IntegerTape.symbol [] [] i = false
  cases i <;> simp [IntegerTape.symbol]

theorem blank_halt (s : Fin 18) : HaltsAt table (blank s) ↔ s = stop := by
  rw [halts_iff_none, ← number_letter s, ← view_blank]
  have h : (∃ t, run table (view (GoldbachMark.blank (letter s))) t = none) ↔
      GoldbachMark.Halts (GoldbachMark.blank (letter s)) :=
    exists_congr fun t => by rw [run_view, Option.map_eq_none_iff]
  rw [h, GoldbachMark.blank_iff]
  cases letter s <;> decide

theorem blank_not_boot (s : Fin 18) : ¬ reaches table (blank s) (pair entry 2 2) := by
  rintro ⟨t,_,ht⟩
  let c := GoldbachMark.blank (letter s)
  have link (i : ℕ) : run table (blank s) i = (GoldbachMark.run c i).map view := by
    have v : view c = blank s := (view_blank _).trans (congrArg blank (number_letter _))
    rw [← v, run_view]
  have early : ∀ r : Fin 18, ∀ i : Fin 9,
      ((GoldbachMark.run (GoldbachMark.blank (letter r)) i.val).map
        (fun a => (a.state, a.right.headD false))) ≠ some (GoldbachMark.State.O,true) ∨
      ((GoldbachMark.run (GoldbachMark.blank (letter r)) i.val).map
        (fun a => (a.state, IntegerTape.read a.right 1))) ≠ some (GoldbachMark.State.O,true) := by
    decide +kernel
  have obs (d : GoldbachMark.Config) (e : view d = pair entry 2 2) :
      d.state = GoldbachMark.State.O ∧ d.right.headD false = true ∧
      IntegerTape.read d.right 1 = true := by
    have es := congrArg (fun z : Config 18 => letter z.1) e
    exact ⟨by change letter (number d.state) = GoldbachMark.State.O at es; rwa [letter_number] at es,
      congrArg (fun z : Config 18 => z.2 0) e,
      congrArg (fun z : Config 18 => z.2 1) e⟩
  rw [link] at ht
  obtain ⟨d,hd,hd'⟩ := Option.map_eq_some_iff.mp ht
  obtain ⟨st,b0,b1⟩ := obs d hd'
  by_cases small : t ≤ 8
  · have h := early s ⟨t,by omega⟩
    change (GoldbachMark.run c t).map _ ≠ _ ∨ (GoldbachMark.run c t).map _ ≠ _ at h
    rw [hd] at h
    simp only [Option.map_some,st,b0,b1,ne_eq,not_true_eq_false,or_self] at h
  have check : ∀ r : Fin 18,
      (GoldbachMark.run (GoldbachMark.blank (letter r)) 8).all GoldbachMark.drift := by
    decide +kernel
  have inv (n : ℕ) (d : GoldbachMark.Config) (e : GoldbachMark.run c (8+n) = some d) :
      GoldbachMark.drift d := by
    induction n generalizing d with
    | zero =>
      have hc : (GoldbachMark.run c 8).all GoldbachMark.drift := check s
      rw [e] at hc
      exact hc
    | succ n ih =>
      rw [← Nat.add_assoc, GoldbachMark.run_add c (8+n) 1] at e
      cases h : GoldbachMark.run c (8+n) with
      | none => rw [h] at e; contradiction
      | some z =>
        obtain ⟨z',hz,hz'⟩ := GoldbachMark.driftNext z (ih z h)
        rw [h] at e
        change GoldbachMark.run z 1 = some d at e
        rw [GoldbachMark.run,hz] at e
        have eq : z' = d := Option.some.inj e
        exact eq ▸ hz'
  rw [show t = 8+(t-8) by omega] at hd
  have bad := inv _ _ hd
  unfold GoldbachMark.drift at bad
  split at bad <;> simp_all only [reduceCtorEq, Bool.false_eq_true]

-- One changed action fixes all boundary tapes, but changes the inner test too.
def erase : Machine 18 := fun s => if s = entry then ((table s).1, some (false,true,12)) else table s

theorem erase_exit :
    (∀ q : ℕ, 2 ≤ q → reaches erase (pair entry 1 q) (output stop (q+1))) ∧
    (∀ n : ℕ, step erase (output stop n) = none) :=
  (TmEighteenTwoStepHaltDispatchGadget erase entry 12 stop rfl rfl rfl).2

theorem erase_breaks_pair_rules : ¬ pairRules erase entry := by
  intro h
  obtain ⟨t,_,ht⟩ := (h 2 2 (by decide) (by decide)).1 ⟨by decide,by decide⟩
  have hit := congrArg (Option.map Prod.fst) ht
  have cut : 6 ≤ t := by
    by_contra bad
    have cases' : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl
    · have hgap := congrArg (fun v => v.map (fun z : Config 18 => z.2 3)) ht
      exact Bool.false_ne_true (Option.some.inj hgap)
    · exact (by decide : (12 : Fin 18) ≠ entry) (Option.some.inj hit)
    · exact (by decide : (4 : Fin 18) ≠ entry) (Option.some.inj hit)
    · exact (by decide : (1 : Fin 18) ≠ entry) (Option.some.inj hit)
    · exact (by decide : (12 : Fin 18) ≠ entry) (Option.some.inj hit)
    · exact (by decide : (6 : Fin 18) ≠ entry) (Option.some.inj hit)
  have base : ∃ z, run erase (pair entry 2 2) 6 = some z ∧
      z.1 = 7 ∧ ∀ i : ℤ, i ≤ 0 → z.2 i = false := by
    refine ⟨_,rfl,rfl,?_⟩
    intro i hi
    change (if i + -1 = 0 then true else
      if i + -1 + -1 = 0 then true else
      if i + -1 + -1 + -1 = 0 then false else
      if i + -1 + -1 + -1 + 1 = 0 then false else
      if i + -1 + -1 + -1 + 1 + 1 = 0 then true else
      if i + -1 + -1 + -1 + 1 + 1 + 1 = 0 then false else
      (pair entry 2 2).2 (i + -1 + -1 + -1 + 1 + 1 + 1)) = false
    simp only [pair]
    split_ifs <;> first | rfl | omega | exact decide_eq_false (by omega)
  obtain ⟨z,hz,hs,hf⟩ := base
  have drift (n : ℕ) : ∃ d, run erase z n = some d ∧ d.1 = 7 ∧
      ∀ i : ℤ, i ≤ 0 → d.2 i = false := by
    induction n with
    | zero => exact ⟨z,rfl,hs,hf⟩
    | succ n ih =>
      obtain ⟨⟨s,f⟩,hr,h7,hg⟩ := ih
      change s = 7 at h7
      subst s
      rw [run_succ,hr,Option.bind_some]
      change ∀ i : ℤ, i ≤ 0 → f i = false at hg
      unfold step
      simp only [hg 0 (by decide), Bool.false_eq_true, ite_false]
      refine ⟨_,rfl,rfl,?_⟩
      intro i hi
      change (if i + -1 = 0 then false else f (i + -1)) = false
      rw [ite_eq_right (by omega),hg _ (by omega)]
  obtain ⟨d,hd,h7,_⟩ := drift (t-6)
  have add (c : Config 18) (a b : ℕ) :
      run erase c (a+b) = (run erase c a).bind (fun v => run erase v b) :=
    (TmEighteenRunAddAndReachesTrans erase).1 c a b
  rw [show t = 6+(t-6) by omega,add,hz,
    Option.bind_some,hd] at ht
  have he : d.1 = entry := congrArg Prod.fst (Option.some.inj ht)
  exact (by decide : (7 : Fin 18) ≠ entry) (h7.symm.trans he)

end Mark18
