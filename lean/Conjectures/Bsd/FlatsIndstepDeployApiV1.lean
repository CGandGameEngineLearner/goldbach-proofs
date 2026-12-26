import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.FlatsIndstepDeployApiV1.M11DeployBallotDivide

/-!
Proof of `Conjectures.Bsd.ShaFlatsIndstepV1.DeployAPIProp`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/HeckeWeil/Flats/Deploy/Result.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.FlatsIndstepDeployApiV1

open scoped Classical
open Finset
open Conjectures.Bsd.ShaFlatsIndstepV1

namespace ScaleDeploy.Theater

abbrev Tickets {c : Scale} (t : c.Tasks) := Bits t.bits × Tree c t.n

def issue {c : Scale} {n : ℕ} (k : Keypad c) (r : c.Roster n) (x : Tree c n) : Option c.Cmd :=
  let a := assign r x
  let l := pack r a.2
  if a.1 ∧ l.1 then some (compile r l.2 k) else none

def mapTickets {c : Scale} (t : c.Tasks) (k : Keypad c) (v : Option (Tickets t)) : Option c.Cmd :=
  if hv : v.isSome then
    let p := v.get hv
    let r := t.plan p.1
    if h : r.isSome then issue k (r.get h) p.2 else none
  else none

lemma width_cmd_le (c : Scale) : width c.Cmd ≤ 4 * (c.E / c.J ^ 8) := by
  change width ((Fin c.T → c.Setting) × (Fin c.T → c.Slot → c.Addr) × Signed c.shellExp) ≤ _
  simp only [width_prod, width_fun, width_bool, width_fin, Nat.card_fin, mul_one,
    SignedAux.width_eq]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have h1 : c.T * c.settingLen = c.E / c.J ^ 8 := by
    rw [c.T_eq, settingLen_pow2 c, E_div_J_pow2 c 8 (by decide), ← pow_add]
    congr 1; omega
  have h2 : c.T * (Nat.card c.Slot * Nat.clog 2 (c.extFill + c.innerFill)) ≤ c.E / c.J ^ 8 := by
    have hts : c.T * Nat.card c.Slot ≤ c.taskCost := by
      simpa [Tick, Nat.card_prod, Nat.card_fin] using tick_slot_card_le c
    have haddr := clog_addr_le c
    have h1' : c.T * (Nat.card c.Slot * Nat.clog 2 (c.extFill + c.innerFill)) =
        (c.T * Nat.card c.Slot) * Nat.clog 2 (c.extFill + c.innerFill) := by ring
    rw [h1']
    exact task_small_term c (hts.trans (Nat.le_mul_of_pos_right _ (ScaleAux.maxInputs_pos c))) (by omega)
  have h3 : Nat.clog 2 (2 * c.shellExp + 1) ≤ c.E / c.J ^ 8 := by
    have hclog : Nat.clog 2 (2 * c.shellExp + 1) ≤ 2 * c.h := by
      apply ScaleAux.clog_le_of_le_pow
      unfold Scale.shellExp
      rw [c.r_eq, ← pow_mul, mul_comm c.R 3, ScaleAux.E_pow2 c, ← pow_add]
      have hp : 1 ≤ 2 ^ (3 * c.R + (c.dT + (c.h + 10000 * c.dp - 4 * c.S))) :=
        pow_pos (by decide : 0 < 2) _
      calc 2 * 2 ^ (3 * c.R + (c.dT + (c.h + 10000 * c.dp - 4 * c.S))) + 1
          ≤ 4 * 2 ^ (3 * c.R + (c.dT + (c.h + 10000 * c.dp - 4 * c.S))) := by omega
        _ = 2 ^ (2 + (3 * c.R + (c.dT + (c.h + 10000 * c.dp - 4 * c.S)))) := by rw [pow_add]; ring
        _ ≤ 2 ^ (2 * c.h) := ScaleAux.two_pow_le_two_pow_iff (by omega)
    rw [E_div_J_pow2 c 8 (by decide)]
    calc Nat.clog 2 (2 * c.shellExp + 1) ≤ 2 * c.h := hclog
      _ = 2 ^ (1 + 10000 * c.dp) := by rw [ScaleAux.h_pow2 c, pow_add, pow_one]
      _ ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 8 * c.dJ) :=
          ScaleAux.two_pow_le_two_pow_iff (by omega)
  omega

lemma width_tickets_le {c : Scale} (t : c.Tasks) : width (Tickets t) ≤ c.E / c.J ^ 8 := by
  simp only [Tickets, Tree, width_prod, width_fun, width_bool, Nat.card_fin, mul_one]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have h1 : t.bits ≤ c.taskCost := t.short
  have h2 : t.n ≤ c.taskCost := t.small
  have hdt : c.dT ≤ 2 ^ (4 * c.dS) := by rw [c.dT_eq, c.S_eq, ← pow_mul, mul_comm c.dS 4]
  rw [E_div_J_pow2 c 8 (by decide)]
  calc t.bits + c.dT * t.n ≤ c.taskCost + c.dT * c.taskCost := by gcongr
    _ = (1 + c.dT) * c.taskCost := by ring
    _ ≤ (2 * 2 ^ (4 * c.dS)) * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ) := by
        rw [← taskCost_pow2 c]; exact Nat.mul_le_mul (by omega) le_rfl
    _ = 2 ^ (1 + 4 * c.dS + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ)) := by
        rw [pow_add, pow_add, pow_one]
    _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)

lemma issue_gates {c : Scale} {n : ℕ} (k : Keypad c) (hn : n ≤ c.taskCost) :
    Gates (fun q : c.Roster n × Tree c n => issue k q.1 q.2) (4 * (c.E / c.J ^ 7)) := by
  let S := c.Roster n × Tree c n
  let D0 := Deck.own S
  have hr : Cost D0 (fun q : S => q.1) 0 := CostAux.fst (CostAux.own S)
  let aF : S → Prop × Casting c n := fun q => assign q.1 q.2
  have ha : Cost D0 aF (c.E / c.J ^ 7) := assign_gates hn
  let D1 := deckAdd D0 aF
  have hr1 : Cost D1 (fun q : S => q.1) 0 := CostAux.weaken hr aF
  have ha1 : Cost D1 aF 0 := CostAux.last D0 aF
  let lF : S → Prop × Layout c n := fun q => pack q.1 (aF q).2
  have hl : Cost D1 lF (c.E / c.J ^ 7) :=
    CostAux.le (CostAux.map (CostAux.pair hr1 (CostAux.snd ha1)) (pack_gates hn)) (by omega)
  let D2 := deckAdd D1 lF
  have hr2 : Cost D2 (fun q : S => q.1) 0 := CostAux.weaken hr1 lF
  have ha2 : Cost D2 aF 0 := CostAux.weaken ha1 lF
  have hl2 : Cost D2 lF 0 := CostAux.last D1 lF
  have hcond : Cost D2 (fun q : S => (aF q).1 ∧ (lF q).1) 1 :=
    CostAux.le (CostAux.map (CostAux.pair (CostAux.fst ha2) (CostAux.fst hl2)) GatesAux.andProp) (by omega)
  have hcomp : Cost D2 (fun q : S => some (compile q.1 (lF q).2 k)) (c.E / c.J ^ 7) := by
    have h1 := CostAux.map (CostAux.pair hr2 (CostAux.snd hl2)) (compile_gates k hn)
    exact CostAux.le (CostAux.map h1 GatesAux.someOpt) (by omega)
  have hite := CostAux.itePin hcond hcomp (CostAux.const D2 (none : Option c.Cmd))
  have htot := CostAux.bind ha (CostAux.bind hl hite)
  refine CostAux.le htot ?_
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hw := width_cmd_le c
  rw [width_option]
  have h1le : 1 ≤ c.E / c.J ^ 8 := by rw [E_div_J_pow2 c 8 (by decide)]; exact pow_pos (by decide : 0 < 2) _
  have h25 : 25 * (c.E / c.J ^ 8) ≤ c.E / c.J ^ 7 := by
    rw [E_div_J_pow2 c 8 (by decide), E_div_J_pow2 c 7 (by decide)]
    calc 25 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 8 * c.dJ)
        ≤ 2 ^ 5 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 8 * c.dJ) := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (5 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 8 * c.dJ)) := (pow_add 2 _ _).symm
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  omega

lemma mapTickets_gates {c : Scale} (t : c.Tasks) (k : Keypad c) :
    Gates (mapTickets t k) (6 * (c.E / c.J ^ 7)) := by
  let S := Option (Tickets t)
  let D0 := Deck.own S
  have hv_is : Cost D0 (fun v : S => v.isSome = true) 0 :=
    CostAux.map (CostAux.map (CostAux.own S) GatesAux.isSome) GatesAux.true_eq
  have hthen : Cost (deckPull D0 Subtype.val)
      (fun w : {v : S // v.isSome = true} =>
        let p := w.1.get w.2
        let r := t.plan p.1
        if h : r.isSome then issue k (r.get h) p.2 else none)
      (c.taskCost + 4 * (c.E / c.J ^ 7) + 4 * width (Option c.Cmd)) := by
    let S1 := {v : S // v.isSome = true}
    let D1 := deckPull D0 (Subtype.val : S1 → S)
    have hp : Cost D1 (fun w : S1 => w.1.get w.2) 0 :=
      CostAux.get (fun w => w.2) (CostAux.pull (CostAux.own S) (Subtype.val : S1 → S))
    let rF : S1 → Option (c.Roster t.n) := fun w => t.plan (w.1.get w.2).1
    have hrF : Cost D1 rF c.taskCost :=
      CostAux.le (CostAux.map (CostAux.fst hp) t.gates) (by omega)
    let D2 := deckAdd D1 rF
    have hr2 : Cost D2 rF 0 := CostAux.last D1 rF
    have hp2 : Cost D2 (fun w : S1 => (w.1.get w.2).2) 0 := CostAux.weaken (CostAux.snd hp) rF
    have hr_is : Cost D2 (fun w : S1 => (rF w).isSome = true) 0 :=
      CostAux.map (CostAux.map hr2 GatesAux.isSome) GatesAux.true_eq
    have hinner : Cost (deckPull D2 (Subtype.val : {w : S1 // (rF w).isSome = true} → S1))
        (fun u : {w : S1 // (rF w).isSome = true} => issue k ((rF u.1).get u.2) (u.1.1.get u.1.2).2)
        (4 * (c.E / c.J ^ 7)) := by
      have hrg := CostAux.get (fun u : {w : S1 // (rF w).isSome = true} => u.2)
        (CostAux.pull hr2 (Subtype.val : {w : S1 // (rF w).isSome = true} → S1))
      have hx := CostAux.pull hp2 (Subtype.val : {w : S1 // (rF w).isSome = true} → S1)
      exact CostAux.le (CostAux.map (CostAux.pair hrg hx) (issue_gates k t.small)) (by omega)
    have hdite := CostAux.ditePin
      (fun (w : S1) (h : (rF w).isSome = true) => issue k ((rF w).get h) (w.1.get w.2).2)
      (fun (_ : S1) _ => (none : Option c.Cmd))
      hr_is hinner (CostAux.const _ (none : Option c.Cmd))
    have hbind := CostAux.bind hrF hdite
    exact CostAux.le hbind (by omega)
  have hdite := CostAux.ditePin
    (fun (v : S) (hv : v.isSome = true) =>
      let p := v.get hv
      let r := t.plan p.1
      if h : r.isSome then issue k (r.get h) p.2 else none)
    (fun (_ : S) _ => (none : Option c.Cmd))
    hv_is hthen (CostAux.const _ (none : Option c.Cmd))
  refine CostAux.le hdite ?_
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hw := width_cmd_le c
  rw [width_option]
  have h1le : 1 ≤ c.E / c.J ^ 8 := by rw [E_div_J_pow2 c 8 (by decide)]; exact pow_pos (by decide : 0 < 2) _
  have htc : c.taskCost ≤ c.E / c.J ^ 8 := by
    rw [taskCost_pow2 c, E_div_J_pow2 c 8 (by decide)]
    exact ScaleAux.two_pow_le_two_pow_iff (by omega)
  have h45 : 45 * (c.E / c.J ^ 8) ≤ c.E / c.J ^ 7 := by
    rw [E_div_J_pow2 c 8 (by decide), E_div_J_pow2 c 7 (by decide)]
    calc 45 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 8 * c.dJ)
        ≤ 2 ^ 6 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 8 * c.dJ) := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (6 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 8 * c.dJ)) := (pow_add 2 _ _).symm
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  omega

def schedule {c : Scale} (t : c.Tasks) (k : Keypad c) : c.Plan where
  bits := width (Tickets t)
  small := by
    have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
    have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
    have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
    refine (width_tickets_le t).trans ?_
    unfold Scale.planCost
    rw [E_div_J_pow2 c 8 (by decide), E_div_J_pow2 c 6 (by decide)]
    exact ScaleAux.two_pow_le_two_pow_iff (by omega)
  cmd v := mapTickets t k (dec le_rfl v)
  gates := by
    let _ : Ready (Bits t.bits) := readyPi
    let _ : Ready (Tree c t.n) := readyPi
    let _ : Ready (Tickets t) := readyProd
    have hdec := GatesAux.dec_bound (α := Tickets t) (n := width (Tickets t)) le_rfl
    have htot := CostAux.map hdec (mapTickets_gates t k)
    refine CostAux.le htot ?_
    have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
    have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
    have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
    have hwt := width_tickets_le t
    have h1le : 1 ≤ c.E / c.J ^ 8 := by rw [E_div_J_pow2 c 8 (by decide)]; exact pow_pos (by decide : 0 < 2) _
    have hdec_le : 2 ^ 24 * (1 + width (Tickets t)) ≤ c.E / c.J ^ 7 := by
      rw [E_div_J_pow2 c 7 (by decide)]
      calc 2 ^ 24 * (1 + width (Tickets t)) ≤ 2 ^ 24 * (2 * (c.E / c.J ^ 8)) := by omega
        _ = 2 ^ (25 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 8 * c.dJ)) := by
            rw [E_div_J_pow2 c 8 (by decide), pow_add]; ring
        _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
    unfold Scale.planCost
    rw [E_div_J_pow2 c 6 (by decide)]
    have h7 : 7 * (c.E / c.J ^ 7) ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 6 * c.dJ) := by
      rw [E_div_J_pow2 c 7 (by decide)]
      calc 7 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 7 * c.dJ)
          ≤ 2 ^ 3 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 7 * c.dJ) := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ (3 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 7 * c.dJ)) := (pow_add 2 _ _).symm
        _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
    omega

lemma schedule_eval {c : Scale} (t : c.Tasks) {k : Keypad c} (hk : Keypad.Opens k t.dictionary)
    {w : c.Worker} (hw : Presents w) (y : c.Exterior) :
    t.eval y = (schedule t k).eval w y := by
  symm
  let perform := fun d : c.Cmd => d.eval w y
  refine (sum_dec (h := le_rfl) (fun v => (mapTickets t k v).elim 0 perform) rfl).trans ?_
  rw [Fintype.sum_prod_type]
  unfold Scale.Tasks.eval
  refine sum_congr rfl (fun b _ => ?_)
  cases e : t.plan b with
  | none => simp [mapTickets, e]
  | some r =>
    simp only [mapTickets, Option.isSome_some, dite_true, Option.get_some, e, Option.elim_some]
    obtain ⟨x, hx, ux⟩ := assign_unique r
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · simp only [issue, hx, true_and]
      split
      · exact ((pack_safe _ _ ‹_›).eval_eq hk hw y).symm
      · rename_i fail
        symm
        by_contra hn
        exact fail (pack_ok _ _ (balanced _ t.small _ hx (fun p => t.uses _ _ _ p e hn)))
    · intro z _ ne
      have : ¬(assign r z).1 := fun h => ne (ux z h)
      simp [issue, this]

end ScaleDeploy.Theater

lemma deploy (c : Scale) : c.Deploy := by
  refine ⟨_, ScaleDeploy.Player.taggable, fun t => ?_⟩
  obtain ⟨_, k⟩ := ScaleDeploy.keypad t.dictionary
  exact ⟨_, ScaleDeploy.Theater.schedule_eval t k ScaleDeploy.Player.presents⟩

end Conjectures.Bsd.FlatsIndstepDeployApiV1

theorem Conjectures.Bsd.FlatsIndstepDeployApiV1 : (Conjectures.Bsd.ShaFlatsIndstepV1.DeployAPIProp) := by
  refine ⟨fun _ => ?_⟩
  unfold Conjectures.Bsd.ShaFlatsIndstepV1.Scale.Large
  exact .of_forall fun _ => .of_forall fun _ => .of_forall fun _ =>
    .of_forall fun _ _ _ _ _ _ _ => Conjectures.Bsd.FlatsIndstepDeployApiV1.deploy _
