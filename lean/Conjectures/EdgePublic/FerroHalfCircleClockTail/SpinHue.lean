import Conjectures.EdgePublic.FerroHalfCircleClockTail.SpinAny
import Conjectures.EdgePublic.FerroHalfCircleClockTail.SpinLaw

noncomputable section
namespace FTOD.HC.Spin
open Finset HalfPulse
open scoped Classical Topology

variable {l D : ℕ}

def tone (l i : ℕ) : Fin 3 :=
  if i = l+2 then 2 else ⟨i % 2, by omega⟩

def hue (x : X l) := tone l (x 0).val

lemma hue_next (x : X l) : hue (other x) ≠ hue x := by
  have hx := (x 0).val_lt
  have hv : ((other x) 0).val = ((x 0).val + 1) % (l+3) := by
    simp [other,FSM.tip,ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt
      (by omega : 1 < l+3)]
  unfold hue
  rw [hv]
  by_cases he : (x 0).val = l+2
  · rw [he,show l+2+1 = l+3 by omega, Nat.mod_self]
    intro h
    have ht := congrArg Fin.val h
    simp [tone] at ht
  rw [Nat.mod_eq_of_lt (by omega)]
  intro h
  have ht := congrArg Fin.val h
  simp only [tone,he,ite_false] at ht
  split at ht
  · change 2 = (x 0).val % 2 at ht
    omega
  change ((x 0).val+1) % 2 = (x 0).val % 2 at ht
  omega

lemma other_inj (l : ℕ) : Function.Injective (other (l:=l)) := by
  intro x y h
  funext i
  have hh := congrFun h i
  simp only [other,FSM.tip] at hh
  exact add_right_cancel hh

abbrev Class (l : ℕ) (k : Fin 3) := {x : X l // hue x = k}

def side (x : X l) (b : Bool) := if b then other x else x

lemma side_inj {k : Fin 3} (x y : Class l k) (a b : Bool) (h : side x.val a = side y.val b) :
    x = y ∧ a = b := by
  cases a <;> cases b
  · exact ⟨Subtype.ext h,rfl⟩
  · have he : x.val = other y.val := h
    exact (hue_next y.val (by rw [← he,x.property,y.property])).elim
  · have he : other x.val = y.val := h
    exact (hue_next x.val (by rw [he,x.property,y.property])).elim
  exact ⟨Subtype.ext (other_inj _ h),rfl⟩

abbrev Box (D : ℕ) := T D × Bool

def view (l D : ℕ) (k : Fin 3) (p : Class l k × Box D) : T D × X l :=
  (p.2.1,side p.1.val p.2.2)

lemma view_inj (l D : ℕ) (k : Fin 3) : Function.Injective (view l D k) := by
  rintro ⟨x,i,a⟩ ⟨y,j,b⟩ h
  obtain ⟨hx,ha⟩ := side_inj x y a b (congrArg Prod.snd h)
  have hi : i = j := congrArg (@Prod.fst (T D) (X l)) h
  exact Prod.ext hx (Prod.ext hi ha)

def rule (s : ℝ) (a b c d : Bool) : ℝ :=
  if a = b then (1+s)⁻¹ else if a ≠ c ∧ b ≠ d then 0 else 1

def read (D : ℕ) (s : ℝ) (v : Box D → Bool) : ℝ :=
  ∏ i : Fin D, rule s (v (i.castSucc,false)) (v (i.castSucc,true))
    (v (i.castSucc+1,false)) (v (i.castSucc+1,true))

lemma rule_ok {s : ℝ} (hs : 0 ≤ s) (a b c d : Bool) :
    rule s a b c d ∈ Set.Icc (0:ℝ) 1 := by
  unfold rule
  split
  · exact ⟨by positivity,inv_le_one_of_one_le₀ (by linarith)⟩
  split <;> simp

lemma read_abs {s : ℝ} (D : ℕ) (hs : 0 ≤ s) (v : Box D → Bool) : |read D s v| ≤ 1 := by
  have hm (i : Fin D) := rule_ok hs (v (i.castSucc,false)) (v (i.castSucc,true))
    (v (i.castSucc+1,false)) (v (i.castSucc+1,true))
  rw [read,abs_of_nonneg (prod_nonneg fun i _ => (hm i).1)]
  exact prod_le_one₀ (fun i _ => (hm i).1) (fun i _ => (hm i).2)

theorem group_calm {s β t η d : ℝ} (hD : 0 < D) (hb : 0 < β) (ht : 0 < t) (ht' : t ≤ 1)
    (hp : Price (Box D) (read D s) η d) (l : ℕ) (k : Fin 3) :
    Calm (freq l D β t) (fun u (x : Class l k) => proxy s x.val u) η (d * rate D t) := by
  exact hp (y:=fun u x i => flatten l D u (view l D k (x,i)))
    ((freq_good hD hb ht ht' l).sub (view_inj l D k))

end FTOD.HC.Spin
