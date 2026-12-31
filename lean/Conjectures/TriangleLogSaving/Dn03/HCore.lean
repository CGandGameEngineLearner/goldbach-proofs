import Conjectures.TriangleLogSaving.Dn03.Active
namespace DN03
def marks (a i : ℕ) (xs : List ℕ) : ℕ :=
  (a::xs).foldl (fun z x => if x % 15015 = i then z ||| (1 <<< (x / 15015)) else z) 0

def rowPass (f : Bool → ℕ → ℕ) (xs : List ℕ) (a : ℕ) (b c : Bool) (s t i : ℕ) : Bool :=
  let w := (f false i &&& shb f b s i) &&& shb f c t i
  w == 0 || (w &&& marks a i xs) == w

def trial (f : Bool → ℕ → ℕ) (xs : List ℕ) (a r l : ℕ) (rev b c u v : Bool) : Bool :=
  let s := disp rev b u a r
  let t := disp rev c v a l
  eachRow (rowPass f xs a b c s t) 1000 (active b c s t)

def testThree (f : Bool → ℕ → ℕ) (xs : Bool → ℕ → List ℕ) (a r l : ℕ) : Bool :=
  [false,true].all fun rev => [false,true].all fun b => [false,true].all fun c =>
    if rev && (b || c) then true else
      [false,true].all fun u => [false,true].all fun v =>
        trial f (xs rev a) a r l rev b c u v

private lemma marked_fold {x : ℕ} (xs : List ℕ) (base : ℕ)
    (ht : (xs.foldl (fun z y => if y % 15015 = x % 15015 then
      z ||| (1 <<< (y / 15015)) else z) base).testBit (x / 15015) = true) :
    base.testBit (x / 15015) = true ∨ x ∈ xs := by
  induction xs generalizing base with
  | nil => exact Or.inl ht
  | cons y ys ih =>
    rw [List.foldl_cons] at ht
    rcases ih _ ht with hb|hs
    · split at hb
      · rename_i he
        rw [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,
          decide_eq_true_eq] at hb
        rcases hb with hb|hb
        · exact Or.inl hb
        · exact Or.inr (List.mem_cons.mpr (.inl (by omega)))
      · exact Or.inl hb
    · exact Or.inr (List.mem_cons_of_mem y hs)

private lemma marks_mem {x a : ℕ} {xs : List ℕ} (hx : x ≠ a)
    (hm : (marks a (x % 15015) xs).testBit (x / 15015) = true) : x ∈ xs := by
  rcases marked_fold (x := x) (a::xs) 0 hm with hz|hh
  · simp at hz
  · exact (List.mem_cons.mp hh).resolve_left hx

private lemma pass_bit {w y m : ℕ} (hw : w.testBit m = true)
    (hp : (w == 0 || (w &&& y) == w) = true) : y.testBit m = true := by
  rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at hp
  rcases hp with hz|he
  · rw [hz] at hw
    simp at hw
  · have hb := congrArg (fun z : ℕ => z.testBit m) he
    change (w &&& y).testBit m = w.testBit m at hb
    rwa [Nat.testBit_and,hw,Bool.true_and] at hb

private lemma trial_sound {f : Bool → ℕ → ℕ} {xs : List ℕ}
    (hf : Apt f) (hen : Enabled f) {a r l x : ℕ} {rev b c u v : Bool}
    (ht : trial f xs a r l rev b c u v = true) (hx : x ∈ A) (hne : x ≠ a)
    (hb : (shb f b (disp rev b u a r) (x % 15015)).testBit (x / 15015) = true)
    (hc : (shb f c (disp rev c v a l) (x % 15015)).testBit (x / 15015) = true) :
    x ∈ xs := by
  have ha := (hf x hx).1
  have hi := active_sound hen (Nat.mod_lt x (by decide : 0 < 15015)) ha hb hc
  unfold trial at ht
  have hpass := eachRow_sound ht hi
  unfold rowPass at hpass
  exact marks_mem hne (pass_bit (by
    rw [Nat.testBit_and,Nat.testBit_and,ha,hb,hc]
    rfl) hpass)

private lemma bool_mem (b : Bool) : b ∈ [false,true] := by cases b <;> simp

lemma testThree_sound {f : Bool → ℕ → ℕ} {xs : Bool → ℕ → List ℕ}
    (hf : Apt f) (hen : Enabled f) (a r l : ℕ)
    (hc : testThree f xs a r l = true)
    (rev : Bool) (h : ℕ) (hh : h < k)
    (ha : Live rev h a) (hr : Live rev h r) (hl : Live rev h l) :
    ∃ x ∈ xs rev a, normH rev h = hxCode rev a x := by
  obtain ⟨x,b,c,u,v,hx,hne,he,hs,hb,hl'⟩ := align hf hh ha hr hl
  have hev := List.all_eq_true.mp hc rev (bool_mem rev)
  have heb := List.all_eq_true.mp hev b (bool_mem b)
  have hec := List.all_eq_true.mp heb c (bool_mem c)
  have ok : (rev && (b || c)) = false := by
    cases rev with
    | false => rfl
    | true => rw [(hs rfl).1, (hs rfl).2]; rfl
  simp only [ok,Bool.false_eq_true,ite_false] at hec
  have heu := List.all_eq_true.mp hec u (bool_mem u)
  have ht := List.all_eq_true.mp heu v (bool_mem v)
  exact ⟨x,trial_sound hf hen ht hx hne hb hl',he⟩

end DN03
