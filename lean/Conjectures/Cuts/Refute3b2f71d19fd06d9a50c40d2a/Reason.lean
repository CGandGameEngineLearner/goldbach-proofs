import Conjectures.Cuts.Refute3b2f71d19fd06d9a50c40d2a.Core
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

section
namespace DN32

abbrev State := List (ℕ × Bool)

def side (b : Bool) : ℤ := if b then 1 else -1

def agrees (z : ℕ → ℤ) (s : State) := ∀ a ∈ s, z a.1 = side a.2

def seen (x : ℕ) : State → Option Bool
  | [] => none
  | (y,b)::s => if x == y then some b else seen x s

lemma seen_agrees {z : ℕ → ℤ} {s : State} {x : ℕ} {b : Bool}
    (ha : agrees z s) (h : seen x s = some b) : z x = side b := by
  induction s with
  | nil => simp [seen] at h
  | cons a s ih =>
    obtain ⟨y,c⟩ := a
    rw [seen] at h
    split at h
    · rename_i e
      rw [beq_iff_eq] at e
      rcases Option.some.inj h with rfl
      subst y
      exact ha _ List.mem_cons_self
    exact ih (fun a ha' => ha _ (List.mem_cons_of_mem _ ha')) h

def tally (u : ℕ → ℕ) (k : ℕ) (s : State) : List ℕ → ℤ × List ℕ
  | [] => (0,[])
  | x::xs =>
    let v := tally u k s xs
    if u x < k then v
    else match seen x s with
      | none => (v.1,x::v.2)
      | some b => (side b + v.1,v.2)

lemma tally_exact {z : ℕ → ℤ} {u : ℕ → ℕ} {s : State} {k : ℕ}
    (ha : agrees z s) (he : ∀ x, u x < k → z x = 0) (xs : List ℕ) :
    (xs.map z).sum = (tally u k s xs).1 + ((tally u k s xs).2.map z).sum := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,tally]
    split
    · rename_i h
      rw [he _ h,zero_add,ih]
    split
    · dsimp only
      rw [List.map_cons,List.sum_cons,ih]
      omega
    · rename_i b e
      dsimp only
      rw [seen_agrees ha e,ih,add_assoc]

def selectSlots : List ℕ → ℕ → List ℕ
  | [],_ => []
  | x::l,b => if b % 2 == 1 then x :: selectSlots l (b/2) else selectSlots l (b/2)

lemma missing_bound {z : ℕ → ℤ} (hz : ∀ x, -1 ≤ z x ∧ z x ≤ 1)
    (xs : List ℕ) (m : ℕ) (b : Bool)
    (h : ∀ x ∈ selectSlots xs m, z x ≠ side b) :
    (b = true → (xs.map z).sum ≤ (xs.length : ℤ) - (selectSlots xs m).length) ∧
    (b = false → (selectSlots xs m).length - (xs.length : ℤ) ≤ (xs.map z).sum) := by
  induction xs generalizing m with
  | nil => simp [selectSlots]
  | cons x xs ih =>
    have hx := hz x
    rw [selectSlots] at h ⊢
    rw [List.map_cons,List.sum_cons,List.length_cons]
    split
    · rename_i hp
      rw [ite_eq_left hp,List.forall_mem_cons] at h
      obtain ⟨ht,hf⟩ := ih (m/2) h.2
      rw [List.length_cons]
      have hh := h.1
      constructor
      · intro he
        rw [he,side] at hh
        have ht' := ht he
        simp at hh
        omega
      · intro he
        rw [he,side] at hh
        have hf' := hf he
        simp at hh
        omega
    · rename_i hp
      rw [ite_eq_right hp] at h
      obtain ⟨ht,hf⟩ := ih (m/2) h
      constructor
      · intro he
        have ht' := ht he
        omega
      · intro he
        have hf' := hf he
        omega

def choice (v : ℤ × List ℕ) (m : ℕ) : List ℕ :=
  if m = 0 then v.2 else selectSlots v.2 m

def enough (v : ℤ × List ℕ) (m : ℕ) : Bool :=
  decide (v.2.length < (choice v m).length + v.1.natAbs)

lemma choice_forced {z : ℕ → ℤ} (hz : ∀ x, -1 ≤ z x ∧ z x ≤ 1)
    {v : ℤ × List ℕ} {m : ℕ} (h : enough v m = true)
    (he : v.1 + (v.2.map z).sum = 0) :
    ∃ x ∈ choice v m, z x = side (decide (v.1 < 0)) := by
  have hh := of_decide_eq_true h
  by_contra! hn
  have hm (b : Bool) (hb : ∀ x ∈ choice v m, z x ≠ side b) :
      (b = true → (v.2.map z).sum ≤ (v.2.length : ℤ) - (choice v m).length) ∧
      (b = false → (choice v m).length - (v.2.length : ℤ) ≤ (v.2.map z).sum) := by
    unfold choice at *
    split
    · rename_i ha
      rw [ite_eq_left ha] at hb
      generalize v.2 = xs at hb ⊢
      clear he
      have hb' : ∀ x ∈ xs, z x ≠ side b := hb
      clear hb
      induction xs with
      | nil => simp
      | cons a l ih =>
        rw [List.forall_mem_cons] at hb'
        have hd := hz a
        have hp := hb'.1
        obtain ⟨ht,hf⟩ := ih hb'.2
        rw [List.map_cons,List.sum_cons]
        cases b <;> simp [side] at hp ht hf ⊢ <;> omega
    · rename_i ha
      rw [ite_eq_right ha] at hb
      exact missing_bound hz _ _ _ hb
  obtain ⟨p,q⟩ := hm _ hn
  by_cases negative : v.1 < 0
  · have := p (decide_eq_true negative)
    omega
  · have := q (decide_eq_false negative)
    omega

def walk (f : ℕ → ℕ → Option ℕ) : List ℕ → ℕ → Option ℕ
  | [],w => some w
  | x::xs,w =>
    match f x w with
    | none => none
    | some y => walk f xs y

lemma walk_visit {f : ℕ → ℕ → Option ℕ} {xs : List ℕ} {w r x : ℕ}
    (h : walk f xs w = some r) (hx : x ∈ xs) : ∃ a b, f x a = some b := by
  induction xs generalizing w with
  | nil => contradiction
  | cons y ys ih =>
    rw [walk] at h
    split at h
    · contradiction
    · rename_i v hv
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨_,_,hv⟩
      exact ih h hx

abbrev Closing := ℕ → State → ℕ → Option ℕ

structure Machine where
  table : Ledger
  size : ℕ
  priority : ℕ → ℕ
  close : Closing

def maskOf (j : ℕ) := if j % 2 = 0 then 0 else (j/2) % 256
def tailOf (j : ℕ) := if j % 2 = 0 then j >>> 1 else j >>> 9

def readBranch (M : Machine) (k : ℕ) : ℕ → State → ℕ → Option ℕ
  | 0,_,_ => none
  | n+1,s,w =>
    if w % 2 = 0 then M.close k s (w >>> 1)
    else
      let g := (w >>> 1) % 262144
      let j := (w >>> 19)
      let m := maskOf j
      let start := tailOf j
      let v := tally M.priority k s (M.table g).ids
      if g < M.size ∧ enough v m = true then
        walk (fun x => readBranch M k n ((x,decide (v.1<0))::s)) (choice v m) start
      else none

structure Legal (M : Machine) (k : ℕ) (z : ℕ → ℤ) : Prop where
  bound : ∀ x, -1 ≤ z x ∧ z x ≤ 1
  prior : ∀ x, M.priority x < k → z x = 0
  total : ∀ g < M.size, ((M.table g).ids.map z).sum = 0
  endcase : ∀ s, agrees z s → ∀ w r, M.close k s w ≠ some r

lemma contradictionOfRead {M : Machine} {z : ℕ → ℤ} {k w r n : ℕ} {s : State}
    (H : Legal M k z) (ha : agrees z s) (h : readBranch M k n s w = some r) : False := by
  induction n generalizing s w r with
  | zero => simp [readBranch] at h
  | succ n ih =>
    rw [readBranch] at h
    split at h
    · exact H.endcase s ha _ _ h
    dsimp only at h
    split at h
    · rename_i hg
      have hb := (tally_exact ha H.prior (M.table ((w >>> 1) % 262144)).ids).symm.trans
        (H.total _ hg.1)
      obtain ⟨x,hx,he⟩ := choice_forced H.bound hg.2 hb
      obtain ⟨a,b,g⟩ := walk_visit h hx
      apply ih _ g
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact he
      exact ha y hy
    contradiction

end DN32
end

section
namespace DN32

def polar (rev : Bool) (z : ℕ → ℤ) (x : ℕ) : ℤ := if rev then -z x else z x

lemma polar_sum (b : Bool) (z : ℕ → ℤ) (xs : List ℕ) :
    (xs.map (polar b z)).sum = if b then -(xs.map z).sum else (xs.map z).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih]
    cases b <;> simp only [polar,Bool.false_eq_true,↓reduceIte]
    omega

def challenge (M : Machine) (x : ℕ) : Prop :=
  ∃ n w r, readBranch M (M.priority x) n [(x,true)] w = some r

def chapter (L : Book) (M : Machine) (wanted : ℕ → Bool) (i : ℕ) : Prop :=
  ∀ j < (L i).n, wanted (256*i + j) = true → challenge M (256*i + j)

def program (M : Machine) (wanted : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | n+1,x,w =>
    if wanted x then
      match readBranch M (M.priority x) 64 [(x,true)] w with
      | none => false
      | some r => program M wanted n (x+1) r
    else program M wanted n (x+1) w

lemma program_sound {M : Machine} {wanted : ℕ → Bool} {n i w : ℕ}
    (h : program M wanted n i w = true) :
    ∀ j < n, wanted (i+j) = true → challenge M (i+j) := by
  induction n generalizing w i with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [program] at h
    intro j hj hx
    split at h
    · split at h
      · contradiction
      · rename_i r hr
        cases j with
        | zero => exact ⟨_,_,_,hr⟩
        | succ j =>
          rw [show i+(j+1) = i+1+j by omega] at hx ⊢
          exact ih h j (by omega) hx
    · rename_i hh
      cases j with
      | zero => contradiction
      | succ j =>
        rw [show i+(j+1) = i+1+j by omega] at hx ⊢
        exact ih h j (by omega) hx

def chapterOK (L : Book) (M : Machine) (wanted : ℕ → Bool) (i w : ℕ) :=
  program M wanted (L i).n (256*i) w

lemma chapterOK_sound {L : Book} {M : Machine} {wanted : ℕ → Bool} {i w : ℕ}
    (h : chapterOK L M wanted i w = true) : chapter L M wanted i :=
  program_sound h

lemma through_chapter {L : Book} {M : Machine} {wanted : ℕ → Bool}
    (h : through (chapter L M wanted) 0 1280) {c : ℕ}
    (hc : keyed L c = true) (hw : wanted c = true) : challenge M c := by
  simp only [keyed,Bool.and_eq_true,decide_eq_true_eq] at hc
  have t := h (c/256) (Nat.zero_le _) hc.1 (c % 256) hc.2
  rw [Nat.div_add_mod] at t
  exact t hw

structure Balanced (L : Book) (D : Ledger) (size : ℕ) (z : ℕ → ℤ) : Prop where
  valid : ∀ c, z c ≠ 0 → keyed L c = true
  range : ∀ c, -1 ≤ z c ∧ z c ≤ 1
  sum : ∀ g < size, ((D g).ids.map z).sum = 0

def SoundClose (M : Machine) (z : ℕ → ℤ) :=
  ∀ k, (∀ x, M.priority x < k → z x = 0) →
    ∀ b s, agrees (polar b z) s → ∀ w r, M.close k s w ≠ some r

def sealedBefore (M : Machine) (t : ℕ) (z : ℕ → ℤ) :=
  ∀ x, M.priority x < t → z x = 0

lemma shrink {L : Book} {M : Machine} {z : ℕ → ℤ} {wanted : ℕ → Bool} {top : ℕ}
    (H : Balanced L M.table M.size z) (sol : SoundClose M z)
    (book : through (chapter L M wanted) 0 1280)
    (need : ∀ x, M.priority x < top → z x ≠ 0 → wanted x = true) :
    sealedBefore M top z := by
  have step : ∀ k ≤ top, sealedBefore M k z := by
    intro k
    induction k with
    | zero => intro _ _ h; omega
    | succ k ih =>
      intro hk x hx
      have hp := ih (by omega)
      by_contra hn
      have ht := need x (by omega) hn
      obtain ⟨n,w,r,hr⟩ := through_chapter book (H.valid _ hn) ht
      let rev := decide (z x < 0)
      have legal : Legal M (M.priority x) (polar rev z) := by
        refine ⟨?_,?_,?_,sol _ (fun a ha => hp a (by omega)) rev⟩
        · intro a
          have := H.range a
          unfold polar
          split <;> omega
        · intro a ha
          simp [polar,hp a (by omega)]
        · intro g hg
          rw [polar_sum,H.sum g hg]
          simp
      have ha : agrees (polar rev z) [(x,true)] := by
        intro a h
        obtain rfl := List.mem_singleton.mp h
        have hh := H.range x
        simp only [polar,rev,decide_eq_true_eq,side,↓reduceIte]
        split <;> omega
      exact contradictionOfRead legal ha hr
  exact step _ le_rfl

def initial (L : Book) (D : Ledger) (n : ℕ) : Machine :=
  ⟨D,n,rank L false,fun _ _ _ => none⟩

def pinned (L : Book) (x : ℕ) := decide (rank L false x < 32)

lemma shrinkFirst {L : Book} {D : Ledger} {n : ℕ} {z : ℕ → ℤ}
    (H : Balanced L D n z)
    (h : through (chapter L (initial L D n) (pinned L)) 0 1280) :
    ∀ x, rank L false x < 32 → z x = 0 := by
  apply shrink (M := initial L D n) H _ h
  · intro x hx _
    exact decide_eq_true hx
  · intro k _ b s _ w r
    exact nofun

def order (L : Book) (rev : Bool) (x : ℕ) :=
  if rev then if rank L false x < 32 then rank L false x else 32 + rank L true x
  else rank L false x

def ceiling (rev : Bool) : ℕ := if rev then 287 else 1023

def selected (L : Book) (rev : Bool) (x : ℕ) :=
  (32 ≤ rank L false x) && (order L rev x < ceiling rev)

def activeMachine (L : Book) (D : Ledger) (n : ℕ) (rev : Bool) (c : Closing) : Machine :=
  ⟨D,n,order L rev,c⟩

lemma shrinkLate {L : Book} {D : Ledger} {n : ℕ} {z : ℕ → ℤ}
    {rev : Bool} {c : Closing} (H : Balanced L D n z)
    (base : ∀ x, rank L false x < 32 → z x = 0)
    (he : SoundClose (activeMachine L D n rev c) z)
    (h : through (chapter L (activeMachine L D n rev c) (selected L rev)) 0 1280) :
    ∀ x, order L rev x < ceiling rev → z x = 0 := by
  apply shrink H he h
  intro x hx hz
  rw [selected,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨le_of_not_gt fun t => hz (base x t),hx⟩
end DN32
end

section
open Finset Polynomial
open scoped Classical

noncomputable section
namespace DN32

abbrev K : ℕ := 3486784401

structure Grid (A : Finset ℕ) : Prop where
  bound : ∀ j ∈ A, j < K
  three : ∀ j ∈ A, j % 3 = 0 ∨ j % 3 = 2
  five : ∀ j ∈ A, j % 5 = 3 ∨ j % 5 = 4

def lift (j : ℕ) := (j+(5-j % 5)*K)/5
def loc (u : Bool) (j : ℕ) := if u then K-lift j else lift j

def mono (u : Bool) (r j : ℕ) : ℤ[X] :=
  if j % 3 = r then X ^ loc u j else 0

def poly (S : Finset ℕ) (u : Bool) (r : ℕ) : ℤ[X] :=
  ∑ j ∈ S, mono u r j

def auto (S : Finset ℕ) (h : ℕ) := (S.filter fun j => (j+h) % K ∈ S).card

structure Pair (A S T : Finset ℕ) : Prop extends Grid A where
  left : S ⊆ A
  right : T ⊆ A
  corr : ∀ h ∈ range K, auto S h = auto T h

variable {A S T : Finset ℕ}

lemma geometry (H : Grid A) {j : ℕ} (hj : j ∈ A) :
    5*lift j = j+(5-j % 5)*K ∧ K ≤ 5*lift j ∧ 5*lift j < 3*K := by
  have hu := H.bound _ hj
  have ht := H.five _ hj
  unfold lift K at *
  omega

set_option maxHeartbeats 1500000 in
lemma gap (H : Grid A) {i j a b : ℕ}
    (hi : i ∈ A) (hj : j ∈ A) (ha : a ∈ A) (hb : b ∈ A)
    (hd : (i+K-j) % K = (a+K-b) % K) :
    lift i + (K-lift j) = lift a + (K-lift b) ∧
    (i+3-j % 3) % 3 = (a+3-b % 3) % 3 := by
  obtain ⟨e₁,l₁,r₁⟩ := geometry H hi
  obtain ⟨e₂,l₂,r₂⟩ := geometry H hj
  obtain ⟨e₃,l₃,r₃⟩ := geometry H ha
  obtain ⟨e₄,l₄,r₄⟩ := geometry H hb
  have iK := H.bound _ hi
  have jK := H.bound _ hj
  have aK := H.bound _ ha
  have bK := H.bound _ hb
  unfold K at *
  omega

lemma bydiff (H : Grid A) (hs : S ⊆ A) (f : ℕ → ℕ → ℤ[X]) :
    (∑ i ∈ S, ∑ j ∈ S, f j i) =
    ∑ h ∈ range K, ∑ i ∈ S.filter (fun x => (x+h) % K ∈ S), f ((i+h) % K) i := by
  simp_rw [sum_filter]
  rw [sum_comm (s := range K)]
  refine sum_congr rfl fun i hi => ?_
  have hi' := H.bound _ (hs hi)
  rw [← sum_filter]
  refine sum_bij' (fun j _ => (j+K-i) % K) (fun h _ => (i+h) % K) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := H.bound _ (hs hj)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),
      by rwa [show (i+(j+K-i) % K) % K = j by unfold K at *; omega]⟩
  · intro h hh
    exact (mem_filter.mp hh).2
  · intro j hj
    have hj' := H.bound _ (hs hj)
    unfold K at *
    omega
  · intro h hh
    have hl := mem_range.mp (mem_filter.mp hh).1
    unfold K at *
    omega
  · intro j hj
    have hj' := H.bound _ (hs hj)
    rw [show (i+(j+K-i) % K) % K = j by unfold K at *; omega]

lemma weighted (H : Pair A S T) (f : ℕ → ℕ → ℤ[X])
    (hf : ∀ i ∈ A, ∀ j ∈ A, ∀ a ∈ A, ∀ b ∈ A,
      (i+K-j) % K = (a+K-b) % K → f i j = f a b) :
    (∑ i ∈ S, ∑ j ∈ S, f j i) = ∑ i ∈ T, ∑ j ∈ T, f j i := by
  rw [bydiff H.toGrid H.left f, bydiff H.toGrid H.right f]
  refine sum_congr rfl fun h hh => ?_
  let p := fun (V : Finset ℕ) => {x ∈ V | (x+h) % K ∈ V}
  let e : ↥(p S) ≃ ↥(p T) := Finset.equivOfCardEq (H.corr _ hh)
  refine sum_bij' (fun i hi => (e ⟨i,hi⟩).val) (fun j hj => (e.symm ⟨j,hj⟩).val)
    (fun _ _ => (e _).property) (fun _ _ => (e.symm _).property)
    (fun i hi => congrArg Subtype.val (e.symm_apply_apply ⟨i,hi⟩))
    (fun j hj => congrArg Subtype.val (e.apply_symm_apply ⟨j,hj⟩)) ?_
  intro i hi
  let j := e ⟨i,hi⟩
  obtain ⟨hi₀,hi₁⟩ := mem_filter.mp hi
  obtain ⟨hj₀,hj₁⟩ := mem_filter.mp j.property
  refine hf _ (H.left hi₁) _ (H.left hi₀) _ (H.right hj₁) _ (H.right hj₀) ?_
  have hiK := H.bound _ (H.left hi₀)
  have hjK := H.bound _ (H.right hj₀)
  have hl := mem_range.mp hh
  change ((i+h) % K + K - i) % K = ((j.val+h) % K + K - j.val) % K
  unfold K at *
  omega

def kernel (d i j : ℕ) : ℤ[X] :=
  if (i+3-j % 3) % 3 = d then X ^ (lift i + (K-lift j)) else 0

def value (S : Finset ℕ) (d : ℕ) : ℤ[X] := ∑ i ∈ S, ∑ j ∈ S, kernel d j i

lemma invariant (H : Pair A S T) (d : ℕ) : value S d = value T d := by
  refine weighted H (kernel d) ?_
  intro i hi j hj a ha b hb hd
  obtain ⟨e,r⟩ := gap H.toGrid hi hj ha hb hd
  unfold kernel
  rw [e,r]

lemma factors (H : Grid A) (hs : S ⊆ A) :
    value S 0 = poly S false 0 * poly S true 0 + poly S false 2 * poly S true 2 ∧
    value S 1 = poly S false 0 * poly S true 2 ∧
    value S 2 = poly S false 2 * poly S true 0 := by
  unfold value poly
  simp_rw [mul_sum, sum_mul, ← sum_add_distrib]
  refine ⟨?_,?_,?_⟩ <;> refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  all_goals
    rcases H.three _ (hs hi) with hi₁|hi₁ <;>
      rcases H.three _ (hs hj) with hj₁|hj₁
    all_goals
      rw [kernel, show (j+3-i % 3) % 3 = (j % 3+3-i % 3) % 3 by omega]
      simp [mono,loc,hi₁,hj₁,pow_add]

lemma reverse_zero (S : Finset ℕ) (r : ℕ) :
    poly S true r = 0 ↔ poly S false r = 0 := by
  have test (u : Bool) : poly S u r = 0 ↔ (S.filter (fun j => j % 3 = r)).card = 0 := by
    have eq : poly S u r = ∑ j ∈ S.filter (fun j => j % 3 = r), (X : ℤ[X]) ^ loc u j := by
      simp only [poly,mono,sum_filter]
    rw [eq]
    constructor
    · intro h
      have := congrArg (Polynomial.eval (1 : ℤ)) h
      simpa [Polynomial.eval_finsetSum] using this
    · intro h
      rw [card_eq_zero.mp h,sum_empty]
  rw [test,test]

lemma casesAlgebra {a b c d e f g h : ℤ[X]}
    (he : e = 0 ↔ a = 0) (hg : g = 0 ↔ c = 0) (hh : h = 0 ↔ d = 0)
    (h₀ : a*e+b*f=c*g+d*h) (h₁ : a*f=c*h) (h₂ : b*e=d*g) :
    (a*e=c*g ∧ b*f=d*h ∧ a*d=b*c) ∨
    (a*e=d*h ∧ b*f=c*g ∧ (a-c)*(e-g) = (b-d)*(f-h)) := by
  have hprod : (a*e-c*g)*(a*e-d*h)=0 := by
    linear_combination a*e*h₀ - b*e*h₁ - c*h*h₂
  rcases mul_eq_zero.mp hprod with u|u
  · have q := sub_eq_zero.mp u
    left
    refine ⟨q,by linear_combination h₀ - q,?_⟩
    by_cases p : g = 0
    · by_cases r : a = 0
      · rw [r,hg.mp p,zero_mul,mul_zero]
      · have := (mul_eq_zero.mp (by rw [q,p,mul_zero] : a*e=0)).resolve_left r
        exact False.elim (r (he.mp this))
    apply mul_right_cancel₀ p
    linear_combination b*q - a*h₂
  · have q := sub_eq_zero.mp u
    right
    have w : b*f=c*g := by linear_combination h₀ - q
    refine ⟨q,w,?_⟩
    have h₃ : a*g=b*h := by
      by_cases p : d = 0
      · rw [hh.mpr p,mul_zero]
        have az : a = 0 := by
          by_contra r
          exact r (he.mp ((mul_eq_zero.mp (by rw [q,p,zero_mul] : a*e=0)).resolve_left r))
        rw [az,zero_mul]
      apply mul_left_cancel₀ p
      linear_combination b*q - a*h₂
    have h₄ : c*e=d*f := by
      by_cases p : a = 0
      · rw [he.mpr p,mul_zero]
        have dz : d = 0 := by
          by_contra r
          exact r (hh.mp ((mul_eq_zero.mp (by rw [← q,p,zero_mul] : d*h=0)).resolve_left r))
        rw [dz,zero_mul]
      apply mul_left_cancel₀ p
      linear_combination c*q - d*h₁
    linear_combination q - w - h₃ - h₄

end DN32
end
end

section
open Finset Polynomial
open scoped Classical

noncomputable section
namespace DN32
variable {A S T : Finset ℕ}

structure Direct (S T : Finset ℕ) : Prop where
  dif : ∀ r ∈ [0,2], ∀ s ∈ [0,2],
    poly S false r * poly S true s = poly T false r * poly T true s
  add : poly S false 0 * poly T false 2 = poly T false 0 * poly S false 2

structure Mirror (S T : Finset ℕ) : Prop where
  dif : ∀ r ∈ [0,2], ∀ s ∈ [0,2], r ≠ s →
    poly S false r * poly S true s = poly T false r * poly T true s
  within : ∀ r ∈ [0,2],
    poly S false r * poly S true r = poly T false (2-r) * poly T true (2-r)
  across : ∀ r ∈ [0,2],
    poly S false r * poly T true r = poly S false (2-r) * poly T true (2-r)
  reversed : ∀ r ∈ [0,2],
    poly T false r * poly S true r = poly T false (2-r) * poly S true (2-r)
  signed : (poly S false 0 - poly T false 0) * (poly S true 0 - poly T true 0) =
    (poly S false 2 - poly T false 2) * (poly S true 2 - poly T true 2)

lemma branches (H : Pair A S T) : Direct S T ∨ Mirror S T := by
  obtain ⟨a,b,c⟩ := factors H.toGrid H.left
  obtain ⟨d,e,f⟩ := factors H.toGrid H.right
  have h₀ := a.symm.trans ((invariant H 0).trans d)
  have h₁ := b.symm.trans ((invariant H 1).trans e)
  have h₂ := c.symm.trans ((invariant H 2).trans f)
  rcases casesAlgebra (reverse_zero S 0) (reverse_zero T 0) (reverse_zero T 2)
      h₀ h₁ h₂ with ⟨u,v,w⟩|⟨u,v,w⟩
  · left
    refine ⟨?_, w.trans (mul_comm _ _)⟩
    intro r hr s hs
    simp at hr hs
    rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> assumption
  · right
    refine ⟨?_,?_,?_,?_,w⟩
    · intro r hr s hs h
      simp at hr hs
      rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> first | assumption | exact (h rfl).elim
    · intro r hr
      simp at hr
      rcases hr with rfl|rfl
      · exact u
      · exact v
    · have mixed : poly S false 0 * poly T true 0 = poly S false 2 * poly T true 2 := by
        by_cases p : poly T false 2 = 0
        · have q := (reverse_zero T 2).mpr p
          have z : poly S false 0 = 0 := by
            by_contra hn
            exact hn ((reverse_zero S 0).mp ((mul_eq_zero.mp
              (by rw [u,p,zero_mul] : poly S false 0 * poly S true 0 = 0)).resolve_left hn))
          rw [z,q,zero_mul,mul_zero]
        apply mul_left_cancel₀ p
        linear_combination poly S false 2 * u - poly S false 0 * h₂
      intro r hr
      simp at hr
      rcases hr with rfl|rfl
      · exact mixed
      · exact mixed.symm

    · have mixed : poly T false 0 * poly S true 0 = poly T false 2 * poly S true 2 := by
        by_cases p : poly S false 0 = 0
        · have q := (reverse_zero S 0).mpr p
          have z : poly T false 2 = 0 := by
            by_contra hn
            exact hn ((reverse_zero T 2).mp ((mul_eq_zero.mp
              (by rw [← u,p,zero_mul] : poly T false 2 * poly T true 2 = 0)).resolve_left hn))
          rw [z,q,mul_zero,zero_mul]
        apply mul_left_cancel₀ p
        linear_combination poly T false 0 * u - poly T false 2 * h₁
      intro r hr
      simp at hr
      rcases hr with rfl|rfl
      · exact mixed
      · exact mixed.symm

def tag (S : Finset ℕ) (r i : ℕ) : ℤ := if i ∈ S ∧ i % 3 = r then 1 else 0
def delta (S T : Finset ℕ) (r i : ℕ) : ℤ := tag S r i - tag T r i
def lin (A : Finset ℕ) (u : Bool) (f : ℕ → ℤ) : ℤ[X] :=
  ∑ j ∈ A, C (f j) * X ^ loc u j

lemma tagged (hs : S ⊆ A) (r : ℕ) (u : Bool) :
    lin A u (tag S r) = poly S u r := by
  unfold lin poly
  rw [← sum_subset hs (f := fun i => C (tag S r i) * X ^ loc u i)
    (by intro i _ hi; simp [tag,hi])]
  refine sum_congr rfl fun i hi => ?_
  by_cases p : i % 3=r <;> simp [tag,hi,mono,p]

lemma signed (H : Pair A S T) (r : ℕ) (u : Bool) :
    lin A u (delta S T r) = poly S u r - poly T u r := by
  rw [← tagged H.left,← tagged H.right]
  simp only [lin,delta,map_sub,sub_mul,sum_sub_distrib]

lemma lin_coeff (A : Finset ℕ) (f g : ℕ → ℤ) (u : Bool) (n : ℕ) :
    (lin A false f * lin A u g).coeff n =
    ∑ z ∈ A ×ˢ A, if n=lift z.1+loc u z.2 then f z.1*g z.2 else 0 := by
  rw [lin,lin,sum_mul,finsetSum_coeff,sum_product]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sum,finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm, ← map_mul, ← pow_add, coeff_C_mul, coeff_X_pow]
  simp [loc]
  split_ifs <;> rfl

def DistinctWitness (A : Finset ℕ) (u : Bool) (x y : ℕ) (f g p q : ℕ → ℤ) :=
  ∃ i ∈ A, ∃ j ∈ A, (i,j) ≠ (x,y) ∧
    lift x + loc u y = lift i + loc u j ∧ f i*g j ≠ p i*q j

lemma other {f g p q : ℕ → ℤ} {u : Bool} {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A)
    (h : lin A false f * lin A u g = lin A false p * lin A u q)
    (hxy : f x*g y ≠ p x*q y) : DistinctWitness A u x y f g p q := by
  by_contra hn
  have e := congrArg (fun P : ℤ[X] => P.coeff (lift x+loc u y)) h
  simp only [lin_coeff] at e
  let H := fun (f g : ℕ → ℤ) (z : ℕ × ℕ) =>
    if lift x+loc u y=lift z.1+loc u z.2 then f z.1*g z.2 else 0
  have he : ∑ z ∈ (A ×ˢ A).erase (x,y), H f g z =
      ∑ z ∈ (A ×ˢ A).erase (x,y), H p q z := by
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨hz₁,hz₂⟩ := mem_erase.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp hz₂
    dsimp only [H]
    split
    · rename_i hh
      exact Classical.byContradiction fun nn => hn ⟨_,hi,_,hj,hz₁,hh,nn⟩
    · rfl
  have hh : (x,y) ∈ A ×ˢ A := mem_product.mpr ⟨hx,hy⟩
  change (∑ z ∈ A ×ˢ A, H f g z) = ∑ z ∈ A ×ˢ A, H p q z at e
  rw [← sum_erase_add _ _ hh, ← sum_erase_add _ (H p q) hh, he] at e
  exact hxy (by simpa [H] using add_left_cancel e)

end DN32
end
end

section
open Finset Polynomial
open scoped Classical

noncomputable section
namespace DN32

variable {A S T : Finset ℕ} {x y : ℕ}

def sig (S T : Finset ℕ) (x : ℕ) : ℤ :=
  (if x ∈ S then 1 else 0) - (if x ∈ T then 1 else 0)

lemma sigCases {x : ℕ} (h : sig S T x ≠ 0) :
    x ∈ S ∧ x ∉ T ∧ sig S T x = 1 ∨ x ∈ T ∧ x ∉ S ∧ sig S T x = -1 := by
  by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [sig, hs, ht] at h ⊢

lemma sigMem (H : Pair A S T) (h : sig S T x ≠ 0) : x ∈ A := by
  rcases sigCases h with ⟨p,_⟩|⟨p,_⟩
  · exact H.left p
  · exact H.right p

lemma stable (h : sig S T x = 0) (r : ℕ) : tag S r x = tag T r x := by
  by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [sig, tag, hs, ht] at h ⊢

lemma delta_eq (S T : Finset ℕ) (x r : ℕ) :
    delta S T r x = if x % 3 = r then sig S T x else 0 := by
  by_cases h : x % 3 = r <;> simp [h,tag,sig,delta]

def OneSlot (A S T : Finset ℕ) (u : Bool) (x y : ℕ) : Prop :=
  ∃ i ∈ A, ∃ j ∈ A, (i,j) ≠ (x,y) ∧ lift x + loc u y = lift i + loc u j ∧
    i % 3 = x % 3 ∧ j % 3 = y % 3 ∧ (sig S T i ≠ 0 ∨ sig S T j ≠ 0)

def TwoSlot (A S T : Finset ℕ) (x y : ℕ) : Prop :=
  ∃ i ∈ A, ∃ j ∈ A, (i,j) ≠ (x,y) ∧ lift x + loc true y = lift i + loc true j ∧
    sig S T i ≠ 0 ∧ sig S T j ≠ 0

def FlipSlot (A : Finset ℕ) (x y : ℕ) : Prop :=
  ∃ i ∈ A, ∃ j ∈ A, lift x + loc true y = lift i + loc true j ∧
    i % 3 = 2 - x % 3 ∧ j % 3 = 2 - x % 3

lemma sameNeed (H : Pair A S T) (hx : sig S T x ≠ 0)
    (hy : sig S T y = sig S T x)
    (hp : poly S false (x % 3) * poly S true (y % 3) =
      poly T false (x % 3) * poly T true (y % 3)) : OneSlot A S T true x y := by
  have hy' : sig S T y ≠ 0 := hy ▸ hx
  have hn : tag S (x % 3) x * tag S (y % 3) y ≠
      tag T (x % 3) x * tag T (y % 3) y := by
    rcases sigCases hx with ⟨a,b,p⟩|⟨a,b,p⟩ <;>
      rcases sigCases hy' with ⟨c,d,q⟩|⟨c,d,q⟩ <;>
        first | omega | simp [tag,a,b,c,d]
  rw [← tagged H.left, ← tagged H.left, ← tagged H.right, ← tagged H.right] at hp
  obtain ⟨i,hi,j,hj,ne,e,diff⟩ := other (sigMem H hx) (sigMem H hy') hp hn
  refine ⟨_,hi,_,hj,ne,e,?_,?_,?_⟩
  · by_contra hi'
    simp [tag,hi'] at diff
  · by_contra hj'
    simp [tag,hj'] at diff
  · by_contra! h
    rw [stable h.1,stable h.2] at diff
    exact diff rfl

lemma addNeed (H : Pair A S T) (D : Direct S T) (hx : sig S T x ≠ 0)
    (hy : sig S T y = -sig S T x) (hc : x % 3 ≠ y % 3) : OneSlot A S T false x y := by
  have hy' : sig S T y ≠ 0 := by omega
  have ax := sigMem H hx
  have ay := sigMem H hy'
  have hp : poly S false (x % 3) * poly T false (y % 3) =
      poly T false (x % 3) * poly S false (y % 3) := by
    rcases H.three _ ax with a|a <;> rcases H.three _ ay with b|b <;> rw [a,b]
    · omega
    · exact D.add
    · rw [mul_comm, ← D.add, mul_comm]
    · omega
  have hn : tag S (x % 3) x * tag T (y % 3) y ≠
      tag T (x % 3) x * tag S (y % 3) y := by
    rcases sigCases hx with ⟨a,b,p⟩|⟨a,b,p⟩ <;>
      rcases sigCases hy' with ⟨c,d,q⟩|⟨c,d,q⟩ <;>
        first | omega | simp [tag,a,b,c,d]
  rw [← tagged H.left, ← tagged H.right, ← tagged H.right, ← tagged H.left] at hp
  obtain ⟨i,hi,j,hj,ne,e,diff⟩ := other ax ay hp hn
  refine ⟨_,hi,_,hj,ne,e,?_,?_,?_⟩
  · by_contra hi'
    simp [tag,hi'] at diff
  · by_contra hj'
    simp [tag,hj'] at diff
  · by_contra! h
    rw [stable h.1,stable h.2] at diff
    exact diff rfl

lemma signedNeed (H : Pair A S T) (D : Mirror S T) (hx : sig S T x ≠ 0)
    (hy : sig S T y ≠ 0) (hc : x % 3 = y % 3) : TwoSlot A S T x y := by
  have hp := D.signed
  rw [← signed H, ← signed H, ← signed H, ← signed H] at hp
  have hn : delta S T 0 x * delta S T 0 y ≠ delta S T 2 x * delta S T 2 y := by
    have h := mul_ne_zero hx hy
    rcases H.three _ (sigMem H hx) with a|a <;> simp [delta_eq,← hc,a,h,hx,hy]
  obtain ⟨i,hi,j,hj,ne,e,diff⟩ := other (sigMem H hx) (sigMem H hy) hp hn
  refine ⟨_,hi,_,hj,ne,e,?_,?_⟩
  · intro h
    simp [delta_eq,h] at diff
  · intro h
    simp [delta_eq,h] at diff

lemma positiveSlot {U V W Z : Finset ℕ} {r s : ℕ} (hu : U ⊆ A) (hv : V ⊆ A)
    (hw : W ⊆ A) (hz : Z ⊆ A) (hx : x ∈ U) (hy : y ∈ V)
    (ax : x % 3 = r) (ay : y % 3 = r) (h : poly U false r * poly V true r =
      poly W false s * poly Z true s) :
    ∃ i ∈ A, ∃ j ∈ A, lift x + loc true y = lift i + loc true j ∧
      i % 3 = s ∧ j % 3 = s := by
  rw [← tagged hu, ← tagged hv, ← tagged hw, ← tagged hz] at h
  have e := congrArg (fun P : ℤ[X] => P.coeff (lift x + loc true y)) h
  simp only [lin_coeff] at e
  have pos : 0 < ∑ z ∈ A ×ˢ A,
      if lift x + loc true y = lift z.1 + loc true z.2 then tag U r z.1 * tag V r z.2 else 0 := by
    apply sum_pos'
    · intro a _
      split
      · exact mul_nonneg (by unfold tag; split <;> decide) (by unfold tag; split <;> decide)
      · exact le_rfl
    · refine ⟨(x,y),mem_product.mpr ⟨hu hx,hv hy⟩,?_⟩
      simp [tag,hx,hy,ax,ay]
  rw [e] at pos
  have witness : ∃ z ∈ A ×ˢ A,
      0 < (if lift x + loc true y = lift z.1 + loc true z.2 then tag W s z.1 * tag Z s z.2 else 0) := by
    by_contra! he
    exact not_le.mpr pos (sum_nonpos he)
  obtain ⟨⟨i,j⟩,hi,hp⟩ := witness
  obtain ⟨hi,hj⟩ := mem_product.mp hi
  dsimp only at hp
  split at hp
  · rename_i hh
    refine ⟨_,hi,_,hj,hh,?_,?_⟩
    · by_contra h'
      simp [tag,h'] at hp
    · by_contra h'
      simp [tag,h'] at hp
  · exact (lt_irrefl _ hp).elim

lemma flipNeed (H : Pair A S T) (D : Mirror S T) (hx : sig S T x ≠ 0)
    (hy : sig S T y ≠ 0) (hc : x % 3 = y % 3) : FlipSlot A x y := by
  have h : x % 3 ∈ [0,2] := by simpa using H.three _ (sigMem H hx)
  rcases sigCases hx with ⟨a,_⟩|⟨a,_⟩ <;> rcases sigCases hy with ⟨b,_⟩|⟨b,_⟩
  · exact positiveSlot H.left H.left H.right H.right a b rfl hc.symm (D.within _ h)
  · exact positiveSlot H.left H.right H.left H.right a b rfl hc.symm (D.across _ h)
  · exact positiveSlot H.right H.left H.right H.left a b rfl hc.symm (D.reversed _ h)
  · have h' : 2 - x % 3 ∈ [0,2] := by simp at *; omega
    have z := (D.within _ h').symm
    rw [show 2 - (2 - x % 3) = x % 3 by omega] at z
    exact positiveSlot H.right H.right H.left H.left a b rfl hc.symm z

end DN32
end
end

section
namespace DN32
variable {A S T : Finset ℕ} {L : Book} {G : Guide}

structure Field (A S T : Finset ℕ) (L : Book) (G : Guide) : Prop where
  hyp : Pair A S T
  catalogue : Admission A L (address G)
  routes : Routes A G
  line : ∀ x ∈ A, sig S T x ≠ 0 →
    (L (address G (x % 15015))).live.val.testBit (x/15015) = true

def erased (r : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs =>
    let h := if x % 15015 = r then 1 <<< (x/15015) else 0
    h ||| erased r xs

def cleared (a : Shelf) (xs : List ℕ) :=
  a.live.val ^^^ (a.live.val &&& erased a.r xs)

lemma erased_out {j : ℕ} {l : List ℕ} (h : j ∉ l) :
    (erased (j % 15015) l).testBit (j/15015) = false := by
  induction l with
  | nil => simp [erased]
  | cons x xs ih =>
    rw [List.mem_cons,not_or] at h
    rw [erased,Nat.testBit_or,ih h.2,Bool.or_false]
    split
    · rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_false_iff_not]
      omega
    exact Nat.zero_testBit _

def frontAt (L : Book) (G : Guide) (x : ℕ) := L (address G (x % 15015))

lemma fresh (H : Field A S T L G) {l : List ℕ} {x j : ℕ}
    (he : ∀ y ∈ l, sig S T y = 0) (hj : j ∈ A) (hz : sig S T j ≠ 0) (hx : j ≠ x) :
    (cleared (frontAt L G j) (x::l)).testBit (j/15015) = true := by
  have h : j ∉ x::l := by
    rw [List.mem_cons,not_or]
    exact ⟨hx, fun t => hz (he j t)⟩
  rw [cleared,Nat.testBit_xor,Nat.testBit_and]
  unfold frontAt
  rw [(H.catalogue.lookup j hj).2,erased_out h,H.line j hj hz]
  rfl

def avoid (a b s : ℕ) : Bool := a &&& (b >>> s) == 0

lemma avoid_fail {a b i j d : ℕ} (ha : a.testBit i = true) (hb : b.testBit j = true)
    (h : d+i=j) : avoid a b d ≠ true := by
  rw [avoid,ne_eq,beq_iff_eq]
  intro e
  have q := congrArg (fun x : ℕ => x.testBit i) e
  simp [Nat.testBit_and,Nat.testBit_shiftRight,h,ha,hb] at q

def disjointRow (L : Book) (kind h x y : ℕ) (l : List ℕ) (u v : ℕ) : Bool :=
  let a := L u
  let b := L v
  let d := (a.r+h)/15015
  avoid a.up.val b.up.val d ||
    if kind = 2 then false else
    let p := cleared a (x::l)
    let q := cleared b (y::l)
    if kind = 3 then avoid p q d
    else avoid p b.up.val d && avoid a.up.val q d

inductive Context (S T : Finset ℕ) (x y i j : ℕ) : ℕ → Prop
  | ordinary (hi : i ≠ x) (hj : j ≠ y) (hz : sig S T i ≠ 0 ∨ sig S T j ≠ 0) :
      Context S T x y i j 0
  | foreign : Context S T x y i j 2
  | coupled (hi : i ≠ x) (hj : j ≠ y) (hi' : sig S T i ≠ 0) (hj' : sig S T j ≠ 0) :
      Context S T x y i j 3

lemma Context.swap {x y i j r : ℕ} (hs : Context S T x y i j r) : Context S T y x j i r := by
  cases hs with
  | ordinary p q u => exact .ordinary q p u.symm
  | foreign => exact .foreign
  | coupled p q u v => exact .coupled q p v u

lemma forbidRow (H : Field A S T L G) {l : List ℕ} {x y i j h c r : ℕ}
    (he : ∀ z ∈ l, sig S T z = 0) (hi : i ∈ A) (hj : j ∈ A)
    (hc : c=1 ∨ i % 3 = c) (hh : i+h=j) (hs : Context S T x y i j r)
    (hw : visit G false h c (disjointRow L r h x y l) = true) : False := by
  have a := visit_ok H.routes hi hj (add := false) hh hc hw
  have ui := (H.catalogue.view hi).1
  have uj := (H.catalogue.view hj).1
  have d : (i % 15015+h)/15015+i/15015 = j/15015 := by omega
  simp only [disjointRow,(H.catalogue.lookup _ hi).2,Bool.or_eq_true] at a
  rcases a with a|a
  · exact avoid_fail ui uj d a
  cases hs with
  | ordinary pi pj h =>
    have z := Bool.and_eq_true_iff.mp a
    rcases h with h|h
    · exact avoid_fail (fresh H he hi h pi) uj d z.1
    · exact avoid_fail ui (fresh H he hj h pj) d z.2
  | foreign => contradiction
  | coupled pi pj u v => exact avoid_fail (fresh H he hi u pi) (fresh H he hj v pj) d a

def apart (G : Guide) (L : Book) (kind a b x y : ℕ) (l : List ℕ) : Bool :=
  let h := (y+K-x) % K
  visit G false h a (disjointRow L kind h x y l) &&
    visit G false (K-h) b (disjointRow L kind (K-h) y x l)

lemma alignment (H : Grid A) {x y i j : ℕ} {u : Bool}
    (hx : x ∈ A) (hy : y ∈ A) (hi : i ∈ A) (hj : j ∈ A)
    (e : lift x + loc u y = lift i + loc u j) :
    (if u then (y+K-x) % K else (x+y) % K) =
      (if u then (j+K-i) % K else (i+j) % K) := by
  obtain ⟨ax,bx,cx⟩ := geometry H hx
  obtain ⟨ay,by',cy⟩ := geometry H hy
  obtain ⟨ai,bi,ci⟩ := geometry H hi
  obtain ⟨aj,bj,cj⟩ := geometry H hj
  have hx' := H.bound _ hx
  have hy' := H.bound _ hy
  have hi' := H.bound _ hi
  have hj' := H.bound _ hj
  cases u <;> simp only [loc,Bool.false_eq_true,↓reduceIte] at * <;> unfold K at * <;> omega

lemma no_repeat (H : Grid A) {x y i j : ℕ} {u : Bool}
    (hx : x ∈ A) (hy : y ∈ A) (hi : i ∈ A) (hj : j ∈ A) (ne : (i,j) ≠ (x,y))
    (e : lift x + loc u y = lift i + loc u j) : i ≠ x ∧ j ≠ y := by
  have hd := alignment H hx hy hi hj e
  have ax := H.bound _ hx
  have ay := H.bound _ hy
  have ai := H.bound _ hi
  have aj := H.bound _ hj
  simp only [ne_eq,Prod.mk.injEq] at ne
  unfold K at *
  cases u <;> simp only [Bool.false_eq_true,↓reduceIte] at hd <;> omega

lemma dif_way {i j t : ℕ} (hi : i < K) (hj : j < K) (ht : t = (j+K-i) % K) :
    i+t=j ∨ j+(K-t)=i := by
  unfold K at *
  omega

lemma sum_way {i j t : ℕ} (hi : i < K) (hj : j < K) (ht : t = (i+j) % K) :
    i+j=t ∨ i+j=t+K := by
  unfold K at *
  omega

lemma apart_fail (H : Field A S T L G) {l : List ℕ} {x y i j r a b : ℕ}
    (he : ∀ z ∈ l, sig S T z = 0)
    (hx : x ∈ A) (hy : y ∈ A) (hi : i ∈ A) (hj : j ∈ A)
    (hu : a=1 ∨ i % 3 = a) (hv : b=1 ∨ j % 3 = b)
    (e : lift x+loc true y=lift i+loc true j) (hs : Context S T x y i j r)
    (hw : apart G L r a b x y l = true) : False := by
  have hd := alignment (u := true) H.hyp.toGrid hx hy hi hj e
  simp only [↓reduceIte] at hd
  have ai := H.hyp.bound _ hi
  have aj := H.hyp.bound _ hj
  simp only [apart,Bool.and_eq_true] at hw
  obtain ⟨hw₁,hw₂⟩ := hw
  rcases dif_way (t := (y+K-x) % K) ai aj hd with h|h
  · exact forbidRow (h := (y+K-x) % K) H he hi hj hu h hs hw₁
  · exact forbidRow (h := K-((y+K-x) % K)) H he hj hi hv h hs.swap hw₂

def evade (a b d : ℕ) : Bool :=
  (a >>> (d-232220)) &&& (b >>> (232220-d)) == 0

lemma evade_fail {a b i j d : ℕ} (ha : a.testBit i = true)
    (hb : b.testBit (232220-j) = true) (h : i+j=d) (hj : j ≤ 232220) :
    evade a b d ≠ true := by
  rw [evade,ne_eq,beq_iff_eq]
  intro e
  have q := congrArg (fun x : ℕ => x.testBit (i-(d-232220))) e
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,
    show d-232220+(i-(d-232220)) = i by omega,
    show 232220-d+(i-(d-232220)) = 232220-j by omega,
    ha,hb,Nat.zero_testBit] at q
  contradiction

def sumRow (L : Book) (h x : ℕ) (l : List ℕ) (u v : ℕ) : Bool :=
  let a := L u
  let b := L v
  let d := (h-a.r)/15015
  evade a.live.val b.down.val d || evade (cleared a (x::l)) b.down.val d

def oppose (G : Guide) (L : Book) (x y : ℕ) (l : List ℕ) : Bool :=
  let h := (x+y) % K
  visit G true h (x % 3) (sumRow L h x l) &&
    visit G true (h+K) (x % 3) (sumRow L (h+K) x l)

lemma forbidSum (H : Field A S T L G) {l : List ℕ} {x i j h : ℕ}
    (he : ∀ z ∈ l, sig S T z = 0) (hi : i ∈ A) (hj : j ∈ A)
    (hc : i % 3=x % 3) (hh : i+j=h) (hn : i ≠ x) (hz : sig S T i ≠ 0)
    (hw : visit G true h (x % 3) (sumRow L h x l) = true) : False := by
  have ai := H.hyp.bound _ hi
  have aj := H.hyp.bound _ hj
  have a := visit_ok H.routes hi hj (add := true) hh (.inr hc) hw
  have uj := (H.catalogue.view hj).2
  have d : i/15015+j/15015=(h-i % 15015)/15015 := by omega
  have j' : j/15015 ≤ 232220 := by unfold K at aj; omega
  simp only [sumRow,(H.catalogue.lookup _ hi).2,Bool.or_eq_true] at a
  rcases a with a|a
  · exact evade_fail (H.line _ hi hz) uj d j' a
  exact evade_fail (fresh H he hi hz hn) uj d j' a

lemma oppose_fail (H : Field A S T L G) {l : List ℕ} {x y i j : ℕ}
    (he : ∀ z ∈ l, sig S T z = 0) (hi : i ∈ A) (hj : j ∈ A)
    (hc : i % 3=x % 3) (hh : (x+y) % K=(i+j) % K) (hn : i ≠ x) (hz : sig S T i ≠ 0)
    (hw : oppose G L x y l = true) : False := by
  have ai := H.hyp.bound _ hi
  have aj := H.hyp.bound _ hj
  simp only [oppose,Bool.and_eq_true] at hw
  obtain ⟨hw₁,hw₂⟩ := hw
  rcases sum_way (t := (x+y) % K) ai aj hh with h|h
  · exact forbidSum (h := (x+y) % K) H he hi hj hc h hn hz hw₁
  · exact forbidSum (h := (x+y) % K+K) H he hi hj hc h hn hz hw₂

end DN32
end

section
namespace DN32
variable {A S T : Finset ℕ} {L : Book} {G : Guide}

def clashed (G : Guide) (L : Book) (rev opposite flip : Bool) (x y : ℕ) (l : List ℕ) : Bool :=
  if rev && x % 3 == y % 3 then
    if flip then apart G L 2 (2-x % 3) (2-x % 3) x y l
    else apart G L 3 1 1 x y l
  else if opposite then
    !rev && (x % 3 != y % 3) && oppose G L x y l && oppose G L y x l
  else apart G L 0 (x % 3) (y % 3) x y l

def orientation (rev : Bool) (S T : Finset ℕ) := if rev then Mirror S T else Direct S T

lemma clash_sound (H : Field A S T L G) {x y : ℕ} {l : List ℕ}
    {rev opposite flip : Bool} (H₀ : orientation rev S T)
    (he : ∀ a ∈ l, sig S T a = 0)
    (hx : sig S T x ≠ 0) (hy : sig S T y ≠ 0)
    (hp : sig S T y = if opposite then -sig S T x else sig S T x)
    (hw : clashed G L rev opposite flip x y l = true) : False := by
  have ax := sigMem H.hyp hx
  have ay := sigMem H.hyp hy
  have az := H.hyp.toGrid
  rw [clashed] at hw
  split at hw
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    have ho : Mirror S T := by simpa only [orientation,h.1,↓reduceIte] using H₀
    split at hw
    · obtain ⟨i,hi,j,hj,e,ai,aj⟩ := flipNeed H.hyp ho hx hy h.2
      exact apart_fail H he ax ay hi hj (.inr ai) (.inr aj) e .foreign hw
    · obtain ⟨i,hi,j,hj,hn,e,pi,pj⟩ := signedNeed H.hyp ho hx hy h.2
      obtain ⟨ni,nj⟩ := no_repeat az ax ay hi hj hn e
      exact apart_fail H he ax ay hi hj (.inl rfl) (.inl rfl) e (.coupled ni nj pi pj) hw
  · rename_i h
    split at hw
    · rename_i hsign
      simp only [Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at hw
      have ho : Direct S T := by
        simpa only [orientation,hw.1.1.1,Bool.false_eq_true,↓reduceIte] using H₀
      rw [ite_eq_left hsign] at hp
      obtain ⟨i,hi,j,hj,ne,e,ai,aj,hh⟩ := addNeed H.hyp ho hx hp hw.1.1.2
      have heq := alignment (u := false) az ax ay hi hj e
      simp only [Bool.false_eq_true,↓reduceIte] at heq
      obtain ⟨ni,nj⟩ := no_repeat az ax ay hi hj ne e
      rcases hh with pi|pj
      · exact oppose_fail H he hi hj ai heq ni pi hw.1.2
      · have ee : (y+x) % K=(j+i) % K := by rw [Nat.add_comm y x,Nat.add_comm j i]; exact heq
        exact oppose_fail H he hj hi aj ee nj pj hw.2
    · rename_i hsign
      rw [ite_eq_right hsign] at hp
      have ux : x % 3 ∈ [0,2] := by simpa using az.three _ ax
      have uy : y % 3 ∈ [0,2] := by simpa using az.three _ ay
      have q : poly S false (x % 3) * poly S true (y % 3) =
          poly T false (x % 3) * poly T true (y % 3) := by
        cases rev
        · have t : Direct S T := H₀
          exact t.dif _ ux _ uy
        · have t : Mirror S T := H₀
          exact t.dif _ ux _ uy (by simpa using h)
      obtain ⟨i,hi,j,hj,ne,e,ai,aj,hh⟩ := sameNeed H.hyp hx hp q
      obtain ⟨ni,nj⟩ := no_repeat az ax ay hi hj ne e
      exact apart_fail H he ax ay hi hj (.inr ai) (.inr aj) e (.ordinary ni nj hh) hw

def weight (L : Book) (S T : Finset ℕ) (x : ℕ) : ℤ :=
  if keyed L x then sig S T (point L x) else 0

lemma weight_value {x : ℕ} (h : weight L S T x ≠ 0) :
    keyed L x = true ∧ weight L S T x = sig S T (point L x) := by
  unfold weight at *
  split at h
  · rename_i e
    exact ⟨e,ite_eq_left e⟩
  contradiction

def closing (G : Guide) (L : Book) (rev : Bool) (k : ℕ) (s : State) (w : ℕ) : Option ℕ :=
  match s[w % 64]?, s[(w >>> 6) % 64]? with
  | some a,some b =>
    let cnt := (w >>> 13) % 16
    let l := unpack cnt (w >>> 17)
    if l.all (fun c => keyed L c && decide (order L rev c < k)) &&
      clashed G L rev (a.2 != b.2) (w.testBit 12) (point L a.1) (point L b.1) (l.map (point L))
    then some (w >>> (17+19*cnt)) else none
  | _,_ => none

lemma unitValue {b t : Bool} {x : ℕ}
    (he : polar b (weight L S T) x = side t) :
    sig S T (point L x) ≠ 0 ∧ polar b (fun j => sig S T (point L j)) x = side t := by
  have hn : weight L S T x ≠ 0 := by
    intro h
    cases b <;> cases t <;> simp [polar,side,h] at he
  have h := (weight_value hn).2
  rw [h] at hn
  refine ⟨hn,?_⟩
  simpa only [polar,h] using he

lemma noClash (H : Field A S T L G) {D : Ledger} {n : ℕ} {rev : Bool}
    (H₀ : orientation rev S T) :
    SoundClose (activeMachine L D n rev (closing G L rev)) (weight L S T) := by
  intro k prior b s hs w r h
  change closing G L rev k s w = some r at h
  rw [closing] at h
  split at h
  · rename_i x y ha hb
    dsimp only at h
    split at h
    · rename_i t
      obtain ⟨hx,hc⟩ := Bool.and_eq_true_iff.mp t
      have p := hs x (List.mem_of_getElem? ha)
      have q := hs y (List.mem_of_getElem? hb)
      obtain ⟨vx,px⟩ := unitValue p
      obtain ⟨vy,py⟩ := unitValue q
      refine clash_sound H H₀ ?_ vx vy ?_ hc
      · intro j hj
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
        have e := List.all_eq_true.mp hx _ hu
        rw [Bool.and_eq_true,decide_eq_true_eq] at e
        have t' := prior _ e.2
        simpa only [weight,e.1,↓reduceIte] using t'
      · cases a : x.2 <;> cases c : y.2 <;> cases b <;>
          simp [polar,side,a,c] at px py ⊢ <;> omega
    contradiction
  contradiction

end DN32
end

section
namespace DN32
variable {A S T : Finset ℕ} {L : Book} {G : Guide} {D : Ledger} {n : ℕ}

def rowCheck (L : Book) (G : Guide) (word r : ℕ) : Bool :=
  !(word.testBit r) ||
   ((address G r < 1280) && ((L (address G r)).r == r) &&
    G.permit.testBit (r % 1001) && G.mirror.testBit ((1001-r % 1001) % 1001) &&
    (r % 3 == 0 || r % 3 == 2) && (r % 5 == 3 || r % 5 == 4))

def drawer (L : Book) (front : ℕ → ℕ) (i : ℕ) :=
  ∃ n w, inspected (L i) (front (L i).r) n w = true

structure Supply (A : Finset ℕ) (L : Book) (G : Guide) : Prop where
  admission : Admission A L (address G)
  routes : Routes A G

structure Sieve (A : Finset ℕ) (word : ℕ) (front : ℕ → ℕ) : Prop where
  pass : ∀ j ∈ A, word.testBit (j % 15015) = true ∧ (front (j % 15015)).testBit (j/15015) = true
  honest : ∀ j ∈ A, ∀ c, rejects j c ≠ true

lemma supply_ok {word : ℕ} {front : ℕ → ℕ} (H : Sieve A word front)
    (a : through (drawer L front) 0 1280)
    (b : through (fun r => rowCheck L G word r = true) 0 15015)
    (d : ∀ rev, through (fun s => stripCheck G rev s = true) 0 1001) :
    Supply A L G := by
  have step (j : ℕ) (hj : j ∈ A) :
      address G (j % 15015) < 1280 ∧ (L (address G (j % 15015))).r = j % 15015 ∧
      G.permit.testBit (j % 1001) = true ∧
      G.mirror.testBit ((1001-j % 1001) % 1001) = true ∧
      (j % 3 = 0 ∨ j % 3 = 2) ∧ (j % 5 = 3 ∨ j % 5 = 4) := by
    have f := b (j % 15015) (Nat.zero_le _) (by omega)
    simp only [rowCheck,(H.pass _ hj).1,Bool.not_true,Bool.false_or,Bool.and_eq_true,
      Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
      show j % 15015 % 1001=j % 1001 by omega,show j % 15015 % 3=j % 3 by omega,
      show j % 15015 % 5=j % 5 by omega] at f
    exact ⟨f.1.1.1.1.1,f.1.1.1.1.2,f.1.1.1.2,f.1.1.2,f.1.2,f.2⟩
  refine ⟨catalogue ?_ ?_,?_⟩
  · exact fun j hj => ⟨(step j hj).1,(step j hj).2.1⟩
  · intro j hj
    have aux := step j hj
    obtain ⟨k,w,ok⟩ := a _ (Nat.zero_le _) aux.1
    rw [aux.2.1] at ok
    exact findSlot (H.honest _ hj) aux.2.1 (H.pass _ hj).2 ok
  · exact ⟨fun j hj => ⟨(step j hj).2.2.1,(step j hj).2.2.2.1⟩,
      fun rev s hs => d rev s (Nat.zero_le _) hs,
      fun j hj => (step j hj).2.2.2.2.1,
      fun j hj => (step j hj).2.2.2.2.2⟩

lemma recorded {d a : ℕ} {u : List ℕ} (h : checks L d a u = true) :
    ∀ i ∈ u, keyed L i = true := by
  induction u generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [checks,Bool.and_eq_true] at h
    exact List.forall_mem_cons.mpr ⟨h.1.1.1,ih h.2⟩

lemma makeBalanced (hc : through (fun i => eligible L (D i) = true) 0 n)
    (hs : ∀ i < n, (((D i).coords L).map (sig S T)).sum = 0) :
    Balanced L D n (weight L S T) := by
  refine ⟨fun _ h => (weight_value h).1,?_,?_⟩
  · intro i
    unfold weight sig
    split_ifs <;> omega
  · intro i hi
    have hx := recorded (Bool.and_eq_true_iff.mp (hc _ (Nat.zero_le _) hi)).2
    have h : (D i).ids.map (weight L S T) = ((D i).coords L).map (sig S T) := by
      rw [Ticket.coords,List.map_map]
      exact List.map_congr_left fun x hy => by simp [weight,hx x hy]
    rw [h,hs i hi]

lemma makeField (U : Supply A L G) (H : Pair A S T)
    (hh : ∀ x, rank L false x < 32 → weight L S T x = 0) :
    Field A S T L G := by
  refine ⟨H,U.admission,U.routes,?_⟩
  intro j hj hz
  apply U.admission.visible hj
  intro x hx e
  by_contra! h
  have t := hh x h
  exact hz (by simpa [weight,hx,e] using t)

def late (L : Book) (D : Ledger) (n : ℕ) (G : Guide) (rev : Bool) :=
  activeMachine L D n rev (closing G L rev)

def kept (L : Book) (rev : Bool) (xs : List ℕ) : List ℕ :=
  xs.filter fun x => decide (ceiling rev ≤ order L rev x)

def joined (D : Ledger) (xs : List ℕ) : List ℕ := xs.flatMap fun i => (D i).ids

def place (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y::ys => if x ≤ y then x :: y :: ys else y :: place x ys

def arrange : List ℕ → List ℕ
  | [] => []
  | x::xs => place x (arrange xs)

def compareLists (xs ys : List ℕ) : Bool := arrange xs == arrange ys

lemma sum_place (z : ℕ → ℤ) (x : ℕ) (xs : List ℕ) :
    ((place x xs).map z).sum = z x + (xs.map z).sum := by
  induction xs with
  | nil => simp [place]
  | cons y ys ih =>
    rw [place]
    split
    · rfl
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,add_left_comm]

lemma sum_arrange (z : ℕ → ℤ) (xs : List ℕ) :
    ((arrange xs).map z).sum = (xs.map z).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [arrange,sum_place,ih,List.map_cons,List.sum_cons]

def reconcile (L : Book) (D : Ledger) (n : ℕ) (rev : Bool)
    (ps ms plus minus : List ℕ) : Bool :=
  (plus.all fun i => decide (i < n)) && (minus.all fun i => decide (i < n)) &&
  compareLists (kept L rev (ps ++ joined D minus)) (kept L rev (ms ++ joined D plus))

lemma equalSum {x y : List ℕ} (h : compareLists x y = true) (z : ℕ → ℤ) :
    (x.map z).sum = (y.map z).sum := by
  rw [compareLists,beq_iff_eq] at h
  rw [← sum_arrange z x,← sum_arrange z y,h]

lemma kept_sum {z : ℕ → ℤ} {rev : Bool}
    (h : ∀ x, order L rev x < ceiling rev → z x = 0) (xs : List ℕ) :
    ((kept L rev xs).map z).sum = (xs.map z).sum := by
  unfold kept
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    split
    · rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih]
    · rename_i hh
      rw [decide_eq_true_eq,not_le] at hh
      rw [List.map_cons,List.sum_cons,h _ hh,zero_add,ih]

lemma joined_sum {z : ℕ → ℤ} {xs : List ℕ} (H : Balanced L D n z)
    (h : (xs.all fun i => decide (i < n)) = true) : ((joined D xs).map z).sum = 0 := by
  unfold joined
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.flatMap_cons,List.map_append,List.sum_append,H.sum x h.1,ih h.2,add_zero]

lemma reconcile_ok {z : ℕ → ℤ} {rev : Bool} {ps ms plus minus : List ℕ}
    (H : Balanced L D n z) (h : ∀ x, order L rev x < ceiling rev → z x = 0)
    (hr : reconcile L D n rev ps ms plus minus = true) :
    (ps.map z).sum = (ms.map z).sum := by
  simp only [reconcile,Bool.and_eq_true] at hr
  have t := equalSum hr.2 z
  rw [kept_sum h,kept_sum h,List.map_append,List.map_append,List.sum_append,List.sum_append,
    joined_sum H hr.1.2,joined_sum H hr.1.1,add_zero,add_zero] at t
  exact t

def ready (L : Book) (D : Ledger) (n : ℕ) (G : Guide) (rev : Bool) :=
  through (chapter L (late L D n G rev) (selected L rev)) 0 1280

lemma balancedCost (U : Supply A L G) (H : Pair A S T)
    (E : Balanced L D n (weight L S T))
    (p : through (chapter L (initial L D n) (pinned L)) 0 1280)
    (s : ∀ rev, ready L D n G rev)
    (ps ms : List ℕ) (c : ∀ rev, ∃ plus minus, reconcile L D n rev ps ms plus minus = true) :
    (ps.map (weight L S T)).sum = (ms.map (weight L S T)).sum := by
  have base := shrinkFirst E p
  have F := makeField U H base
  have useIt (rev : Bool) (h : orientation rev S T) :
      (ps.map (weight L S T)).sum = (ms.map (weight L S T)).sum := by
    obtain ⟨a,b,r⟩ := c rev
    exact reconcile_ok E (shrinkLate E base (noClash F h) (s _)) r
  rcases branches H with h|h
  · exact useIt false h
  exact useIt true h

end DN32
end

section
namespace DN32

lemma sole {P : ℕ → Prop} {x : ℕ} (h : P x) : through P x (x+1) := by
  intro i hi hj
  rw [show i = x by omega]
  exact h

lemma singleDrawer {L : Book} {front : ℕ → ℕ} {i : ℕ} (n w : ℕ)
    (h : inspected (L i) (front (L i).r) n w = true) :
    through (drawer L front) i (i+1) :=
  sole (P := drawer L front) ⟨n,w,h⟩

def jobs (L : Book) (D : Ledger) (n : ℕ) (G : Guide) (i : ℕ) : Prop :=
  chapter L (initial L D n) (pinned L) i ∧
   chapter L (late L D n G false) (selected L false) i ∧
   chapter L (late L D n G true) (selected L true) i

def warrant (L : Book) (D : Ledger) (n : ℕ) (G : Guide) (x : ℕ) : Prop :=
  keyed L x = true →
   (pinned L x = true → challenge (initial L D n) x) ∧
   (selected L false x = true → challenge (late L D n G false) x) ∧
   (selected L true x = true → challenge (late L D n G true) x)

def phaseOK (L : Book) (D : Ledger) (n : ℕ) (G : Guide) (lo hi p a b : ℕ) : Bool :=
  program (initial L D n) (fun x => keyed L x && pinned L x) (hi-lo) lo p &&
  program (late L D n G false) (fun x => keyed L x && selected L false x) (hi-lo) lo a &&
  program (late L D n G true) (fun x => keyed L x && selected L true x) (hi-lo) lo b

lemma phase {L : Book} {D : Ledger} {n : ℕ} {G : Guide} {lo hi : ℕ} (p a b : ℕ)
    (h : phaseOK L D n G lo hi p a b = true) :
    through (warrant L D n G) lo hi := by
  simp only [phaseOK,Bool.and_eq_true] at h
  intro x hx hy
  have h₀ : x-lo < hi-lo := by omega
  have u := program_sound h.1.1 (x-lo) h₀
  have v := program_sound h.1.2 (x-lo) h₀
  have w := program_sound h.2 (x-lo) h₀
  rw [Nat.add_sub_of_le hx] at u v w
  intro hp
  exact ⟨fun t => u (Bool.and_eq_true_iff.mpr ⟨hp,t⟩),
    fun t => v (Bool.and_eq_true_iff.mpr ⟨hp,t⟩),
    fun t => w (Bool.and_eq_true_iff.mpr ⟨hp,t⟩)⟩

lemma roll {L : Book} {D : Ledger} {n : ℕ} {G : Guide} {front : ℕ → ℕ}
    (hc : through (drawer L front) 0 1280)
    (h : through (warrant L (fixLedger D) n G) 0 327680) :
    through (jobs L D n G) 0 1280 := by
  rw [fixLedger_eq] at h
  intro i hi hj
  obtain ⟨m,w,hm⟩ := hc i hi hj
  have h₀ : (L i).n ≤ 256 := of_decide_eq_true (Bool.and_eq_true_iff.mp hm).1
  have ok (j : ℕ) (hj' : j < (L i).n) :=
    h (256*i+j) (Nat.zero_le _) (by omega)
      (by simp only [keyed,Bool.and_eq_true,decide_eq_true_eq,
          show (256*i+j)/256=i by omega, show (256*i+j) % 256=j by omega]
          exact ⟨hj,hj'⟩)
  exact ⟨fun j h' => (ok j h').1,fun j h' => (ok j h').2.1,fun j h' => (ok j h').2.2⟩


structure Piece (P : ℕ → Prop) (lo hi : ℕ) : Type where
  valid : through P lo hi

def link {P : ℕ → Prop} {lo mid hi : ℕ}
    (a : Piece P lo mid) (b : Piece P mid hi) : Piece P lo hi :=
  ⟨a.valid.join b.valid⟩

def checkedDrawer {L : Book} {front : ℕ → ℕ} {i : ℕ} (n w : ℕ)
    (h : inspected (L i) (front (L i).r) n w = true) :
    Piece (drawer L front) i (i+1) :=
  ⟨singleDrawer n w h⟩

def checkedJob {L : Book} {D : Ledger} {n : ℕ} {G : Guide} {lo hi : ℕ} (p a b : ℕ)
    (h : phaseOK L D n G lo hi p a b = true) : Piece (warrant L D n G) lo hi :=
  ⟨phase p a b h⟩

def checkedRange (f : ℕ → Bool) (i n : ℕ)
    (h : scan f n i = true) : Piece (fun j => f j = true) i (i+n) :=
  ⟨scan_ok h⟩

def rewards : List ℕ := [3017106918,3026398274,3068664744,3104715213,3125554089,
  3131935959,3191292143,3197595809,3251560233,3260450529,3311913903,
  3327801659,3348382343,3349562388,3375163584]

def charges : List ℕ := [128714429,248669423,688250399,1044418559,1993661154,
  2146721189,2188933758,2781109739,3112563834,3164091663]

def account (f : ℕ → ℤ) : ℤ := (rewards.map f).sum - (charges.map f).sum

def matchesKeys (L : Book) (ps ms : List ℕ) : Bool :=
  ps.all (keyed L) && ms.all (keyed L) &&
    (ps.map (point L) == rewards) && (ms.map (point L) == charges)

lemma weights {L : Book} {ps : List ℕ} (h : ps.all (keyed L) = true) (S T : Finset ℕ) :
    ps.map (weight L S T) = (ps.map (point L)).map (sig S T) := by
  rw [List.map_map]
  refine List.map_congr_left fun x hx => ?_
  simp [weight,List.all_eq_true.mp h x hx]

variable {A S T : Finset ℕ} {L : Book} {n : ℕ} {G : Guide}

structure Checked (L : Book) (R : Rack L 0 n) (G : Guide)
    (word : ℕ) (front : ℕ → ℕ) : Prop where
  map : through (fun r => rowCheck L G word r = true) 0 15015
  cases : ∀ rev, through (fun s => stripCheck G rev s = true) 0 1001
  clear : through (drawer L front) 0 1280
  power : ∃ u, certified R.batch (crop L) u = true
  trace : through (jobs L R.table n G) 0 1280
  cancel : ∃ ps ms, matchesKeys L ps ms = true ∧
    ∀ rev, ∃ plus minus, reconcile L R.table n rev ps ms plus minus = true

lemma useCertificate {R : Rack L 0 n} {front : ℕ → ℕ} {word : ℕ}
    (cert : Checked L R G word front)
    (sv : Sieve A word front)
    (bound : ∀ j ∈ A, j < K)
    (s : S ⊆ A) (t : T ⊆ A)
    (corr : ∀ h ∈ Finset.range K, auto S h = auto T h)
    (degree : ∀ g, Complete A L g → ((g.coords L).map (sig S T)).sum = 0) :
    account (sig S T) = 0 := by
  have U := supply_ok sv cert.clear cert.map cert.cases
  have H : Pair A S T := ⟨⟨bound,U.routes.three,U.routes.five⟩,s,t,corr⟩
  obtain ⟨u,hu⟩ := cert.power
  rw [crop_total] at hu
  have E : Balanced L R.table n (weight L S T) := makeBalanced R.valid fun i hi =>
    degree _ (completeness U.admission hu (R.valid i (Nat.zero_le _) hi)
      (R.values.2 i (Nat.zero_le _) hi))
  obtain ⟨ps,ms,hok,hc⟩ := cert.cancel
  have trace : ∀ rev, ready L R.table n G rev := by
    intro rev i hi hj
    cases rev
    · exact (cert.trace i hi hj).2.1
    exact (cert.trace i hi hj).2.2
  have a := balancedCost U H E (fun i hi hj => (cert.trace i hi hj).1) trace ps ms hc
  simp only [matchesKeys,Bool.and_eq_true,beq_iff_eq] at hok
  rw [weights hok.1.1.1,weights hok.1.1.2,hok.1.2,hok.2] at a
  exact sub_eq_zero.mpr a

end DN32
end

section
open Finset
open scoped Classical
noncomputable section
namespace DN32

def soundCell (x : ℕ) : Prop :=
  82990547640 ≤ 4*x ∧ 2*x < 82990547640 ∧ (82990547640-x).Prime ∧
  82990547640 < x.minFac^3 ∧ x.sqrt^2 ≠ x

def tri (j : ℕ) := (Finset.range 3).image (frame j)

lemma rejects_false {j : ℕ} (h : ∀ x ∈ tri j, soundCell x) (c : ℕ) :
    rejects j c ≠ true := by
  have clean (i : ℕ) (hi : i < 3) :=
    h (frame j i) (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
  rw [rejects]
  split
  · intro hh
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
    have z := (clean (c % 3) (by omega)).2.2.1.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hh.2)
    omega
  split
  · intro hh
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
    have z := Nat.minFac_le_of_dvd hh.1.1.1 (Nat.dvd_of_mod_eq_zero hh.1.2)
    exact (not_le.mpr (clean ((c-380000) % 3) (by omega)).2.2.2.1)
      ((Nat.pow_le_pow_left z 3).trans hh.2)
  intro hh
  exact (clean ((c-500000) % 3) (by omega)).2.2.2.2 (beq_iff_eq.mp hh)

lemma hit_grain {d j i : ℕ} (hi : i < 3) (hd : d ∣ frame j i) : d ∣ grain j := by
  apply grain_dvd
  simp only [touches,Bool.or_eq_true,beq_iff_eq]
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
  · exact .inl (.inl (Nat.mod_eq_zero_of_dvd hd))
  · exact .inl (.inr (Nat.mod_eq_zero_of_dvd hd))
  exact .inr (Nat.mod_eq_zero_of_dvd hd)

lemma separated {G : Ticket} (h : rightSize G = true)
    {i u j : ℕ} (hi : i < 3) (hu : u < 3)
    (ha : G.d ∣ frame j i) (hb : G.d ∣ frame j u) : i = u := by
  simp only [rightSize,Bool.and_eq_true,bne_iff_ne] at h
  have forbid (a b : ℕ) (h₁ : a < b) (h₂ : b < 3)
      (h₃ : G.d ∣ frame j a) (h₄ : G.d ∣ frame j b) : False := by
    have p := Nat.dvd_sub h₄ h₃
    rcases show frame j b - frame j a = 6973568802 ∨
      frame j b - frame j a = 13947137604 by unfold frame; omega with e|e
    · rw [e] at p
      exact h.1.2 (Nat.mod_eq_zero_of_dvd p)
    · rw [e] at p
      exact h.2 (Nat.mod_eq_zero_of_dvd p)
  rcases lt_trichotomy i u with l|e|r
  · exact (forbid _ _ l hu ha hb).elim
  · exact e
  exact (forbid _ _ r hi hb ha).elim

lemma exactRead {A : Finset ℕ} {L : Book} {G : Ticket} (h : Complete A L G) :
    ((G.coords L).all (fun j => decide (((tri j).filter fun x => G.d ∣ x).card = 1))) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have ht := h.hit _ hj
  simp only [touches,Bool.or_eq_true,beq_iff_eq] at ht
  obtain ⟨i,hi,hd⟩ : ∃ i < 3, G.d ∣ frame j i := by
    rcases ht with (u|u)|u
    · exact ⟨0,by decide,Nat.dvd_of_mod_eq_zero u⟩
    · exact ⟨1,by decide,Nat.dvd_of_mod_eq_zero u⟩
    exact ⟨2,by decide,Nat.dvd_of_mod_eq_zero u⟩
  apply decide_eq_true
  apply card_eq_one.mpr
  refine ⟨frame j i,?_⟩
  ext x
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨hh,hx⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
    exact congrArg _ (separated h.small (mem_range.mp ha) hi hx hd)
  rintro rfl
  exact ⟨mem_image.mpr ⟨_,mem_range.mpr hi,rfl⟩,hd⟩

lemma enoughSize {G : Ticket} (h : rightSize G = true) : G.d ∈ Icc 1 9218586 := by
  simp only [rightSize,Bool.and_eq_true,decide_eq_true_eq] at h
  exact mem_Icc.mpr ⟨h.1.1.1.le,h.1.1.2⟩

end DN32
namespace DN32
def n : ℕ := 82990547640
def cutoff : ℕ := 9218586

def good (x : ℕ) := n ≤ 4*x ∧ 2*x < n ∧ n < x.minFac^3

def hit (x : ℕ) := ∃ p ∈ Icc 2 x, p.Prime ∧ p ∣ x ∧ n < p^3 ∧ p^5 ≤ n^2

def small : Finset ℕ :=
  (Icc 1 cutoff).filter fun p => p.Prime ∧ n < p^3 ∧ p^5 ≤ n^2

def score (R : Finset ℕ) : ℤ :=
  30*((R.filter hit).card : ℤ) + (R.card : ℤ) - 10*((R.filter fun x => ¬x.Prime).card : ℤ)

lemma upper {p : ℕ} (hp : p^5 ≤ n^2) : p ≤ 100000 := by
  by_contra! h
  have h₁ := Nat.pow_le_pow_left h 5
  exact (not_le.mpr (by decide +kernel : n^2 < 100001^5)) (h₁.trans hp)

def GoodSmall (U : Finset ℕ) :=
  ∀ p, p ∈ U ↔ p ∈ Icc 1 cutoff ∧ p.Prime ∧ n < p^3 ∧ p^5 ≤ n^2
lemma single_hit {U : Finset ℕ} (hu : GoodSmall U) {x : ℕ} (hx : good x) :
    (U.filter fun p => p ∣ x).card = if hit x then 1 else 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := hx
  have hx' : 10000000000 < x := by unfold n at h₀; omega
  split
  · rename_i h
    obtain ⟨p,hp,pp,hpx,hp3,hp5⟩ := h
    have pu := upper hp5
    apply card_eq_one.mpr
    refine ⟨p,?_⟩
    ext q
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hq,hqx⟩
      obtain ⟨_,qp,_,hq5⟩ := (hu _).mp hq
      by_contra hne
      have hco := (Nat.coprime_primes pp qp).mpr (Ne.symm hne)
      obtain ⟨r,hr⟩ := hco.mul_dvd_of_dvd_of_dvd hpx hqx
      have hr' : 2 ≤ r := by
        by_contra! ht
        have hm := Nat.mul_le_mul (Nat.mul_le_mul pu (upper hq5)) (show r ≤ 1 by omega)
        omega
      have hle := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.minFac_le_of_dvd pp.two_le hpx)
          (Nat.minFac_le_of_dvd qp.two_le hqx))
        (Nat.minFac_le_of_dvd hr' (show r ∣ x from ⟨p*q,hr.trans (mul_comm _ _)⟩))
      rw [← pow_two,← pow_succ] at hle
      exact (not_le.mpr h₂) (hle.trans (hr.symm.le.trans (by omega)))
    · rintro rfl
      exact ⟨(hu _).mpr ⟨mem_Icc.mpr ⟨pp.pos,by unfold cutoff; omega⟩,pp,hp3,hp5⟩,hpx⟩
  · rename_i h
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro p hp hpx
    obtain ⟨_,pp,hp3,hp5⟩ := (hu _).mp hp
    exact h ⟨p,mem_Icc.mpr ⟨pp.two_le,Nat.le_of_dvd (by omega) hpx⟩,pp,hpx,hp3,hp5⟩

lemma hit_card {U : Finset ℕ} (hu : GoodSmall U) {R : Finset ℕ} (hR : ∀ x ∈ R, good x) :
    (R.filter hit).card = ∑ p ∈ U, (R.filter fun x => p ∣ x).card := by
  calc
    _ = ∑ x ∈ R, if hit x then 1 else (0:ℕ) := by simp
    _ = ∑ x ∈ R, ∑ p ∈ U, if p ∣ x then 1 else (0:ℕ) := by
      apply sum_congr rfl
      intro x hx
      rw [sum_boole]
      exact (single_hit hu (hR x hx)).symm
    _ = _ := by rw [sum_comm]; simp

lemma score_gap_general {U : Finset ℕ} (hu : GoodSmall U) {R Q : Finset ℕ} (hR : ∀ x ∈ R, good x) (hQ : ∀ x ∈ Q, good x)
    (h : ∀ p ∈ Icc 1 cutoff, (R.filter fun x => p ∣ x).card =
      (Q.filter fun x => p ∣ x).card) :
    score R - score Q =
      10 * (((R.filter Nat.Prime).card : ℤ) - ((Q.filter Nat.Prime).card : ℤ)) := by
  have hs : R.card = Q.card := by simpa using h 1 (mem_Icc.mpr ⟨le_rfl,by decide⟩)
  have he : (R.filter hit).card = (Q.filter hit).card := by
    rw [hit_card hu hR,hit_card hu hQ]
    exact sum_congr rfl fun p hp => h p ((hu _).mp hp).1
  have r := card_filter_add_card_filter_not (s := R) Nat.Prime
  have q := card_filter_add_card_filter_not (s := Q) Nat.Prime
  unfold score
  omega

lemma score_gap {R Q : Finset ℕ} (hR : ∀ x ∈ R, good x) (hQ : ∀ x ∈ Q, good x)
    (h : ∀ p ∈ Icc 1 cutoff, (R.filter fun x => p ∣ x).card =
      (Q.filter fun x => p ∣ x).card) :
    score R - score Q =
      10 * (((R.filter Nat.Prime).card : ℤ) - ((Q.filter Nat.Prime).card : ℤ)) :=
  score_gap_general (U:=small) (fun _ => mem_filter) hR hQ h

end DN32
end
end
