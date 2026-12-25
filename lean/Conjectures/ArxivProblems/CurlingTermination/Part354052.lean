import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3540522
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/354052, Apache-2.0. -/
namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1_H2_R1
namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma carry_fork (p : Passage w A C e f i a g) (d : Passage w A C e f n b m)
    (small : t < g-1) (le : t < m)
    (cp : ∀ k, k < t → selfList w A C g k = selfList w A C m k)
    (no : letters w f (a+1+t) ≠ letters w f (b+1+t))
    (fo : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (nn : f (a+1+t) ≤ e i+j) :
    BreakAt (letters w f (a+1+t)) (letters w f (b+1+t)) (e i+j-f (a+1+t)) := by
  have eq := (h.write_same (a:=a+1) (b:=b+1) t (by
    intro k l
    rw [p.self _ (by omega),d.self _ (by omega),cp _ l])).1
  rw [h.cross_pos p.start,h.cross_pos d.start] at eq
  have pre : Block w w (f (a+1+t)) (f (b+1+t)) (e i+j-f (a+1+t)) := by
    intro k l r
    have := (h.within p (i:=a+1+t) (by omega) (by omega)).1
    have u := fo.common.flip (f (a+1+t)-e i+k) (by omega) (by omega)
    rwa [show e i+(f (a+1+t)-e i+k) = f (a+1+t)+k by omega,
      show e n+(f (a+1+t)-e i+k) = f (b+1+t)+k by omega] at u
  refine break_lit (by omega)
    (prefix_impossible (h.trace.step _) (h.trace.step _) h.layout.best.left no pre)
    (prefix_impossible (h.trace.step _) (h.trace.step _) h.layout.best.left (Ne.symm no) pre.flip)
    ?_ ?_ pre
  · rw [show f (a+1+t)+(e i+j-f (a+1+t)) = e i+j by omega,fo.low]
  rw [show f (b+1+t)+(e i+j-f (a+1+t)) = e n+j by omega,fo.high]
lemma dif_step (p : Passage w A C e f i a (countOf w A C S (weight e i)))
    (d : Passage w A C e f n b (countOf w A C S (weight e n)))
    (r : RiseAt w A C S z (weight e i)) (lt : weight e n < weight e i)
    (fo : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (eq : countOf w A C S (weight e i) = t+countOf w A C S z+2)
    (le : t < countOf w A C S (weight e n))
    (cp : ∀ k, k < t → token w A C S (weight e i) k = token w A C S (weight e n) k) :
    letters w f (a+1+t) ≠ letters w f (b+1+t) := by
  intro same
  by_cases end_ : t+1 = countOf w A C S (weight e n)
  · have := h.cross_same d.stop p.start
    rw [←end_,show b+(t+1) = b+1+t by omega] at this
    exact h.middle p (by omega) (by omega) (same.trans this)
  apply h.no_more r lt fo (by omega) (by omega)
  intro k l
  rcases show k < t ∨ k = t by omega with small|sameK
  · exact cp _ small
  subst k
  rw [p.self _ (by omega),d.self _ (by omega)] at same
  exact same
lemma boundK (cp : SuffixAt w f O X k) : k < X.1+A.len := by
  obtain ⟨i,n,l,r,d⟩ := cp.proof
  have u := (h.limit_letters (i:=i) (n:=n) (by rw [l,r]; exact cp.ne) d.copy).2
  rwa [litSize r] at u
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma into_step (p : Passage w A C e f i a (countOf w A C S (weight e i)))
    (tag : weight e b = z)
    (eq : countOf w A C S (weight e i) = t+countOf w A C S z+2)
    (cost : SuffixAt w f O (incoming w A C S z)
      (S.span+((weight e i:ℤ)-j-(z:ℤ)))) :
    f (a+1+t) < e i+j ∧
    incoming w A C S z = letters w f (a+1+t+1) ∧
    S.span+((weight e i:ℤ)-j-(z:ℤ)) = f (a+1+t+1+1)-(e i+j) := by
  have hp : 0 < countOf w A C S z := by rw [←tag]; exact h.count_pos _
  have diff := h.pass_depth p (i:=a+1+t+1+1) (b:=b) (by omega) (by omega) (by rw [tag]; omega)
  rw [tag] at diff
  have := h.val i
  have inc : incoming w A C S z = letters w f (a+1+t+1) := by
    rw [show a+1+t+1 = a+1+(t+1) by omega,p.self _ (by omega),incoming_eq (z:=weight e i) (by omega),
      show countOf w A C S (weight e i)-countOf w A C S z-1 = t+1 by omega]
  have up := h.boundK cost
  rw [inc] at up
  change S.span+((weight e i:ℤ)-j-(z:ℤ)) < f (a+1+t+1+1)-f (a+1+t+1)+A.len at up
  have v := h.trace.step (a+1+t)
  have := h.layout.best.left.distance v.start v.hit v.later
  exact ⟨by omega,inc,by omega⟩
lemma turn_step (row : BaseRow w C e B M z m) (r : RiseAt w A C S z m)
    (d : SplitAt w C e m z n i b j) (lt : weight e n < m)
    (gate : Gate w C f O) (eq : countOf w A C S m = t+countOf w A C S z+2)
    (two : binary w A C X Y (countOf w A C S m)) :
    ∃ V k, (V = O ∨ V = X ∨ V = Y) ∧ BreakAt (token w A C S m t) V k ∧
      Charge w f A.len (token w A C S m t) (incoming w A C S z) O k 1 := by
  obtain ⟨c,a,mc,p,_⟩ := h.latePass row.maximum
  obtain ⟨u,v,nu,q,_⟩ := h.latePass (row.present n)
  have fo := h.moveFork d.fork nu.symm (d.base.trans mc.symm)
  have le : countOf w A C S (weight e n) < countOf w A C S m := by
    rw [←mc,h.count_lt,mc]; exact lt
  obtain ⟨room,same⟩ := h.key_agree d
  rw [show countOf w A C S m-countOf w A C S z-2 = t by omega] at room same
  have pos := r.pos
  have no : letters w f (a+1+t) ≠ letters w f (v+1+t) := by
    have p' := p
    have q' := q
    rw [←mc] at p' r eq same
    rw [←nu] at q' room same
    exact h.dif_step p' q' r (by rw [nu,mc]; exact lt) fo eq room same
  have zt := h.fullK gate d row.minimum
  have p' := p
  rw [←mc] at p' eq zt
  obtain ⟨nn,inc,origin⟩ := h.into_step p' d.source eq zt
  rw [mc] at eq zt origin
  have br := h.carry_fork p q (t:=t) (by omega) room same no fo nn.le
  rw [p.self _ (by omega)] at br
  refine ⟨_,_,?_,br,Or.inr ⟨rfl,?_⟩,?_⟩
  · by_cases ed : t+1 = countOf w A C S (weight e n)
    · left
      rw [show v+1+t = v+countOf w A C S (weight e n) by omega,h.gate_label gate q.stop]
    right
    rw [q.self _ (by omega)]
    exact two.take le.le _ (by omega)
  · unfold token
    rw [←p.self _ (by omega)]
    change f (a+1+t+1)-f (a+1+t)-(e c+j-f (a+1+t)) < A.len
    have u := h.boundK zt
    rw [inc,origin] at u
    change f (a+1+t+1+1)-(e c+j) < f (a+1+t+1+1)-f (a+1+t+1)+A.len at u
    omega
  have id : Amount (token w A C S m t) (incoming w A C S z) (e c+j-f (a+1+t)) 1 =
      S.span+((m:ℤ)-j-(z:ℤ)) := by
    unfold token
    rw [←p.self _ (by omega),inc,origin]
    change f (a+1+t+1)-f (a+1+t)-(e c+j-f (a+1+t))+(f (a+1+t+1+1)-f (a+1+t+1)) = _
    omega
  rwa [id]
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
lemma binary_of_two (all : TwoSelf w A C S m)
    (l : a < countOf w A C S m-1) (r : b < countOf w A C S m-1)
    (x : token w A C S m a = X) (y : token w A C S m b = Y) (ne : X ≠ Y) :
    binary w A C X Y (countOf w A C S m) := by
  obtain ⟨l₁,l₂,t⟩ := all
  have p := t _ l
  have q := t _ r
  unfold token at x y
  rw [x] at p
  rw [y] at q
  intro i h
  have := t _ h
  grind

structure Turn (w : Line) (A C : Marker) (S : Row) (f : ℕ → ℤ)
    (z m t : ℕ) (O X Y : ℤ × Line) (j k : ℤ) : Prop where
  gate : Gate w C f O
  pos : 1 < countOf w A C S z
  size : countOf w A C S m = t+countOf w A C S z+2
  small : BreakAt X O k
  big : BreakAt O Y j
  two : binary w A C X Y (countOf w A C S m)
  first : token w A C S z 0 = X
  next : token w A C S m (countOf w A C S z-1) = Y
  lower : token w A C S m t = X
  upper : incoming w A C S z = Y
  co : SuffixAt w f O Y (O.1-j)
  bill : Charge w f A.len X Y O k 1
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma turn_bill {O' V : ℤ × Line} (hit : Known w f X) (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (v : Z = X ∨ Z = Y) (co : SuffixAt w f O O' (O.1-j))
    (br : V = O ∨ V = X ∨ V = Y) (cmp : BreakAt Z V d)
    (bill : Charge w f A.len Z O' O d 1) :
    Z = X ∧ Charge w f A.len X O' O k 1 := by
  have l := lo.chain hi
  rcases v with rfl|rfl
  · refine ⟨rfl,?_⟩
    rcases br with rfl|rfl|rfl
    · rwa [←cmp.unique lo]
    · exact (digit_ne cmp.less rfl).elim
    have same := cmp.unique l.2
    by_cases le : j ≤ k
    · have eq : d = j := by omega
      rw [eq] at bill
      exact (h.no_partial_high hit lo le co bill).elim
    rwa [← show d = k by omega]
  rcases br with rfl|rfl|rfl
  · exact (cmp.anti hi).elim
  · exact (cmp.anti l.2).elim
  exact (digit_ne cmp.less rfl).elim
lemma lower_triple (seen : ∃ i, weight e i = m)
    (pos : 1 < countOf w A C S z) (sz : countOf w A C S m = t+countOf w A C S z+2)
    (start : token w A C S z 0 = X) (low : token w A C S m t = X)
    (two : binary w A C X Y (countOf w A C S m)) :
    incoming w A C S z = Y := by
  rw [incoming_eq (z:=m) (by omega),
    show countOf w A C S m-countOf w A C S z-1 = t+1 by omega]
  refine (two _ (by omega)).resolve_left ?_
  intro bad
  unfold token at start low
  rw [self_shift (z:=countOf w A C S m) (by omega),
    show 0+(countOf w A C S m-countOf w A C S z) = t+2 by omega] at start
  obtain ⟨i,tag⟩ := seen
  have free := h.free i
  rw [tag] at free
  apply free t 1 (by decide) (by omega)
  intro i l r
  rcases show i = t ∨ i = t+1 by omega with rfl|rfl
  · exact low.trans bad.symm
  exact bad.trans start.symm
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma pay_in (gate : Gate w C f O) (d : FirstPay w C e B z z m) :
    ∃ j, BreakAt O (token w A C S m (countOf w A C S z-1)) j ∧
      SuffixAt w f O (incoming w A C S z) (O.1-j) := by
  obtain ⟨a,_,_,_,_,p,rfl,rfl,_⟩ := d.pay
  exact h.upper_split gate p
lemma make_turn (row : BaseRow w C e B M z m) (up : FirstPay w C e B z z m)
    (big : 1 < countOf w A C S z) (d : SplitAt w C e m z n i b s) (lt : weight e n < m) :
    ∃ t O X Y j k, Turn w A C S f z m t O X Y j k := by
  have r := h.rise_pay up
  obtain ⟨_,wide,all⟩ := (h.full_rise r d lt).resolve_left (lt_irrefl _)
  obtain ⟨O,gate⟩ := h.gate_exists
  obtain ⟨k,lo⟩ := h.first_low gate row.toPreferred row.minimum big
  obtain ⟨j,hi,co⟩ := h.pay_in gate up
  have hit : Known w f (token w A C S z 0) := by
    obtain ⟨u,tag⟩ := row.sample
    rw [←tag] at big ⊢
    exact h.knownA u _ (by omega)
  have same : token w A C S m 0 = token w A C S z 0 := by
    unfold token
    rw [self_shift r.lt.le]
    exact r.per _ (by omega)
  have x := binary_of_two all (by omega : 0 < countOf w A C S m-1)
    (by omega : countOf w A C S z-1 < countOf w A C S m-1) same rfl (digit_ne (lo.chain hi).2.less)
  obtain ⟨t,eq⟩ : ∃ t, countOf w A C S m = t+countOf w A C S z+2 :=
    ⟨countOf w A C S m-countOf w A C S z-2,by omega⟩
  obtain ⟨V,l,br,cmp,bill⟩ := h.turn_step row r d lt gate eq x
  obtain ⟨low,bill'⟩ := h.turn_bill hit lo hi (x t (by omega)) co br cmp bill
  have high := h.lower_triple row.maxSeen big eq rfl low x
  rw [high] at co bill'
  exact ⟨t,O,_,_,j,k,gate,big,eq,lo,hi,x,rfl,rfl,low,high,co,bill'⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
def reattach (H : List ℕ) := H.take (H.length-1) ++ [2,0]
lemma endChecks :
    hasCube (reattach longA) = true ∧ hasCube (reattach longB) = true ∧
    canPay smallA [PJO,PJL] = false ∧ canPay smallB [PJO,PJL] = false := by
  decide +kernel
lemma codes_free (x : binary w A C X Y g) (free : NoCube (selfList w A C g) (g-1))
    (pos : 0 < t) (le : t+n ≤ g) :
    NoCube (fun i => digits w A C X g (t+i)) n := by
  intro a p lp f cp
  apply free (t+a-1) p lp (by omega)
  intro i l r
  have eq := cp (i+1-t) (by omega) (by omega)
  dsimp only at eq
  rw [show t+(i+1-t) = i+1 by omega,show t+(i+1-t+p) = i+p+1 by omega] at eq
  have le₁ : 0 < i+1 := by omega
  have le₂ : 0 < i+p+1 := by omega
  rcases digitAt (w:=w) (X:=X) (A:=A) (C:=C) le₁ (by omega : i+1 < g) with z|z
  · exact ((digitLow le₁ (by omega)).mp z).trans
      ((digitLow le₂ (by omega)).mp (eq.symm.trans z)).symm
  exact (digitHigh x le₁ (by omega) z).trans
    (digitHigh x le₂ (by omega) (eq.symm.trans z)).symm
namespace Turn
variable (r₀ : Turn w A C S f z m t O X Y j k)
include r₀
lemma different : X ≠ Y := digit_ne (r₀.small.chain r₀.big).2.less
lemma inc : token w A C S m (t+1) = Y := by
  have s := r₀.size
  have u := r₀.upper
  rw [incoming_eq (z:=m) (by omega),
    show countOf w A C S m-countOf w A C S z-1 = t+1 by omega] at u
  exact u
lemma attach (l : H.length = countOf w A C S z)
    (p : Occurs (digits w A C X (countOf w A C S z)) H) :
    Occurs (fun i => digits w A C X (countOf w A C S m) (t+1+i)) (reattach H) := by
  have s := r₀.size
  have lo := r₀.pos
  have size : (H.take (H.length-1)).length = H.length-1 := by rw [List.length_take]; omega
  have len : (reattach H).length = H.length+1 := by
    unfold reattach
    rw [List.length_append,size,show [2,0].length = 2 by rfl]
    omega
  constructor
  intro i e
  rw [len] at e ⊢
  by_cases lt : i < H.length-1
  · have eq := p.seek i (by omega)
    rw [l] at eq
    unfold reattach atRev
    rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt lt]
    refine eq.trans ?_
    rw [digitSuffix (n:=countOf w A C S m) (by omega) (by omega)]
    congr 1
    omega
  unfold reattach atRev
  rw [List.getElem?_append_right (by omega),size]
  rcases show i = H.length-1 ∨ i = H.length by omega with eq|eq
  · rw [show i-(H.length-1) = 0 by omega,show t+1+(H.length+1-1-i) = t+1+1 by omega]
    change 2 = _
    symm
    refine (digitAt (by omega) (by omega)).resolve_left ?_
    intro bad
    have tag := (digitLow (by omega) (by omega)).mp bad
    exact r₀.different (tag.symm.trans r₀.inc)
  rw [show i-(H.length-1) = 1 by omega,show t+1+(H.length+1-1-i) = t+1 by omega]
  change 0 = _
  symm
  apply (digitLow (by omega) (by omega)).mpr
  exact r₀.lower
lemma no_attach (free : NoCube (selfList w A C (countOf w A C S m)) (countOf w A C S m-1))
    (l : H.length = countOf w A C S z) (p : Occurs (digits w A C X (countOf w A C S z)) H)
    (yes : hasCube (reattach H) = true) : False := by
  have := r₀.size
  have := r₀.pos
  have bad := (r₀.attach l p).cube
    (codes_free r₀.two free (t:=t+1) (n:=H.length+1) (by omega) (by omega)) (by
      unfold reattach
      rw [List.length_append,List.length_take,show [2,0].length = 2 by rfl]
      omega)
  simp [yes] at bad
end Turn
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma length_ne (s : SuffixAt w f X Y d) (le : X.1 ≤ d) : X.1 ≠ Y.1 := by
  intro eq
  obtain ⟨i,n,l,r,z⟩ := s.proof
  have p := litSize l
  have q := litSize r
  apply s.ne
  refine l.symm.trans (Eq.trans ?_ r)
  apply (h.codingA.code i n).mpr
  refine ⟨by omega,Tail.block ?_⟩
  rw [show f i+(f (i+1)-f i) = f (i+1) by omega,show f n+(f (i+1)-f i) = f (n+1) by omega]
  exact z.copy.sub (by omega)
variable (turn : Turn w A C S f z m t O X Y j k)
include turn
lemma late_charge (lt : j < k) (p : Charge w f A.len X X O j 1)
    (b : Charge w f A.len X X Y k 1) : False := by
  have eq := h.triangle b.suffix.symm p.suffix.symm turn.bill.suffix.symm
    (by change X.1-k+X.1 < X.1-j+X.1; omega)
  change X.1-k+Y.1 = X.1-k+X.1 at eq
  have := turn.small.short
  exact h.length_ne b.suffix.symm (by change X.1 ≤ X.1-k+X.1; omega) (by omega)
lemma short_cover (lt : j < k) (cl : Classified w A C f X O Y j k g r false) :
    covered w f A.len X O Y k [PJO,PJL] := by
  intro b mem paid
  have got := cl.stop b mem paid
  have short : X.1-k < A.len := by rcases turn.bill.clip with c|c <;> omega
  rcases cl.first.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · change b ∈ [PJO,PJL,CLJ] at got
    simp only [List.mem_cons,List.not_mem_nil,or_false] at got
    rcases got with rfl|rfl|rfl
    · decide
    · decide
    have := (show Charge w f A.len X X Y k 0 from paid).clip
    omega
  change b ∈ [PJO,PJL,PLJ] at got
  simp only [List.mem_cons,List.not_mem_nil,or_false] at got
  rcases got with rfl|rfl|rfl
  · decide
  · decide
  exact (h.late_charge turn lt cl.first paid).elim
lemma short_block (lt : j < k) (cl : Classified w A C f X O Y j k g r false)
    (sup : Supported w f A.len X O Y j k (digits w A C X g) 1 g) : False := by
  have bad := cl.read.payment (F:=[PJO,PJL]) (by
    rw [cl.len]
    exact sup.gives le_rfl (h.short_cover turn lt cl) sup.stop)
  rcases cl.first.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact Bool.false_ne_true (endChecks.2.2.2.symm.trans bad)
  exact Bool.false_ne_true (endChecks.2.2.1.symm.trans bad)
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (turn : Turn w A C S f z m t O X Y j k)
include turn
lemma turnKnown (row : BaseRow w C e B M z m) : Known w f X := by
  obtain ⟨i,tag⟩ := row.sample
  rw [←turn.first,←tag]
  exact h.knownA i 0 (by have p := turn.pos; rw [←tag] at p; omega)
lemma turnLow (row : BaseRow w C e B M z m)
    (sup : Supported w f A.len X O Y j k (digits w A C X (countOf w A C S z)) 1
      (countOf w A C S z)) :
    ∀ i, 0 < i → i < countOf w A C S z → digits w A C X (countOf w A C S z) i = 0 := by
  intro i pos lt
  refine (sup.mid i pos lt).resolve_right ?_
  intro high
  obtain ⟨cmp,_,r,u,cl⟩ := h.classify (h.turnKnown turn row) turn.small turn.big sup
    ⟨i,lt,high⟩ (Or.inr turn.co)
  cases u
  · exact h.short_block turn cmp cl sup
  obtain ⟨i,tag⟩ := row.maxSeen
  have free := h.free i
  rw [tag] at free
  apply turn.no_attach free cl.len cl.read
  rcases cl.first.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact endChecks.2.1
  exact endChecks.1
end ATape

lemma unary_step
    (low : ∀ i, 0 < i → i < g → v i = 0) (pos : 1 < g)
    (sup : Supported w f d X O Y j k v 1 g) (part : X.1-k < d) :
    g = 2 ∧ Charge w f d X X O k 1 := by
  have le : g ≤ 3 := by
    by_contra! bad
    apply sup.free 1 1 (by decide) (by omega)
    intro i l r
    exact (low i (by omega) (by omega)).trans (low (i+1) (by omega) (by omega)).symm
  obtain ⟨q,r,z,p⟩ := sup.stop
  have := z.pos
  have := z.size
  have one : r = 1 := by
    have ck := p.clip
    change (r = 0 ∧ d ≤ X.1-k) ∨ (r = 1 ∧ X.1-k < d) at ck
    omega
  subst r
  have eq : q = 1 := by omega
  subst q
  unfold settle CurlingDecisions.code at p
  dsimp only at p
  rcases show g = 2 ∨ g = 3 by omega with rfl|rfl
  · norm_num [sup.first,low 1 (by decide) (by decide),symbol] at p
    exact ⟨rfl,p⟩
  norm_num [low 1 (by decide) (by decide),low 2 (by decide) (by decide),symbol] at p
  exact (p.suffix.ne rfl).elim
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma turnTwo (turn : Turn w A C S f z m t O X Y j k) (row : BaseRow w C e B M z m) :
    countOf w A C S z = 2 ∧ Charge w f A.len X X O k 1 := by
  have sup := h.read_preferred turn.gate (h.turnKnown turn row) turn.small turn.big
    row.toPreferred row.minimum (turn.two.take (by have := turn.size; omega))
  exact unary_step (h.turnLow turn row sup) turn.pos sup (by rcases turn.bill.clip with c|c <;> omega)
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma leastSelected (p : Passage w A C e f c a (countOf w A C S m))
    (tag : weight e c = m) (pick : Selection w C e B 1 (weight e b) z m)
    (main : ForkAt w C (e c) (e (c+1)) (e b) (e (b+1)) s)
    (lo : countOf w A C S (weight e b) < i) (hi : i ≤ countOf w A C S m) :
    Least (letters w f) digitLess (a+i) (a+i-a) := by
  apply h.least_after p (by omega) (by omega)
  intro n j cmp le
  have bound := h.selectedBound (by rwa [tag] : Selection w C e B 1 (weight e b) z (weight e c)) main cmp
  have lower := h.trace.strict.monotone (by omega : a+1 ≤ a+i)
  rw [h.cross_pos p.start] at lower
  have upper := (h.trace.strict.monotone (by omega : a+i ≤ a+countOf w A C S m)).trans_lt p.stop.1
  have bad := (h.read_return main.common main.before lower upper (by omega)
    (h.trace.step _).start).2.1
  rw [tag,h.ends_left p.start p.stop (by omega) (by omega)] at bad
  omega
lemma turnRead (turn : Turn w A C S f z m t O X Y j k)
    (rise : FirstRise w C e B M z m m) (two : countOf w A C S z = 2) :
    Supported w f A.len X O Y j k (digits w A C X (countOf w A C S m)) 3
      (countOf w A C S m) := by
  obtain ⟨c,a,tag,p,offer⟩ := h.latePass rise.row.maximum
  have := turn.size
  apply h.support (h.makeScript turn.gate turn.two p) p (by decide) (by omega)
    turn.gate (h.turnKnown turn rise.row) turn.small turn.big
  intro i l hi b d br
  obtain ⟨p',s,u,q,r,v⟩ := offer _ (by omega) b d br
  obtain ⟨n,_,_,_,_,win,cmp,targ,_⟩ := rise.pay.pay
  have main := h.moveFork win.fork (targ.trans tag.symm) rfl
  have least := h.leastSelected p tag (z:=z) (by rw [cmp]; exact rise.pick) main
    (by rw [cmp]; omega : countOf w A C S (weight e (n-1)) < i) hi
  have := h.internal p (by omega : a < a+i) (by omega) least v
  exact ⟨p',s,u,q,r,v,by omega⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (turn : Turn w A C S f z m t O X Y j k)
include turn
lemma early_charge (lt : j < k) (p : Charge w f A.len X X O k 1)
    (b : Charge w f A.len X X Y j 1) : False := by
  have eq := h.triangle p.suffix.symm b.suffix.symm turn.bill.suffix
    (by change X.1-k+X.1 < X.1-j+X.1; omega)
  change X.1-k+Y.1 = X.1-k+X.1 at eq
  have := turn.small.short
  exact h.length_ne b.suffix.symm (by change X.1 ≤ X.1-j+X.1; omega) (by omega)
lemma complete_charge (p : Charge w f A.len X X O k 1)
    (b : Charge w f A.len X X Y j 0) : False := by
  have := turn.big.nn
  have := turn.small.short
  have eq := h.triangle b.suffix.symm p.suffix.symm turn.co.symm
    (by change X.1-j+0 < X.1-k+X.1; omega)
  change O.1-j = X.1-j+0 at eq
  have lim := h.gate_limit turn.gate p.suffix
  change X.1-k+X.1 < O.1 at lim
  omega
lemma turnRoute (p : Charge w f A.len X X O k 1) (sup : Supported w f A.len X O Y j k v 3 n) :
    Route v 3 n [CLO,PLO,PJL,PJO] [PLO,PJO,PJL,PLJ] := by
  refine ⟨sup.free,?_,sup.gives le_rfl ?_ sup.stop⟩
  · intro i l r
    rcases sup.mid i (by omega) r with z|z
    · exact Or.inl z
    obtain ⟨lt,pay⟩ := sup.high i l r z
    refine Or.inr ⟨z,sup.gives r.le ?_ pay⟩
    intro b mem paid
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (h.complete_charge turn p paid).elim
    · decide
    · exact (h.early_charge turn lt p paid).elim
    · decide
    decide
  intro b mem paid
  have eq : b.1 = 1 := by rcases p.clip with g|g <;> rcases paid.clip with t|t <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | contradiction
end ATape
set_option maxHeartbeats 700000 in
lemma turnCert : cert [CLO,PLO,PJL,PJO] [PLO,PJO,PJL,PLJ] [smallA] 8 [2,0,1] = true := by
  decide +kernel
lemma turnFour (p : Route v 3 n [CLO,PLO,PJL,PJO] [PLO,PJO,PJL,PLJ])
    (pos : 3 ≤ n) (a : v 0 = 1) (b : v 1 = 0) (c : v 2 = 2) : n = 4 := by
  have first : Occurs v [1] := by
    constructor
    intro i s
    have : i = 0 := by simp at s; omega
    subst i
    exact a.symm
  obtain ⟨H,mem,len,_⟩ := p.sound ((first.cons b).cons c) le_rfl pos turnCert
  rw [List.mem_singleton] at mem
  subst H
  exact len.symm
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma completeSplit (win : F3Trace.Window w C e n j p s u B q 0)
    (cmp : weight e (n-q) = m) (src : weight e (n-3*q) = z) :
    SplitAt w C e m z n (n-3*q) (n-q) s :=
  ⟨win.fork,src,cmp,h.completeLess win,
    win.completeFrom h.layout.actual h.good rfl (by have := win.fits; omega)⟩
lemma completeDifferent (row : BaseRow w C e B M z m)
    (win : F3Trace.Window w C e n j p s u B q 0)
    (cmp : weight e (n-q) = m) : weight e n < m ∧ weight e n ≠ z := by
  refine ⟨(row.top n).lt_of_ne ?_,row.least _ _ _ win.fork⟩
  intro eq
  have g := h.forkPrice win.fork
  rw [cmp,eq] at g
  exact lt_irrefl _ g
end Stream

lemma prefix_token (p : RiseAt w A C S z m) (l : i < countOf w A C S z-1) :
    token w A C S m i = token w A C S z i := by
  have := p.lt
  unfold token
  rw [self_shift (z:=countOf w A C S m) p.lt.le]
  exact p.per i (by omega)
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (turn : Turn w A C S f z m t O X Y j k)
include turn
lemma turnCount (rise : FirstRise w C e B M z m m) (two : countOf w A C S z = 2)
    (p : Charge w f A.len X X O k 1) : countOf w A C S m = 4 := by
  have sup := h.turnRead turn rise two
  have := turn.size
  apply turnFour (h.turnRoute turn p sup) (by omega) sup.first
  · apply (digitLow (by decide) (by omega)).mpr
    exact (prefix_token (h.rise_pay rise.pay) (by omega : 0 < countOf w A C S z-1)).trans turn.first
  refine (sup.mid 2 (by decide) (by omega)).resolve_left ?_
  intro bad
  have eq := (digitLow (by omega) (by omega)).mp bad
  have y := turn.next
  rw [two] at y
  exact turn.different (eq.symm.trans y)
lemma turnBan (seen : CurlingWords.Present (weight e) a)
    (d : SplitAt w C e y a n i b s) (eq : countOf w A C S y = countOf w A C S a+1)
    (start : token w A C S y 0 = X) (p : Charge w f A.len X X O k 1) : False := by
  have inc : incoming w A C S a = X := by
    rw [incoming_eq (z:=y) (by omega),show countOf w A C S y-countOf w A C S a-1 = 0 by omega]
    exact start
  apply h.no_adjacent turn.gate d seen eq (k:=Amount X X k 1)
  · rw [inc]
    exact p.suffix
  rw [inc]
  have := turn.small.short
  change X.1 < X.1-k+X.1
  omega
lemma turnMiddle (rise : FirstRise w C e B M z m m)
    (two : countOf w A C S z = 2) (four : countOf w A C S m = 4)
    (p : Charge w f A.len X X O k 1) (l : z < weight e a) (u : weight e a < m) : False := by
  have mid : countOf w A C S (weight e a) = 3 := by
    obtain ⟨i,eq⟩ := rise.row.sample
    obtain ⟨b,e'⟩ := rise.row.maxSeen
    have lo := h.count_lt i a
    have hi := h.count_lt a b
    rw [eq] at lo
    rw [e'] at hi
    omega
  obtain ⟨n,j',p',s,u',q,win,cmp,src⟩ := h.middlePay rise (rise.row.present a) l u
  exact h.turnBan turn (rise.row.present a) (h.completeSplit win cmp src) (by omega)
    ((prefix_token (h.rise_pay rise.pay) (by omega : 0 < countOf w A C S z-1)).trans turn.first) p
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (turn : Turn w A C S f z m t O X Y j k)
include turn
lemma turnLowBan (rise : FirstRise w C e B M z m m)
    (two : countOf w A C S z = 2) (four : countOf w A C S m = 4)
    (p : Charge w f A.len X X O k 1) (l : weight e a < z) : False := by
  have one : countOf w A C S (weight e a) = 1 := by
    obtain ⟨i,eq⟩ := rise.row.sample
    have lo := h.count_lt a i
    rw [eq] at lo
    have := h.count_pos a
    omega
  obtain ⟨y,fol,hit⟩ := h.firstFollower rise.row.toPreferred (rise.row.present a)
  rcases hit with rfl|pay
  · obtain ⟨_,_,n,key,_⟩ := h.regular rise.row.toPreferred l fol.seen
    obtain ⟨i,b,s,d⟩ := h.keyHit key
    exact h.turnBan turn (rise.row.present a) d (by omega) turn.first p
  obtain ⟨n,_,_,_,_,win,tag,rfl,_⟩ := pay.pay
  obtain ⟨d,br,_⟩ := h.upper_split turn.gate win
  rw [tag,one] at br
  have lt := h.count_lt (n-1) n
  have more := h.higher win
  rw [tag] at more lt
  have bound : z ≤ weight e n := by
    obtain ⟨i,eq⟩ := rise.row.sample
    have le := h.count_le i n
    rw [eq] at le
    omega
  have choice : weight e n = z ∨ weight e n = m := by
    rcases bound.eq_or_lt with eq|pos
    · exact Or.inl eq.symm
    rcases (rise.row.top n).eq_or_lt with eq|hi
    · exact Or.inr eq
    exact (h.turnMiddle turn rise two four p pos hi).elim
  have first : token w A C S (weight e n) 0 = X := by
    rcases choice with eq|eq <;> rw [eq]
    · exact turn.first
    exact (prefix_token (h.rise_pay rise.pay) (by omega : 0 < countOf w A C S z-1)).trans turn.first
  rw [show 1-1 = (0:ℕ) by decide,first] at br
  exact turn.small.anti br
end ATape

namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem noSource (rise : FirstRise w C e B M z m m) (big : 1 < countOf w A C S z)
    (win : F3Trace.Window w C e n j p s u B q 0) (cmp : weight e (n-q) = m)
    (src : weight e (n-3*q) = z) : False := by
  obtain ⟨lt,ne⟩ := h.completeDifferent rise.row win cmp
  obtain ⟨f,g⟩ := h.tape
  obtain ⟨_,_,_,_,_,_,turn⟩ := g.make_turn rise.row rise.pay big (h.completeSplit win cmp src) lt
  obtain ⟨two,pay⟩ := g.turnTwo turn rise.row
  have four := g.turnCount turn rise two pay
  rcases ne.lt_or_gt with l|l
  · exact g.turnLowBan turn rise two four pay l
  exact g.turnMiddle turn rise two four pay l lt
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem noFullHigh (row : FinalPair w C e B M z m) (up : FirstPay w C e B z z m)
    (win : F3Trace.Window w C e n j p s u B q 0)
    (cmp : weight e (n-q) = m) : False := by
  obtain ⟨lt,ne⟩ := h.completeDifferent row.toBaseRow win cmp
  have low : weight e n < z := ne.lt_or_gt.resolve_right fun hi => lt.ne (row.above n hi)
  have big : 1 < countOf w A C S z := by
    obtain ⟨i,rfl⟩ := row.sample
    exact lt_of_le_of_lt (h.count_pos n) ((h.count_lt n i).mpr low)
  have less := h.completeLess win
  rw [cmp] at less
  have src := (h.payment_rise (h.rise_pay up) row.sample win cmp lt).resolve_left
    (fun l => less.ne (row.above _ l))
  obtain ⟨v,rise⟩ := h.firstRise row.toBaseRow (h.payRise up).1
  obtain ⟨i,_,eq⟩ := rise.pick
  have vm : v = m := eq.symm.trans (row.above i (by rw [eq]; exact rise.lt))
  rw [vm] at rise
  exact h.noSource rise big win cmp src.1.symm
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i m n t z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma twoCount (row : BaseRow w C e B M z m) (lt : weight e i < z) :
    1 < countOf w A C S z := by
  obtain ⟨j,rfl⟩ := row.sample
  exact lt_of_le_of_lt (h.count_pos i) ((h.count_lt _ _).mpr lt)

theorem endRise (d : FirstRise w C e B M z m m) : EndRise w C e B M z m := by
  refine ⟨d,?_⟩
  intro tr
  have pair : CurlingWords.Pair (weight e) z z := (threeOften tr).pair (i := 0) (by decide)
  obtain ⟨a,lt,word⟩ := h.beforeDouble d.row pair
  obtain ⟨i,_,hit,_⟩ := word 0
  have big := h.twoCount d.row (i := i) (lt_of_eq_of_lt hit lt)
  obtain ⟨_,_,_,_,_,_,_,_,n,g,_⟩ := h.sixRise d tr d.lt
  obtain ⟨_,_,_,_,_,win,cmp,src⟩ := g.hit
  exact h.noSource d big win cmp src

theorem noFinal
    (escape : LastPair w C e B M z m → ∃ t, Irr (weight e) z t)
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (d : FirstRise w C e B M z m m)
    (top : ∀ i, z < weight e i → weight e i = m) : False := by
  have row := h.make_final d.row d.pay top
  apply h.noLastPair escape blockJump d
  refine ⟨row,d.lt,?_,?_⟩
  · intro n j p s f q win cmp
    exact h.noFullHigh row d.pay win cmp
  intro n j p s f q a b win tag fo key kb lo
  exact h.clipSecond row d.pay win tag fo key kb lo

theorem hasMiddle
    (escape : LastPair w C e B M z m → ∃ t, Irr (weight e) z t)
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (d : FirstRise w C e B M z m m) :
    ∃ a, Present (weight e) a ∧ z < a ∧ a < m := by
  by_contra bad
  apply h.noFinal escape blockJump d
  intro i lt
  exact (d.row.top i).eq_or_lt.resolve_right (fun small => bad ⟨_,d.row.present i,lt,small⟩)
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b c i k m n r t u y z : ℕ}

structure Anchored (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop where
  rise : FirstRise w C e B M z m m
  below : ∃ b c, b < z ∧ StartRise (weight e) m b c
  regular : ∀ t, Low (weight e) z t → Reg (weight e) z t
lemma Anchored.noStart (d : Anchored w C e B M z m)
    (h : Stream w A C R S B M L e) (p : StartRise (weight e) m z t) : False := by
  obtain ⟨_,_,lt,head⟩ := d.below
  exact lt.ne (h.startUnique head p).1
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma regularKey
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (d : FirstRise w C e B M z m m) (reg : Reg (weight e) z a)
    (key : Key w C e B z a b) : Reg (weight e) z b := by
  obtain ⟨u,low,word,g⟩ := h.regularLast d reg
  have eq := h.keyRight key g
  subst u
  refine ⟨low,?_⟩
  by_contra bad
  obtain ⟨_,p⟩ := h.afterKey d reg word ⟨low,bad⟩
  exact blockJump _ _ d p

theorem anchored
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (d : FirstRise w C e B M z m m)
    (reg : Reg (weight e) z a) : Anchored w C e B M z m := by
  obtain ⟨_,_,word,_⟩ := h.regularLast d reg
  have zz : CurlingWords.Pair (weight e) z z := by
    intro N
    obtain ⟨i,l,_,one,two,_⟩ := word N
    exact ⟨i + 1,by omega,one,two⟩
  obtain ⟨_,_,ex⟩ := h.doubleExit d.row d.lt zz
  obtain ⟨k,r,p⟩ := h.entryLow (h.endRise d) ex
  obtain ⟨b,post,key⟩ := h.keyAfterMax d p r.1.2
  have good := h.regularKey blockJump d r key
  obtain ⟨c,head,_⟩ := h.riseAfterMax d post good.1.2
  refine ⟨d,⟨b,c,good.1.2,head⟩,?_⟩
  intro t low
  refine ⟨low,?_⟩
  by_contra bad
  obtain ⟨y,jump⟩ := h.highJump blockJump d (t := t) ⟨low,bad⟩
  have l := low.2.trans jump.high
  have path := h.aboveFour d jump.choice.seen l.ne jump.high low.2.ne
  have raised := h.retainMiddle d.row ex path (l.trans jump.low) jump.high jump.low
  have arc := startPair d.row (fourStart raised) l jump.low
  have eq := (h.startUnique head arc).1
  exact bad (eq ▸ good.2)
lemma lowImages (d : Anchored w C e B M z m) (p : Present (weight e) r)
    (l : z < r) (u : r < m) :
    ∃ b, Low (weight e) z b ∧ Triple (weight e) m z b ∧ Selection w C e B 0 m r b := by
  obtain ⟨b,tr,sel⟩ := h.middleChoice d.rise p l u
  obtain ⟨ne,hi⟩ := h.maxExit d.rise tr sel
  refine ⟨b,⟨(threeOften tr).present (i := 2) (by decide),?_⟩,tr,sel⟩
  exact ne.lt_or_gt.resolve_right fun gt => d.noStart h (startPair d.rise.row tr gt hi)

theorem anchoredOrbit (d : Anchored w C e B M z m) (l : Low (weight e) z b) :
    ∃ g o k, Orbit w C e B g o z b k := by
  classical
  have next (a : ℕ) (ok : Low (weight e) z a) :
      ∃ y, Low (weight e) z y ∧ Key w C e B z a y := by
    obtain ⟨y,lo,_,key⟩ := h.regularLast d.rise (d.regular a ok)
    exact ⟨y,⟨lo,key⟩⟩
  choose! g hg using next
  have perm : Perm (Low (weight e) z) g z := by
    refine ⟨fun _ u => u.2,fun i u => (hg i u).1,?_⟩
    intro i j u v eq
    have key := (hg i u).2
    rw [eq] at key
    exact h.keyLeft key (hg j v).2
  obtain ⟨k,o,ring⟩ := perm.lap l
  refine ⟨g,o,k,ring,?_⟩
  intro i
  rw [ring.step]
  exact (hg _ (ring.stays i)).2
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {g o x : ℕ → ℕ} {a b i k m n r t u y z : ℕ}
lemma Orbit.previous (v : Orbit w C e B g o z b k) :
    Key w C e B z (o (k - 1)) b := by
  have hit := v.keys (k - 1)
  rwa [v.step,v.toRing.prev] at hit
lemma Orbit.smallLabel (v : Orbit w C e B g o z b k) (pos : 0 < i) :
    CurlingLaps.spelling o z m i ≤ z := by
  rw [spelling_pos _ _ _ pos]
  split
  · exact (v.stays _).2.le
  exact le_rfl
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma anchorOnto (d : Anchored w C e B M z m) (l : Low (weight e) z b) :
    ∃ a, Low (weight e) z a ∧ Key w C e B z a b := by
  obtain ⟨g,o,k,v⟩ := h.anchoredOrbit d l
  exact ⟨_,v.stays (k - 1),v.previous⟩
lemma firstAbove (d : Anchored w C e B M z m) (p : FirstPay w C e B z t y)
    (lt : t < z) : z < y ∧ y < m := by
  refine ⟨?_,h.firstMiddle d.rise lt p⟩
  rcases lt_or_gt_of_ne (h.first_le p).2.2 with low|gt
  · obtain ⟨n,_,_,_,_,win,rfl,rfl,_,tag,fo⟩ := p.pay
    obtain ⟨b,kb,_,key⟩ := h.regularLast d.rise
      (d.regular _ ⟨d.rise.row.present _,lt⟩)
    obtain ⟨a,_,toY⟩ := h.anchorOnto d ⟨d.rise.row.present _,low⟩
    have le := h.clipFloor d.rise.row win tag fo key kb.2 low (Or.inl ⟨a,toY⟩)
    exact False.elim (lt.not_ge (by simpa [second] using le))
  exact gt
lemma shiftRead (d : Anchored w C e B M z m) (v : Orbit w C e B g o z b k)
    (word : Often (weight e) x (n + 1)) (c : Chosen w C e B x a n)
    (loc : LocalOnly w C e B (a + n)) (lo : 3 ≤ n)
    (cp : ∀ i, i < n → x i = CurlingLaps.spelling o z m i) :
    x n = CurlingLaps.spelling o z m n := by
  have one : x 1 = z := cp 1 (by omega)
  have small (i : ℕ) (l : 0 < i) (hi : i < n) : x i ≤ z :=
    (cp i hi).le.trans (v.smallLabel l)
  rcases (v.shiftedStep m lo).predict with ⟨diff,eq⟩|⟨_,fst,snd,key⟩
  · rw [eq]
    by_contra ne
    rw [← cp _ (by omega),← cp _ (by omega)] at diff
    have only := fun j p u f q r win => h.onlyClip c loc diff (j := j) (p := p)
      (s := u) (f := f) (q := q) (r := r) win
    obtain ⟨_,_,_,_,_,_,win⟩ := h.windowAt d.rise.row.toPreferred c ne
    obtain ⟨rfl,rfl⟩ := only _ _ _ _ _ _ win
    have lt := ((h.localPart c win).2.2 (by omega)).trans_le (small _ (by omega) (by omega))
    obtain ⟨gt,hi⟩ := h.firstAbove d (h.fromOne d.rise.row.toPreferred c ne only) lt
    rcases show n = 3 ∨ n = 4 ∨ 5 ≤ n by omega with rfl|rfl|len
    · have four : Four (weight e) m z (x 2) (x 3) := by
        intro N
        obtain ⟨j,l,t⟩ := word N
        exact ⟨j,l,(t 0 (by decide)).trans (cp 0 (by decide)),
          (t 1 (by decide)).trans one,t 2 (by decide),t 3 (by decide)⟩
      exact d.noStart h (startThree d.rise.row four d.rise.lt gt.ne (lt.trans gt) hi)
    · exact lt.ne (cp 3 (by decide))
    have three : x 3 = z := cp 3 (by omega)
    have four : x 4 = z := cp 4 (by omega)
    exact hi.ne (h.crossesDouble d.rise.row word (i := 3) (by omega) (three.trans four.symm)
      (fun i l r => (small _ (by omega) r).trans_lt gt))
  have previous := h.afterDouble d.rise.row.toPreferred c loc lo
    ((cp _ (by omega)).trans fst) ((cp _ (by omega)).trans snd)
  rw [cp _ (by omega)] at previous
  exact h.keyRight previous key
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps CurlingCycle
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {g o x u : ℕ → ℕ} {a b i k m n q r t y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma firstChange (start : Often (weight e) u i) (fit : i ≤ k)
    (ban : ¬ Often (weight e) u k) :
    ∃ n x a, i ≤ n ∧ n < k ∧ Often (weight e) x (n + 1) ∧ Chosen w C e B x a n ∧
      (∀ j, j < n → x j = u j) ∧ x n ≠ u n := by
  obtain ⟨x,word,cp,cheap⟩ := start.walk h.finite (price w C e B) fit
  have ex : ∃ n, n < k ∧ x n ≠ u n := by
    by_contra! agree
    exact ban (word.change agree)
  obtain ⟨n,⟨hi,diff⟩,first⟩ := leastIndex _ ex
  have lo : i ≤ n := le_of_not_gt fun lt => diff (cp _ lt)
  have seen := word.shortenWord (k := n + 1) hi
  obtain ⟨a,_,c⟩ := h.chooseWord seen (cheap n lo hi) 0
  exact ⟨n,x,a,lo,hi,seen,c,fun j l => Classical.byContradiction
    fun bad => first j l ⟨l.trans hi,bad⟩,diff⟩
lemma shiftPosition (d : Anchored w C e B M z m) (v : Orbit w C e B g o z b k)
    (c : Chosen w C e B x a n) (hi : n < 9 * k)
    (cp : ∀ i, i < n → x i = CurlingLaps.spelling o z m i)
    (win : F3Trace.Window w C e (a + n) j p s f B q r) (long : 2 ≤ q) :
    q = 3 * k ∧ n + 1 = 9 * k ∧ r = 1 := by
  have paid := h.chosenTest c win long
  have test : Test (CurlingLaps.spelling o z m) n q r := by
    refine ⟨paid.tag,paid.long,paid.fits,?_⟩
    intro i l u
    rw [← cp i (by omega),← cp (i + q) u]
    exact paid.copies _ l u
  have shape := v.shifted d.rise.lt hi.le
  rcases test.shifted shape with ⟨bad,_⟩|⟨eq,l⟩
  · exact False.elim (d.rise.lt.not_ge (bad.le.trans shape.two.le))
  have := win.small
  omega
lemma shiftExit (d : Anchored w C e B M z m) (v : Orbit w C e B g o z b k)
    (tr : Triple (weight e) m z b) :
    ∃ n x a j p s f, n + 1 = 9 * k ∧ Often (weight e) x (n + 1) ∧
      Chosen w C e B x a n ∧ (∀ i, i < n → x i = CurlingLaps.spelling o z m i) ∧
      F3Trace.Window w C e (a + n) j p s f B (3 * k) 1 := by
  have start : Often (weight e) (CurlingLaps.spelling o z m) 3 := by
    intro N
    obtain ⟨i,l,one,two,three⟩ := tr N
    refine ⟨i,l,?_⟩
    intro j hj
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl
    · exact one
    · exact two
    exact three.trans v.start.symm
  have := v.pos
  obtain ⟨n,x,a,lo,hi,word,c,cp,diff⟩ := h.firstChange start
    (by omega : 3 ≤ 9 * k) (v.shiftedBan h d.rise.lt)
  have ex : ∃ j p s f q r, F3Trace.Window w C e (a + n) j p s f B q r ∧ 2 ≤ q := by
    by_contra bad
    apply diff
    refine h.shiftRead d v word c ?_ lo cp
    intro j p s f q r win
    have := win.pos
    by_contra ne
    exact bad ⟨j,p,s,f,q,r,win,by omega⟩
  obtain ⟨j,p,s,f,q,r,win,long⟩ := ex
  obtain ⟨eq,len,one⟩ := h.shiftPosition d v c hi cp win long
  subst q
  subst r
  exact ⟨n,x,a,j,p,s,f,len,word,c,cp,win⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords

structure MiddleCase (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z m r a b y : ℕ) : Prop where
  rise : FirstRise w C e B M z m m
  lower : z < r
  upper : r < m
  present : Present (weight e) r
  unique : ∀ i, z < weight e i → weight e i < m → weight e i = r
  keys : ∀ u, Low (weight e) z u → ∃ d, Low (weight e) z d ∧ Key w C e B z u d
  onto : ∀ d, Low (weight e) z d → ∃ u, Low (weight e) z u ∧ Key w C e B z u d
  small : Low (weight e) z a
  minimum : ∀ u, Low (weight e) z u → a ≤ u
  target : Low (weight e) z b
  exit : Low (weight e) z y
  select : Selection w C e B 0 m r b
  key : Key w C e B z a b
  clip : ∃ n j p s f q, F3Trace.Window w C e n j p s f B q 1 ∧
    weight e (n - q) = a ∧ weight e (second n q) = z ∧ weight e n = y ∧
    ∃ i, weight e i = z ∧ ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j

def MiddleCaseSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z m r a b y : ℕ) : Prop :=
  (FirstRiseSpec w C e B M z m m) ∧
  (z < r) ∧
  (r < m) ∧
  (Present (weight e) r) ∧
  (∀ i, z < weight e i → weight e i < m → weight e i = r) ∧
  (∀ u, Low (weight e) z u → ∃ d, Low (weight e) z d ∧ KeySpec w C e B z u d) ∧
  (∀ d, Low (weight e) z d → ∃ u, Low (weight e) z u ∧ KeySpec w C e B z u d) ∧
  (Low (weight e) z a) ∧
  (∀ u, Low (weight e) z u → a ≤ u) ∧
  (Low (weight e) z b) ∧
  (Low (weight e) z y) ∧
  (SelectionSpec w C e B 0 m r b) ∧
  (KeySpec w C e B z a b) ∧
  (∃ n j p s f q, F3Trace.WindowSpec w C e n j p s f B q 1 ∧
    weight e (n - q) = a ∧ weight e (second n q) = z ∧ weight e n = y ∧
    ∃ i, weight e i = z ∧ ForkAtSpec w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)

lemma MiddleCase.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z m r a b y : ℕ) :
    MiddleCase w C e B M z m r a b y ↔ MiddleCaseSpec w C e B M z m r a b y := by
  unfold MiddleCaseSpec
  simp only [← FirstRise.iff_spec, ← Key.iff_spec, ← Selection.iff_spec,
    ← F3Trace.Window.iff_spec, ← ForkAt.iff_spec]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩

end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {g o x : ℕ → ℕ} {a b i k m n q r t y z : ℕ}
def PayAtZ (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z t y : ℕ) :=
  ∃ n j p s f q, F3Trace.Window w C e n j p s f B q 1 ∧
    weight e (n - q) = t ∧ weight e (second n q) = z ∧ weight e n = y ∧
    ∃ i, weight e i = z ∧ ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j
lemma PayAtZ.toClip (p : PayAtZ w C e B z t y) : ∃ q, ClipPay w C e B q z t y := by
  obtain ⟨n,j,p,s,f,q,win,l,_,r,fo⟩ := p
  exact ⟨q,n,j,p,s,f,win,l,r,fo⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
omit h in
lemma shiftLabels (v : Orbit w C e B g o z b k) (len : n + 1 = 9 * k)
    (c : Chosen w C e B x a n)
    (cp : ∀ i, i < n → x i = CurlingLaps.spelling o z m i) :
    weight e (a + n - 3 * k) = o (k - 1) ∧ weight e (second (a + n) (3 * k)) = z := by
  have := v.pos
  constructor
  · rw [show a + n - 3 * k = a + (n - 3 * k) by omega,c.text _ (by omega),cp _ (by omega),
      shiftLow _ _ _ (by omega) (by omega),show (n - 3 * k) / 3 = k - 1 + k by omega,v.turn]
  rw [second,ite_eq_right (by omega : 3 * k ≠ 1),show a + n - 3 * k + 1 = a + 6 * k by omega,
    c.text _ (by omega),cp _ (by omega),shiftBase _ _ _ (by omega) (by omega)]

theorem shiftBill (d : Anchored w C e B M z m) (v : Orbit w C e B g o z b k)
    (tr : Triple (weight e) m z b) :
    ∃ y, Low (weight e) z y ∧ PayAtZ w C e B z (o (k - 1)) y := by
  obtain ⟨n,x,a,j,p,s,f,len,word,c,cp,win⟩ := h.shiftExit d v tr
  obtain ⟨cmp,sec⟩ := shiftLabels v len c cp
  have := v.pos
  have cheap := h.cheaper_high d.rise.row.toPreferred d.rise.pay
    (lt_of_eq_of_lt cmp (v.stays _).2)
  have diff : weight e (a + n) ≠ m := by
    intro eq
    have lt := h.forkPrice win.fork
    rw [eq] at lt
    exact cheap.not_ge lt.le
  have low : weight e (a + n) < z := by
    rcases lt_or_gt_of_ne (d.rise.row.least _ _ _ win.fork) with lt|gt
    · exact lt
    have three : x 3 = z := cp 3 (by omega)
    have four : x 4 = z := cp 4 (by omega)
    rw [c.text _ le_rfl] at gt diff
    apply False.elim
    apply diff
    apply h.crossesDouble d.rise.row word (i := 3) (by omega) (three.trans four.symm)
    intro i l r
    rw [cp _ r]
    exact (v.smallLabel (i := i) (m := m) (by omega)).trans_lt gt
  have small : Low (weight e) z (weight e (a + n)) := ⟨d.rise.row.present _,low⟩
  obtain ⟨_,_,key⟩ := h.anchorOnto d small
  obtain ⟨i,eq,fo⟩ := h.keyedSplit key d.rise.row.toPreferred win.fork
  exact ⟨_,small,a + n,s,p,s,f,3 * k,actualSplit win,cmp,sec,rfl,i,eq,fo⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b m r y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma selectSource (p : Selection w C e B 0 m a y)
    (p' : Selection w C e B 0 m b y) : a = b := by
  obtain ⟨n,g,eq⟩ := p
  obtain ⟨i,g',eq'⟩ := p'
  obtain ⟨_,_,_,_,q,win,cmp,src⟩ := g.hit
  obtain ⟨_,_,_,_,q',win',cmp',src'⟩ := g'.hit
  have u := h.completeSplit win cmp (show weight e (n - 3 * q) = a from src)
  have v := h.completeSplit win' cmp' (show weight e (i - 3 * q') = b from src')
  have base := u.base.trans v.base.symm
  have gap := ((h.literal _ _).mpr base).1
  have fork := h.moveFork u.fork (x := i) (y := i - q') (eq.trans eq'.symm) base
  have same := F3Trace.forkUnique fork v.fork
  rw [← u.source,← v.source]
  rcases lt_trichotomy (weight e (n - 3 * q)) (weight e (i - 3 * q')) with lt|yes|gt
  · have := h.separated u.lt lt v.lt u.offset v.offset
    omega
  · exact yes
  have := h.separated v.lt gt u.lt v.offset u.offset
  omega
lemma anchoredSelection (d : Anchored w C e B M z m)
    (p : Present (weight e) r) (l : z < r) (u : r < m) :
    ∃ a b y, Low (weight e) z a ∧ (∀ t, Low (weight e) z t → a ≤ t) ∧
      Low (weight e) z b ∧ Low (weight e) z y ∧ Selection w C e B 0 m r b ∧
      Key w C e B z a b ∧ PayAtZ w C e B z a y := by
  obtain ⟨b,lb,tr,sel⟩ := h.lowImages d p l u
  obtain ⟨g,o,k,v⟩ := h.anchoredOrbit d lb
  obtain ⟨y,ly,bill⟩ := h.shiftBill d v tr
  refine ⟨_,b,y,v.stays (k - 1),?_,lb,ly,sel,v.previous,bill⟩
  intro t lt
  obtain ⟨_,clip⟩ := bill.toClip
  obtain ⟨_,la,_,key⟩ := h.regularLast d.rise (d.regular t lt)
  exact h.clip_key clip ly.2 key la.2

theorem toMiddleCase
    (escape : LastPair w C e B M z m → ∃ t, Irr (weight e) z t)
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (d : Anchored w C e B M z m) :
    ∃ r a b y, MiddleCase w C e B M z m r a b y := by
  obtain ⟨r,p,l,u⟩ := h.hasMiddle escape blockJump d.rise
  obtain ⟨a,b,y,la,mn,lb,ly,sel,key,bill⟩ := h.anchoredSelection d p l u
  refine ⟨r,a,b,y,d.rise,l,u,p,?_,?_,fun _ => h.anchorOnto d,la,mn,lb,ly,sel,key,bill⟩
  · intro i lo hi
    obtain ⟨a',b',_,la',mn',_,_,sel',key',_⟩ :=
      h.anchoredSelection d (d.rise.row.present i) lo hi
    have aa := le_antisymm (mn _ la') (mn' _ la)
    subst a'
    have bb := h.keyRight key key'
    subst b'
    exact h.selectSource sel' sel
  intro t lt
  obtain ⟨c,lc,_,kc⟩ := h.regularLast d.rise (d.regular t lt)
  exact ⟨c,lc,kc⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i m r t y z : ℕ}

structure Steep (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z m r b : ℕ) : Prop where
  rise : FirstRise w C e B M z m m
  present : Present (weight e) r
  lower : z < r
  upper : r < m
  unique : ∀ i, z < weight e i → weight e i < m → weight e i = r
  next : ∀ t, Low (weight e) z t → HighJump w C e B z m t r
  head : StartRise (weight e) m z b
  target : b = r ∨ Low (weight e) z b
  select : Selection w C e B 0 m r b

def SteepSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z m r b : ℕ) : Prop :=
  (FirstRiseSpec w C e B M z m m) ∧
  (Present (weight e) r) ∧
  (z < r) ∧
  (r < m) ∧
  (∀ i, z < weight e i → weight e i < m → weight e i = r) ∧
  (∀ t, Low (weight e) z t → HighJumpSpec w C e B z m t r) ∧
  (StartRiseSpec (weight e) m z b) ∧
  (b = r ∨ Low (weight e) z b) ∧
  (SelectionSpec w C e B 0 m r b)

lemma Steep.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z m r b : ℕ) :
    Steep w C e B M z m r b ↔ SteepSpec w C e B M z m r b := by
  unfold SteepSpec
  simp only [← FirstRise.iff_spec, ← HighJump.iff_spec, ← StartRise.iff_spec,
    ← Selection.iff_spec]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma steepHead
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (d : FirstRise w C e B M z m m)
    (none : ∀ t, Low (weight e) z t → Irr (weight e) z t)
    (p : Present (weight e) r) (lo : z < r) (hi : r < m) :
    ∃ b, StartRise (weight e) m z b ∧ Present (weight e) b ∧ b ≠ z ∧ b < m ∧
      Selection w C e B 0 m r b := by
  obtain ⟨b,tr,sel⟩ := h.middleChoice d p lo hi
  obtain ⟨ne,top⟩ := h.maxExit d tr sel
  have seen : Present (weight e) b := (threeOften tr).present (i := 2) (by decide)
  refine ⟨b,?_,seen,ne,top,sel⟩
  rcases ne.lt_or_gt with lt|gt
  · obtain ⟨_,jump⟩ := h.highJump blockJump d (none b ⟨seen,lt⟩)
    exact h.jumpHead d jump tr
  exact startPair d.row tr gt top

theorem steepCase
    (escape : LastPair w C e B M z m → ∃ t, Irr (weight e) z t)
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (d : FirstRise w C e B M z m m)
    (none : ∀ t, Low (weight e) z t → Irr (weight e) z t) :
    ∃ r b, Steep w C e B M z m r b := by
  obtain ⟨r,p,lo,hi⟩ := h.hasMiddle escape blockJump d
  obtain ⟨b,head,seen,ne,top,sel⟩ := h.steepHead blockJump d none p lo hi
  have unique (i) (l : z < weight e i) (u : weight e i < m) : weight e i = r := by
    obtain ⟨c,head',_,_,_,sel'⟩ := h.steepHead blockJump d none (d.row.present i) l u
    have eq := (h.startUnique head head').2
    subst c
    exact h.selectSource sel' sel
  have middle {a} (s : Present (weight e) a) (l : z < a) (u : a < m) : a = r := by
    obtain ⟨i,_,rfl⟩ := s 0
    exact unique i l u
  refine ⟨r,b,d,p,lo,hi,unique,?_,head,?_,sel⟩
  · intro t lt
    obtain ⟨y,jump⟩ := h.highJump blockJump d (none t lt)
    have ps : Present (weight e) y := (twoOften jump.choice.seen).present (i := 1) (by decide)
    have eq := middle ps jump.high jump.low
    exact eq ▸ jump
  rcases ne.lt_or_gt with lt|gt
  · exact Or.inr ⟨seen,lt⟩
  exact Or.inl (middle seen gt top)
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem steepOnly
    (escape : LastPair w C e B M z m → ∃ t, Irr (weight e) z t)
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (blockMiddle : ∀ r a b y, MiddleCase w C e B M z m r a b y → False)
    (rise : FirstRise w C e B M z m m) :
    ∃ r b, Steep w C e B M z m r b := by
  apply h.steepCase escape blockJump rise
  intro t low
  refine ⟨low,?_⟩
  intro pair
  obtain ⟨_,_,_,_,d⟩ := h.toMiddleCase escape blockJump (h.anchored blockJump rise ⟨low,pair⟩)
  exact blockMiddle _ _ _ _ d
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingCycle
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {b m r z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem noLast
    (escape : LastPair w C e B M z m → ∃ t, Irr (weight e) z t)
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (blockMiddle : ∀ r a b y, MiddleCase w C e B M z m r a b y → False)
    (blockSteep : ∀ r b, Steep w C e B M z m r b → False)
    (d : FirstRise w C e B M z m m) : False := by
  obtain ⟨_,_,steep⟩ := h.steepOnly escape blockJump blockMiddle d
  exact blockSteep _ _ steep
end Stream
end Isolated

/-- A terminal pair must have an irregular lower label. -/
def H1 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (z m : ℕ),
    Isolated.StreamSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e →
    Isolated.LastPairSpec w ⟨c,l⟩ e B M z m → ∃ t, Isolated.Irr (Isolated.weight e) z t

/-- A jump from an irregular lower label to a regular lower label is impossible. -/
def H2 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (z m t y₀ : ℕ),
    Isolated.StreamSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e →
    Isolated.FirstRiseSpec w ⟨c,l⟩ e B M z m m →
    Isolated.JumpToSpec w ⟨c,l⟩ e B z t y₀ → False

/-- The intermediate configuration with a regular lower label is impossible. -/
def H3 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (z m r a₀ b y₀ : ℕ),
    Isolated.StreamSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e →
    Isolated.MiddleCaseSpec w ⟨c,l⟩ e B M z m r a₀ b y₀ → False

/-- The steep configuration with no regular lower label is impossible. -/
def H4 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (z m r b : ℕ),
    Isolated.StreamSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e →
    Isolated.SteepSpec w ⟨c,l⟩ e B M z m r b → False

theorem assemble (escape : H1) (blockJump : H2) (blockMiddle : H3) (blockSteep : H4) :
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (z m : ℕ),
    Isolated.StreamSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e →
    Isolated.FirstRiseSpec w ⟨c,l⟩ e B M z m m → False := by
  intro w B M a k c l x y u v L e z m path hit
  let A : Marker := ⟨a,k⟩
  let C : Marker := ⟨c,l⟩
  let R : Row := ⟨w,k,x,y⟩
  let S : Row := ⟨w,l,u,v⟩
  have h := (Isolated.Stream.iff_spec w A C R S B M L e).mpr path
  have d := (Isolated.FirstRise.iff_spec w C e B M z m m).mpr hit
  refine h.noLast ?_ ?_ ?_ ?_ d
  · intro pair
    exact escape w B M a k c l x y u v L e z m path
      ((Isolated.LastPair.iff_spec w C e B M z m).mp pair)
  · intro t j rise jump
    exact blockJump w B M a k c l x y u v L e z m t j path
      ((Isolated.FirstRise.iff_spec w C e B M z m m).mp rise)
      ((Isolated.JumpTo.iff_spec w C e B z t j).mp jump)
  · intro r i b j mid
    exact blockMiddle w B M a k c l x y u v L e z m r i b j path
      ((Isolated.MiddleCase.iff_spec w C e B M z m r i b j).mp mid)
  intro r b steep
  exact blockSteep w B M a k c l x y u v L e z m r b path
    ((Isolated.Steep.iff_spec w C e B M z m r b).mp steep)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1.H2 := by
  exact assemble

end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1_H2_R1
