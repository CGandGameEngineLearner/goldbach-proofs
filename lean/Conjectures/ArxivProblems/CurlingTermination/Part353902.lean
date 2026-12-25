import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3539022
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/353902, Apache-2.0. -/
namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1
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
end ATape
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
omit h in
lemma rising (rise : FirstRise w C e B M z m m') : CurlingWords.Present (weight e) m := by
  obtain ⟨i,_,eq⟩ := rise.pick
  rw [←eq]
  exact rise.row.present i
lemma sideExit (rise : FirstRise w C e B M z m m') (l : z < weight e i) (u : weight e i < m) :
    ∃ n a b s, SplitAt w C e m (weight e i) n a b s := by
  obtain ⟨_,_,_,_,_,_,_,_,n,g,_⟩ := h.sixRise rise
    (h.highTriple rise (rise.row.present i) l) u
  obtain ⟨_,_,_,_,q,win,cmp,src⟩ := g.hit
  exact ⟨_,_,_,_,h.completeSplit win cmp (src : weight e (n-3*q) = weight e i)⟩
end Stream

namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma sideStep (row : BaseRow w C e B M z m') (seen : CurlingWords.Present (weight e) m) (r : RiseAt w A C S z m)
    (d : SplitAt w C e m z n i b j) (lt : weight e n < m)
    (gate : Gate w C f O) (eq : countOf w A C S m = t+countOf w A C S z+2)
    (two : binary w A C X Y (countOf w A C S m)) :
    ∃ V k, (V = O ∨ V = X ∨ V = Y) ∧ BreakAt (token w A C S m t) V k ∧
      Charge w f A.len (token w A C S m t) (incoming w A C S z) O k 1 := by
  obtain ⟨c,a,mc,p,_⟩ := h.latePass seen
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
lemma sideTurn (row : BaseRow w C e B M z m') (seen : CurlingWords.Present (weight e) m) (up : FirstPay w C e B z z m)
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
  obtain ⟨V,l,br,cmp,bill⟩ := h.sideStep row seen r d lt gate eq x
  obtain ⟨low,bill'⟩ := h.turn_bill hit lo hi (x t (by omega)) co br cmp bill
  obtain ⟨h',_,h0⟩ := seen 0
  have high := h.lower_triple (m:=m) ⟨h',h0⟩ big eq rfl low x
  rw [high] at co bill'
  exact ⟨t,O,_,_,j,k,gate,big,eq,lo,hi,x,rfl,rfl,low,high,co,bill'⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (turn : Turn w A C S f z m t O X Y j k)
include turn
lemma sideKnown (row : BaseRow w C e B M z m') : Known w f X := by
  obtain ⟨i,tag⟩ := row.sample
  rw [←turn.first,←tag]
  exact h.knownA i 0 (by have p := turn.pos; rw [←tag] at p; omega)
lemma sideLow (seen : CurlingWords.Present (weight e) m) (row : BaseRow w C e B M z m')
    (sup : Supported w f A.len X O Y j k (digits w A C X (countOf w A C S z)) 1
      (countOf w A C S z)) :
    ∀ i, 0 < i → i < countOf w A C S z → digits w A C X (countOf w A C S z) i = 0 := by
  intro i pos lt
  refine (sup.mid i pos lt).resolve_right ?_
  intro high
  obtain ⟨cmp,_,r,u,cl⟩ := h.classify (h.sideKnown turn row) turn.small turn.big sup
    ⟨i,lt,high⟩ (Or.inr turn.co)
  cases u
  · exact h.short_block turn cmp cl sup
  obtain ⟨i,_,tag⟩ := seen 0
  have free := h.free i
  rw [tag] at free
  apply turn.no_attach free cl.len cl.read
  rcases cl.first.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact endChecks.2.1
  exact endChecks.1
end ATape

namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma sideTwo (seen : CurlingWords.Present (weight e) m) (turn : Turn w A C S f z m t O X Y j k) (row : BaseRow w C e B M z m') :
    countOf w A C S z = 2 ∧ Charge w f A.len X X O k 1 := by
  have sup := h.read_preferred turn.gate (h.sideKnown turn row) turn.small turn.big
    row.toPreferred row.minimum (turn.two.take (by have := turn.size; omega))
  exact unary_step (h.sideLow turn seen row sup) turn.pos sup (by rcases turn.bill.clip with c|c <;> omega)
lemma sideRead (turn : Turn w A C S f z m t O X Y j k)
    (rise : FirstRise w C e B M z m m') (two : countOf w A C S z = 2) :
    Supported w f A.len X O Y j k (digits w A C X (countOf w A C S m)) 3
      (countOf w A C S m) := by
  obtain ⟨c,a,tag,p,offer⟩ := h.latePass (Stream.rising rise)
  have := turn.size
  apply h.support (h.makeScript turn.gate turn.two p) p (by decide) (by omega)
    turn.gate (h.sideKnown turn rise.row) turn.small turn.big
  intro i l hi b d br
  obtain ⟨p',s,u,q,r,v⟩ := offer _ (by omega) b d br
  obtain ⟨n,_,_,_,_,win,cmp,targ,_⟩ := rise.pay.pay
  have main := h.moveFork win.fork (targ.trans tag.symm) rfl
  have least := h.leastSelected p tag (z:=z) (by rw [cmp]; exact rise.pick) main
    (by rw [cmp]; omega : countOf w A C S (weight e (n-1)) < i) hi
  have := h.internal p (by omega : a < a+i) (by omega) least v
  exact ⟨p',s,u,q,r,v,by omega⟩
variable (turn : Turn w A C S f z m t O X Y j k)
include turn
lemma sideCount (rise : FirstRise w C e B M z m m') (two : countOf w A C S z = 2)
    (p : Charge w f A.len X X O k 1) : countOf w A C S m = 4 := by
  have sup := h.sideRead turn rise two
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
lemma sideMiddle (rise : FirstRise w C e B M z m m')
    (two : countOf w A C S z = 2) (four : countOf w A C S m = 4)
    (p : Charge w f A.len X X O k 1) (l : z < weight e a) (u : weight e a < m) : False := by
  have mid : countOf w A C S (weight e a) = 3 := by
    obtain ⟨i,eq⟩ := rise.row.sample
    obtain ⟨b,_,e'⟩ := Stream.rising rise 0
    have lo := h.count_lt i a
    have hi := h.count_lt a b
    rw [eq] at lo
    rw [e'] at hi
    omega
  obtain ⟨n,i,b,s,exit⟩ := h.sideExit rise l u
  exact h.turnBan turn (rise.row.present a) exit (by omega)
    ((prefix_token (h.rise_pay rise.pay) (by omega : 0 < countOf w A C S z-1)).trans turn.first) p
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma markedStep (row : BaseRow w C e B M z m') (seen : CurlingWords.Present (weight e) m) (r : RiseAt w A C S z m)
    (d : SplitAt w C e m z n i b j) (lt : weight e n < m)
    (gate : Gate w C f O) (eq : countOf w A C S m = t+countOf w A C S z+2)
    :
    ∃ V k, ((t+1 = countOf w A C S (weight e n) ∧ V = O) ∨
      (t+1 < countOf w A C S (weight e n) ∧ V = token w A C S (weight e n) t)) ∧ BreakAt (token w A C S m t) V k ∧
      Charge w f A.len (token w A C S m t) (incoming w A C S z) O k 1 := by
  obtain ⟨c,a,mc,p,_⟩ := h.latePass seen
  obtain ⟨u,v,nu,q,_⟩ := h.latePass (row.present n)
  have fo := h.moveFork d.fork nu.symm (d.base.trans mc.symm)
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
    · refine Or.inl ⟨ed,?_⟩
      rw [show v+1+t = v+countOf w A C S (weight e n) by omega,h.gate_label gate q.stop]
    exact Or.inr ⟨by omega,q.self _ (by omega)⟩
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
lemma sideBig (rise : FirstRise w C e B M z m m') (big : 1 < countOf w A C S z)
    (d : SplitAt w C e m z n i b s) (lo : z < weight e n) (lt : weight e n < m) : False := by
  have seen := Stream.rising rise
  obtain ⟨_,_,_,_,_,_,p⟩ := h.sideTurn rise.row seen rise.pay big d lt
  obtain ⟨two,bill⟩ := h.sideTwo seen p rise.row
  exact h.sideMiddle p rise two (h.sideCount p rise two bill) bill lo lt
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
noncomputable def tourCode (w : Line) (A C : Marker) (O : ℤ × Line) (n i : ℕ) :=
  if i = 0 ∨ i = n then O else selfList w A C n (i-1)
lemma tourInside (pos : 0 < i) (lt : i < countOf w A C S m) :
    tourCode w A C O (countOf w A C S m) i = token w A C S m (i-1) := by
  unfold tourCode
  rw [ite_eq_right (by omega)]
  rfl

structure LanePay (w : Line) (A C : Marker) (f : ℕ → ℤ) (O : ℤ × Line)
    (n i q r : ℕ) (s : ℤ) : Prop where
  pos : 0 < q
  clip : r ≤ 1
  fit : 3*q ≤ i+r
  br : BreakAt (tourCode w A C O n (i-q)) (tourCode w A C O n i) s
  bill : Charge w f A.len (tourCode w A C O n (i-q)) (tourCode w A C O n (viewed i q r))
    (tourCode w A C O n (i+r-3*q)) s r
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma readTour (gate : Gate w C f O) (p : Passage w A C e f n a g) (hi : i ≤ g) :
    letters w f (a+i) = tourCode w A C O g i := by
  unfold tourCode
  split
  next d =>
    rcases d with rfl|rfl
    · exact h.gate_label gate p.start
    exact h.gate_label gate p.stop
  rw [show a+i = a+1+(i-1) by omega]
  exact p.self _ (by omega)
lemma lanePay (rise : FirstRise w C e B M z m m')
    (gate : Gate w C f O) (gt : countOf w A C S z < i) (le : i ≤ countOf w A C S m)
    (known : Known w f X) (br : BreakAt X (tourCode w A C O (countOf w A C S m) i) j) :
    ∃ q r s, LanePay w A C f O (countOf w A C S m) i q r s := by
  obtain ⟨n,a,tag,p,off⟩ := h.latePass (Stream.rising rise)
  obtain ⟨b,eq⟩ := known
  have cmp := br
  rw [←eq,←h.readTour gate p le] at cmp
  have fork := cmp.toFork (h.trace.step b) (h.trace.step (a+i))
  obtain ⟨x,s,u,q,r,d⟩ := off _ (by omega) b j fork
  obtain ⟨v,_,_,_,_,up,prev,targ,_⟩ := rise.pay.pay
  have main := h.moveFork up.fork (targ.trans tag.symm) rfl
  have least := h.leastSelected p tag (z:=z) (by rw [prev]; exact rise.pick) main (i:=i)
    (by rw [prev]; exact gt) le
  have fit := h.internal p (by omega : a < a+i) (by omega) least d
  have := d.small
  have := d.pos
  have pay := h.charge d
  have decision : BreakAt (letters w f (a+i-q)) (letters w f (a+i)) s := BreakAt.ofFork d.fork
  rw [show a+i-q = a+(i-q) by omega,h.readTour gate p (by omega)] at decision pay
  rw [h.readTour gate p le] at decision
  rw [show viewed (a+i) q r = a+viewed i q r by unfold viewed; omega,
    show a+i+r-3*q = a+(i+r-3*q) by omega,h.readTour gate p (by unfold viewed; omega),
    h.readTour gate p (by omega)] at pay
  exact ⟨q,r,s,d.pos,d.small,by omega,decision,pay⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
lemma laneEnd (pay : LanePay w A C f O g g q r s)
    (size : g = 4 ∨ g = 6)
    (lo : BreakAt X O k) (hi : BreakAt O Y j) (part : X.1-k < A.len)
    (first : selfList w A C g 0 = Y)
    (pen : selfList w A C g (g-3) = X) (last : selfList w A C g (g-2) = Y) : False := by
  have := pay.pos
  have := pay.clip
  have := pay.fit
  have br := pay.br
  have bill := pay.bill
  have head : tourCode w A C O g 1 = Y := by
    unfold tourCode
    rw [ite_eq_right (by omega)]
    exact first
  have tail : tourCode w A C O g (g-1) = Y := by
    unfold tourCode
    rw [ite_eq_right (by omega),show g-1-1 = g-2 by omega,last]
  have edge : tourCode w A C O g (g-2) = X := by
    unfold tourCode
    rw [ite_eq_right (by omega),show g-2-1 = g-3 by omega,pen]
  have stop : tourCode w A C O g g = O := by simp [tourCode]
  rcases show q = 1 ∨ (q = 2 ∧ g = 6) by omega with one|⟨two,len⟩
  · rw [one,tail,stop] at br
    exact hi.anti br
  rw [two,edge,stop] at br
  have eq := lo.unique br
  rcases show r = 0 ∨ r = 1 by omega with zero|one
  · rw [zero,two,edge] at bill
    have u := bill.clip
    omega
  rw [one,two,show viewed g 2 1 = g-1 by unfold viewed; omega,
    show g+1-3*2 = 1 by omega,head,tail] at bill
  exact bill.suffix.ne rfl
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma laneNext (rise : FirstRise w C e B M z m m') (one : countOf w A C S z = 1)
    (gate : Gate w C f O) (hi : BreakAt O (token w A C S m 1) j)
    (len : 2 < countOf w A C S m) :
    ∃ s, BreakAt (token w A C S m 0) (token w A C S m 1) s ∧
      Charge w f A.len (token w A C S m 0) (token w A C S m 0) O s 1 := by
  have br : BreakAt O (tourCode w A C O (countOf w A C S m) 2) j := by
    rw [tourInside (by decide) len]
    exact hi
  have known : Known w f O := by
    obtain ⟨n,_,_,tag⟩ := gate
    exact ⟨n,tag⟩
  obtain ⟨q,r,s,pay⟩ := h.lanePay rise gate (by omega) len.le known br
  have := pay.pos
  have := pay.clip
  have := pay.fit
  have eq : q = 1 := by omega
  have ee : r = 1 := by omega
  subst q r
  have d := pay.br
  have p := pay.bill
  have start : tourCode w A C O (countOf w A C S m) 0 = O := by simp [tourCode]
  have low : tourCode w A C O (countOf w A C S m) 1 = token w A C S m 0 :=
    tourInside (by decide) (by omega)
  rw [show 2-1 = (1:ℕ) by decide,low,tourInside (by decide) len] at d
  rw [show viewed 2 1 1 = 1 by rfl,show 2+1-3*1 = (0:ℕ) by decide,
    show 2-1 = (1:ℕ) by decide,start,low] at p
  exact ⟨s,d,p⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma laneRepeat (rise : FirstRise w C e B M z m m') (one : countOf w A C S z = 1)
    (gate : Gate w C f O) (hi : BreakAt O (token w A C S m 0) j)
    (len : 2 < countOf w A C S m) (rep : token w A C S m 0 = token w A C S m 1) : False := by
  rw [rep] at hi
  obtain ⟨_,v,_⟩ := h.laneNext rise one gate hi len
  exact digit_ne v.less rep
lemma laneOne (rise : FirstRise w C e B M z m m') (one : countOf w A C S z = 1)
    (gate : Gate w C f O) (hi : BreakAt O (token w A C S m 0) j)
    (len : 2 < countOf w A C S m) (lo : z < weight e n) (lt : weight e n < m)
    (size : countOf w A C S (weight e n)+1 = countOf w A C S m)
    (cp : ∀ i, i < countOf w A C S m-3 → token w A C S m i = token w A C S m (i+1))
    (br : BreakAt (token w A C S m (countOf w A C S m-3))
      (token w A C S (weight e n) (countOf w A C S m-3)) k) : False := by
  have short : countOf w A C S m = 3 := by
    by_contra bad
    exact h.laneRepeat rise one gate hi len (cp 0 (by omega))
  rw [show countOf w A C S m-3 = 0 by omega] at br
  have id : token w A C S (weight e n) 0 = token w A C S m 1 := by
    unfold token
    rw [self_shift (z:=countOf w A C S m) (by omega),
      show 0+(countOf w A C S m-countOf w A C S (weight e n)) = 1 by omega]
  rw [id] at br
  obtain ⟨s,u,bill⟩ := h.laneNext rise one gate (hi.chain br).2 len
  obtain ⟨_,_,_,_,d⟩ := h.sideExit rise lo lt
  have inc : incoming w A C S (weight e n) = token w A C S m 0 := by
    rw [incoming_eq (z:=m) (by omega),show countOf w A C S m-countOf w A C S (weight e n)-1 = 0 by omega]
    rfl
  let X := token w A C S m 0
  apply h.no_adjacent gate d (rise.row.present n) size.symm (k:=Amount X X s 1)
  · rw [inc]
    exact bill.suffix
  rw [inc]
  change X.1 < X.1-s+X.1
  have l : s < X.1 := u.short
  omega
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma laneTwo (rise : FirstRise w C e B M z m m') (one : countOf w A C S z = 1)
    (gate : Gate w C f O) (hi : BreakAt O (token w A C S m 0) j)
    (len : 4 ≤ countOf w A C S m)
    (cp : ∀ i, i < countOf w A C S m-3 → token w A C S m i = token w A C S m (i+2))
    (lo : BreakAt (token w A C S m (countOf w A C S m-3)) O k)
    (part : (token w A C S m (countOf w A C S m-3)).1-k < A.len) : False := by
  obtain ⟨n,_,tag⟩ := Stream.rising rise 0
  have bound : countOf w A C S m ≤ 6 := by
    by_contra! bad
    have free := h.free n
    rw [tag] at free
    apply free 0 2 (by decide) (by omega)
    intro i l r
    exact cp i (by omega)
  have size : countOf w A C S m = 4 ∨ countOf w A C S m = 6 := by
    by_contra! bad
    rw [show countOf w A C S m-3 = 0+2 by omega,←cp 0 (by omega)] at lo
    exact lo.anti hi
  have last : token w A C S m (countOf w A C S m-2) = token w A C S m 0 := by
    rcases size with eq|eq
    · rw [show countOf w A C S m-2 = 0+2 by omega,←cp 0 (by omega)]
    rw [show countOf w A C S m-2 = 2+2 by omega,←cp 2 (by omega),←cp 0 (by omega)]
  have end_ : tourCode w A C O (countOf w A C S m) (countOf w A C S m) = O := by simp [tourCode]
  have known : Known w f (token w A C S m (countOf w A C S m-3)) := by
    rw [←tag] at len ⊢
    exact h.knownA n _ (by omega)
  obtain ⟨_,_,_,d⟩ := h.lanePay rise gate (by omega) le_rfl known (by rw [end_]; exact lo)
  exact laneEnd d size lo hi part rfl rfl last
lemma unitSource (rise : FirstRise w C e B M z m m') (one : countOf w A C S z = 1)
    (d : SplitAt w C e m z n i b s) (l : z < weight e n) (r : weight e n < m) : False := by
  have base := h.rise_pay rise.pay
  obtain ⟨_,de,_⟩ := (h.full_rise base d r).resolve_left (lt_irrefl _)
  obtain ⟨O,gate⟩ := h.gate_exists
  obtain ⟨u,hi,_⟩ := h.pay_in gate rise.pay
  rw [one,show 1-1 = (0:ℕ) by decide] at hi
  have more : 1 < countOf w A C S (weight e n) := by
    rw [←one,←d.source,h.count_lt,d.source]
    exact l
  have less : countOf w A C S (weight e n) < countOf w A C S m := by
    rw [←d.base,h.count_lt,d.base]
    exact r
  obtain ⟨_,cp⟩ := h.key_agree d
  rw [one] at cp
  have period (p : ℕ) (eq : countOf w A C S m-countOf w A C S (weight e n) = p) :
      ∀ i, i < countOf w A C S m-3 → token w A C S m i = token w A C S m (i+p) := by
    intro i v
    rw [←eq]
    exact (cp i (by omega)).trans (self_shift less.le i)
  obtain ⟨V,k,casesV,br,bill⟩ := h.markedStep rise.row (Stream.rising rise) base d r gate
    (t:=countOf w A C S m-3) (by omega)
  rcases casesV with ⟨sz,rfl⟩|⟨sz,rfl⟩
  · exact h.laneTwo rise one gate hi (by omega) (period 2 (by omega)) br
      (bill.clip.resolve_left (by omega)).2
  exact h.laneOne rise one gate hi (by omega) l r (by omega) (period 1 (by omega)) br
end ATape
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

/- Excluding a return strictly between the preferred label and its first rise -/

theorem noInner (d : FirstRise w C e B M z m m') (v : SplitAt w C e m z n i b s)
    (lo : z < weight e n) (lt : weight e n < m) : False := by
  obtain ⟨f,tape⟩ := h.tape
  have pos := (h.rise_pay d.pay).pos
  rcases show 1 = countOf w A C S z ∨ 1 < countOf w A C S z by omega with one|big
  · exact tape.unitSource d one.symm v lo lt
  exact tape.sideBig d big v lo lt

theorem noInteriorSource {v : ℕ} (d : Interior w C e B M z v m) (sel : Selection w C e B 0 v z a)
    (lo : z < a) (lt : a < v) : False := by
  obtain ⟨n,g,rfl⟩ := sel
  obtain ⟨_,_,_,_,q,win,cmp,src⟩ := g.hit
  exact h.noInner d.toFirstRise (h.completeSplit win cmp (src : weight e (n-3*q) = z)) lo lt
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {i j k l m n t v z : ℕ}

/- The two switch preferences coincide -/

lemma Spaced.shortSkip (d : Spaced w C e B M z v m)
    (s : Skipped (weight e) m i n) : Seen (weight e) i (n + 1) := by
  obtain ⟨r,len,top⟩ := d.near i
  have le : n ≤ r := le_of_not_gt fun lt => (s.first r lt).ne top
  exact d.seen _ (by omega)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem sameBack (d : Spaced w C e B M z v m)
    (p : Skipped (weight e) m i n) (q : Skipped (weight e) m j k)
    (left : l ≤ n) (right : l ≤ k) :
    weight e (i + (n - l)) = weight e (j + (k - l)) := by
  obtain ⟨u,eq⟩ := d.row.maxSeen
  have a := d.shortSkip p
  have b := d.shortSkip q
  rw [← eq] at p q
  rcases le_total k n with le|le
  · have cp := h.chain p q a b le (k - l) (by omega)
    rwa [show n - k + (k - l) = n - l by omega] at cp
  have cp := h.chain q p b a le (n - l) (by omega)
  rw [show k - n + (n - l) = k - l by omega] at cp
  exact cp.symm
lemma shortVZ (d : Interior w C e B M z v m) (i : ℕ)
    (a : weight e i = m) (b : weight e (i + 1) = v) (c : weight e (i + 2) = z)
    (end_ : weight e (i + 3) = m) : False := by
  have gap : GapSeen (weight e) v m 2 := by
    refine ⟨fun j => weight e (i + j),d.row.short i (by decide),⟨by decide,
      lt_of_lt_of_eq d.below a.symm,b,?_,lt_of_lt_of_eq d.below end_.symm⟩,end_⟩
    intro r lo hi
    rcases show r = 1 ∨ r = 2 by omega with rfl|rfl
    · exact b.le
    exact c.le.trans d.lt.le
  have := (h.gapFour d gap).1
  omega
lemma skippedVZ (d : Interior w C e B M z v m)
    (p : Triple (weight e) v z m) :
    ∃ i, Skipped (weight e) m i 2 ∧ weight e i = v ∧ weight e (i + 1) = z := by
  obtain ⟨i,_,a,b,c⟩ := p 0
  refine ⟨i,⟨?_,c.ge,?_⟩,a,b⟩
  · intro r l
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · exact lt_of_eq_of_lt a d.below
    exact lt_of_eq_of_lt b (d.lt.trans d.below)
  intro j high cp
  exact h.shortVZ d j (le_antisymm (d.row.top j) high) ((cp 0 (by decide)).trans a)
    ((cp 1 (by decide)).trans b) ((cp 2 (by decide)).trans c)
lemma belowVZ (d : Spaced w C e B M z v m)
    (p : Triple (weight e) v z m) (s : Skipped (weight e) m i n)
    (low : weight e i < z) (small : ∀ j, j < n → weight e (i + j) ≤ z) : False := by
  obtain ⟨k,q,start,next⟩ := h.skippedVZ d.toInterior p
  have := d.lt
  have := d.below
  rcases lt_or_ge n 2 with short|long
  · rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
    · have bad : m ≤ weight e i := s.last
      omega
    have eq : weight e i = weight e (k + 1) := h.sameBack d s q (l := 1) le_rfl (by decide)
    omega
  have eq : weight e (i + (n - 2)) = weight e k := h.sameBack d s q long le_rfl
  have := small (n - 2) (by omega)
  omega
end Stream
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {i m n q r t u v z : ℕ}

structure Ladder (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop
    extends SoleHigh w C e B M z v m where
  last : LateSplit w C e v m
  alphabet : ∀ i, weight e i = z ∨ weight e i = v ∨ weight e i = m
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma ladderFork (d : Ladder w C e B M z v m)
    (fo : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j) :
    LateSplit w C e (weight e i) (weight e n) := by
  have less := h.forkPrice fo
  have first := h.latePrice d.pick.late
  have last := h.latePrice d.last
  have ne := d.row.least _ _ _ fo
  rcases d.alphabet i with l|l|l
  · rw [l]
    rcases (d.alphabet n).resolve_left ne with r|r
    · rw [r]
      exact d.pick.late
    rw [r]
    exact h.extendLate d.pick.late d.last
  · rw [l] at less ⊢
    rcases (d.alphabet n).resolve_left ne with r|r
    · rw [r] at less
      omega
    rw [r]
    exact d.last
  rw [l] at less
  rcases (d.alphabet n).resolve_left ne with r|r
  · rw [r] at less
    omega
  rw [r] at less
  omega
lemma ladderClip (d : Ladder w C e B M z v m)
    (fo : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)
    (win : F3Trace.Window w C e n j p s f B q r) :
    r = 1 ∧ weight e (n - q) = weight e i := by
  rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact False.elim (h.fullApart (h.ladderFork d win.fork) win)
  have data : ClipPay w C e B q (weight e i) (weight e (n - q)) (weight e n) :=
    ⟨n,j,p,s,f,win,rfl,rfl,i,rfl,fo⟩
  exact ⟨rfl,le_antisymm (h.clip_le data).1 (h.lateFloor (h.ladderFork d fo) fo win)⟩
lemma noZZ (d : Ladder w C e B M z v m) (pos : 0 < i)
    (l : weight e i = z) : weight e (i + 1) ≠ z := by
  intro r
  have bad := h.ordered (i - 1) 1 (by decide) (by
    intro k lk uk
    rw [show k = 1 by omega,show i - 1 + 1 = i by omega,l,r])
  rw [show i - 1 + 1 = i by omega,l] at bad
  have := d.alphabet (i - 1)
  have := d.lt
  have := d.below
  omega
lemma ladderPrimary (d : Ladder w C e B M z v m)
    (win : F3Trace.Window w C e n j p s f B q 1)
    (base : weight e (n - q) = z) (prev : weight e (n - 1) ≠ z) :
    weight e (second n q) = v := by
  have := win.pos
  have := win.fits
  have big : q ≠ 1 := by intro eq; subst q; exact prev base
  have low := h.secondLt win (u := n + 1 - 3 * q) (by omega)
  have top := d.row.top (n + 1 - 3 * q)
  have ne : weight e (second n q) ≠ z := by
    rw [second,ite_eq_right big]
    exact h.noZZ d (by omega) base
  have := d.alphabet (second n q)
  omega
lemma ladderNext (d : Ladder w C e B M z v m)
    (win : F3Trace.Window w C e n j p s f B q 1)
    (cmp : weight e (n - q) = v) (sec : weight e (second n q) = z)
    (st : n + 1 = u + 3 * q) : weight e (u + 1) ≠ z := by
  have := win.pos
  have := d.lt
  have big : q ≠ 1 := by
    intro eq
    subst q
    rw [second,ite_eq_left rfl] at sec
    omega
  rw [second,ite_eq_right big] at sec
  rw [h.trail win (i := u + 1) (by omega) (by omega)]
  by_cases two : q = 2
  · rw [show u + 1 + q = n - q by omega,cmp]
    omega
  rw [h.trail win (i := u + 1 + q) (by omega) (by omega),
    show u + 1 + q + q = n - q + 1 + 1 by omega]
  exact h.noZZ d (by omega) sec
end Stream
end Isolated

namespace CurlingPairs
open F1.EventWidth
variable {D : ℕ → ℕ} {z K a b k N : ℕ}
def record (D : ℕ → ℕ) (z : ℕ) (small : ∀ i, D i < K) (i : ℕ) : Bool ⊕ Fin K :=
  if i % 2 = 0 then .inl (decide (D (i / 2) = z)) else .inr ⟨D (i / 2),small _⟩
variable (small : ∀ i, D i < K)
lemma parity (eq : record D z small a = record D z small b) : a % 2 = b % 2 := by
  unfold record at eq
  split at eq
  · split at eq
    · omega
    contradiction
  split at eq
  · contradiction
  omega
lemma value (odd : a % 2 = 1) (eq : record D z small a = record D z small b) :
    D (a / 2) = D (b / 2) := by
  have := parity small eq
  rw [record,record,ite_eq_right (by omega : a % 2 ≠ 0),ite_eq_right (by omega : b % 2 ≠ 0)] at eq
  exact congrArg Fin.val (Sum.inr.inj eq)
lemma test (even : a % 2 = 0) (eq : record D z small a = record D z small b) :
    D (a / 2) = z ↔ D (b / 2) = z := by
  have same := parity small eq
  rw [record,record,ite_eq_left even,ite_eq_left (same.symm.trans even)] at eq
  simpa using Sum.inl.inj eq
lemma recordFree (free : NoCube D 0) : NoCube (record D z small) N := by
  intro i _ p pos cp
  have := parity small (cp 0 (by omega))
  have even : p = 2 * (p / 2) := by omega
  apply free (i / 2) (by omega) (p / 2) (by omega)
  intro j hj
  let t := 2 * j + (1 - i % 2)
  have odd : (i + t) % 2 = 1 := by unfold t; omega
  have eq := value small odd (cp t (by unfold t; omega))
  rwa [show (i + t) / 2 = i / 2 + j by unfold t; omega,
    show (i + t + p) / 2 = i / 2 + j + p / 2 by unfold t; omega] at eq
lemma history (ha : 2 * k + 2 ≤ a) (hb : 2 * k + 2 ≤ b)
    (cp : PastEq (record D z small) a b (2 * k + 2)) :
    a % 2 = b % 2 ∧ PastEq D (a / 2) (b / 2) k ∧
    (a % 2 = 1 → (D (a / 2) = z ↔ D (b / 2) = z)) := by
  have eq := cp 0 (by omega)
  have := parity small eq
  have same : a % 2 = b % 2 := by omega
  refine ⟨same,?_,?_⟩
  · intro i l
    let j := 2 * i + a % 2
    have odd : (a - (j + 1)) % 2 = 1 := by unfold j; omega
    have h := value small odd (cp j (by unfold j; omega))
    rwa [show (a - (j + 1)) / 2 = a / 2 - (i + 1) by unfold j; omega,
      show (b - (j + 1)) / 2 = b / 2 - (i + 1) by unfold j; omega] at h
  intro odd
  have h := test small (by omega) eq
  rwa [show (a - (0 + 1)) / 2 = a / 2 by omega,
    show (b - (0 + 1)) / 2 = b / 2 by omega] at h
lemma agree (par : a % 2 = b % 2)
    (first : a % 2 = 0 → (D (a / 2) = z ↔ D (b / 2) = z))
    (last : a % 2 = 1 → D (a / 2) = D (b / 2)) :
    record D z small a = record D z small b := by
  by_cases even : a % 2 = 0
  · rw [record,record,ite_eq_left even,ite_eq_left (par.symm.trans even)]
    simp [first even]
  rw [record,record,ite_eq_right even,ite_eq_right (by omega : b % 2 ≠ 0)]
  exact congrArg Sum.inr (Fin.ext (last (by omega)))
end CurlingPairs

namespace Isolated
open F1.EventWidth CurlingPairs
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b N z : ℕ} {pay : ℕ → Prop} {edge : ℕ → ℕ → Prop}
def DoubleTicket (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ)
    (pay : ℕ → Prop) (edge : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  pay a ∧ ∃ i c, edge a c ∧ c ≤ 2 * i + 2 ∧ Witness w C e B (a / 2) (b / 2) i

structure DoubleBalance (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z : ℕ)
    (pay : ℕ → Prop) (edge : ℕ → ℕ → Prop) (N : ℕ) : Prop where
  issue : ∀ a, N ≤ a → pay a → ∃ i, edge a i
  back : ∀ a i, N ≤ a → pay a → edge a i → i ≤ a ∧ pay i
  unique : ∀ a b i, N ≤ a → N ≤ b → pay a → pay b → edge a i → edge b i → a = b
  ask : ∀ a b j, N ≤ a → N ≤ b → weight e (a / 2 - 1) = weight e (b / 2 - 1) →
    (a % 2 = 0 ↔ weight e (b / 2) = z) →
    ForkAt w C (e (a / 2)) (e (a / 2 + 1)) (e (b / 2)) (e (b / 2 + 1)) j →
    DoubleTicket w C e B pay edge a b
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma doubleFork (law : DoubleBalance w C e B z pay edge N) (row : Preferred w C e z)
    (ha : N ≤ a) (hb : N ≤ b) (prev : weight e (a / 2 - 1) = weight e (b / 2 - 1))
    (first : a % 2 = 0 → ¬ (weight e (a / 2) = z ↔ weight e (b / 2) = z))
    (last : a % 2 = 1 → (weight e (a / 2) = z ↔ weight e (b / 2) = z))
    (lt : price w C e B (weight e (b / 2)) < price w C e B (weight e (a / 2))) :
    DoubleTicket w C e B pay edge a b := by
  obtain ⟨j,fork⟩ := h.priceFork lt
  have ne := row.least _ _ _ fork
  refine law.ask _ _ _ ha hb prev ⟨?_,?_⟩ fork
  · intro even
    by_contra bad
    exact first even ⟨fun x => (ne x).elim,fun x => (bad x).elim⟩
  intro eq
  by_contra bad
  exact ne ((last (by omega)).mpr eq)

theorem doubleImpossible (law : DoubleBalance w C e B z pay edge N)
    (row : Preferred w C e z) : False := by
  classical
  let src (a : ℕ) := if hit : ∃ i, edge a i then Nat.find hit else a
  have chosen (a : ℕ) (ha : N ≤ a) (pa : pay a) : edge a (src a) := by
    have ex := law.issue a ha pa
    unfold src
    rw [dite_eq_left ex]
    exact Nat.find_spec ex
  have earliest (a i : ℕ) (link : edge a i) : src a ≤ i := by
    have ex : ∃ i, edge a i := ⟨i,link⟩
    unfold src
    rw [dite_eq_left ex]
    exact Nat.find_min' ex link
  have small : ∀ i, weight e i < (2 * B).toNat := fun i => by have := h.small i; omega
  have ban : NoCube (record (weight e) z small) N :=
    recordFree small (fun i _ p pos cp => h.cube_free i p pos cp)
  apply F1.EventWidth.paid (f := src) ban pay
  · exact fun a ha pa => law.back a _ ha pa (chosen a ha pa)
  · intro a ha b hb pa pb eq
    have left := chosen a ha pa
    rw [eq] at left
    exact law.unique a b _ ha hb pa pb left (chosen b hb pb)
  intro d
  let k := 3 * ((((d + 2 : ℕ) : ℤ) + 1) * (2 * B)).toNat + 1
  have large : 3 * ((((d + 2 : ℕ) : ℤ) + 1) * (2 * B)).toNat ≤ k := by dsimp [k]; omega
  have pos : 0 < k := by dsimp [k]; omega
  refine ⟨2 * k + 2,?_⟩
  intro a b ha hb sa sb same
  obtain ⟨par,cp,last⟩ := history small (by omega) (by omega) same
  have prev : weight e (a / 2 - 1) = weight e (b / 2 - 1) := cp 0 pos
  have equal (first : a % 2 = 0 → ¬ (weight e (a / 2) = z ↔ weight e (b / 2) = z)) :
      weight e (a / 2) = weight e (b / 2) := by
    rcases lt_trichotomy (price w C e B (weight e (b / 2))) (price w C e B (weight e (a / 2)))
      with lt|eq|gt
    · obtain ⟨pa,i,c,link,le,t⟩ := h.doubleFork law row (a := a) (b := b)
        (by omega) (by omega) prev first last lt
      have := earliest a c link
      have := sa pa
      exact False.elim (h.shortConflict (d := d + 2) t (by omega) (by omega) (by omega) large cp)
    · exact (h.priceEq eq).symm
    obtain ⟨pb,i,c,link,le,t⟩ := h.doubleFork law row (a := b) (b := a) (by omega) (by omega) prev.symm
      (fun l yes => first (by omega) yes.symm) (fun l => (last (by omega)).symm) gt
    have := earliest b c link
    have := sb pb
    exact False.elim (h.shortConflict (d := d + 2) t (by omega) (by omega) (by omega) large cp.symm)
  refine agree small par ?_ ?_
  · intro even
    by_contra bad
    exact bad (by rw [equal (fun _ => bad)])
  intro odd
  exact equal (fun _ => by omega)
end Stream
end Isolated

namespace Isolated
open F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j : ℤ}
variable {e : ℕ → ℤ} {a b c i m n q u v z : ℕ}
def LMark (D : ℕ → ℕ) (z m a : ℕ) :=
  if a % 2 = 0 then D (a / 2) ≠ z ∧ D (a / 2 - 1) ≠ z else D (a / 2) = m
def LType (D : ℕ → ℕ) (z v a q : ℕ) :=
  (a % 2 = 0 ∧ D (a / 2 - q) = z) ∨ (a % 2 = 1 ∧ D (a / 2 - q) = v)
def LEdge (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z v a c : ℕ) :=
  ∃ u j p s f q, F3Trace.Window w C e (a / 2) j p s f B q 1 ∧
    a / 2 + 1 = u + 3 * q ∧ LType (weight e) z v a q ∧
    ((weight e (second (a / 2) q) = v ∧ c = 2 * u + 1) ∨
     (weight e (second (a / 2) q) = z ∧ c = 2 * u + 2))
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma ladderBack (d : Ladder w C e B M z v m) (paid : LMark (weight e) z m a)
    (edge : LEdge w C e B z v a c) : c ≤ a ∧ LMark (weight e) z m c := by
  obtain ⟨u,_,_,_,_,q,win,st,kind,src⟩ := edge
  have := win.pos
  have := d.lt
  have lt := h.secondLt win st
  rcases src with ⟨sec,rfl⟩|⟨sec,rfl⟩
  · have eq := d.above u (by omega)
    rw [LMark,ite_eq_right (by omega : (2 * u + 1) % 2 ≠ 0),
      show (2 * u + 1) / 2 = u by omega]
    exact ⟨by omega,eq⟩
  have after : weight e (u + 1) ≠ z := by
    rcases kind with ⟨even,cmp⟩|⟨_,cmp⟩
    · rw [LMark,ite_eq_left even] at paid
      have := h.ladderPrimary d win cmp paid.2
      omega
    exact h.ladderNext d win cmp sec st
  rw [LMark,ite_eq_left (by omega : (2 * u + 2) % 2 = 0),show (2 * u + 2) / 2 = u + 1 by omega]
  exact ⟨by omega,after,show weight e u ≠ z by omega⟩

theorem ladderUnique (d : Ladder w C e B M z v m)
    (one : LEdge w C e B z v a c) (two : LEdge w C e B z v b c) : a = b := by
  obtain ⟨u,_,_,_,_,q,win,st,kind,src⟩ := one
  obtain ⟨u',_,_,_,_,q',win',st',kind',src'⟩ := two
  have both : u = u' ∧ weight e (second (a / 2) q) = weight e (second (b / 2) q') := by
    rcases src with ⟨_,_⟩|⟨_,_⟩
    · rcases src' with ⟨_,_⟩|⟨_,_⟩
      · omega
      omega
    rcases src' with ⟨_,_⟩|⟨_,_⟩
    · omega
    omega
  obtain ⟨rfl,eq⟩ := both
  have same := h.partUnique win win' st st' eq
  have width : q = q' := by omega
  have := d.lt
  unfold LType at kind kind'
  rw [same,width] at kind
  omega
lemma ladderEdge (d : Ladder w C e B M z v m) (off : Offers w C e B n)
    (late : n ≤ a / 2) (base : a % 2 = 0 ↔ weight e (b / 2) = z)
    (paid : LMark (weight e) z m a)
    (fo : ForkAt w C (e (a / 2)) (e (a / 2 + 1)) (e (b / 2)) (e (b / 2 + 1)) j) :
    DoubleTicket w C e B (LMark (weight e) z m) (LEdge w C e B z v) a b := by
  obtain ⟨p,s,f,q,r,win⟩ := off _ late _ j fo
  obtain ⟨rfl,cmp⟩ := h.ladderClip d fo win
  have := win.fits
  have lt := h.higher win
  have := d.row.top (a / 2)
  have kind : LType (weight e) z v a q := by
    have := d.alphabet (b / 2)
    unfold LType
    omega
  let u := a / 2 + 1 - 3 * q
  have st : a / 2 + 1 = u + 3 * q := by unfold u; omega
  have low := h.secondLt win st
  have := d.row.top u
  have sec := d.alphabet (second (a / 2) q)
  rcases sec with z'|v'|bad
  · exact ⟨paid,u,2 * u + 2,⟨u,j,p,s,f,q,win,st,kind,.inr ⟨z',rfl⟩⟩,
      le_rfl,j,p,s,f,q,1,win,st,fo⟩
  · exact ⟨paid,u,2 * u + 1,⟨u,j,p,s,f,q,win,st,kind,.inl ⟨v',rfl⟩⟩,
      by omega,j,p,s,f,q,1,win,st,fo⟩
  omega
end Stream
end Isolated

namespace Isolated
open F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j : ℤ}
variable {e : ℕ → ℤ} {a b m n v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma ladderIssue (d : Ladder w C e B M z v m) (off : Offers w C e B n)
    (late : n ≤ a / 2) (paid : LMark (weight e) z m a) :
    ∃ c, LEdge w C e B z v a c := by
  have test : ∃ i j, (a % 2 = 0 ↔ weight e i = z) ∧
      ForkAt w C (e (a / 2)) (e (a / 2 + 1)) (e i) (e (i + 1)) j := by
    by_cases even : a % 2 = 0
    · rw [LMark,ite_eq_left even] at paid
      obtain ⟨i,j,eq,fo⟩ := h.againstPreferred d.row.toPreferred paid.1
      exact ⟨i,j,⟨fun _ => eq,fun _ => even⟩,fo⟩
    rw [LMark,ite_eq_right even] at paid
    obtain ⟨i,eq⟩ := d.pick.present
    have less := h.latePrice d.last
    rw [← eq,← paid] at less
    obtain ⟨j,fo⟩ := h.priceFork less
    exact ⟨i,j,by have := d.lt; omega,fo⟩
  obtain ⟨i,j,base,fo⟩ := test
  have eq : 2 * i / 2 = i := by omega
  obtain ⟨_,_,c,edge,_⟩ := h.ladderEdge d off (b := 2 * i) (j := j) late
    (by rwa [eq]) paid (by rwa [eq])
  exact ⟨c,edge⟩
lemma ladderAsk (d : Ladder w C e B M z v m) (off : Offers w C e B n)
    (ha : 2 * n + 6 ≤ a) (hb : 2 * n + 6 ≤ b)
    (prev : weight e (a / 2 - 1) = weight e (b / 2 - 1))
    (base : a % 2 = 0 ↔ weight e (b / 2) = z)
    (fo : ForkAt w C (e (a / 2)) (e (a / 2 + 1)) (e (b / 2)) (e (b / 2 + 1)) j) :
    DoubleTicket w C e B (LMark (weight e) z m) (LEdge w C e B z v) a b := by
  refine h.ladderEdge d off (by omega) base ?_ fo
  unfold LMark
  split
  · rename_i even
    refine ⟨d.row.least _ _ _ fo,?_⟩
    intro bad
    have ne := h.noZZ d (by omega) (prev.symm.trans bad)
    rw [show b / 2 - 1 + 1 = b / 2 by omega] at ne
    exact ne (base.mp even)
  rename_i odd
  have := h.lateHigher (h.ladderFork d fo)
  have := d.alphabet (b / 2)
  have := d.row.top (a / 2)
  exact d.above _ (by omega)

theorem noLadder (d : Ladder w C e B M z v m) : False := by
  obtain ⟨n,off⟩ := h.offers
  refine h.doubleImpossible (pay := LMark (weight e) z m) (edge := LEdge w C e B z v)
    (N := 2 * n + 6) ?_ d.row.toPreferred
  exact ⟨fun _ l paid => h.ladderIssue d off (by omega) paid,
    fun _ _ _ paid edge => h.ladderBack d paid edge,
    fun _ _ _ _ _ _ _ x y => h.ladderUnique d x y,
    fun _ _ _ l g prev base fo => h.ladderAsk d off l g prev base fo⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i m t v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma belowSkip (d : Spaced w C e B M z v m) (low : weight e i < z)
    (bad : ∀ j, z < weight e j → weight e (j + 1) = weight e i →
      weight e (j + 2) = weight e (i + 1) → False) :
    ∃ n, Skipped (weight e) m i n ∧ ∀ r, r < n → weight e (i + r) ≤ z := by
  have lt := d.lt.trans d.below
  obtain ⟨n,len,top,rest⟩ := d.firstAfter (fun a => z < a) lt i
  change z < weight e (i + n) at top
  have small (r : ℕ) (l : r < n) := le_of_not_gt (rest r l)
  have pos : 0 < n := by
    by_contra! no
    rw [show n = 0 by omega,Nat.add_zero] at top
    omega
  have no (j : ℕ) (gt : z < weight e j)
      (cp : ∀ r, r ≤ n → weight e (j + 1 + r) = weight e (i + r)) : False :=
    bad j gt (cp 0 (by omega)) (cp 1 (by omega))
  refine ⟨n,⟨fun r l => (small r l).trans_lt lt,?_,
    fun j high => no j (lt.trans_le high)⟩,small⟩
  by_contra! lower
  obtain ⟨u,hit⟩ := d.row.maxSeen
  obtain ⟨j,l,cp⟩ := h.afterLarge (n := n) (d.seen i (by omega))
    (fun r hr => (small r hr).trans_lt top) (Or.inr ⟨u,by rwa [hit]⟩)
  exact no j (top.trans_le l) cp
lemma lateNoLow (d : SoleHigh w C e B M z v m) (p : Triple (weight e) v z m)
    (late : LateSplit w C e v m) (i : ℕ) : z ≤ weight e i := by
  by_contra! low
  obtain ⟨n,s,small⟩ := h.belowSkip d.toSpaced low (by
    intro j high one _
    have pay := (h.lowExit d (d.row.pair j) high (lt_of_eq_of_lt one low)).2
    exact h.noEarlyPay pay (lt_of_eq_of_lt one low) (h.extendLate d.pick.late late))
  exact h.belowVZ d.toSpaced p s low small
lemma sideChoice (d : SoleHigh w C e B M z v m) (pa : Present (weight e) a)
    (lo : z < a) (hi : a < v) :
    ∃ b, Triple (weight e) v z b ∧ Selection w C e B 0 v a b ∧ (b < z ∨ b = m) := by
  obtain ⟨x,word,_,_,_,_,four,five,sel⟩ := h.sixRise d.toFirstRise
    (h.highTriple d.toFirstRise pa lo) hi
  have tr := word.triple (i := 4) (by decide)
  change Triple _ (x 4) (x 5) (x 6) at tr
  rw [four,five] at tr
  refine ⟨_,tr,sel,?_⟩
  obtain ⟨i,eq⟩ := sel.present
  have ne : x 6 ≠ z := by
    obtain ⟨j,g,hit⟩ := sel
    obtain ⟨_,_,_,_,_,win,_⟩ := g.hit
    exact hit ▸ d.row.least _ _ _ win.fork
  rcases ne.lt_or_gt with small|big
  · exact .inl small
  rcases lt_trichotomy (x 6) v with lt|same|gt
  · exact False.elim (lt.ne (h.onlyValley d.toInterior tr big lt).2)
  · have := h.selectPrice sel
    rw [same] at this
    exact (lt_irrefl _ this).elim
  exact .inr (eq.symm.trans (d.above i (by omega)))

theorem noSVZ (d : SoleHigh w C e B M z v m)
    (p : Triple (weight e) a v z) (high : z < a) : False := by
  obtain ⟨x,o,_,_,_,three,four,sel⟩ := h.fiveUp d.toFirstRise p high
  have eq := d.only (o.present (i := 5) (by decide)) (h.selectHigher sel)
  have tr := o.triple (i := 3) (by decide)
  change Triple _ (x 3) (x 4) (x 5) at tr
  rw [three,four,eq] at tr
  rw [eq] at sel
  have min := h.lateNoLow d tr sel.late
  refine h.noLadder ⟨d,sel.late,?_⟩
  intro i
  rcases (min i).eq_or_lt with same|gt
  · exact .inl same.symm
  rcases lt_trichotomy (weight e i) v with lt|same|large
  · obtain ⟨b,_,pick,small|rfl⟩ := h.sideChoice d (d.row.present i) gt lt
    · obtain ⟨j,hit⟩ := pick.present
      exact False.elim (small.not_ge ((min j).trans hit.le))
    exact False.elim (h.selectApart pick sel.late)
  · exact .inr (.inl same)
  exact .inr (.inr (d.above i large))
lemma noHighV (d : SoleHigh w C e B M z v m)
    (p : CurlingWords.Pair (weight e) a v) (gt : z < a) : a = v := by
  by_contra ne
  exact h.noSVZ d (h.abovePair d.row.toPreferred p ne d.lt) gt
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i m n t v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma lowToV (d : Interior w C e B M z v m)
    (p : CurlingWords.Pair (weight e) t v) (lt : t < z) : False := by
  obtain ⟨i,le,cp⟩ := h.wordAbove d.row (n := 1) (twoOften p) (by
    intro j hj
    rw [show j = 0 by omega]
    exact lt.trans d.lt) d.below
  change v ≤ weight e i at le
  have one : weight e (i + 1) = t := cp 0 (by decide)
  have two : weight e (i + 2) = v := cp 1 (by decide)
  have tr := d.row.triple i
  rw [one,two] at tr
  have word := threeOften tr
  obtain ⟨x,o,c,least⟩ := (word.shortenWord (k := 2) (by decide)).extend h.finite (price w C e B)
  have h0 : x 0 = weight e i := c 0 (by decide)
  have h1 : x 1 = t := c 1 (by decide)
  have bound : price w C e B (x 2) ≤ price w C e B v :=
    least v ((word.next (i := 2) (by decide)).change (fun j l => (c j l).symm))
  have := d.lt
  have ne : x 2 ≠ z := by
    intro eq
    have q := o.triple (i := 0) (by decide)
    change Triple _ (x 0) (x 1) (x 2) at q
    rw [h0,h1,eq] at q
    exact lt.ne (h.onlyValley d q lt (by omega)).1
  obtain ⟨_,_,g⟩ := h.chooseWord o least 0
  have pay := (h.afterPair d.row.toPreferred g (by omega) ne).1
  rw [h1] at pay
  exact (h.dearJump d.toFirstRise pay lt).not_ge bound
lemma doubleAtV (d : SoleHigh w C e B M z v m) :
    Triple (weight e) z v v := by
  obtain ⟨i,hit⟩ := d.pick.present
  have seen : Present (weight e) v := by rw [← hit]; exact d.row.present _
  obtain ⟨s,le,p⟩ := h.fromAbove d.row seen d.below
  have eq := h.noHighV d p (d.lt.trans_le le)
  subst s
  obtain ⟨j,l,left,right⟩ := p 1
  have prev := d.row.pair (j - 1)
  rw [show j - 1 + 1 = j by omega,left] at prev
  have first : weight e (j - 1) = z := by
    rcases lt_trichotomy (weight e (j - 1)) z with lt|yes|gt
    · exact False.elim (h.lowToV d.toInterior prev lt)
    · exact yes
    have bad := h.ordered (j - 1) 1 (by decide) (by
      intro k lo hi
      rw [show k = 1 by omega,show j - 1 + 1 = j by omega,left,right])
    rw [show j - 1 + 1 = j by omega,left] at bad
    exact (bad.ne (h.noHighV d prev gt)).elim
  have tr := d.row.triple (j - 1)
  rwa [show j - 1 + 2 = j + 1 by omega,show j - 1 + 1 = j by omega,first,left,right] at tr
lemma doubleDecision (d : SoleHigh w C e B M z v m)
    (g : Chosen w C e B x a n) (o : Often (weight e) x (n + 1)) (len : 3 ≤ n)
    (l : x (n - 3) = z) (mid : x (n - 2) = v) (r : x (n - 1) = v)
    (loc : LocalOnly w C e B (a + n)) : Selection w C e B 0 v z (x n) := by
  have ne : x n ≠ z := by
    intro eq
    have tr := o.triple (i := n - 2) (by omega)
    rw [show n - 2 + 1 = n - 1 by omega,show n - 2 + 2 = n by omega,mid,r,eq] at tr
    exact h.noSVZ d tr d.lt
  apply h.bySlot d.row.toPreferred g ne
  intro j p s f q t win
  have one := loc _ _ _ _ _ _ win
  subst q
  rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · refine ⟨rfl,?_,?_⟩
    · rw [show a + n - 1 = a + (n - 1) by omega,g.text _ (by omega),r]
    change weight e (a + n - 3) = z
    rw [show a + n - 3 = a + (n - 3) by omega,g.text _ (by omega),l]
  have := (h.localPart g win).2.2 (by omega)
  omega

theorem doubleChoice (d : SoleHigh w C e B M z v m) :
    ∃ b, Triple (weight e) v v b ∧ Selection w C e B 0 v z b ∧ b ≠ z ∧ b ≠ v := by
  obtain ⟨x,i,o,l,mid,r,g⟩ := h.pickTriple (h.doubleAtV d)
  have := d.lt
  have sel := h.doubleDecision d g o le_rfl l mid r (h.threeLocal g (by omega))
  have tr := o.triple (i := 1) (by decide)
  change Triple _ (x 1) (x 2) (x 3) at tr
  rw [mid,r] at tr
  refine ⟨_,tr,sel,fun eq => h.noSVZ d (eq ▸ tr) d.lt,?_⟩
  exact fun eq => h.wordDouble g (by decide) (show x 2 ≤ x 1 by omega) (eq.trans r.symm)
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i m n t v y z : ℕ}

/- The two final choices for the isolated case -/

structure FinalTwo (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z v m b : ℕ) : Prop extends SoleHigh w C e B M z v m where
  select : Selection w C e B 0 v z b
  double : Triple (weight e) v v b
  ends : b = m ∨ (b < z ∧ FirstPay w C e B z b m ∧ Triple (weight e) v b m)

def FinalTwoSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z v m b : ℕ) : Prop :=
  (SoleHighSpec w C e B M z v m) ∧
  (SelectionSpec w C e B 0 v z b) ∧
  (Triple (weight e) v v b) ∧
  (b = m ∨ (b < z ∧ FirstPaySpec w C e B z b m ∧ Triple (weight e) v b m))

lemma FinalTwo.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z v m b : ℕ) :
    FinalTwo w C e B M z v m b ↔ FinalTwoSpec w C e B M z v m b := by
  unfold FinalTwoSpec
  simp only [← SoleHigh.iff_spec, ← Selection.iff_spec, ← FirstPay.iff_spec]
  exact ⟨fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩,
    fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩⟩

namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem finalTwo (d : SoleHigh w C e B M z v m) : ∃ b, FinalTwo w C e B M z v m b := by
  obtain ⟨b,tr,sel,ne,other⟩ := h.doubleChoice d
  refine ⟨b,d,sel,tr,?_⟩
  rcases ne.lt_or_gt with lo|gt
  · have pair : CurlingWords.Pair (weight e) v b := (threeOften tr).pair (i := 1) (by decide)
    have exit := h.lowExit d pair d.lt lo
    exact .inr ⟨lo,exit.2,exit.1⟩
  rcases other.lt_or_gt with lt|large
  · exact False.elim (h.noInteriorSource d.toInterior sel gt lt)
  exact .inl (d.only ((threeOften tr).present (i := 2) (by decide)) large)
end Stream
end Isolated

/-- Rule out the case where the preferred return has maximum length. -/
def H1 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (z : ℕ),
    Isolated.StreamSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e →
    Isolated.BaseRowSpec w ⟨c,l⟩ e B M z z → False

/-- Rule out the case where the first rise above the preferred length reaches the maximum. -/
def H2 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (z m : ℕ),
    Isolated.StreamSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e →
    Isolated.FirstRiseSpec w ⟨c,l⟩ e B M z m m → False

/-- Rule out the case where the first rise is interior and the chosen successor is the maximum. -/
def H3 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (z r m : ℕ),
    Isolated.StreamSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e →
    Isolated.FinalTwoSpec w ⟨c,l⟩ e B M z r m m → False

/-- Rule out the case where the first rise is interior and the chosen successor is below the preferred length. -/
def H4 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (z r m b : ℕ),
    Isolated.StreamSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e →
    Isolated.FinalTwoSpec w ⟨c,l⟩ e B M z r m b → b < z → False

theorem assemble (atMax : H1) (reaches : H2) (toMax : H3) (toLow : H4) :
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v : ℤ),
    Admissible w B M → MaximalPair w a k c l →
    Longest w a k c l x y → Longest w c l a k u v →
    ¬ RowInside w l u v → False := by
  intro w B M a k c l x y u v orbit best ac ca alone
  let A : Marker := ⟨a,k⟩
  let C : Marker := ⟨c,l⟩
  let R : Row := ⟨w,k,x,y⟩
  let S : Row := ⟨w,l,u,v⟩
  have act : Actual w B M := actual_spec.mpr orbit
  have g : StrongPair w A C := strongPair_spec.mpr best
  have p : LiveRow w A C R := liveRow_spec.mpr ⟨rfl,rfl,ac⟩
  have q : LiveRow w C A S := liveRow_spec.mpr ⟨rfl,rfl,ca⟩
  obtain ⟨L,layout⟩ := Isolated.setup act g p q alone
  obtain ⟨e,z,m,h,row,fixed⟩ := layout.longReady
  have path := (Isolated.Stream.iff_spec w A C R S B M L e).mp h
  have lt : z < m := by
    apply row.le.lt_of_ne
    intro same
    subst m
    exact atMax w B M a k c l x y u v L e z path
      ((Isolated.BaseRow.iff_spec w C e B M z z).mp row)
  obtain ⟨r,d⟩ := h.firstRise row lt
  have below : r < m := by
    apply d.le.lt_of_ne
    intro same
    subst r
    exact reaches w B M a k c l x y u v L e z m path
      ((Isolated.FirstRise.iff_spec w C e B M z m m).mp d)
  obtain ⟨b,f⟩ := h.finalTwo (h.sole (h.spaced ⟨d,below⟩ fixed))
  rcases f.ends with eq|⟨low,_⟩
  · subst b
    exact toMax w B M a k c l x y u v L e z r m path
      ((Isolated.FinalTwo.iff_spec w C e B M z r m m).mp f)
  exact toLow w B M a k c l x y u v L e z r m b path
    ((Isolated.FinalTwo.iff_spec w C e B M z r m b).mp f) low

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3.H1 := by
  exact assemble

end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1
