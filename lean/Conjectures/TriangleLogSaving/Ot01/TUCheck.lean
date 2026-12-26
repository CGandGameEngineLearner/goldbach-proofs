import Conjectures.TriangleLogSaving.Ot01.Pairs
import Conjectures.TriangleLogSaving.Ot01.Probes

namespace OT01

/- The two initial and the additional tests determine each compatible
   unordered pair from its corresponding active list. -/
def tPairs : Finset (Finset ℕ) := {
  {0x8000000040000000,0x208000000000000000000000000000020001},
  {0x8000000040020000,0x208000000000000000000000000000000001}}

def uPairs : Finset (Finset ℕ) := {
  {0x100000000002000000000000000000000000000000,0x800000000000000000000400000000000},
  {0x800000000000000000000400000000000,0x100000000002000000000000000000080040840000},
  {0x800000000000000000000400000000000,0x10000000000200020000000000000000000010c000},
  {0x800000000000000000000400000000000,0x10000000000200020000000000000008004094c000},
  {0x800000000000000000000400000000000,0x100000000002020000000000000600020000000800},
  {0x800000000000000000000400000000000,0x1000000000020200000000000006000a0040840800},
  {0x800000000000000000000400000000000,0x10000000000202020000000000060002000010c800},
  {0x800000000000000000000400000000000,0x1000000000020202000000000006000a004094c800}}


private def seen (x y lo width : ℕ) : Bool :=
  (List.range width).all fun i => flag x (lo+i) || flag y (lo+i)

private lemma seen_of {x y lo width : ℕ}
    (h : ∀ i : ℕ, lo ≤ i → i < lo + width → flag x i = true ∨ flag y i = true) :
    seen x y lo width = true := by
  apply List.all_eq_true.mpr
  intro i hi
  exact Bool.or_eq_true_iff.mpr (h (lo+i) (Nat.le_add_right _ _)
    (Nat.add_lt_add_left (List.mem_range.mp hi) _))

private def check (L : List (ℕ × ℕ)) (a b c : ℕ) (out : Finset (Finset ℕ)) :=
  L.all fun p => L.all fun q =>
    !(seen p.1 q.1 a 2 && seen p.1 q.1 b c && compatible p.1 q.1) ||
    decide (({p.1,q.1} : Finset ℕ) ∈ out)

private lemma classified {L : List (ℕ × ℕ)} {a b c : ℕ} {out : Finset (Finset ℕ)}
    (h : check L a b c out = true)
    {p q : ℕ × ℕ} (hp : p ∈ L) (hq : q ∈ L) (ok : compatible p.1 q.1 = true)
    (cv : ∀ i : ℕ, a ≤ i → i < a+2 → flag p.1 i = true ∨ flag q.1 i = true)
    (ex : ∀ i : ℕ, b ≤ i → i < b+c → flag p.1 i = true ∨ flag q.1 i = true) :
    ({p.1,q.1} : Finset ℕ) ∈ out := by
  have passed := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  simpa [seen_of cv,seen_of ex,ok] using passed

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem passedT : check specialT 6 14 6 tPairs = true := by
  decide +kernel

theorem t_pair {p q : ℕ × ℕ} (hp : p ∈ specialT) (hq : q ∈ specialT)
    (ok : compatible p.1 q.1 = true)
    (cv : ∀ i : ℕ, 6 ≤ i → i < 8 → flag p.1 i = true ∨ flag q.1 i = true)
    (ex : ∀ i : ℕ, 14 ≤ i → i < 20 → flag p.1 i = true ∨ flag q.1 i = true) :
    ({p.1,q.1} : Finset ℕ) ∈ tPairs :=
  classified passedT hp hq ok cv ex

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem passedU : check specialU 8 20 5 uPairs = true := by
  decide +kernel

theorem u_pair {p q : ℕ × ℕ} (hp : p ∈ specialU) (hq : q ∈ specialU)
    (ok : compatible p.1 q.1 = true)
    (cv : ∀ i : ℕ, 8 ≤ i → i < 10 → flag p.1 i = true ∨ flag q.1 i = true)
    (ex : ∀ i : ℕ, 20 ≤ i → i < 25 → flag p.1 i = true ∨ flag q.1 i = true) :
    ({p.1,q.1} : Finset ℕ) ∈ uPairs :=
  classified passedU hp hq ok cv ex

end OT01
