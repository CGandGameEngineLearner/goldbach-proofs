import Conjectures.TriangleLogSaving.Oe02.HiExtend

namespace OE.Hi

/-!
If two independent labels vanish, take the two least positive ones.
A representative of a nonzero syndrome can also be taken least in its
fiber. The resulting 12 ordered embeddings leave only 18 possible short
supports, of which only one has cardinality below three.
-/

def ordered (a b : Atom) : Bool :=
  decide (a.t < b.t) && decide (b.t < a.t ^^^ b.t) && agrees a b

def pref (a b : Atom) (t : ℕ) : Bool :=
  decide (t < t ^^^ a.t) && decide (t < t ^^^ b.t) && decide (t < t ^^^ (a.t ^^^ b.t))

def fits (a b e : Atom) : Bool :=
  agrees a e && agrees b e && agrees (plus a b) e

def bases : List (Atom × Atom) :=
  zs.flatMap fun a => (zs.filter (ordered a)).map fun b => (a,b)

def basesAt (t : ℕ) := bases.filter fun p => pref p.1 p.2 t

def patterns : List (List ℕ) := [[11, 22, 121], [17, 25, 41], [19, 20, 34], [26, 111, 159], [27, 72, 164], [27, 116], [35, 102, 149], [37, 58, 161], [38, 136, 146], [45, 156, 166], [48, 68, 89], [65, 102, 139], [66, 118, 155], [69, 145, 153], [76, 141, 159], [85, 127, 135], [88, 92, 128], [105, 110, 162]]

def listed (l : List ℕ) : Bool :=
  ((cells l).all fun e => (basesAt e.t).all (fun p => !fits p.1 p.2 e)) ||
    (patterns.contains l)

def group (n : ℕ) : Bool := (((triples 0).drop n).take 768).all listed

def third (a b : Atom) : List Atom :=
  (patterns.flatMap cells).filter fun e => pref a b e.t && fits a b e

def noTwo : Bool :=
  bases.all fun p =>
    let cs := third p.1 p.2
    cs.all fun a => cs.all fun b =>
      spills p.2 a b.y || !enters p.1 p.2 a b

end OE.Hi
