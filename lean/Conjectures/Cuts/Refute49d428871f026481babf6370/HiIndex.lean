import Conjectures.Cuts.Refute49d428871f026481babf6370.HiZone0
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiZone1
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiZone2

namespace RH.Hi
open Finset hiding fold
open OE OE.Hi

def lineIndex (a : Atom) : ℕ :=
  if a.z == c 1 && a.t == 2 then 0 else
  if a.z == c 2 && a.t == 4 then 1 else
  if a.z == c 2 && a.t == 8 then 2 else
  if a.z == c 2 && a.t == 13 then 3 else
  if a.z == c 3 && a.t == 5 then 4 else
  if a.z == c 3 && a.t == 6 then 5 else
  if a.z == c 3 && a.t == 9 then 6 else
  if a.z == c 3 && a.t == 14 then 7 else
  if a.z == c 4 && a.t == 4 then 8 else
  if a.z == c 4 && a.t == 8 then 9 else
  if a.z == c 4 && a.t == 13 then 10 else
  if a.z == c 5 && a.t == 1 then 11 else
  if a.z == c 5 && a.t == 10 then 12 else
  if a.z == c 5 && a.t == 12 then 13 else
  if a.z == c 6 && a.t == 1 then 14 else
  if a.z == c 6 && a.t == 10 then 15 else
  if a.z == c 6 && a.t == 12 then 16 else
  if a.z == c 7 && a.t == 5 then 17 else
  if a.z == c 7 && a.t == 6 then 18 else
  if a.z == c 7 && a.t == 9 then 19 else
  if a.z == c 7 && a.t == 14 then 20 else 0

def zone (a : Atom) : ℕ × ℕ × ℕ × ℕ :=
  let i := lineIndex a
  if i < 7 then zone0 i else if i < 14 then zone1 i else zone2 i

def digit (k : ℕ) : List ℕ := if k = 0 then [] else [k-1]

def entryAt (a : Atom) (k : ℕ) : Entry :=
  let p := ((zone a).2.1 >>> (31*k)) % (2^31)
  let l := digit (p/128 % 256) ++ digit (p/32768 % 256) ++ digit (p/8388608)
  (l,⟨p % 16,fold g l ^^^ c (p/16 % 8),mask l⟩)

def rowsAt (a : Atom) := (List.range (zone a).1).map (entryAt a)

def namesAt (a : Atom) (i : ℕ) : List ℕ :=
  let s := ((zone a).2.2.1 >>> (18*i)) % (2^18)
  (List.range (s/4096)).map fun k =>
    ((zone a).2.2.2 >>> (10*((s % 4096)+k))) % 1024

def occurs (a : Atom) (k : ℕ) := (entryAt a k).1.all fun i => (namesAt a i).contains k

abbrev directory (a : Atom) : Prop :=
  cloud a = rowsAt a ∧ (List.range (zone a).1).all (occurs a) = true

def aroundPt (a : Atom) (i : ℕ) := (namesAt a i).map fun k => (entryAt a k).2
def aroundRow (a : Atom) (e : Entry) :=
  if e.1.length ≤ 2 then (rowsAt a).map Prod.snd else e.1.flatMap (aroundPt a)

def touches (a : Atom) (e : Entry) := (aroundRow a e).filter (link a e.2)
def condition (a : Atom) (e : Entry) : Bool :=
  (touches a e).all fun b => (touches a e).all (clear a e.2 b)

def testLine (a : Atom) : Bool := (rowsAt a).all (condition a)
abbrev testDirectory (n : ℕ) : Prop := ∀ a ∈ ((zs.drop n).take 1), directory a
def checkLine (n : ℕ) : Bool := ((zs.drop n).take 1).all testLine

end RH.Hi
