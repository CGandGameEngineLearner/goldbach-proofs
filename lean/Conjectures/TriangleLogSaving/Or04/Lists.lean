import Conjectures.TriangleLogSaving.Or04.Weighing
import Conjectures.TriangleLogSaving.Or04.Orient
import Conjectures.TriangleLogSaving.Or04.Roots

namespace OR04
open Finset

def triples : List Trial :=
  [(164,99,164,121),(17,6,17,130),(126,0,126,71),(158,112,158,139),(169,81,169,124),
   (46,1,46,92),(86,31,86,62),(91,26,91,107),(55,13,55,48)]

def quadsList : List Trial :=
  [(99,164,20,21),(24,91,37,71),(0,15,14,84),(55,108,87,154),(6,126,24,98),
   (90,140,40,142),(12,19,31,75),(80,152,99,111)]

def mixed : List Trial :=
  [(0,92,0,126),(91,37,91,62),(126,0,126,42),(148,100,148,134),(158,112,158,139),
   (164,99,164,121),(46,43,46,47),(55,16,55,25),(80,17,80,92),(12,46,92,118),
   (44,55,40,58),(90,140,53,142)]

def T := triples.toFinset
def Q := quadsList.toFinset
def U := mixed.toFinset
def V := (quadsList.take 5).toFinset
def W := (mixed.take 6).toFinset
def special : Trial := (12,46,92,118)
def units (t : Trial) : ℕ := if t = special then 2 else 1

def groups := demands triples T ++ demands quadsList V ++ demands mixed W

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma enumerated : groups.flatMap layouts = roots := by
  apply eq_of_beq
  decide +kernel

end OR04
