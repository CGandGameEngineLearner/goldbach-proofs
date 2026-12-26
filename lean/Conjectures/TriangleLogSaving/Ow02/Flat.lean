import Conjectures.TriangleLogSaving.Ow02.Marks

namespace OW02
open PairErasure Finset OV01 OV03

def shortList : List (ℕ × ℕ × ℕ) :=
  [(31,124,164),(32,122,133),(33,120,161),(34,124,132),(44,147,152),
   (48,125,136),(56,123,147),(62,121,160),(64,116,162),(65,130,160),
   (73,123,163),(74,120,130),(82,121,146),(83,115,152),(85,146,150),
   (88,120,149),(90,121,131),(91,137,161),(94,114,134),(95,134,164),
   (99,131,162),(100,132,152),(102,132,163),(112,138,150),(112,145,161),
   (113,148,163),(113,163,180),(114,134,164),(122,139,162),(128,135,160)]

set_option maxRecDepth 8192 in
theorem short_eq : shortList = shared := by decide +kernel

def determinant (b c i j k : ℕ) : ℤ :=
  z 171 i * (response b j * response c k - response b k * response c j) +
  response b i * (response c j * z 171 k - response c k * z 171 j) +
  response c i * (z 171 j * response b k - z 171 k * response b j)

def flat (b c : ℕ) : Bool :=
  shortList.any fun t => determinant b c t.1 t.2.1 t.2.2 == 0

theorem flat_iff (b c : ℕ) : flat b c = true ↔ Sing (w b) (w c) := by
  unfold flat Sing
  rw [short_eq,List.any_eq_true]
  apply exists_congr
  intro t
  apply and_congr_right
  intro h
  have mem := mem_t.mp (List.mem_filter.mp h).1
  have hi := mem3.mp (show (t.1,t.2.1,t.2.2) ∈ triplets from mem)
  simp only [beq_iff_eq,determinant,volume,response_eq b hi.1,response_eq b hi.2.1,
    response_eq b hi.2.2.1,response_eq c hi.1,response_eq c hi.2.1,response_eq c hi.2.2.1,w]

def checkRow (b : ℕ) : Prop := ∀ c ∈ Ico (b+1) 42, rankBit b c = flat b c
instance (b : ℕ) : Decidable (checkRow b) := by unfold checkRow; infer_instance

end OW02
