import Conjectures.TriangleLogSaving.Gv01.Pack

namespace GV01

def hX16 : ℕ := 5731291856304737068314351985265150035142639617
def hY16 : ℕ := 110427948156378260124419647690874833822296206519912007194240219078459393
def cx16 : ℕ := 452312848583266388373324160184455848195531140531844101293866037495768023039
def cy16 : ℕ := 452202420635110010113199740542496265218013581393638541271936947311832203263
def cz16 : ℕ := 452202420635110010113199740536764973361708844325324189286671797276689563646

def exclude : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, r =>
      if 8 ≤ n ∧ 9162596898 < r % 68719476736 then true else
      if r % 16 = 0 then exclude n (r / 16) else
      if r % 16 = 1 then exclude n ((r + cx16) / 16) && exclude n ((r + cy16) / 16) else
      if r % 16 = 2 then exclude n ((r + cz16) / 16) else true

def review (d n X Y : ℕ) : Bool :=
  if d = 11 ∨ d = 24 then true else
  if X % 16 = Y % 16 then true else
  exclude (min d n - 1)
    ((X * hY16 + Y * hX16 + (if X % 16 = 1 then cx16 else cy16)) / 16)

theorem review_large {d n X Y : ℕ} (hd : 62 ≤ d) (hn : n ≤ 62) :
    review d n X Y = review 62 n X Y := by
  have h : ¬ (d = 11 ∨ d = 24) := by omega
  simp only [review, ite_eq_right h, min_eq_right (hn.trans hd), min_eq_right hn]
  rfl

end GV01
