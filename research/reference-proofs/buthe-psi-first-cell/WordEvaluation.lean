module
public import RectOps
public section
namespace ButheNumeric.Rect

@[expose] def quick (u v : Nat→Nat) (mask i j : Nat) : Int :=
  let l:=Pack.multiplier i
  Int.ofNat (Pack.part (u j) mask l) - Int.ofNat (Pack.part (v j) mask l)

theorem page_batch {u v : Nat→Nat} {m lim i a n : Nat} {z : Int}
    (pu : ∀ {j}, j<lim → u j=Pack.word 1 1024 (j*1024+1))
    (pv : ∀ {j}, j<lim → v j=Pack.word (-1) 1024 (j*1024+1)) (pm : m=Pack.mask 1024)
    (bound : a+n≤lim) (hit : fold (quick u v m i) n a 0=z) : Sum (page i) a n z := by
  apply checked
  rw [←hit]
  apply change_fold
  intro j l h
  have lt : j<lim := by omega
  simp only [quick,page,pu lt,pv lt,pm]

end ButheNumeric.Rect
