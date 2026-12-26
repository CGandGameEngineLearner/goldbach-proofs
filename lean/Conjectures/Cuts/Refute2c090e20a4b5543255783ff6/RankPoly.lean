import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankEval

namespace OA09Rank

lemma signed_cast (u i : ℕ) :
    ((signed u i : ℤ) : ZMod 4294967296) = (residue u i : ZMod 4294967296) := by
  rw [signed,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat,residue,ZMod.natCast_mod,
    Nat.cast_add,Nat.cast_ofNat,sub_eq_add_neg]
  congr 1

lemma same {x y : ℕ} (h : (x : ZMod 4294967296) = (y : ZMod 4294967296)) :
    x % 4294967296 = y % 4294967296 := by
  simpa only [ZMod.val_natCast] using congrArg ZMod.val h

lemma minor_ok {g : Pack} {i j : ℕ} (h : poly2 (col g i) (col g j) = true) :
    minor (coeff g i) (coeff g j) ≠ 0 := by
  intro eq
  have z := congrArg (fun n : ℤ => (n : ZMod 4294967296)) eq
  simp only [minor,coeff,Int.cast_sub,Int.cast_mul,signed_cast,Int.cast_zero] at z
  simp only [poly2,col,bne_iff_ne] at h
  apply h
  apply same
  rw [Nat.cast_mul,Nat.cast_mul]
  exact sub_eq_zero.mp z

lemma vol_ok {g : Pack} {i j k : ℕ} (h : poly3 (col g i) (col g j) (col g k) = true) :
    vol (coeff g i) (coeff g j) (coeff g k) ≠ 0 := by
  intro eq
  have z := congrArg (fun n : ℤ => (n : ZMod 4294967296)) eq
  simp only [vol,minor,coeff,Int.cast_sub,Int.cast_add,Int.cast_mul,signed_cast,Int.cast_zero] at z
  simp only [poly3,col,bne_iff_ne] at h
  apply h
  apply same
  simp only [Nat.cast_add,Nat.cast_mul]
  linear_combination z

end OA09Rank
