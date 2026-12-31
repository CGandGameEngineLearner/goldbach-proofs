import Conjectures.TriangleLogSaving.Dn04.Base

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

def quick (R : Rows) (d v : ℕ) (keys : List ℕ) (errs : List (ℕ × ℕ)) : Bool :=
  eachRow (fun r => [0,1,2].all fun i =>
    let a := (d - (cell r i * v) % d) % d
    if width ≤ a then true else
    (List.range (width / d + 1)).all fun t =>
      let m := a+d*t
      let j := r+15015*m
      !((front R r).testBit m) || keys.contains j ||
        errs.any fun z => z.1 == j && bad j z.2) 1400 (word false)

lemma quick_residue {d v r m i : ℕ} (hd : 0 < d) (hv : 30030*v % d = 1)
    (he : d ∣ cell (r+15015*m) i) : m % d = (d - (cell r i * v) % d) % d := by
  have h1 : 1 < d := hv ▸ Nat.mod_lt (30030*v) hd
  have hinv : 1 ≡ 30030*v [MOD d] := by
    change 1 % d = _
    rw [Nat.mod_eq_of_lt h1, hv]
  have hz : (cell r i*v) % d + m ≡ 0 [MOD d] := by
    calc
      _ ≡ cell r i*v + m*(30030*v) [MOD d] :=
        (show (cell r i*v) % d ≡ cell r i*v [MOD d] from Nat.mod_mod _ _).add
          (by simpa only [mul_one] using hinv.mul_left m)
      _ = cell (r+15015*m) i * v := by unfold cell; ring
      _ ≡ 0 [MOD d] := (dvd_mul_of_dvd_left he v).modEq_zero_nat
  apply Nat.ModEq.add_left_cancel' ((cell r i*v) % d)
  rw [Nat.add_sub_of_le (Nat.mod_lt _ hd).le]
  exact hz.trans ((dvd_refl d).modEq_zero_nat.symm)

lemma quick_ok {R : Rows} (htab : RowsOK R) {d v : ℕ} {keys : List ℕ}
    {errs : List (ℕ × ℕ)} (hd : 0 < d) (hv : 30030*v % d = 1)
    (h : quick R d v keys errs = true) : hits d keys := by
  intro j hj i hi he
  let r := j % 15015
  let m := j / 15015
  have hm : m < width := (coverA hj).1
  have hjm : r + 15015*m = j := Nat.mod_add_div _ _
  have ha := quick_residue (r := r) (m := m) (i := i) hd hv (by rwa [hjm])
  have hr : m % d < width := (Nat.mod_le _ _).trans_lt hm
  obtain ⟨hw,hf⟩ := Bool.and_eq_true_iff.mp (plausible_of htab hj)
  have hrow := eachRow_sound h hw
  have hi' : i ∈ [0,1,2] := by interval_cases i <;> decide
  have hx := List.all_eq_true.mp hrow i hi'
  rw [← ha, ite_eq_right hr.not_ge] at hx
  have ht : m/d ∈ List.range (width / d + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hm.le))
  have hc := List.all_eq_true.mp hx _ ht
  change (!(front R r).testBit (m % d+d*(m/d)) || keys.contains (r+15015*(m % d+d*(m/d))) ||
    errs.any fun z => z.1 == r+15015*(m % d+d*(m/d)) && bad (r+15015*(m % d+d*(m/d))) z.2) = true at hc
  change (front R r).testBit m = true at hf
  rw [Nat.mod_add_div m d, hjm] at hc
  simp only [hf, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.contains_iff_mem,
    List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
  rcases hc with hc | ⟨z,_,_,hz⟩
  · exact hc
  · exact (genuine hj z.2 hz).elim

end JD4
end
