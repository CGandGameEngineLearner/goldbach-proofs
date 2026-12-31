import Mathlib

theorem Conjectures.RationalDistanceSquare.ReducedLeg : (by
  classical
  exact ∀ h x : ℕ, 0 < x → x < h → h % 2 ≠ x % 2 → IsSquare (h ^ 2 + x ^ 2) →
    let g := Nat.gcd h x
    let f := if 2 ∣ h then 2 else 1
    Odd g ∧ ∃ u v : ℕ, 0 < u ∧ u < v ∧ 2 * v < 5 * u ∧ Nat.Coprime u v ∧
      h = f * g * u * v ∧ 2 * x + f * g * u ^ 2 = f * g * v ^ 2) := by
  intro h x hx xh par sqr
  obtain ⟨z,hz⟩ := sqr
  rw [← sq] at hz
  have xz : x < z := by nlinarith
  let a := z-x
  let b := z+x
  let d := a.gcd b
  let g := h.gcd x
  have ax : a+x=z := Nat.sub_add_cancel xz.le
  have bx : 2*x+a=b := by unfold b;omega
  have prod : a*b=h^2 := by unfold b;rw [← ax] at hz ⊢;nlinarith
  have da : d ∣ a := Nat.gcd_dvd_left _ _
  have db : d ∣ b := Nat.gcd_dvd_right _ _
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have dh : d ∣ h := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (by
    rw [← prod,sq];exact Nat.mul_dvd_mul da db)
  have dx : d ∣ 2*x := (Nat.dvd_add_iff_left da).mpr (by rwa [bx])
  have gh : g ∣ h := Nat.gcd_dvd_left _ _
  have gx : g ∣ x := Nat.gcd_dvd_right _ _
  have odd : Odd g := by
    rw [Nat.odd_iff]
    by_contra n
    have two : 2 ∣ g := by omega
    have := two.trans gh
    have := two.trans gx
    omega
  have gz : g ∣ z := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (by
    rw [← hz];exact dvd_add (pow_dvd_pow_of_dvd gh _) (pow_dvd_pow_of_dvd gx _))
  have gd : g ∣ d := Nat.dvd_gcd (Nat.dvd_sub gz gx) (dvd_add gz gx)
  have de : (if 2 ∣ h then 2 else 1)*g=d := by
    split
    next even =>
      have ed : 2 ∣ d := by
        have t : 2 ∣ a*b := by rw [prod];exact dvd_pow even (by decide : 2 ≠ 0)
        have k : 2 ∣ a ∨ 2 ∣ b := Nat.prime_two.dvd_mul.mp t
        exact Nat.dvd_gcd (by omega) (by omega)
      refine Nat.dvd_antisymm ((Nat.coprime_two_left.mpr odd).mul_dvd_of_dvd_of_dvd ed gd) ?_
      rw [show g=h.gcd x by rfl,← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (dvd_mul_of_dvd_right dh _) dx
    next no =>
      have o : Odd d := Nat.odd_iff.mpr (by
        have n : ¬ 2 ∣ d := fun t => no (t.trans dh)
        omega)
      rw [one_mul]
      exact Nat.dvd_antisymm gd (Nat.dvd_gcd dh ((Nat.coprime_two_right.mpr o).dvd_of_dvd_mul_left dx))
  have cop : Nat.Coprime (a/d) (b/d) := Nat.coprime_div_gcd_div_gcd dp
  have pair : a/d * (b/d) = (h/d)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos dp 2)
    rw [← mul_pow,Nat.mul_div_cancel' dh,← prod,sq,mul_mul_mul_comm,
      Nat.mul_div_cancel' da,Nat.mul_div_cancel' db]
  have root (r s : ℕ) (c : Nat.Coprime r s) (e : r*s=(h/d)^2) : ∃ u, r=u^2 := by
    apply exists_eq_pow_of_mul_eq_pow _ e
    change IsUnit (Nat.gcd r s)
    rw [c.gcd_eq_one];exact isUnit_one
  obtain ⟨u,eu⟩ := root _ _ cop pair
  obtain ⟨v,ev⟩ := root _ _ cop.symm (by rw [mul_comm];exact pair)
  rw [eu,ev,← mul_pow] at pair
  have hu : h=d*u*v := by rw [mul_assoc,(Nat.pow_left_inj (by decide : 2 ≠ 0)).mp pair,Nat.mul_div_cancel' dh]
  have ea : d*u^2=a := by rw [← eu,Nat.mul_div_cancel' da]
  have eb : d*v^2=b := by rw [← ev,Nat.mul_div_cancel' db]
  have up : 0 < u := Nat.pos_of_ne_zero fun e => by simp [e] at hu;omega
  have uv : u < v := by
    have lt : d*u^2 < d*v^2 := by omega
    have := Nat.lt_of_mul_lt_mul_left lt
    nlinarith
  have ratio : 2*v < 5*u := by
    have lt : d*v^2 < d*(2*(u*v)+u^2) := by
      rw [eb,mul_add,ea,show d*(2*(u*v))=2*(d*u*v) by ring,← hu];omega
    have r := Nat.lt_of_mul_lt_mul_left lt
    by_contra! bad
    nlinarith [Nat.mul_le_mul bad bad,Nat.mul_le_mul_right u bad,
      Nat.mul_le_mul_right v bad]
  rw [eu,ev] at cop
  have co : Nat.Coprime u v := Nat.Coprime.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
    (dvd_pow_self _ (by decide : 2 ≠ 0)) cop
  refine ⟨odd,u,v,up,uv,ratio,co,?_,?_⟩
  · rw [de];exact hu
  · rw [de,ea,eb];exact bx
