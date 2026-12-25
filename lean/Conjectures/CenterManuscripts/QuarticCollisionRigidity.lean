import Mathlib

theorem Conjectures.CenterManuscripts.QuarticCollisionRigidity : (by
  classical
  exact ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (t s : L), Transcendental K t → s ≠ t → s+2 ≠ 0 → t+2 ≠ 0 → s^4*(t+2)=t^4*(s+2) → (∀ n : ℕ, 0 < n → (s+2)^n ≠ (t+2)^n) ∧ Transcendental K (-1/t-1/s)) := by
  intro K L _ _ _ _ t s ht hst hs h2 he
  let _ : CharZero L := ⟨fun a b h => Nat.cast_injective (R:=K) ((algebraMap K L).injective (by simpa using h))⟩
  have tt := ht.ne_zero
  let r := s/t
  have hr : r*t = s := div_mul_cancel₀ _ tt
  have h1 : r ≠ 1 := by intro e;rw [e,one_mul] at hr;exact hst hr.symm
  have eq : r^4*(t+2)=s+2 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 tt)
    rw [← he,← hr,mul_pow]
    ring
  have r0 : r ≠ 0 := by intro e;rw [e,zero_pow (by decide),zero_mul] at eq;exact hs eq.symm
  have f : (r^3+r^2+r)*t+2*(r+1)*(r^2+1)=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h1)
    linear_combination eq - hr
  let A := algebraicClosure K L
  have a : (2 : L) ∈ A := by simp
  have tr : Transcendental K r := by
    intro ar
    have m : r ∈ A := mem_algebraicClosure_iff.mpr ar
    have h : r^4-r ≠ 0 := by
      intro e
      rw [sub_eq_zero.mp e,← hr] at eq
      apply h1
      apply mul_left_cancel₀ (two_ne_zero (α:=L));linear_combination eq
    apply ht
    apply mem_algebraicClosure_iff.mp
    rw [show t = (2-2*r^4)/(r^4-r) by
      apply (eq_div_iff h).mpr
      linear_combination eq - hr]
    exact A.div_mem (A.sub_mem a (A.mul_mem a (pow_mem m 4))) (A.sub_mem (pow_mem m 4) m)
  constructor
  · intro n hn e
    apply tr.pow (n := 4*n) (by omega)
    rw [pow_mul]
    have v := congrArg (fun x : L => x^n) eq
    simp only [mul_pow,e] at v
    rw [mul_right_cancel₀ (pow_ne_zero n h2) (v.trans (one_mul _).symm)]
    exact isAlgebraic_one
  intro hc
  let d := 2*(-1/t-1/s)-1
  have ma : d ∈ A := A.sub_mem (A.mul_mem a (mem_algebraicClosure_iff.mpr hc)) A.one_mem
  have e : d*(r^2+1) = r := by
    unfold d
    rw [← hr]
    field_simp
    linear_combination -f
  have z : d ≠ 0 := by intro h;rw [h,zero_mul] at e;exact r0 e.symm
  have b : (2*d*r-1) ∈ A := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [show (2*d*r-1)^2 = 1-(2*d)^2 by linear_combination 4*d*e]
    exact mem_algebraicClosure_iff.mp (A.sub_mem A.one_mem (pow_mem (A.mul_mem a ma) 2))
  apply tr
  apply mem_algebraicClosure_iff.mp
  rw [show r = (2*d*r-1+1)/(2*d) by field_simp;ring]
  exact A.div_mem (A.add_mem b A.one_mem) (A.mul_mem a ma)
