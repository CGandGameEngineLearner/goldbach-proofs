import Conjectures.Goldbach.PoleLong.PrimeJacobi

/-! Uniqueness of the sum of two triangular numbers attached to a prime. -/
namespace HeckeShadow.Jacobi

theorem no_square {p a : ℕ} (hp : Nat.Prime p) (he : a^2 = p) : False := by
  have h := hp.dvd_of_dvd_pow (show p ∣ a^2 by rw [he])
  have h₁ := hp.two_le
  have ha : 0 < a := by by_contra! hn; interval_cases a; simp at he; omega
  nlinarith [Nat.le_of_dvd ha h]

theorem unique_norm {p a b c d : ℕ} (hp : p.Prime) (h₁ : a^2+b^2 = p) (h₂ : c^2+d^2 = p)
    (hab : b < a) (hcd : d < c) : a = c ∧ b = d := by
  have : Fact p.Prime := ⟨hp⟩
  have h₀ : 0 < b := Nat.pos_of_ne_zero (fun h => no_square hp (a:=a) (by simpa [h] using h₁))
  have hpos : 0 < a*d+b*c := by
    have : 0 < c := by omega
    positivity
  have hlt : a*d+b*c < p := by
    have hn : a ≠ d ∨ b ≠ c := by omega
    rcases hn with h|h
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h : (a:ℤ) ≠ d)),
        sq_nonneg ((b:ℤ)-c)]
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h : (b:ℤ) ≠ c)),
        sq_nonneg ((a:ℤ)-d)]
  have hu : (a:ZMod p)^2+b^2 = 0 := by
    exact_mod_cast (show ((a^2+b^2:ℕ):ZMod p)=0 by rw [h₁,ZMod.natCast_self])
  have hv : (c:ZMod p)^2+d^2 = 0 := by
    exact_mod_cast (show ((c^2+d^2:ℕ):ZMod p)=0 by rw [h₂,ZMod.natCast_self])
  have hprod : ((a:ZMod p)*d+b*c) * (a*d-b*c) = 0 := by
    linear_combination (d:ZMod p)^2 * hu - (b:ZMod p)^2 * hv
  have hnz : (a:ZMod p)*d+b*c ≠ 0 := by
    intro hh
    have hh' : p ∣ a*d+b*c := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hh)
    exact hlt.not_ge (Nat.le_of_dvd hpos hh')
  have he : a*d ≡ b*c [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      push_cast
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hnz))
  have hcross : a*d = b*c := by
    rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : a*d < p),
      Nat.mod_eq_of_lt (by omega : b*c < p)] at he
    exact he
  have hs : (a^2)*p = (c^2)*p := by
    calc
      _ = a^2*c^2 + (a*d)^2 := by rw [h₂.symm]; ring
      _ = _ := by rw [hcross,h₁.symm]; ring
  have hac := (sq_eq_sq₀ (Nat.zero_le a) (Nat.zero_le c)).mp (Nat.eq_of_mul_eq_mul_right hp.pos hs)
  exact ⟨hac,(sq_eq_sq₀ (Nat.zero_le b) (Nat.zero_le d)).mp (by rw [hac] at h₁; omega)⟩

theorem tri_norm {r s : ℕ} (h : s ≤ r) :
    (r+s+1)^2+(r-s)^2 = 4*(tri r + tri s)+1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  nlinarith [twice_tri (s+t),twice_tri s]

theorem unique_tri {n r s u v : ℕ} (hp : (4*n+1).Prime)
    (h : tri r+tri s = n) (h' : tri u + tri v = n) (hrs : s ≤ r) (huv : v ≤ u) :
    r = u ∧ s = v := by
  have h₁ := tri_norm hrs
  have h₂ := tri_norm huv
  rw [h] at h₁
  rw [h'] at h₂
  obtain ⟨h₃,h₄⟩ := unique_norm hp h₁ h₂ (by omega) (by omega)
  omega

theorem prime_tri {n : ℕ} (hp : (4*n+1).Prime) :
    ∃ r s : ℕ, s < r ∧ tri r + tri s = n := by
  have : Fact (4*n+1).Prime := ⟨hp⟩
  obtain ⟨x,y,hxy⟩ := Nat.Prime.sq_add_sq (p:=4*n+1) (by omega)
  obtain ⟨a,b,he,hle⟩ : ∃ a b : ℕ, a^2 + b^2 = 4*n+1 ∧ b ≤ a := by
    rcases le_total y x with h|h
    · exact ⟨x,y,hxy,h⟩
    · exact ⟨y,x,by rw [add_comm,hxy],h⟩
  have hb : 0 < b := Nat.pos_of_ne_zero (fun h => no_square hp (a:=a) (by simpa [h] using he))
  have odd : (a+b)%2 = 1 := by
    have h (x : ℕ) : x^2%2 = x%2 := by
      rw [Nat.pow_mod]
      have ht : x%2 = 0 ∨ x%2 = 1 := by omega
      rcases ht with ht|ht <;> rw [ht]
    have ht := congrArg (fun t : ℕ => t%2) he
    rw [Nat.add_mod,h,h] at ht
    omega
  let r := (a+b)/2
  let s := (a-b)/2
  have hr : s < r := by unfold s r; omega
  have hu := tri_norm hr.le
  rw [show r+s+1 = a by unfold s r; omega,show r-s = b by unfold s r; omega,he] at hu
  exact ⟨r,s,hr,by omega⟩

end HeckeShadow.Jacobi
