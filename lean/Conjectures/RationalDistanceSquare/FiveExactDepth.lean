import Mathlib

private lemma fdDiv (x : ℤ) (hx : IsSquare x) (h : 5 ∣ x) :
    ∃ y : ℤ, x = 25*y ∧ IsSquare y := by
  obtain ⟨a, rfl⟩ := hx
  have p : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  obtain ⟨w, rfl⟩ := (p.dvd_or_dvd h).elim id id
  exact ⟨w*w, by ring, w, rfl⟩

private lemma fdLift (x : ℤ) (j : ℕ) (h : 5^(2*j) ∣ x ∧ ¬5^(2*j+1) ∣ x) :
    5^(2*(j+1)) ∣ 25*x ∧ ¬5^(2*(j+1)+1) ∣ 25*x := by
  rw [show 2*(j+1)+1=2+(2*j+1) by omega, show 2*(j+1)=2+2*j by omega,
      pow_add, pow_add (5:ℤ) 2 (2*j+1)]
  exact ⟨mul_dvd_mul (dvd_refl (25:ℤ)) h.1, fun e =>
    h.2 ((mul_dvd_mul_iff_left (show (25:ℤ) ≠ 0 by decide)).mp e)⟩

private lemma fdAux (k : ℕ) (x a b : ℤ) (hk : 0 < k)
    (ha : ¬5 ∣ a) (hb : ¬5 ∣ b) (ht : 5 ∣ a^2+b^2)
    (h1 : IsSquare x) (h2 : IsSquare (x+5^k*a))
    (h3 : IsSquare (x+5^k*b)) (h4 : IsSquare (x+5^k*(a+b))) :
    ∃ j : ℕ, 2*j < k ∧ (5^(2*j) ∣ x ∧ ¬5^(2*j+1) ∣ x) := by
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    by_cases hx : 5 ∣ x
    · obtain ⟨y,rfl,hy⟩ := fdDiv x h1 hx
      have hp : (5:ℤ) ∣ 5^k := dvd_pow_self _ (by omega)
      obtain ⟨z,hz,hs⟩ := fdDiv _ h2 (by exact dvd_add (by omega) (dvd_mul_of_dvd_left hp _))
      have kk : 2 ≤ k := by
        by_contra! h
        have ek : k = 1 := by omega
        rw [ek,pow_one] at hz
        omega
      obtain ⟨l,rfl⟩ : ∃ l, k = 2+l := ⟨k-2, by omega⟩
      have red (v : ℤ) (h : IsSquare (25*y+5^(2+l)*v)) : IsSquare (y+5^l*v) := by
        rw [show (25*y+5^(2+l)*v)=25*(y+5^l*v) by rw [pow_add]; ring] at h
        obtain ⟨q,eq,hq⟩ := fdDiv _ h (by omega)
        rwa [show y+5^l*v=q by omega]
      have A := red a h2
      have B := red b h3
      have C := red (a+b) h4
      by_cases hl : l = 0
      · subst l
        simp only [pow_zero,one_mul] at A B C
        have cast (t : ℤ) (h : IsSquare t) : IsSquare (t : ZMod 5) := by
          obtain ⟨u,rfl⟩ := h
          exact ⟨u, Int.cast_mul _ _⟩
        have test : ∀ a b y : ZMod 5, a ≠ 0 → b ≠ 0 → a^2+b^2=0 →
            IsSquare y → IsSquare (y+a) → IsSquare (y+b) → ¬ IsSquare (y+(a+b)) := by
          simp only [IsSquare]
          decide +kernel
        exfalso
        apply test a b y
        · exact fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp h)
        · exact fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b 5).mp h)
        · simpa only [Int.cast_add, Int.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+b^2) 5).mpr ht
        · exact cast _ hy
        · simpa only [Int.cast_add] using cast _ A
        · simpa only [Int.cast_add] using cast _ B
        · simpa only [Int.cast_add] using cast _ C
      · obtain ⟨j,hj,hsj⟩ := ih l (by omega) y (by omega) hy A B C
        exact ⟨j+1,by omega,fdLift y j hsj⟩
    · exact ⟨0,by omega,one_dvd _,hx⟩

theorem Conjectures.RationalDistanceSquare.FiveExactDepth : (by
  classical
  exact ∀ (t b n : ℤ) (k : ℕ), 0 < k → (5 : ℤ) ^ k ∣ n → ¬ (5 : ℤ) ^ (k + 1) ∣ n →
    ¬ 5 ∣ t → ¬ 5 ∣ b → (IsSquare (t ^ 2 + b ^ 2) ∧
      IsSquare ((t - n) ^ 2 + b ^ 2) ∧
      IsSquare ((t - n) ^ 2 + (b - n) ^ 2) ∧
      IsSquare (t ^ 2 + (b - n) ^ 2)) →
    ∃ j : ℕ, 0 < j ∧ 2 * j < k ∧
      ∀ a : ℤ, (a = t ^ 2 + b ^ 2 ∨ a = (t - n) ^ 2 + b ^ 2 ∨
        a = (t - n) ^ 2 + (b - n) ^ 2 ∨ a = t ^ 2 + (b - n) ^ 2) →
        (5 : ℤ) ^ (2 * j) ∣ a ∧ ¬ (5 : ℤ) ^ (2 * j + 1) ∣ a) := by
  rintro t b n k hk h hn ht hb ⟨h1,h2,h3,h4⟩
  have p : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have h5 : 5 ∣ n := dvd_trans (dvd_pow_self _ (by omega)) h
  obtain ⟨m,hm⟩ := h
  have hnm : ¬ 5 ∣ m := fun e => hn (by rw [hm, pow_succ]; exact mul_dvd_mul (dvd_refl _) e)
  have htb : 5 ∣ t^2+b^2 := by
    obtain ⟨q,hq⟩ := h1
    have aux : ∀ x y z : ZMod 5, x ≠ 0 → y ≠ 0 → x^2+y^2=z*z → x^2+y^2=0 := by decide +kernel
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    rw [Int.cast_add,Int.cast_pow,Int.cast_pow]
    apply aux _ _ q
    · exact fun e => ht ((ZMod.intCast_zmod_eq_zero_iff_dvd t 5).mp e)
    · exact fun e => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b 5).mp e)
    · simpa only [Int.cast_add,Int.cast_pow,Int.cast_mul] using congrArg (fun x : ℤ => (x : ZMod 5)) hq
  let u := m*(n-2*t)
  let v := m*(n-2*b)
  have hu : ¬5 ∣ u := fun e => (p.dvd_or_dvd e).elim hnm (by omega)
  have hv : ¬5 ∣ v := fun e => (p.dvd_or_dvd e).elim hnm (by omega)
  have huv : 5 ∣ u^2+v^2 := by
    rw [show u^2+v^2 = m^2*n*(2*n-4*t-4*b) + 4*m^2*(t^2+b^2) by unfold u v; ring]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5 _) _) (dvd_mul_of_dvd_right htb _)
  have e2 : (t-n)^2+b^2=t^2+b^2+5^k*u := by unfold u; rw [hm]; ring
  have e3 : (t-n)^2+(b-n)^2=t^2+b^2+5^k*(u+v) := by unfold u v; rw [hm]; ring
  have e4 : t^2+(b-n)^2=t^2+b^2+5^k*v := by unfold v; rw [hm]; ring
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  obtain ⟨j,hj,hj1,hj2⟩ := fdAux k _ u v hk hu hv huv h1 h2 h4 h3
  have go (w : ℤ) : 5^(2*j) ∣ t^2+b^2+5^k*w ∧ ¬5^(2*j+1) ∣ t^2+b^2+5^k*w := by
    refine ⟨dvd_add hj1 (dvd_mul_of_dvd_left (pow_dvd_pow _ hj.le) _), fun e => hj2 ?_⟩
    simpa using Int.dvd_sub e (dvd_mul_of_dvd_left (pow_dvd_pow (5:ℤ) (show 2*j+1 ≤ k by omega)) w)
  refine ⟨j, ?_, hj, ?_⟩
  · by_contra! hz
    have : j = 0 := by omega
    subst j
    exact hj2 htb
  · intro x hx
    rw [e2,e3,e4] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨hj1,hj2⟩
    · exact go _
    · exact go _
    · exact go _
