import Conjectures.Goldbach.GaussianQuadrantParity
import Conjectures.Goldbach.GaussianPrimeNormPrime

/-! Conditional reductions between the two first-quadrant Gaussian Goldbach
statements and their boundary at real coordinate two. The global propositions
use the thresholds of the two registered tasks. -/

namespace GoldbachResearch.GaussianQuadrant

def Binary : Prop :=
  ∀ a b : ℤ, 1 < a → 1 < b → Even (a + b) →
    ∃ z w : GaussianInt, Prime z ∧ Prime w ∧
      z + w = (⟨a, b⟩ : GaussianInt) ∧
      0 < z.re ∧ 0 < z.im ∧ 0 < w.re ∧ 0 < w.im

def Ternary : Prop :=
  ∀ a b : ℤ, 2 < a → 2 < b →
    ∃ z w u : GaussianInt, Prime z ∧ Prime w ∧ Prime u ∧
      z + w + u = (⟨a, b⟩ : GaussianInt) ∧
      0 < z.re ∧ 0 < z.im ∧ 0 < w.re ∧ 0 < w.im ∧ 0 < u.re ∧ 0 < u.im

private theorem primeOfNorm {z : GaussianInt} (hp : z.norm.natAbs.Prime) : Prime z := by
  apply irreducible_iff_prime.mp
  constructor
  · exact fun hu => hp.ne_one (Zsqrtd.norm_eq_one_iff.mpr hu)
  · intro x y h
    have hnorm := congrArg (fun t : GaussianInt => t.norm.natAbs) h
    simp only [Zsqrtd.norm_mul, Int.natAbs_mul] at hnorm
    have hirr := (Nat.irreducible_iff_nat_prime _).mpr hp
    rcases hirr.isUnit_or_isUnit hnorm with hx | hy
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp (Nat.isUnit_iff.mp hx))
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp (Nat.isUnit_iff.mp hy))

theorem ternary_of_binary (hb : Binary) : Ternary := by
  intro a b ha hb'
  have appendPrime (r s : ℤ) (hp : Prime (⟨r, s⟩ : GaussianInt))
      (hr : 0 < r) (hs : 0 < s) (hra : 1 < a - r) (hsb : 1 < b - s)
      (he : Even (a - r + (b - s))) :
      ∃ z w u : GaussianInt, Prime z ∧ Prime w ∧ Prime u ∧
        z + w + u = (⟨a, b⟩ : GaussianInt) ∧
        0 < z.re ∧ 0 < z.im ∧ 0 < w.re ∧ 0 < w.im ∧ 0 < u.re ∧ 0 < u.im := by
    obtain ⟨z, w, hz, hw, hzw, hzr, hzi, hwr, hwi⟩ := hb (a-r) (b-s) hra hsb he
    refine ⟨z, w, ⟨r,s⟩, hz, hw, hp, ?_, hzr, hzi, hwr, hwi, hr, hs⟩
    rw [hzw]
    apply Zsqrtd.ext_iff.mpr
    exact ⟨show a-r+r = a by omega, show b-s+s = b by omega⟩
  by_cases h : (a + b) % 2 = 0
  · apply appendPrime 1 1 (primeOfNorm (by decide))
      (by decide) (by decide) (by omega) (by omega)
    rw [Int.even_iff]
    omega
  · by_cases h' : 3 < b
    · apply appendPrime 1 2 (primeOfNorm (by decide))
        (by decide) (by decide) (by omega) (by omega)
      rw [Int.even_iff]
      omega
    · apply appendPrime 2 1 (primeOfNorm (by decide))
        (by decide) (by decide) (by omega) (by omega)
      rw [Int.even_iff]
      omega

theorem binary_of_ternary (ht : Ternary) : Binary := by
  intro a b ha hb he
  obtain ⟨z, w, u, hz, hw, hu, hsum, hzr, hzi, hwr, hwi, hur, hui⟩ :=
    ht (a+1) (b+1) (by omega) (by omega)
  have hr := congrArg (fun t : GaussianInt => t.re) hsum
  have hi := congrArg (fun t : GaussianInt => t.im) hsum
  change z.re + w.re + u.re = a + 1 at hr
  change z.im + w.im + u.im = b + 1 at hi
  have oneEven : Even (z.re+z.im) ∨ Even (w.re+w.im) ∨ Even (u.re+u.im) := by
    simp only [Int.even_iff] at he ⊢
    omega
  rcases oneEven with hez | hew | heu
  · have hz1 := (Conjectures.Goldbach.GaussianQuadrantParity z hz hzr hzi).1 hez
    subst z
    change 1 + w.re + u.re = a + 1 at hr
    change 1 + w.im + u.im = b + 1 at hi
    exact ⟨w,u,hw,hu,Zsqrtd.ext_iff.mpr
      ⟨show w.re+u.re = a by omega, show w.im+u.im = b by omega⟩,hwr,hwi,hur,hui⟩
  · have hw1 := (Conjectures.Goldbach.GaussianQuadrantParity w hw hwr hwi).1 hew
    subst w
    change z.re + 1 + u.re = a + 1 at hr
    change z.im + 1 + u.im = b + 1 at hi
    exact ⟨z,u,hz,hu,Zsqrtd.ext_iff.mpr
      ⟨show z.re+u.re = a by omega, show z.im+u.im = b by omega⟩,hzr,hzi,hur,hui⟩
  · have hu1 := (Conjectures.Goldbach.GaussianQuadrantParity u hu hur hui).1 heu
    subst u
    change z.re + w.re + 1 = a + 1 at hr
    change z.im + w.im + 1 = b + 1 at hi
    exact ⟨z,w,hz,hw,Zsqrtd.ext_iff.mpr
      ⟨show z.re+w.re = a by omega, show z.im+w.im = b by omega⟩,hzr,hzi,hwr,hwi⟩

theorem binary_iff_ternary : Binary ↔ Ternary :=
  ⟨ternary_of_binary, binary_of_ternary⟩

private theorem normOnVerticalLine (z : GaussianInt) (hp : Prime z)
    (hr : z.re = 1) (hi : 0 < z.im) :
    (z.im.toNat ^ 2 + 1).Prime := by
  have h := Conjectures.Goldbach.GaussianPrimeNormPrime z hp (by omega) (by omega)
  have hnorm : z.norm = ((z.im.toNat ^ 2 + 1 : ℕ) : ℤ) := by
    rw [Zsqrtd.norm_def, hr]
    push_cast
    rw [Int.toNat_of_nonneg hi.le]
    ring
  simpa only [hnorm, Int.natAbs_natCast] using h

private theorem even_or_one {t : ℕ} (hp : (t ^ 2 + 1).Prime) :
    Even t ∨ t = 1 := by
  rcases Nat.even_or_odd t with h | ⟨k, hk⟩
  · exact Or.inl h
  · right
    have hd : 2 ∣ t ^ 2 + 1 := by
      refine ⟨2*k^2 + 2*k + 1, ?_⟩
      rw [hk]
      ring
    have h2 := ((Nat.dvd_prime hp).1 hd).resolve_left (by decide : 2 ≠ 1)
    by_contra ht
    have ht2 : 2 ≤ t := by omega
    nlinarith

/-- Every point with real coordinate 2 and even imaginary coordinate at least 4
has a two-prime representation in the open first quadrant. -/
def Boundary : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    ∃ z w : GaussianInt, Prime z ∧ Prime w ∧ z + w = (⟨2, 2*(N : ℤ)⟩ : GaussianInt) ∧
      0 < z.re ∧ 0 < z.im ∧ 0 < w.re ∧ 0 < w.im

def SquarePrimeBasis : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ k + l = N ∧
    (4*k^2 + 1).Prime ∧ (4*l^2 + 1).Prime

theorem boundary_of_binary (hb : Binary) : Boundary := by
  intro N hN
  exact hb 2 (2*(N : ℤ)) (by decide) (by omega) (by rw [Int.even_iff]; omega)

theorem basis_of_boundary (hb : Boundary) : SquarePrimeBasis := by
  intro N hN
  obtain ⟨z, w, hz, hw, hs, hzr, hzi, hwr, hwi⟩ := hb N hN
  have hr := congrArg (fun t : GaussianInt => t.re) hs
  have hi := congrArg (fun t : GaussianInt => t.im) hs
  change z.re + w.re = 2 at hr
  change z.im + w.im = 2 * (N : ℤ) at hi
  have hpz := normOnVerticalLine z hz (by omega) hzi
  have hpw := normOnVerticalLine w hw (by omega) hwi
  have hcZ : (z.im.toNat : ℤ) = z.im := Int.toNat_of_nonneg hzi.le
  have hcW : (w.im.toNat : ℤ) = w.im := Int.toNat_of_nonneg hwi.le
  have bothEven : Even z.im.toNat ∧ Even w.im.toNat := by
    have hparZ := even_or_one hpz
    have hparW := even_or_one hpw
    simp only [Nat.even_iff] at hparZ hparW ⊢
    omega
  obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := bothEven
  refine ⟨k,l,by omega,by omega,by omega,?_,?_⟩
  · have h := hpz
    rwa [hk, show (k+k)^2 + 1 = 4*k^2 + 1 by ring] at h
  · have h := hpw
    rwa [hl, show (l+l)^2 + 1 = 4*l^2 + 1 by ring] at h

private theorem prime_one_two_mul (k : ℕ) (hk : (4*k^2+1).Prime) :
    Prime (⟨1, 2*(k : ℤ)⟩ : GaussianInt) := by
  apply primeOfNorm
  have heq : (⟨1, 2*(k : ℤ)⟩ : GaussianInt).norm = ((4*k^2+1 : ℕ) : ℤ) := by
    rw [Zsqrtd.norm_def]
    push_cast
    ring
  simpa only [heq, Int.natAbs_natCast] using hk

theorem boundary_of_basis (h : SquarePrimeBasis) : Boundary := by
  intro N hN
  obtain ⟨k, l, hk, hl, hkl, hpk, hpl⟩ := h N hN
  refine ⟨⟨1, 2*(k : ℤ)⟩, ⟨1, 2*(l : ℤ)⟩,
    prime_one_two_mul k hpk, prime_one_two_mul l hpl, ?_, (zero_lt_one : (0 : ℤ) < 1), ?_,
    (zero_lt_one : (0 : ℤ) < 1), ?_⟩
  · apply Zsqrtd.ext_iff.mpr
    exact ⟨rfl, show 2*(k : ℤ) + 2*(l : ℤ) = 2*(N : ℤ) by omega⟩
  · change 0 < 2*(k : ℤ)
    omega
  · change 0 < 2*(l : ℤ)
    omega

theorem boundary_iff_basis : Boundary ↔ SquarePrimeBasis :=
  ⟨basis_of_boundary, boundary_of_basis⟩

theorem unbounded_of_basis (h : SquarePrimeBasis)
    (B : ℕ) : ∃ k : ℕ, B < k ∧ (4*k^2+1).Prime := by
  obtain ⟨k,l,_,_,hkl,hk,hl⟩ := h (2*B+2) (by omega)
  by_cases hBk : B < k
  · exact ⟨k,hBk,hk⟩
  · exact ⟨l,by omega,hl⟩

/-- The binary formulation forces infinitely many prime values of Landau's polynomial. -/
theorem landau_of_binary (hb : Binary) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ (n^2 + 1).Prime := by
  obtain ⟨k, hk, hp⟩ := unbounded_of_basis (basis_of_boundary (boundary_of_binary hb)) B
  refine ⟨2*k, by omega, ?_⟩
  rwa [show (2*k)^2 + 1 = 4*k^2 + 1 by ring]

theorem landau_of_ternary (ht : Ternary) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ (n^2 + 1).Prime :=
  landau_of_binary (binary_of_ternary ht) B

end GoldbachResearch.GaussianQuadrant
