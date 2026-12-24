import Mathlib

open MvPolynomial

namespace MaskPrime

/-- A birational substitution preserves prime factors away from the exceptional divisor
provided the new equation avoids that divisor and does not become a unit. -/
theorem clear_denom {A : Type*} [CommRing A] [IsDomain A]
    (s : A →+* A) (hinj : Function.Injective s) (H : A) (fixed : s H = H)
    (liftable : ∀ a, ∃ (n : ℕ) (u : A), s u = H ^ n * a)
    {P : A} (hp : Prime P) (hu : ¬ IsUnit (s P))
    (hc : IsCoprime (s P) H) : Irreducible (s P) := by
  have nz : s P ≠ 0 := fun he => hp.ne_zero (hinj (he.trans (map_zero s).symm))
  refine ⟨hu, ?_⟩
  intro a b hab
  obtain ⟨n,u,hu'⟩ := liftable a
  obtain ⟨m,v,hv⟩ := liftable b
  have eq : u * v = P * H ^ (n+m) := by
    apply hinj
    rw [map_mul, map_mul, hu', hv, map_pow, fixed, hab, pow_add]
    ring
  have factor {r t : A} {k : ℕ} (ht : s t = H ^ k * r) (hd : P ∣ t) : s P ∣ r :=
    hc.pow_right.dvd_of_dvd_mul_left (ht ▸ map_dvd s hd)
  have unit {r t : A} (e : s P = r * t) (hd : s P ∣ r) : IsUnit t := by
    obtain ⟨z,hz⟩ := hd
    exact isUnit_of_dvd_one ⟨z, mul_left_cancel₀ nz (by
      rw [mul_one, mul_comm t z, ← mul_assoc, ← hz, ← e])⟩
  rcases hp.dvd_or_dvd (show P ∣ u * v from ⟨_, eq⟩) with h | h
  · exact Or.inr (unit hab (factor hu' h))
  · exact Or.inl (unit (hab.trans (mul_comm _ _)) (factor hv h))

variable {k : Type*} [Field k]
abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k

noncomputable def S (H : A k) (c : k) : A k →ₐ[k] A k :=
  bind₁ ![X 0, C c + H * X 1]

theorem clear (H : A k) (c : k) (fixed : S H c H = H) (P : A k) :
    ∃ (n : ℕ) (u : A k), S H c u = H ^ n * P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp [S]⟩
  | add p q hp hq =>
    obtain ⟨n,u,hu⟩ := hp
    obtain ⟨m,v,hv⟩ := hq
    exact ⟨n+m,H^m*u + H^n*v, by
      rw [map_add, map_mul, map_mul, hu, hv, map_pow, map_pow, fixed, pow_add]
      ring⟩
  | mul_X p i hp =>
    obtain ⟨n,u,hu⟩ := hp
    fin_cases i
    · refine ⟨n,u*X 0, ?_⟩
      rw [map_mul, hu, mul_assoc]
      simp [S]
    · refine ⟨n+1,u*(X 1-C c), ?_⟩
      rw [map_mul, hu, pow_succ]
      simp [S]
      ring

omit [Field k] in
theorem coords (v : Fin 2 → k) : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl

theorem values [Infinite k] {P Q : A k}
    (h : ∀ x y : k, aeval ![x,y] P = aeval ![x,y] Q) : P = Q := by
  apply MvPolynomial.funext
  intro v
  rw [coords v, ← aeval_eq_eval]
  exact h _ _

theorem shear_eval (H : A k) (c x y : k) (P : A k) :
    aeval ![x,y] (S H c P) = aeval ![x,c + aeval ![x,y] H * y] P := by
  unfold S
  rw [aeval_bind₁]
  have e : (fun i => aeval ![x,y] (![X 0, C c + H * X 1] i)) =
      ![x,c + aeval ![x,y] H * y] := by
    funext i
    fin_cases i <;> simp
  rw [e]

theorem preserve [Infinite k] [IsAlgClosed k] {H P : A k} (c : k) (f : k → k)
    (he : ∀ x y, aeval ![x,y] H = f x) (hn : H ≠ 0)
    (hp : Irreducible P) (avoid : ∀ x, f x = 0 → aeval ![x,c] P ≠ 0) :
    Irreducible (S H c P) := by
  have inj : Function.Injective (S H c) := by
    intro p q ep
    apply mul_left_cancel₀ hn
    apply values
    intro x y
    rw [map_mul, map_mul, he]
    by_cases hx : f x = 0
    · simp [hx]
    have t := congrArg (aeval ![x,(y-c)/f x]) ep
    rw [shear_eval, shear_eval, he, mul_div_cancel₀ _ hx, add_sub_cancel] at t
    rw [t]
  have fixed : S H c H = H := values fun x y => by rw [shear_eval, he, he]
  apply clear_denom (S H c).toRingHom inj H fixed (clear H c fixed) hp.prime
  · intro hu
    obtain ⟨r,hr,er⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have hc : P = C r := inj (er.trans (by simp [S]))
    exact hp.not_isUnit (hc.symm ▸ hr.map C)
  · change IsCoprime (S H c P) H
    let I := Ideal.span ({S H c P,H} : Set (A k))
    have hr : (1 : A k) ∈ I.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), mem_vanishingIdeal_iff]
      intro v hv
      have ha := mem_zeroLocus_iff.mp hv H (Ideal.subset_span (by simp))
      have hb := mem_zeroLocus_iff.mp hv (S H c P) (Ideal.subset_span (by simp))
      rw [coords v, he] at ha
      rw [coords v, shear_eval, he, ha, zero_mul, add_zero] at hb
      exact (avoid _ ha hb).elim
    obtain ⟨n,h⟩ := hr
    rw [one_pow] at h
    exact Ideal.mem_span_pair.mp h



abbrev Plane := MvPolynomial (Fin 2) ℤ

noncomputable def liftX (h : Polynomial ℤ) : Plane := Polynomial.eval₂ C (X 0) h

variable {F : Type*} [CommRing F]

theorem lift_eval (h : Polynomial ℤ) (x y : F) :
    aeval ![x,y] (liftX h) = Polynomial.aeval x h := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simp [liftX, Polynomial.eval₂_add] at hp hq ⊢; rw [hp, hq]
  | monomial n a => simp [liftX, Polynomial.aeval_def, Polynomial.eval₂_monomial]

theorem cast_eval (v : Fin 2 → k) (p : Plane) :
    aeval v (MvPolynomial.map (Int.castRingHom k) p) = aeval v p := by
  rw [aeval_eq_eval, eval_map, aeval_def]
  rfl

theorem mask_prime [CharZero k] [IsAlgClosed k] (P : Plane) (h : Polynomial ℤ) (c : ℤ)
    (hp : Irreducible (MvPolynomial.map (Int.castRingHom k) P))
    (hn : h ≠ 0) (avoid : ∀ x : k, Polynomial.aeval x h = 0 → ¬ aeval ![x,(c : k)] P = 0) :
    Irreducible (MvPolynomial.map (Int.castRingHom k)
      (bind₁ ![X 0,C c + liftX h * X 1] P)) := by
  let H := MvPolynomial.map (Int.castRingHom k) (liftX h)
  have he (x y : k) : aeval ![x,y] H = Polynomial.aeval x h := by
    unfold H
    rw [cast_eval, lift_eval]
  have hz : H ≠ 0 := by
    intro hh
    apply hn
    apply Polynomial.map_injective (algebraMap ℤ k) (RingHom.injective_int _)
    apply Polynomial.funext
    intro x
    rw [Polynomial.map_zero, Polynomial.eval_zero, Polynomial.eval_map,
      ← Polynomial.aeval_def, ← he x 0, hh, map_zero]
  rw [map_bind₁]
  have es : (fun i => MvPolynomial.map (Int.castRingHom k)
      (![X 0,C c + liftX h * X 1] i)) = ![X 0,C (c : k) + H * X 1] := by
    funext i
    fin_cases i <;> simp [H]
  rw [es]
  apply preserve (c : k) (fun x => Polynomial.aeval x h) he hz hp
  intro x hx
  rw [cast_eval]
  exact avoid x hx

end MaskPrime

open MaskPrime

theorem Conjectures.CenterManuscripts.HighMaskIrreducible : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let root := fun l (x y : K) => MvPolynomial.aeval ![x,y] (poly l) = 0; let regular := fun l (x y : K) => ∃ i : Fin 2, MvPolynomial.aeval ![x,y] (MvPolynomial.pderiv i (poly l)) ≠ 0; let smooth := fun l => ∀ x y, root l x y → regular l x y; let mask := fun (h : Polynomial ℤ) (x : K) => Polynomial.aeval x h; let good := fun l (h : Polynomial ℤ) (c : ℤ) => h ≠ 0 ∧ (∀ x y, root l x y → ¬ regular l x y → mask h x = 0) ∧ (∀ x, mask h x = 0 → ¬ root l x (c : K)); let sub := fun l (h : Polynomial ℤ) (c : ℤ) => let X : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0; MvPolynomial.bind₁ ![X,MvPolynomial.C c + Polynomial.eval₂ MvPolynomial.C X h * MvPolynomial.X 1] (poly l); ∀ l h c, high l → good l h c → ∀ w, poly w = sub l h c → Irreducible (MvPolynomial.map (Int.castRingHom K) (poly w))) := by
  classical
  intro poly Z high K root regular smooth mask good sub l h c hl hg w hw
  rw [hw]
  exact mask_prime (k := K) (poly l) h c hl.1 hg.1 hg.2.2
