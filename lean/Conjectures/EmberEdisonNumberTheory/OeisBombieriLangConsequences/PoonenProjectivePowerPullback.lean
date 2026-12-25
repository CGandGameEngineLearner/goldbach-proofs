import Conjectures.EmberEdisonNumberTheory.OeisBombieriLangConsequences.PoonenProjectivePointSet

/-! The rational-point map used to pull back Poonen's collision surface. -/

namespace PolynomialMapsFromAlpoge

open MvPolynomial

local notation "V" => (Fin 2 → ℚ)
local notation "P" => (Projectivization ℚ (V × V))

private def coordinatePower (n : ℕ) (x : V) : V :=
  fun i => x i ^ n

private def powerChange (n : ℕ) (A : V ≃ₗ[ℚ] V) (x : V) : V :=
  A (coordinatePower n x)

private theorem powerChange_injective {n : ℕ} (hn : Odd n) (A : V ≃ₗ[ℚ] V) :
    Function.Injective (powerChange n A) := by
  intro x y h
  exact funext fun i => hn.pow_injective (congrFun (A.injective h) i)

private def pairChange (n : ℕ) (A : V ≃ₗ[ℚ] V) (z : V × V) : V × V :=
  (powerChange n A z.1, powerChange n A z.2)

private theorem pairChange_ne_zero {n : ℕ} (hn : Odd n) (A : V ≃ₗ[ℚ] V)
    {z : V × V} (hz : z ≠ 0) : pairChange n A z ≠ 0 := by
  have hzero : pairChange n A 0 = 0 := by
    have hn0 : n ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd (0 : ℕ)) hn
    have h : coordinatePower n 0 = 0 := by
      funext i
      exact zero_pow hn0
    change (A (coordinatePower n 0), A (coordinatePower n 0)) = 0
    rw [h, map_zero]
    rfl
  intro h
  have he := h.trans hzero.symm
  exact hz (Prod.ext
    (powerChange_injective hn A (congrArg Prod.fst he))
    (powerChange_injective hn A (congrArg Prod.snd he)))

private theorem pairChange_smul (n : ℕ) (A : V ≃ₗ[ℚ] V) (c : ℚ) (z : V × V) :
    pairChange n A (c • z) = c ^ n • pairChange n A z := by
  have h (x : V) : coordinatePower n (c • x) = c ^ n • coordinatePower n x := by
    funext i
    exact mul_pow c (x i) n
  change (A (coordinatePower n (c • z.1)), A (coordinatePower n (c • z.2))) =
    (c ^ n • A (coordinatePower n z.1), c ^ n • A (coordinatePower n z.2))
  rw [h, h, A.map_smul, A.map_smul]

/-- The same change of variables is applied to each of the two inputs. -/
def poonenProjectivePowerChange (n : ℕ) (hn : Odd n) (A : V ≃ₗ[ℚ] V) : P → P :=
  Projectivization.lift
    (fun z => Projectivization.mk ℚ (pairChange n A z) (pairChange_ne_zero hn A z.2))
    (by
      intro u v c h
      apply (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).2
      refine ⟨c ^ n, ?_⟩
      rw [h, pairChange_smul])

private theorem poonenProjectivePowerChange_mk {n : ℕ} (hn : Odd n) (A : V ≃ₗ[ℚ] V)
    (z : V × V) (hz : z ≠ 0) :
    poonenProjectivePowerChange n hn A (Projectivization.mk ℚ z hz) =
      Projectivization.mk ℚ (pairChange n A z) (pairChange_ne_zero hn A hz) :=
  rfl

theorem poonenProjectivePowerChange_injective {n : ℕ} (hn : Odd n) (A : V ≃ₗ[ℚ] V) :
    Function.Injective (poonenProjectivePowerChange n hn A) := by
  intro u v
  induction u using Projectivization.ind with
  | h u hu =>
    induction v using Projectivization.ind with
    | h v hv =>
      intro huv
      simp only [poonenProjectivePowerChange_mk, Projectivization.mk_eq_mk_iff'] at huv ⊢
      obtain ⟨c, hc⟩ := huv
      have coordinates (x y : V) (h : c • powerChange n A y = powerChange n A x) (i : Fin 2) :
          x i ^ n = c * y i ^ n := by
        change c • A (coordinatePower n y) = A (coordinatePower n x) at h
        rw [← A.map_smul] at h
        exact (congrFun (A.injective h) i).symm
      have h₁ := coordinates u.1 v.1 (congrArg Prod.fst hc)
      have h₂ := coordinates u.2 v.2 (congrArg Prod.snd hc)
      have hcoord : ∃ a b : ℚ, b ≠ 0 ∧ a ^ n = c * b ^ n := by
        by_contra! h
        apply hv
        apply Prod.ext <;> funext i
        · by_contra hi
          exact h _ _ hi (h₁ i)
        · by_contra hi
          exact h _ _ hi (h₂ i)
      obtain ⟨a, b, hb, hab⟩ := hcoord
      have hpow : (a / b) ^ n = c := by
        rw [div_pow, div_eq_iff (pow_ne_zero n hb)]
        exact hab
      have scale (x y : ℚ) (h : x ^ n = c * y ^ n) : (a / b) * y = x := by
        apply hn.pow_injective
        change ((a / b) * y) ^ n = x ^ n
        rw [mul_pow, hpow, h]
      exact ⟨a / b, Prod.ext (funext fun i => scale _ _ (h₁ i))
        (funext fun i => scale _ _ (h₂ i))⟩

/-- The homogeneous polynomial obtained from the simultaneous power and linear substitution. -/
noncomputable def poonenPowerPullback (n : ℕ) (A : V ≃ₗ[ℚ] V)
    (G : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℚ :=
  bind₁ (fun i =>
    C (A ![1, 0] i) * X 0 ^ n + C (A ![0, 1] i) * X 1 ^ n) G

theorem poonenPowerPullback_isHomogeneous {G : MvPolynomial (Fin 2) ℚ} {d : ℕ}
    (hG : G.IsHomogeneous d) (n : ℕ) (A : V ≃ₗ[ℚ] V) :
    (poonenPowerPullback n A G).IsHomogeneous (n * d) := by
  unfold poonenPowerPullback bind₁
  exact hG.aeval _ fun i => (isHomogeneous_C_mul_X_pow (A ![1, 0] i) 0 n).add
    (isHomogeneous_C_mul_X_pow (A ![0, 1] i) 1 n)

private theorem eval_poonenPowerPullback (n : ℕ) (A : V ≃ₗ[ℚ] V)
    (G : MvPolynomial (Fin 2) ℚ) (x : V) :
    (poonenPowerPullback n A G).eval x = G.eval (powerChange n A x) := by
  have hvec : coordinatePower n x = x 0 ^ n • ![1, 0] + x 1 ^ n • ![0, 1] := by
    funext i
    fin_cases i <;> simp [coordinatePower]
  have hcoords : (fun i : Fin 2 =>
      aeval x (C (A ![1, 0] i) * X 0 ^ n + C (A ![0, 1] i) * X 1 ^ n)) =
      powerChange n A x := by
    funext i
    simp only [map_add, map_mul, aeval_C, aeval_X, map_pow, Algebra.algebraMap_self_apply,
      powerChange, hvec, A.map_add, A.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [poonenPowerPullback, ← aeval_eq_eval, aeval_bind₁, hcoords, aeval_eq_eval]

private theorem mk_mem_collisionPoints_iff {G : MvPolynomial (Fin 2) ℚ} {d : ℕ}
    (hG : G.IsHomogeneous d) {z : V × V} (hz : z ≠ 0) :
    Projectivization.mk ℚ z hz ∈ projectiveCollisionPoints G ↔
      z.1 ≠ z.2 ∧ G.eval z.1 = G.eval z.2 := by
  constructor
  · rintro ⟨u, v, huv, hpoint, hne, hval⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ (u, v) z huv hz).mp hpoint
    rw [Units.smul_def] at hc
    have hl : (c : ℚ) • z.1 = u := congrArg Prod.fst hc
    have hr : (c : ℚ) • z.2 = v := congrArg Prod.snd hc
    rw [← hl, ← hr, hG.eval_smul, hG.eval_smul] at hval
    exact ⟨fun he => hne (hl.symm.trans (he ▸ hr)),
      mul_left_cancel₀ (pow_ne_zero d (Units.ne_zero c)) hval⟩
  · rintro ⟨hne, hval⟩
    exact ⟨z.1, z.2, hz, rfl, hne, hval⟩

/-- An invertible linear change after taking odd powers preserves the diagonal
and pulls back the off-diagonal rational collision set exactly. -/
theorem projectiveCollisionPoints_poonenPowerPullback {G : MvPolynomial (Fin 2) ℚ} {d n : ℕ}
    (hG : G.IsHomogeneous d) (hn : Odd n) (A : V ≃ₗ[ℚ] V) :
    projectiveCollisionPoints (poonenPowerPullback n A G) =
      poonenProjectivePowerChange n hn A ⁻¹' projectiveCollisionPoints G := by
  ext z
  induction z using Projectivization.ind with
  | h z hz =>
    change Projectivization.mk ℚ z hz ∈ projectiveCollisionPoints (poonenPowerPullback n A G) ↔
      poonenProjectivePowerChange n hn A (Projectivization.mk ℚ z hz) ∈
        projectiveCollisionPoints G
    rw [poonenProjectivePowerChange_mk,
      mk_mem_collisionPoints_iff (poonenPowerPullback_isHomogeneous hG n A) hz,
      mk_mem_collisionPoints_iff hG (pairChange_ne_zero hn A hz)]
    simp only [pairChange, eval_poonenPowerPullback]
    simp only [(powerChange_injective hn A).ne_iff]

end PolynomialMapsFromAlpoge

#print axioms PolynomialMapsFromAlpoge.poonenProjectivePowerChange_injective
#print axioms PolynomialMapsFromAlpoge.poonenPowerPullback_isHomogeneous
#print axioms PolynomialMapsFromAlpoge.projectiveCollisionPoints_poonenPowerPullback
