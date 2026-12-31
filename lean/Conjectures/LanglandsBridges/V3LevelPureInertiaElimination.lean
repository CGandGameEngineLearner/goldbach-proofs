import Mathlib

open Module.End

section
variable {E V : Type} [Field E] [CharZero E] [AddCommGroup V] [Module E V]

private lemma firstDiff (U : Module.End E V) (x : V)
    (h : (U - 1) ((U - 1) x) = 0) (m : ℕ) :
    (U ^ m - 1) x = (m : E) • (U - 1) x := by
  have hf : U ((U - 1) x) = (U - 1) x := sub_eq_zero.mp h
  induction m with
  | zero => simp
  | succ m ih =>
    have he : (U ^ m) x = (m : E) • (U - 1) x + x :=
      sub_eq_iff_eq_add.mp ih
    rw [pow_succ', LinearMap.sub_apply, Module.End.mul_apply, he, map_add,
      map_smul, hf, Nat.cast_succ, add_smul, one_smul, Module.End.one_apply]
    simp only [LinearMap.sub_apply, Module.End.one_apply]
    abel

private lemma topDiff (U : Module.End E V) (q k : ℕ) (x : V)
    (h : ((U - 1) ^ (k+1)) x = 0) :
    ((U ^ q - 1) ^ k) x = (q : E)^k • ((U - 1)^k) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hc : Commute (U - 1) (U ^ q - 1) :=
      ((Commute.refl U).pow_right q).sub_left (Commute.one_left _) |>.sub_right (Commute.one_right _)
    have hx : ((U - 1) ^ (k+1)) ((U^q - 1) x) = 0 := by
      rw [← Module.End.mul_apply, (hc.pow_left (k+1)).eq, Module.End.mul_apply]
      have hh : (U - 1) (((U - 1) ^ (k+1)) x) = 0 := by
        rwa [pow_succ' (U - 1) (k+1), Module.End.mul_apply] at h
      rw [firstDiff U (((U - 1) ^ (k+1)) x) (by rw [hh, map_zero]) q, hh, smul_zero]
    have hh : (U - 1) ((U - 1) (((U - 1)^k) x)) = 0 := by
      rwa [pow_succ' (U - 1) (k+1), pow_succ' (U - 1) k, Module.End.mul_apply,
        Module.End.mul_apply] at h
    rw [pow_succ (U^q - 1), Module.End.mul_apply, ih _ hx, ← Module.End.mul_apply,
      (hc.pow_left k).eq, Module.End.mul_apply, firstDiff U _ hh, smul_smul,
      ← pow_succ, pow_succ' (U - 1) k, Module.End.mul_apply]

private lemma diffVanishing (U : Module.End E V) (hn : IsNilpotent (U - 1))
    (x : V) (step : ∀ k : ℕ, 0 < k → ((U - 1)^(k+1)) x = 0 → ((U - 1)^k) x = 0) :
    (U - 1) x = 0 := by
  obtain ⟨n, hn⟩ := hn
  have h : ((U - 1)^(n+1)) x = 0 := by rw [pow_succ, hn, zero_mul]; rfl
  clear hn
  induction n with
  | zero => simpa using h
  | succ n ih => exact ih (step (n+1) (Nat.succ_pos _) h)

end

theorem Conjectures.LanglandsBridges.V3LevelPureInertiaElimination : (by
  classical
  exact
    ∀ (E V I : Type) [Field E] [IsAlgClosed E] [CharZero E]
      [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Group I]
      (ι : E →+* ℂ) (q : ℕ) (F : V ≃ₗ[E] V) (ρ : Representation E I V),
    1 < q →
    (∀ a : E, Module.End.HasEigenvalue F.toLinearMap a → ‖ι a‖ = 1) →
    (∀ i, IsNilpotent (ρ i - 1)) →
    (∀ i, ∃ m : ℕ, 0 < m ∧ F.toLinearMap * (ρ i)^m = (ρ i)^(m*q) * F.toLinearMap) →
    ∀ i, ρ i = 1) := by
  classical
  intro E V I _ _ _ _ _ _ _ ι q F ρ hq hp hn hr i
  obtain ⟨m, hm, hrm⟩ := hr i
  let U := ρ i ^ m
  let A := F.toLinearMap
  have hu : IsNilpotent (U - 1) := by simpa only [map_pow] using hn (i^m)
  rw [pow_mul] at hrm
  have hc : A * (U - 1) = (U^q - 1) * A := by
    rw [mul_sub, sub_mul, mul_one, one_mul]
    exact congrArg (fun B : Module.End E V => B - A) hrm
  have hpow (k : ℕ) : A * (U - 1)^k = (U^q - 1)^k * A := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hc, ← mul_assoc, ← pow_succ]
  have heig (a : E) (x : V) (hx : x ≠ 0) (ha : A x = a • x) : ‖ι a‖ = 1 :=
    hp a (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr ha, hx⟩)
  have hall (a : E) (n : ℕ) (x : V)
      (hx : ((A - a • (1 : Module.End E V))^n) x = 0) : (U - 1) x = 0 := by
    induction n generalizing x with
    | zero => simp at hx; simp [hx]
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply] at hx
      have hy := ih _ hx
      by_cases ha : ‖ι a‖ = 1
      · apply diffVanishing U hu x
        intro k hk hz
        by_contra hne
        have hy' : ((U^q - 1)^k) ((A - a • (1 : Module.End E V)) x) = 0 := by
          obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
          rw [pow_succ, Module.End.mul_apply,
            firstDiff U ((A - a • (1 : Module.End E V)) x) (by rw [hy, map_zero]) q, hy,
            smul_zero, map_zero]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          map_sub, map_smul, sub_eq_zero] at hy'
        have he : A (((U - 1)^k) x) = (a * (q : E)^k) • ((U - 1)^k) x := by
          rw [← Module.End.mul_apply, hpow, Module.End.mul_apply, hy', topDiff U q k x hz,
            smul_smul]
        have hb := heig _ _ hne he
        rw [map_mul, map_pow, map_natCast, norm_mul, ha, one_mul, norm_pow,
          Complex.norm_natCast] at hb
        exact (one_lt_pow₀ (show (1 : ℝ) < q by exact_mod_cast hq) hk.ne').ne' hb
      · have hz : (A - a • (1 : Module.End E V)) x = 0 := by
          by_contra hne
          have haux (j : ℕ) (y : V) (h : ((A - a • (1 : Module.End E V))^j) y = 0) : y = 0 := by
            induction j generalizing y with
            | zero => simpa using h
            | succ j hj =>
              rw [pow_succ, Module.End.mul_apply] at h
              by_contra hny
              exact ha (heig a y hny (sub_eq_zero.mp (hj _ h)))
          exact hne (haux n _ hx)
        have hxx : x = 0 := by
          by_contra hne
          exact ha (heig a x hne (sub_eq_zero.mp hz))
        simp [hxx]
  have ht : (⊤ : Submodule E V) ≤ LinearMap.ker (U - 1) := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top A]
    apply iSup_le
    intro a x hx
    simp only [Module.End.mem_maxGenEigenspace] at hx
    obtain ⟨n, hn'⟩ := hx
    exact hall a n x hn'
  have hu1 : U = 1 := by
    apply sub_eq_zero.mp
    ext x
    exact ht (show x ∈ (⊤ : Submodule E V) from trivial)
  apply sub_eq_zero.mp
  ext x
  apply diffVanishing (ρ i) (hn i) x
  intro k hk hz
  have hh := topDiff (ρ i) m k x hz
  change ρ i ^ m = 1 at hu1
  rw [hu1, sub_self, zero_pow hk.ne', LinearMap.zero_apply] at hh
  exact (smul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne'))
