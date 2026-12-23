import Conjectures.Bsd.LfunctionRational.Part13

-- Adapted from OpenAI math, Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- EC/Job blob c9d57550a3c20529c442c5997bf52923cbd81a92, Base and initial Job lemmas only.
-- No field/job geometry consumers beyond the root dependency cut.
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

variable {n m : ℕ} {P : Pt}

lemma torsion_of_grid [NeZero n] (hp : P ∈ grid n) : IsOfFinAddOrder P :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,NeZero.pos _,hp⟩

lemma Model.auto_grid (E : Model) (g) :
    E.auto g P ∈ grid n ↔ P ∈ grid n := by simp [mem_grid,←map_nsmul]

namespace Base

variable (E : Base)

lemma mem_level : P ∈ E.level n ↔ n • P ∈ E.seed := Iff.rfl

lemma seed_le_level (n) : E.seed ≤ E.level n :=
  fun _ h => E.seed.nsmul_mem h _

lemma grid_level (n) : grid n ≤ E.level n := by
  intro P hp
  rw [mem_level, mem_grid.mp hp]
  exact E.seed.zero_mem

lemma nsmul_level : n • P ∈ E.level m ↔ P ∈ E.level (m*n) := by
  rw [mem_level,mem_level,mul_smul]

lemma level_mono (h : n ∣ m) : E.level n ≤ E.level m := by
  obtain ⟨k,rfl⟩ := h
  intro P hp
  rw [←nsmul_level]
  exact (E.level _).nsmul_mem hp k

lemma grid_of_level (hp : P ∈ E.level n) (ht : IsOfFinAddOrder P) :
    P ∈ grid n :=
  E.seed_torsion (n • P) hp ht.nsmul

lemma frac_level [NeZero n] {z} (hz : pr z ∈ E.level m) :
    pr (Z.frac n z) ∈ E.level (m*n) := by rwa [←nsmul_level,←map_nsmul,Z.nsmul_frac]

lemma auto_seed (g) : E.auto g P ∈ E.seed ↔ P ∈ E.seed := by
  constructor
  · intro h
    rwa [show E.auto g P = P by
      exact (E.auto g).injective (E.seed_fixed g _ h)] at h
  · intro h; rwa [E.seed_fixed g _ h]

lemma auto_level (g) : E.auto g P ∈ E.level n ↔ P ∈ E.level n := by
  rw [mem_level,←map_nsmul,auto_seed,mem_level]

lemma drift_grid (g) (hp : P ∈ E.level n) :
    E.auto g P - P ∈ grid n := by
  rw [mem_grid,smul_sub,←map_nsmul,E.seed_fixed g (n • P) hp, sub_self]

lemma vec_grid [NeZero n] (hp : P ∈ grid n) : E.vec P = 0 := by
  have h := E.vec.map_nsmul n P
  rw [mem_grid.mp hp,map_zero,←Nat.cast_smul_eq_nsmul ℝ] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast NeZero.ne n)

lemma vec_auto [NeZero n] (g) (hp : P ∈ E.level n) :
    E.vec (E.auto g P) = E.vec P := by
  rw [←sub_eq_zero,←map_sub]
  exact E.vec_grid (E.drift_grid g hp)

lemma ell_le_C : E.ℓ ≤ E.C := E.bad_le _ E.ell_bad

lemma r_le_C : E.r ≤ E.C := by have := E.C_dom; omega
lemma Cgeo_le_C : E.Cgeo ≤ E.C := by have := E.C_dom; omega
lemma C_pos : 0 < E.C := E.r_pos.trans_le E.r_le_C

lemma ell_odd : Odd E.ℓ := E.ell.prop.odd_of_ne_two (by have := E.ell_large; omega)

lemma clean_ne {p} (hp : p ∉ E.bad) : p.val ≠ E.ℓ :=
  fun e => hp ((Subtype.ext e : p = E.ell).symm ▸ E.ell_bad)

lemma clean_coprime {p} (hp : p ∉ E.bad) : Nat.Coprime p.val E.ℓ :=
  (Nat.coprime_primes p.prop E.ell.prop).mpr (E.clean_ne hp)

end Base

namespace Job

variable {E : Env} (J : Job E)

lemma k_large : 100 ≤ J.k := E.C_large.trans J.large
lemma k_pos : 0 < J.k := NeZero.pos _
lemma ell_le_k : E.ℓ ≤ J.k := E.ell_le_C.trans J.large
lemma d_odd : Odd J.d := E.ell_odd.pow
lemma k_lt_d : J.k < J.d := (Nat.lt_two_pow_self).trans_le
  (Nat.pow_le_pow_left E.ell.prop.two_le _)
lemma d_large : 100 ≤ J.d := J.k_large.trans J.k_lt_d.le
lemma ell_dvd : E.ℓ ∣ J.d := dvd_pow_self E.ℓ J.k_pos.ne'
lemma d_dvd : J.d ∣ J.mainN := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
lemma main_dvd : J.mainN ∣ J.fullN := mul_dvd_mul_left _ (pow_dvd_pow _ (by decide))

lemma main_full : J.main ≤ J.full := E.level_mono J.main_dvd

lemma auto_full (g) : E.auto g P ∈ J.full ↔ P ∈ J.full := E.auto_level g
lemma auto_main (g) : E.auto g P ∈ J.main ↔ P ∈ J.main := E.auto_level g

lemma full_coprime {p} (hp : p ∉ E.bad) : Nat.Coprime p.val J.fullN := by
  refine Nat.Coprime.mul_right ?_ ((E.clean_coprime hp).pow_right J.k |>.pow_right 32)
  have ne : p.val ≠ 2 := by have := E.clean_large p hp; omega
  exact ((Nat.coprime_primes p.prop Nat.prime_two).mpr ne).pow_right 5

end Job
end OAI.NumberTheory.RankCircuits.EC
