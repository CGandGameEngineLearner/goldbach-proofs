import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

private lemma star_char_eq_inv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {a : ZMod N} (ha : IsUnit a) :
    starRingEnd ℂ (χ a) = χ a⁻¹ := by
  have hnorm : ‖χ a‖ = 1 := by
    simpa [ha.unit_spec] using χ.unit_norm_eq_one ha.unit
  have hconj : χ a * starRingEnd ℂ (χ a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hmul : χ a * χ a⁻¹ = 1 := by
    rw [← map_mul, mul_comm, (ZMod.inv_mul_eq_one_of_isUnit ha a).mpr rfl]
    simp
  have hne : χ a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hconj
    exact zero_ne_one hconj
  exact mul_left_cancel₀ hne (hconj.trans hmul.symm)

private lemma sum_char_mul_conj {N : ℕ} [NeZero N] (a b : ZMod N) :
    ∑ χ : DirichletCharacter ℂ N, χ a * starRingEnd ℂ (χ b) =
      if IsUnit b ∧ a = b then (Nat.totient N : ℂ) else 0 := by
  let : NeZero (Monoid.exponent (ZMod N)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod N)ˣ) :=
    { prim := ⟨Complex.exp (2 * Real.pi * Complex.I / (Monoid.exponent (ZMod N)ˣ : ℂ)),
        Complex.isPrimitiveRoot_exp _ (NeZero.ne _)⟩
      cyc := inferInstance }
  by_cases hb : IsUnit b
  · have hrew : ∀ χ : DirichletCharacter ℂ N,
        χ a * starRingEnd ℂ (χ b) = χ b⁻¹ * χ a := by
      intro χ
      rw [star_char_eq_inv χ hb, mul_comm]
    simp_rw [hrew]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb a]
    simp [hb, eq_comm]
  · have hzero : ∀ χ : DirichletCharacter ℂ N, χ a * starRingEnd ℂ (χ b) = 0 := by
      intro χ
      rw [MulChar.map_nonunit χ hb, map_zero, mul_zero]
    simp [hb, hzero]

private lemma two_mul_sum_parity_even {N : ℕ} [NeZero N]
    (f : DirichletCharacter ℂ N → ℂ) :
    (2 : ℂ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = 1), f χ =
      ∑ χ : DirichletCharacter ℂ N, (1 + χ (-1)) * f χ := by
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rcases χ.even_or_odd with hev | hodd
  · change χ (-1) = 1 at hev
    rw [ite_eq_left hev, hev]
    ring
  · change χ (-1) = -1 at hodd
    have hne : χ (-1) ≠ 1 := by
      rw [hodd]
      norm_num
    rw [ite_eq_right hne, hodd]
    ring

private lemma two_mul_sum_parity_odd {N : ℕ} [NeZero N]
    (f : DirichletCharacter ℂ N → ℂ) :
    (2 : ℂ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1), f χ =
      ∑ χ : DirichletCharacter ℂ N, (1 - χ (-1)) * f χ := by
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rcases χ.even_or_odd with hev | hodd
  · change χ (-1) = 1 at hev
    have hne : χ (-1) ≠ -1 := by
      rw [hev]
      norm_num
    rw [ite_eq_right hne, hev]
    ring
  · change χ (-1) = -1 at hodd
    rw [ite_eq_left hodd, hodd]
    ring

private lemma normSq_weighted_sum_eq {N : ℕ} [NeZero N] (φ : ℝ → ℝ)
    (χ : DirichletCharacter ℂ N) :
    (Complex.normSq
      (((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ) *
        ∑ a ∈ Finset.range N,
          (ArithmeticFunction.vonMangoldt a : ℂ) * χ (a : ZMod N) *
            (φ ((a : ℝ) / (N : ℝ)) : ℂ)) : ℂ) =
      ((1 : ℂ) / (N : ℂ)) *
        ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
          ((ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b *
              φ ((a : ℝ) / (N : ℝ)) * φ ((b : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            (χ (a : ZMod N) * starRingEnd ℂ (χ (b : ZMod N))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [Complex.normSq_eq_conj_mul_self, mul_comm, map_mul]
  have hcoeff :
      ((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ) *
          starRingEnd ℂ ((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ) =
        (1 : ℂ) / (N : ℂ) := by
    have hcast :
        starRingEnd ℂ ((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ) =
          ((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ) := by
      simp only [map_div₀, map_one, Complex.ofReal_one, Complex.conj_ofReal]
    rw [hcast, div_mul_div_comm, Complex.ofReal_one, one_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hNpos.le, Complex.ofReal_natCast]
  calc
    (((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ) *
          ∑ a ∈ Finset.range N,
            (ArithmeticFunction.vonMangoldt a : ℂ) * χ (a : ZMod N) *
              (φ ((a : ℝ) / (N : ℝ)) : ℂ)) *
        (starRingEnd ℂ ((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ) *
          starRingEnd ℂ (∑ b ∈ Finset.range N,
            (ArithmeticFunction.vonMangoldt b : ℂ) * χ (b : ZMod N) *
              (φ ((b : ℝ) / (N : ℝ)) : ℂ)))
        = (((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ) *
            starRingEnd ℂ ((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ)) *
          ((∑ a ∈ Finset.range N,
              (ArithmeticFunction.vonMangoldt a : ℂ) * χ (a : ZMod N) *
                (φ ((a : ℝ) / (N : ℝ)) : ℂ)) *
            ∑ b ∈ Finset.range N,
              (ArithmeticFunction.vonMangoldt b : ℂ) * starRingEnd ℂ (χ (b : ZMod N)) *
                (φ ((b : ℝ) / (N : ℝ)) : ℂ)) := by
          rw [map_sum]
          have hterms : ∀ b ∈ Finset.range N,
              starRingEnd ℂ
                ((ArithmeticFunction.vonMangoldt b : ℂ) * χ (b : ZMod N) *
                  (φ ((b : ℝ) / (N : ℝ)) : ℂ)) =
                (ArithmeticFunction.vonMangoldt b : ℂ) * starRingEnd ℂ (χ (b : ZMod N)) *
                  (φ ((b : ℝ) / (N : ℝ)) : ℂ) := by
            intro b _
            simp only [map_mul, Complex.conj_ofReal]
          rw [Finset.sum_congr rfl hterms]
          ring
    _ = ((1 : ℂ) / (N : ℂ)) *
          ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
            ((ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b *
                φ ((a : ℝ) / (N : ℝ)) * φ ((b : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
              (χ (a : ZMod N) * starRingEnd ℂ (χ (b : ZMod N))) := by
          rw [hcoeff, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          push_cast
          ring

private lemma zmod_natCast_eq_iff_of_lt {N a b : ℕ} (ha : a < N) (hb : b < N) :
    ((a : ZMod N) = (b : ZMod N)) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private lemma zmod_natCast_neg_eq_iff {N a b : ℕ} (hN : 1 < N)
    (ha : a < N) (hb : b < N) :
    (IsUnit (b : ZMod N) ∧ -(a : ZMod N) = (b : ZMod N)) ↔
      (Nat.Coprime a N ∧ Nat.Coprime (N - a) N ∧ b = N - a) := by
  constructor
  · rintro ⟨hbu, heq⟩
    have ha0 : a ≠ 0 := by
      intro h0
      subst h0
      simp only [Nat.cast_zero, neg_zero] at heq
      have h0u : IsUnit (0 : ZMod N) := by rwa [← heq] at hbu
      have : Nontrivial (ZMod N) := by
        rw [ZMod.nontrivial_iff]
        omega
      exact not_isUnit_zero h0u
    have hlt : N - a < N := by omega
    have hneg : -(a : ZMod N) = ((N - a : ℕ) : ZMod N) := by
      have hsum : ((N - a : ℕ) : ZMod N) + (a : ZMod N) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel ha.le, ZMod.natCast_self]
      exact (eq_neg_of_add_eq_zero_left hsum).symm
    have hba : b = N - a :=
      (zmod_natCast_eq_iff_of_lt hb hlt).mp (heq.symm.trans hneg)
    have hcop_sub : Nat.Coprime (N - a) N := by
      rw [← hba]
      exact (ZMod.isUnit_iff_coprime b N).mp hbu
    have hcop_a : Nat.Coprime a N := by
      have h1 : Nat.Coprime (N - (N - a)) N :=
        (Nat.coprime_self_sub_left hlt.le).mpr hcop_sub
      rwa [Nat.sub_sub_self ha.le] at h1
    exact ⟨hcop_a, hcop_sub, hba⟩
  · rintro ⟨_, hcop_sub, rfl⟩
    have ha0 : a ≠ 0 := by
      intro h0
      subst h0
      simp only [Nat.sub_zero, Nat.coprime_self] at hcop_sub
      omega
    have hneg : -(a : ZMod N) = ((N - a : ℕ) : ZMod N) := by
      have hsum : ((N - a : ℕ) : ZMod N) + (a : ZMod N) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel ha.le, ZMod.natCast_self]
      exact (eq_neg_of_add_eq_zero_left hsum).symm
    exact ⟨(ZMod.isUnit_iff_coprime (N - a) N).mpr hcop_sub, hneg⟩

private lemma sum_diag_normSq_eq {N : ℕ} [NeZero N] (φ : ℝ → ℝ) :
    ∑ χ : DirichletCharacter ℂ N,
      (Complex.normSq
        (((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ) *
          ∑ a ∈ Finset.range N,
            (ArithmeticFunction.vonMangoldt a : ℂ) * χ (a : ZMod N) *
              (φ ((a : ℝ) / (N : ℝ)) : ℂ)) : ℂ) =
      (Nat.totient N : ℂ) *
        (((1 : ℝ) / (N : ℝ) *
          ∑ a ∈ (Finset.range N).filter (fun a => Nat.Coprime a N),
            (ArithmeticFunction.vonMangoldt a) ^ 2 *
              (φ ((a : ℝ) / (N : ℝ))) ^ 2 : ℝ) : ℂ) := by
  simp_rw [normSq_weighted_sum_eq]
  rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∀ a ∈ Finset.range N,
      ∑ χ : DirichletCharacter ℂ N, ∑ b ∈ Finset.range N,
        ((ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b *
            φ ((a : ℝ) / (N : ℝ)) * φ ((b : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
          (χ (a : ZMod N) * starRingEnd ℂ (χ (b : ZMod N))) =
      (Nat.totient N : ℂ) *
        if Nat.Coprime a N then
          (((ArithmeticFunction.vonMangoldt a) ^ 2 *
              (φ ((a : ℝ) / (N : ℝ))) ^ 2 : ℝ) : ℂ)
        else 0 := by
    intro a ha
    rw [Finset.sum_comm]
    have hinner : ∀ b ∈ Finset.range N,
        ∑ χ : DirichletCharacter ℂ N,
          ((ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b *
              φ ((a : ℝ) / (N : ℝ)) * φ ((b : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            (χ (a : ZMod N) * starRingEnd ℂ (χ (b : ZMod N))) =
        if b = a then
          if Nat.Coprime a N then
            (Nat.totient N : ℂ) *
              (((ArithmeticFunction.vonMangoldt a) ^ 2 *
                  (φ ((a : ℝ) / (N : ℝ))) ^ 2 : ℝ) : ℂ)
          else 0
        else 0 := by
      intro b hb
      rw [← Finset.mul_sum, sum_char_mul_conj]
      have ha' : a < N := Finset.mem_range.mp ha
      have hb' : b < N := Finset.mem_range.mp hb
      have hcond : (IsUnit (b : ZMod N) ∧ (a : ZMod N) = (b : ZMod N)) ↔
          (b = a ∧ Nat.Coprime a N) := by
        rw [zmod_natCast_eq_iff_of_lt ha' hb', ZMod.isUnit_iff_coprime]
        constructor
        · rintro ⟨hc, rfl⟩; exact ⟨rfl, hc⟩
        · rintro ⟨rfl, hc⟩; exact ⟨hc, rfl⟩
      by_cases hba : b = a
      · subst hba
        by_cases hcop : Nat.Coprime b N
        · rw [ite_eq_left (hcond.mpr ⟨rfl, hcop⟩), ite_eq_left rfl, ite_eq_left hcop]
          push_cast
          ring
        · rw [ite_eq_right (fun h => hcop (hcond.mp h).2), ite_eq_left rfl, ite_eq_right hcop, mul_zero]
      · rw [ite_eq_right (fun h => hba (hcond.mp h).1), ite_eq_right hba, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', ite_eq_left ha]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum, ← Finset.sum_filter]
  push_cast
  ring

private lemma sum_anti_normSq_eq {N : ℕ} [NeZero N] (hN : 4 ≤ N) (φ : ℝ → ℝ) :
    ∑ χ : DirichletCharacter ℂ N,
      χ (-1) *
        (Complex.normSq
          (((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ) *
            ∑ a ∈ Finset.range N,
              (ArithmeticFunction.vonMangoldt a : ℂ) * χ (a : ZMod N) *
                (φ ((a : ℝ) / (N : ℝ)) : ℂ)) : ℂ) =
      (Nat.totient N : ℂ) *
        (((1 : ℝ) / (N : ℝ) *
          ∑ a ∈ (Finset.range N).filter (fun a => Nat.Coprime a N ∧ Nat.Coprime (N - a) N),
            ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (N - a) *
              φ ((a : ℝ) / (N : ℝ)) * φ (((N - a : ℕ) : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
  have h1N : 1 < N := by omega
  simp_rw [normSq_weighted_sum_eq]
  have hfactor : ∀ χ : DirichletCharacter ℂ N,
      χ (-1) *
        (((1 : ℂ) / (N : ℂ)) *
          ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
            ((ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b *
                φ ((a : ℝ) / (N : ℝ)) * φ ((b : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
              (χ (a : ZMod N) * starRingEnd ℂ (χ (b : ZMod N)))) =
      ((1 : ℂ) / (N : ℂ)) *
        ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
          ((ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b *
              φ ((a : ℝ) / (N : ℝ)) * φ ((b : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            (χ (-(a : ZMod N)) * starRingEnd ℂ (χ (b : ZMod N))) := by
    intro χ
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hneg : χ (-1) * χ (a : ZMod N) = χ (-(a : ZMod N)) := by
      rw [← map_mul]
      simp
    calc
      χ (-1) *
          (((ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b *
              φ ((a : ℝ) / (N : ℝ)) * φ ((b : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            (χ (a : ZMod N) * starRingEnd ℂ (χ (b : ZMod N))))
          = ((ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b *
              φ ((a : ℝ) / (N : ℝ)) * φ ((b : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            ((χ (-1) * χ (a : ZMod N)) * starRingEnd ℂ (χ (b : ZMod N))) := by ring
      _ = _ := by rw [hneg]
  simp_rw [hfactor]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hswap : ∀ a ∈ Finset.range N,
      ∑ χ : DirichletCharacter ℂ N, ∑ b ∈ Finset.range N,
        ((ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b *
            φ ((a : ℝ) / (N : ℝ)) * φ ((b : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
          (χ (-(a : ZMod N)) * starRingEnd ℂ (χ (b : ZMod N))) =
      (Nat.totient N : ℂ) *
        if Nat.Coprime a N ∧ Nat.Coprime (N - a) N then
          ((ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (N - a) *
              φ ((a : ℝ) / (N : ℝ)) * φ (((N - a : ℕ) : ℝ) / (N : ℝ)) : ℝ) : ℂ)
        else 0 := by
    intro a ha
    rw [Finset.sum_comm]
    have ha' : a < N := Finset.mem_range.mp ha
    have hinner : ∀ b ∈ Finset.range N,
        ∑ χ : DirichletCharacter ℂ N,
          ((ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b *
              φ ((a : ℝ) / (N : ℝ)) * φ ((b : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            (χ (-(a : ZMod N)) * starRingEnd ℂ (χ (b : ZMod N))) =
        if b = N - a then
          if Nat.Coprime a N ∧ Nat.Coprime (N - a) N then
            (Nat.totient N : ℂ) *
              ((ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (N - a) *
                  φ ((a : ℝ) / (N : ℝ)) * φ (((N - a : ℕ) : ℝ) / (N : ℝ)) : ℝ) : ℂ)
          else 0
        else 0 := by
      intro b hb
      rw [← Finset.mul_sum, sum_char_mul_conj]
      have hb' : b < N := Finset.mem_range.mp hb
      have hcond := zmod_natCast_neg_eq_iff h1N ha' hb'
      by_cases hba : b = N - a
      · subst hba
        by_cases hcop : Nat.Coprime a N ∧ Nat.Coprime (N - a) N
        · rw [ite_eq_left (hcond.mpr ⟨hcop.1, hcop.2, rfl⟩), ite_eq_left rfl, ite_eq_left hcop]
          ring
        · rw [ite_eq_right (fun h => hcop ⟨(hcond.mp h).1, (hcond.mp h).2.1⟩),
            ite_eq_left rfl, ite_eq_right hcop, mul_zero]
      · rw [ite_eq_right (fun h => hba (hcond.mp h).2.2), ite_eq_right hba, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    by_cases hcop : Nat.Coprime a N ∧ Nat.Coprime (N - a) N
    · have ha0 : a ≠ 0 := by
        intro h0
        subst h0
        have := Nat.coprime_zero_left N |>.mp hcop.1
        omega
      have hmem : N - a ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      rw [ite_eq_left hmem, ite_eq_left hcop, ite_eq_left hcop]
    · split_ifs <;> simp
  rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum, ← Finset.sum_filter]
  push_cast
  ring

private lemma primePow_minFac_eq {a p k : ℕ} (hp : p.Prime) (hk : 0 < k) (ha : a = p ^ k) :
    a.minFac = p := by
  have hmin_p : a.minFac.Prime := by
    apply Nat.minFac_prime
    rw [ha]
    have hp2 : 2 ≤ p := hp.two_le
    have hpow : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
    rw [pow_one] at hpow
    omega
  have hdvd : a.minFac ∣ p ^ k := by
    rw [← ha]
    exact Nat.minFac_dvd a
  exact (Nat.prime_dvd_prime_iff_eq hmin_p hp).mp (hmin_p.dvd_of_dvd_pow hdvd)

private lemma primePow_inj_on_mid_window {N a₁ a₂ : ℕ}
    (hp₁ : IsPrimePow a₁) (hp₂ : IsPrimePow a₂)
    (h1l : N < 3 * a₁) (h1r : 3 * a₁ < 2 * N)
    (h2l : N < 3 * a₂) (h2r : 3 * a₂ < 2 * N)
    (hmin : a₁.minFac = a₂.minFac) :
    a₁ = a₂ := by
  rw [isPrimePow_nat_iff] at hp₁ hp₂
  obtain ⟨p₁, k₁, hp₁', hk₁, rfl⟩ := hp₁
  obtain ⟨p₂, k₂, hp₂', hk₂, rfl⟩ := hp₂
  have hm₁ : (p₁ ^ k₁).minFac = p₁ := primePow_minFac_eq hp₁' hk₁ rfl
  have hm₂ : (p₂ ^ k₂).minFac = p₂ := primePow_minFac_eq hp₂' hk₂ rfl
  rw [hm₁, hm₂] at hmin
  subst hmin
  have hp2 : 2 ≤ p₁ := hp₁'.two_le
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · have hstep : 2 * p₁ ^ k₁ ≤ p₁ ^ k₂ := calc
      2 * p₁ ^ k₁ ≤ p₁ * p₁ ^ k₁ := Nat.mul_le_mul_right _ hp2
      _ = p₁ ^ (k₁ + 1) := by rw [pow_succ']
      _ ≤ p₁ ^ k₂ := Nat.pow_le_pow_right (by omega) hlt
    omega
  · rw [heq]
  · have hstep : 2 * p₁ ^ k₂ ≤ p₁ ^ k₁ := calc
      2 * p₁ ^ k₂ ≤ p₁ * p₁ ^ k₂ := Nat.mul_le_mul_right _ hp2
      _ = p₁ ^ (k₂ + 1) := by rw [pow_succ']
      _ ≤ p₁ ^ k₁ := Nat.pow_le_pow_right (by omega) hgt
    omega

private lemma sum_vonMangoldt_mid_bad_le {N : ℕ} (hN : 0 < N) :
    ∑ a ∈ (Finset.range N).filter
        (fun a => IsPrimePow a ∧ ¬ Nat.Coprime a N ∧ N < 3 * a ∧ 3 * a < 2 * N),
      ArithmeticFunction.vonMangoldt a ≤ Real.log (N : ℝ) := by
  let S := (Finset.range N).filter
    (fun a => IsPrimePow a ∧ ¬ Nat.Coprime a N ∧ N < 3 * a ∧ 3 * a < 2 * N)
  have hterm : ∀ a ∈ S, ArithmeticFunction.vonMangoldt a = Real.log (a.minFac : ℝ) := by
    intro a ha
    have hpp : IsPrimePow a := (Finset.mem_filter.mp ha).2.1
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    rw [primePow_minFac_eq hp hk rfl]
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hinj : Set.InjOn Nat.minFac (S : Set ℕ) := by
    intro a₁ ha₁ a₂ ha₂ hmin
    have h₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)).2
    have h₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha₂)).2
    exact primePow_inj_on_mid_window h₁.1 h₂.1 h₁.2.2.1 h₁.2.2.2 h₂.2.2.1 h₂.2.2.2 hmin
  have hsub : S.image Nat.minFac ⊆ N.primeFactors := by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
    have hf := (Finset.mem_filter.mp ha).2
    have hpp := hf.1
    have hnc := hf.2.1
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    rw [primePow_minFac_eq hp hk rfl]
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hN.ne'⟩
    by_contra hndvd
    exact hnc ((hp.coprime_iff_not_dvd.mpr hndvd).pow_left k)
  have hnonneg : ∀ p ∈ N.primeFactors, 0 ≤ Real.log (p : ℝ) := by
    intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
  have hprod_pos : (0 : ℝ) < ∏ p ∈ N.primeFactors, (p : ℝ) := by
    refine Finset.prod_pos fun p hp => ?_
    exact Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  have hprod_le : (∏ p ∈ N.primeFactors, (p : ℝ)) ≤ (N : ℝ) := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))
  calc
    ∑ a ∈ S, ArithmeticFunction.vonMangoldt a
        = ∑ a ∈ S, Real.log (a.minFac : ℝ) := Finset.sum_congr rfl hterm
    _ = ∑ p ∈ S.image Nat.minFac, Real.log (p : ℝ) := by
          rw [Finset.sum_image hinj]
    _ ≤ ∑ p ∈ N.primeFactors, Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hnonneg p hp
    _ = Real.log (∏ p ∈ N.primeFactors, (p : ℝ)) := by
          rw [Real.log_prod fun p hp => Nat.cast_ne_zero.mpr
            (Nat.prime_of_mem_primeFactors hp).ne_zero]
    _ ≤ Real.log (N : ℝ) := Real.log_le_log hprod_pos hprod_le

private lemma primitive_replace_error_bound {N q : ℕ} [NeZero N] [NeZero q]
    (hq : q ∣ N) (χ₀ : DirichletCharacter ℂ q) (φ : ℝ → ℝ)
    (hφ_bdd : ∀ u : ℝ, |φ u| ≤ 1)
    (hφ_supp : ∀ u : ℝ, (u ≤ (1 : ℝ) / 3 ∨ (2 : ℝ) / 3 ≤ u) → φ u = 0) :
    ‖((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ) *
        ∑ a ∈ Finset.range N,
          (ArithmeticFunction.vonMangoldt a : ℂ) *
            DirichletCharacter.changeLevel hq χ₀ (a : ZMod N) *
            (φ ((a : ℝ) / (N : ℝ)) : ℂ) -
      ((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ) *
        ∑ a ∈ Finset.range N,
          (ArithmeticFunction.vonMangoldt a : ℂ) * χ₀ (a : ZMod q) *
            (φ ((a : ℝ) / (N : ℝ)) : ℂ)‖ ≤
      Real.log (N : ℝ) / Real.sqrt (N : ℝ) := by
  have hNpos : 0 < N := NeZero.pos N
  have hNrpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hsqrt_nonneg : 0 ≤ (1 : ℝ) / Real.sqrt (N : ℝ) := by positivity
  have hdiff :
      ((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ) *
          ∑ a ∈ Finset.range N,
            (ArithmeticFunction.vonMangoldt a : ℂ) *
              DirichletCharacter.changeLevel hq χ₀ (a : ZMod N) *
              (φ ((a : ℝ) / (N : ℝ)) : ℂ) -
        ((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ) *
          ∑ a ∈ Finset.range N,
            (ArithmeticFunction.vonMangoldt a : ℂ) * χ₀ (a : ZMod q) *
              (φ ((a : ℝ) / (N : ℝ)) : ℂ) =
      ((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ) *
        ∑ a ∈ Finset.range N,
          (ArithmeticFunction.vonMangoldt a : ℂ) *
            (DirichletCharacter.changeLevel hq χ₀ (a : ZMod N) - χ₀ (a : ZMod q)) *
            (φ ((a : ℝ) / (N : ℝ)) : ℂ) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hcoeff_norm : ‖((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ)‖ = (1 : ℝ) / Real.sqrt (N : ℝ) := by
    simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [hdiff, norm_mul, hcoeff_norm]
  have hterm_le : ∀ a ∈ Finset.range N,
      ‖(ArithmeticFunction.vonMangoldt a : ℂ) *
          (DirichletCharacter.changeLevel hq χ₀ (a : ZMod N) - χ₀ (a : ZMod q)) *
          (φ ((a : ℝ) / (N : ℝ)) : ℂ)‖ ≤
        if IsPrimePow a ∧ ¬ Nat.Coprime a N ∧ N < 3 * a ∧ 3 * a < 2 * N then
          ArithmeticFunction.vonMangoldt a
        else 0 := by
    intro a _
    by_cases hcop : Nat.Coprime a N
    · have hicop : IsCoprime (a : ℤ) (N : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
      have heq : DirichletCharacter.changeLevel hq χ₀ (a : ZMod N) = χ₀ (a : ZMod q) := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ hq hicop
      rw [heq, sub_self, mul_zero, zero_mul, norm_zero]
      split_ifs
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
    · by_cases hpp : IsPrimePow a
      · by_cases hmid : N < 3 * a ∧ 3 * a < 2 * N
        · rw [ite_eq_left ⟨hpp, hcop, hmid.1, hmid.2⟩]
          have hu : ¬ IsUnit (a : ZMod N) := by
            rwa [ZMod.isUnit_iff_coprime]
          have hcl0 : DirichletCharacter.changeLevel hq χ₀ (a : ZMod N) = 0 :=
            MulChar.map_nonunit _ hu
          rw [hcl0, zero_sub, norm_mul, norm_mul, norm_neg,
            Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            Complex.norm_real, Real.norm_eq_abs]
          have hχ : ‖χ₀ (a : ZMod q)‖ ≤ 1 := χ₀.norm_le_one _
          have hφ : |φ ((a : ℝ) / (N : ℝ))| ≤ 1 := hφ_bdd _
          have hlam : 0 ≤ ArithmeticFunction.vonMangoldt a :=
            ArithmeticFunction.vonMangoldt_nonneg
          calc
            ArithmeticFunction.vonMangoldt a * ‖χ₀ (a : ZMod q)‖ *
                |φ ((a : ℝ) / (N : ℝ))|
                ≤ ArithmeticFunction.vonMangoldt a * 1 * 1 := by
                  gcongr
            _ = ArithmeticFunction.vonMangoldt a := by ring
        · have hout : (a : ℝ) / (N : ℝ) ≤ (1 : ℝ) / 3 ∨
              (2 : ℝ) / 3 ≤ (a : ℝ) / (N : ℝ) := by
            by_cases hl : 3 * a ≤ N
            · left
              rw [div_le_div_iff₀ hNrpos (by norm_num : (0 : ℝ) < 3)]
              exact_mod_cast (by linarith : a * 3 ≤ 1 * N)
            · right
              have hr : 2 * N ≤ 3 * a := by omega
              rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hNrpos]
              exact_mod_cast (by linarith : 2 * N ≤ a * 3)
          rw [hφ_supp _ hout, Complex.ofReal_zero, mul_zero, norm_zero]
          split_ifs
          · exact ArithmeticFunction.vonMangoldt_nonneg
          · exact le_rfl
      · have hlam0 : ArithmeticFunction.vonMangoldt a = 0 :=
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
        rw [hlam0, Complex.ofReal_zero, zero_mul, zero_mul, norm_zero]
        split_ifs
        · exact le_rfl
        · exact le_rfl
  calc
    (1 : ℝ) / Real.sqrt (N : ℝ) *
        ‖∑ a ∈ Finset.range N,
          (ArithmeticFunction.vonMangoldt a : ℂ) *
            (DirichletCharacter.changeLevel hq χ₀ (a : ZMod N) - χ₀ (a : ZMod q)) *
            (φ ((a : ℝ) / (N : ℝ)) : ℂ)‖
        ≤ (1 : ℝ) / Real.sqrt (N : ℝ) *
            ∑ a ∈ Finset.range N,
              ‖(ArithmeticFunction.vonMangoldt a : ℂ) *
                (DirichletCharacter.changeLevel hq χ₀ (a : ZMod N) - χ₀ (a : ZMod q)) *
                (φ ((a : ℝ) / (N : ℝ)) : ℂ)‖ := by
          gcongr
          exact norm_sum_le _ _
    _ ≤ (1 : ℝ) / Real.sqrt (N : ℝ) *
          ∑ a ∈ Finset.range N,
            if IsPrimePow a ∧ ¬ Nat.Coprime a N ∧ N < 3 * a ∧ 3 * a < 2 * N then
              ArithmeticFunction.vonMangoldt a
            else 0 := by
          gcongr with a ha
          exact hterm_le a ha
    _ = (1 : ℝ) / Real.sqrt (N : ℝ) *
          ∑ a ∈ (Finset.range N).filter
              (fun a => IsPrimePow a ∧ ¬ Nat.Coprime a N ∧ N < 3 * a ∧ 3 * a < 2 * N),
            ArithmeticFunction.vonMangoldt a := by
          rw [Finset.sum_filter]
    _ ≤ (1 : ℝ) / Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
          gcongr
          exact sum_vonMangoldt_mid_bad_le hNpos
    _ = Real.log (N : ℝ) / Real.sqrt (N : ℝ) := by ring

theorem Conjectures.Goldbach.ParityParsevalGoldbachProjectionIdentities : (by
  classical
  exact ∀ (N : ℕ) [NeZero N] (φ : ℝ → ℝ),
    Even N → 4 ≤ N →
    (∀ u : ℝ, |φ u| ≤ 1) →
    (∀ u : ℝ, φ (1 - u) = φ u) →
    (∀ u : ℝ, (u ≤ (1 : ℝ) / 3 ∨ (2 : ℝ) / 3 ≤ u) → φ u = 0) →
    let P (χ : DirichletCharacter ℂ N) : ℂ :=
      ((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ) *
        ∑ a ∈ Finset.range N,
          (ArithmeticFunction.vonMangoldt a : ℂ) * χ (a : ZMod N) * (φ ((a : ℝ) / (N : ℝ)) : ℂ);
    let D : ℝ := (1 : ℝ) / (N : ℝ) *
      ∑ a ∈ (Finset.range N).filter (fun a => Nat.Coprime a N),
        (ArithmeticFunction.vonMangoldt a) ^ 2 * (φ ((a : ℝ) / (N : ℝ))) ^ 2;
    let G : ℝ := (1 : ℝ) / (N : ℝ) *
      ∑ a ∈ (Finset.range N).filter (fun a => Nat.Coprime a N ∧ Nat.Coprime (N - a) N),
        ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (N - a) *
          φ ((a : ℝ) / (N : ℝ)) * φ (((N - a : ℕ) : ℝ) / (N : ℝ));
    let P_even : ℝ := (2 : ℝ) / (Nat.totient N : ℝ) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = 1), Complex.normSq (P χ);
    let P_odd : ℝ := (2 : ℝ) / (Nat.totient N : ℝ) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1), Complex.normSq (P χ);
    (P_odd = D - G ∧ P_even = D + G ∧ G = (P_even - P_odd) / 2) ∧
    (∀ (q : ℕ) [NeZero q] (hq : q ∣ N) (χ₀ : DirichletCharacter ℂ q),
      let P_prim : ℂ := ((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ) *
        ∑ a ∈ Finset.range N,
          (ArithmeticFunction.vonMangoldt a : ℂ) * χ₀ (a : ZMod q) * (φ ((a : ℝ) / (N : ℝ)) : ℂ);
      ‖P (DirichletCharacter.changeLevel hq χ₀) - P_prim‖ ≤ Real.log (N : ℝ) / Real.sqrt (N : ℝ))) := by
  classical
  intro N _ φ _ hN hφ_bdd _ hφ_supp
  dsimp only
  let P (χ : DirichletCharacter ℂ N) : ℂ :=
    ((1 : ℝ) / Real.sqrt (N : ℝ) : ℂ) *
      ∑ a ∈ Finset.range N,
        (ArithmeticFunction.vonMangoldt a : ℂ) * χ (a : ZMod N) * (φ ((a : ℝ) / (N : ℝ)) : ℂ)
  let D : ℝ := (1 : ℝ) / (N : ℝ) *
    ∑ a ∈ (Finset.range N).filter (fun a => Nat.Coprime a N),
      (ArithmeticFunction.vonMangoldt a) ^ 2 * (φ ((a : ℝ) / (N : ℝ))) ^ 2
  let G : ℝ := (1 : ℝ) / (N : ℝ) *
    ∑ a ∈ (Finset.range N).filter (fun a => Nat.Coprime a N ∧ Nat.Coprime (N - a) N),
      ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (N - a) *
        φ ((a : ℝ) / (N : ℝ)) * φ (((N - a : ℕ) : ℝ) / (N : ℝ))
  let P_even : ℝ := (2 : ℝ) / (Nat.totient N : ℝ) *
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = 1), Complex.normSq (P χ)
  let P_odd : ℝ := (2 : ℝ) / (Nat.totient N : ℝ) *
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1), Complex.normSq (P χ)
  have hphi_pos : (0 : ℝ) < (Nat.totient N : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hdiag : ∑ χ : DirichletCharacter ℂ N, (Complex.normSq (P χ) : ℂ) =
      (Nat.totient N : ℂ) * (D : ℂ) := by
    simpa [P, D] using sum_diag_normSq_eq (N := N) φ
  have hanti : ∑ χ : DirichletCharacter ℂ N, χ (-1) * (Complex.normSq (P χ) : ℂ) =
      (Nat.totient N : ℂ) * (G : ℂ) := by
    simpa [P, G] using sum_anti_normSq_eq (N := N) hN φ
  have heven_c : (2 : ℂ) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = 1),
        (Complex.normSq (P χ) : ℂ) =
      (Nat.totient N : ℂ) * ((D : ℂ) + (G : ℂ)) := by
    rw [two_mul_sum_parity_even]
    have hsplit : ∀ χ : DirichletCharacter ℂ N,
        (1 + χ (-1)) * (Complex.normSq (P χ) : ℂ) =
          (Complex.normSq (P χ) : ℂ) + χ (-1) * (Complex.normSq (P χ) : ℂ) := by
      intro χ; ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, hdiag, hanti]
    ring
  have hodd_c : (2 : ℂ) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
        (Complex.normSq (P χ) : ℂ) =
      (Nat.totient N : ℂ) * ((D : ℂ) - (G : ℂ)) := by
    rw [two_mul_sum_parity_odd]
    have hsplit : ∀ χ : DirichletCharacter ℂ N,
        (1 - χ (-1)) * (Complex.normSq (P χ) : ℂ) =
          (Complex.normSq (P χ) : ℂ) - χ (-1) * (Complex.normSq (P χ) : ℂ) := by
      intro χ; ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, hdiag, hanti]
    ring
  have heven_r : (2 : ℝ) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = 1),
        Complex.normSq (P χ) =
      (Nat.totient N : ℝ) * (D + G) := by
    exact_mod_cast heven_c
  have hodd_r : (2 : ℝ) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
        Complex.normSq (P χ) =
      (Nat.totient N : ℝ) * (D - G) := by
    exact_mod_cast hodd_c
  have hP_even : P_even = D + G := by
    change (2 : ℝ) / (Nat.totient N : ℝ) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = 1),
        Complex.normSq (P χ) = D + G
    field_simp [hphi_pos.ne']
    exact heven_r
  have hP_odd : P_odd = D - G := by
    change (2 : ℝ) / (Nat.totient N : ℝ) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
        Complex.normSq (P χ) = D - G
    field_simp [hphi_pos.ne']
    exact hodd_r
  have hG : G = (P_even - P_odd) / 2 := by
    linarith [hP_even, hP_odd]
  refine ⟨⟨hP_odd, hP_even, hG⟩, ?_⟩
  intro q _ hq χ₀
  exact primitive_replace_error_bound hq χ₀ φ hφ_bdd hφ_supp
