import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.Common.Affine
import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.LongDivisor.GridOne
import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.Budget


def FourTargets.TwoClaim : Prop := (by
  classical
  exact
    ∀ (F : Type) [Field F] [Fintype F],
      let q : ℝ := Fintype.card F
      Odd (Fintype.card F) →
      let low := fun (L : ℕ) (c : Fin L → F) =>
        ∑ i : Fin L, Polynomial.monomial i.val (c i)
      let μ := fun f : Polynomial F => (UniqueFactorizationMonoid.moebius f : ℝ)
      ∀ (L : ℕ) (a₁ b₁ a₂ b₂ D : Polynomial F), 1 ≤ L →
        a₁ ≠ 0 → a₂ ≠ 0 → D ≠ 0 →
        b₁.Monic → b₂.Monic →
        a₁.natDegree + L ≤ b₁.natDegree →
        a₂.natDegree + L ≤ b₂.natDegree →
        IsCoprime a₁ a₂ → IsCoprime (a₁ * a₂) D → a₁ * b₂ - a₂ * b₁ = D →
        |∑ c : Fin L → F,
          let f₁ := a₁ * low L c + b₁
          let f₂ := a₂ * low L c + b₂
          if IsCoprime f₁ D ∧ IsCoprime f₂ D then μ f₁ * μ f₂ else 0| ≤
          (10 : ℝ) ^ (L + 2 * (b₁.natDegree + b₂.natDegree) + D.natDegree + 1) *
            q ^ (3 * (L : ℝ) / 4 + 3))

/- Recover the extension estimate used by the signed long-divisor proof
   from exactly the explicit affine two-point statement. -/
open Polynomial
open scoped Classical
noncomputable section
namespace FourTargets
variable {F : Type} [Field F] [Fintype F]

set_option maxRecDepth 4096 in
theorem two_to_extensions (h₂ : FourTargets.TwoClaim)
    (ho : Odd (Fintype.card F)) {L : ℕ}
    {a₁ b₁ a₂ b₂ D : F[X]} (h : TwoPoint.AffineData L a₁ b₁ a₂ b₂ D) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (E : Type) [Field E] [Fintype E] (ι : F →+* E),
        |TwoPoint.targetSum L (a₁.map ι) (b₁.map ι) (a₂.map ι) (b₂.map ι) (D.map ι)| ≤
          C * (Fintype.card E : ℝ) ^ (3 * (L : ℝ) / 4 + 3) := by
  refine ⟨(10 : ℝ) ^ (L + 2 * (b₁.natDegree + b₂.natDegree) + D.natDegree + 1), by positivity, ?_⟩
  intro E _ _ ι
  have he_char : ringChar E ≠ 2 := by
    let : CharP E (ringChar F) := charP_of_injective_ringHom ι.injective _
    rw [ringChar.eq E (ringChar F)]
    exact FqtPellet.char_odd ho
  have he_odd : Odd (Fintype.card E) :=
    Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two he_char)
  have t := h.extend ι
  have hh := h₂ E he_odd L (a₁.map ι) (b₁.map ι) (a₂.map ι) (b₂.map ι) (D.map ι)
    t.hL t.ha₁ t.ha₂ t.hD t.hb₁ t.hb₂ t.hdeg₁ t.hdeg₂ t.hcop₁₂ t.hcopD t.hdet
  change |TwoPoint.targetSum L (a₁.map ι) (b₁.map ι) (a₂.map ι) (b₂.map ι) (D.map ι)| ≤
    (10 : ℝ) ^ (L + 2 * ((b₁.map ι).natDegree + (b₂.map ι).natDegree) + (D.map ι).natDegree + 1) *
    (Fintype.card E : ℝ) ^ (3 * (L : ℝ) / 4 + 3) at hh
  simpa only [natDegree_map] using hh

end FourTargets
end

/- Adapted from LongDivisor.AffineFibres. -/
noncomputable section
open scoped Classical BigOperators
open Polynomial Finset GFG GFGStep

namespace LongDivisor

section GridTwoFibres

variable {F : Type} [Field F]

/-- `TwoPoint.AffineData` constructed from a Grid 2 fibre `(B, Q, c, z)` with `B*c + Q*z = N`. -/
theorem grid2_affineData {n j k : ℕ} {N B Q c z : F[X]}
    (hj : j ≤ n + 1) (hk : k ≤ n) (hL : n + 1 < j + k)
    (hN : IsMonicOfDegree N (n + 1)) (hB : IsMonicOfDegree B (n + 1 - j))
    (hQ : IsMonicOfDegree Q (n - k)) (hc : IsMonicOfDegree c j)
    (hz : IsMonicOfDegree z k) (hg : GFG.Good N B Q) (he : B * c + Q * z = N) :
    TwoPoint.AffineData (j + k - (n + 1)) Q c (-B) z N where
  hL := by omega
  ha₁ := hQ.monic.ne_zero
  ha₂ := neg_ne_zero.mpr hB.monic.ne_zero
  hD := hN.monic.ne_zero
  hb₁ := hc.monic
  hb₂ := hz.monic
  hdeg₁ := by rw [hQ.natDegree_eq, hc.natDegree_eq]; omega
  hdeg₂ := by rw [natDegree_neg, hB.natDegree_eq, hz.natDegree_eq]; omega
  hcop₁₂ := hg.1.symm.neg_right
  hcopD := hg.2.2.mul_left hg.2.1.neg_left
  hdet := by linear_combination he

theorem grid2_formDeg_c {n j k : ℕ} {Q c : F[X]}
    (_hj : j ≤ n + 1) (hk : k ≤ n) (hL : n + 1 < j + k)
    (hQ : IsMonicOfDegree Q (n - k)) (hc : IsMonicOfDegree c j) :
    GFGStep.FormDegree (j + k - (n + 1)) j c Q :=
  ⟨by omega, hc, Or.inr (by rw [hQ.natDegree_eq]; omega)⟩

theorem grid2_formDeg_z {n j k : ℕ} {B z : F[X]}
    (hj : j ≤ n + 1) (_hk : k ≤ n) (hL : n + 1 < j + k)
    (hB : IsMonicOfDegree B (n + 1 - j)) (hz : IsMonicOfDegree z k) :
    GFGStep.FormDegree (j + k - (n + 1)) k z (-B) :=
  ⟨by omega, hz, Or.inr (by rw [natDegree_neg, hB.natDegree_eq]; omega)⟩

variable [Fintype F]

theorem grid2_cell_bad {n j k : ℕ} {N B Q : F[X]} (hg : ¬ GFG.Good N B Q) :
    GFG.cell n N j (n - k) true B Q = 0 :=
  GFG.bad_fiber _ _ hg (fun x y => GFG.mu x * GFG.sideMu true Q y)

theorem grid2_cell_eq_affineSum {n j k : ℕ} {N B Q c z : F[X]}
    (hj : j ≤ n + 1) (hk : k ≤ n) (hL : n + 1 < j + k)
    (hB : IsMonicOfDegree B (n + 1 - j)) (hQ : IsMonicOfDegree Q (n - k))
    (hc : IsMonicOfDegree c j) (hz : IsMonicOfDegree z k)
    (hg : GFG.Good N B Q) (he : B * c + Q * z = N) :
    GFG.cell n N j (n - k) true B Q =
      GFG.affineSum (j + k - (n + 1)) N Q B c z true := by
  have hj_eq : n - k + (j + k - (n + 1) + 1) = j := by omega
  have hk_eq : n + 1 - j + (j + k - (n + 1)) = k := by omega
  have hc' : IsMonicOfDegree c (n - k + (j + k - (n + 1) + 1)) := by rw [hj_eq]; exact hc
  have hz' : IsMonicOfDegree z (n + 1 - j + (j + k - (n + 1))) := by rw [hk_eq]; exact hz
  have hf := GFG.fiber_sum hc' hz' he hB hQ hg (fun x y => GFG.mu x * GFG.sideMu true Q y)
  rw [hj_eq, hk_eq] at hf
  unfold GFG.cell GFG.affineSum
  rw [Nat.sub_sub_self hk]
  exact hf

theorem grid2_cell_eq_jointProduct (ho : ringChar F ≠ 2) {n j k : ℕ} {N B Q c z : F[X]}
    (hj : j ≤ n + 1) (hk : k ≤ n) (hL : n + 1 < j + k)
    (hB : IsMonicOfDegree B (n + 1 - j)) (hQ : IsMonicOfDegree Q (n - k))
    (hc : IsMonicOfDegree c j) (hz : IsMonicOfDegree z k)
    (hg : GFG.Good N B Q) (he : B * c + Q * z = N) :
    GFG.cell n N j (n - k) true B Q =
      GFGStep.jointProduct (j + k - (n + 1)) c Q z B := by
  rw [grid2_cell_eq_affineSum hj hk hL hB hQ hc hz hg he]
  exact GFGStep.jointProduct_eq ho hg he
    (grid2_formDeg_c hj hk hL hQ hc) (grid2_formDeg_z hj hk hL hB hz)

omit [Fintype F] in
/-- Exact identification of the Grid 2 fibre cell with `TwoPoint.targetSum`
and elimination of the coprimality screen into `jointProduct` over every extension `ι : F →+* E`. -/
theorem grid2_jointProduct_eq_targetSum {E : Type} [Field E] [Fintype E]
    (ho : ringChar F ≠ 2) (ι : F →+* E) {n j k : ℕ} {N B Q c z : F[X]}
    (hj : j ≤ n + 1) (hk : k ≤ n) (hL : n + 1 < j + k)
    (hN : IsMonicOfDegree N (n + 1)) (hB : IsMonicOfDegree B (n + 1 - j))
    (hQ : IsMonicOfDegree Q (n - k)) (hc : IsMonicOfDegree c j)
    (hz : IsMonicOfDegree z k) (hg : GFG.Good N B Q) (he : B * c + Q * z = N) :
    GFGStep.jointProduct (j + k - (n + 1)) (c.map ι) (Q.map ι) (z.map ι) (B.map ι) =
      TwoPoint.targetSum (j + k - (n + 1)) (Q.map ι) (c.map ι) ((-B).map ι) (z.map ι) (N.map ι) := by
  have had := (grid2_affineData hj hk hL hN hB hQ hc hz hg he).extend ι
  have hts := had.targetSum_eq_affineSum
  have hN_monic : (N.map ι).Monic := hN.monic.map ι
  have hnorm : TwoPoint.AffineData.normD (N.map ι) = N.map ι := by
    unfold TwoPoint.AffineData.normD
    rw [hN_monic.leadingCoeff, inv_one, map_one, one_mul]
  rw [hnorm, Polynomial.map_neg, neg_neg] at hts
  rw [Polynomial.map_neg, hts]
  exact (GFGStep.draw_signed ho hg he
    (grid2_formDeg_c hj hk hL hQ hc) (grid2_formDeg_z hj hk hL hB hz)).symm

/-- Unconditional existential extension bound for every Grid 2 fibre with `4 ≤ L`,
valid over EVERY odd finite field `F` (including characteristics `p = 3, 5, 7`). -/
theorem grid2_jointProduct_extension_bound (htwo : FourTargets.TwoClaim) (ho : Odd (Fintype.card F))
    {n j k : ℕ} {N B Q c z : F[X]}
    (hj : j ≤ n + 1) (hk : k ≤ n) (hL4 : 4 ≤ j + k - (n + 1))
    (hN : IsMonicOfDegree N (n + 1)) (hB : IsMonicOfDegree B (n + 1 - j))
    (hQ : IsMonicOfDegree Q (n - k)) (hc : IsMonicOfDegree c j)
    (hz : IsMonicOfDegree z k) (hg : GFG.Good N B Q) (he : B * c + Q * z = N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [Field E] [Fintype E] (ι : F →+* E),
      |GFGStep.jointProduct (j + k - (n + 1)) (c.map ι) (Q.map ι) (z.map ι) (B.map ι)| ≤
        C * (Fintype.card E : ℝ) ^ (3 * ((j + k - (n + 1) : ℕ) : ℝ) / 4 + 3) := by
  have hL : n + 1 < j + k := by omega
  have had := grid2_affineData hj hk hL hN hB hQ hc hz hg he
  obtain ⟨C, hC, hbd⟩ := FourTargets.two_to_extensions htwo ho had
  have ho_char : ringChar F ≠ 2 := FqtPellet.char_odd ho
  refine ⟨C, hC, fun E _ _ ι => ?_⟩
  rw [grid2_jointProduct_eq_targetSum ho_char ι hj hk hL hN hB hQ hc hz hg he]
  exact hbd E ι

omit [Fintype F] in
/-- Center existence for any good Grid 2 pair `(B, Q)`. -/
theorem grid2_center_exists {n j k : ℕ} {N B Q : F[X]}
    (hj : j ≤ n + 1) (hk : k ≤ n) (hL : n + 1 < j + k)
    (hN : IsMonicOfDegree N (n + 1)) (hB : IsMonicOfDegree B (n + 1 - j))
    (hQ : IsMonicOfDegree Q (n - k)) (hg : GFG.Good N B Q) :
    ∃ c z : F[X], IsMonicOfDegree c j ∧ IsMonicOfDegree z k ∧ B * c + Q * z = N := by
  have hN' : IsMonicOfDegree N (n - k + (n + 1 - j + (j + k - (n + 1)) + 1)) := by
    rw [show n - k + (n + 1 - j + (j + k - (n + 1)) + 1) = n + 1 by omega]
    exact hN
  obtain ⟨c, z, hc, hz, he⟩ := GFG.center_exists hN' hB hQ hg.1
  rw [show n - k + (j + k - (n + 1) + 1) = j by omega] at hc
  rw [show n + 1 - j + (j + k - (n + 1)) = k by omega] at hz
  exact ⟨c, z, hc, hz, he⟩

end GridTwoFibres
end LongDivisor
end

/- Adapted from LongDivisor.GridTwo. -/
noncomputable section
open scoped Classical BigOperators
open Polynomial Finset GFG GFGStep TgfqtShortProof UniqueFactorizationMonoid

namespace LongDivisor

/-! ## Section 1: Elementary `2^ω(N) ≤ C_ω(F) * screenBase ^ d` Bound -/

section SquarefreeDivisorsBound

variable {F : Type} [Field F]

theorem primesOf_one : GFGStep.primesOf (1 : F[X]) = ∅ := by
  ext P
  simp only [GFGStep.in_primes monic_one, notMem_empty, iff_false]
  exact fun h => h.1.2.not_isUnit (isUnit_of_dvd_one h.2)

theorem primesOf_mul_prime {P w : F[X]} (hp : GFGSeries.Good P) (hw : w.Monic) :
    GFGStep.primesOf (P * w) = insert P (GFGStep.primesOf w) := by
  ext Q
  rw [GFGStep.in_primes (hp.1.mul hw), Finset.mem_insert, GFGStep.in_primes hw]
  constructor
  · rintro ⟨hQ, hd⟩
    exact (hQ.2.prime.dvd_mul.mp hd).imp (hQ.eq hp) (fun h => ⟨hQ, h⟩)
  · rintro (rfl | ⟨hQ, hd⟩)
    · exact ⟨hp, dvd_mul_right _ _⟩
    · exact ⟨hQ, dvd_mul_of_dvd_right hd _⟩

theorem eq_prod_primesOf_of_squarefree {D : F[X]} (hD : D.Monic) (hs : Squarefree D) :
    D = ∏ P ∈ GFGStep.primesOf D, P := by
  induction D using WellFounded.induction (measure (fun f : F[X] => f.natDegree)).wf with
  | h D ih =>
    by_cases hu : IsUnit D
    · rw [hD.eq_one_of_isUnit hu, primesOf_one, Finset.prod_empty]
    obtain ⟨P, hP, hpi, w, rfl⟩ := exists_monic_irreducible_factor D hu
    have hp : GFGSeries.Good P := ⟨hP, hpi⟩
    have hw : w.Monic := hP.of_mul_monic_left hD
    have hlt : w.natDegree < (P * w).natDegree := by
      rw [hP.natDegree_mul hw]; have := hp.pos; omega
    have hsw : Squarefree w := hs.of_mul_right
    have hndvd : ¬ P ∣ w := by
      intro hd
      obtain ⟨u, rfl⟩ := hd
      have hsq : P * P ∣ P * (P * u) := ⟨u, by ring⟩
      exact hpi.not_isUnit (hs P hsq)
    have hnmem : P ∉ GFGStep.primesOf w := fun hm => hndvd ((GFGStep.in_primes hw).mp hm).2
    rw [primesOf_mul_prime hp hw, Finset.prod_insert hnmem, ← ih w hlt hw hsw]

theorem sum_natDegree_primesOf_le {f : F[X]} (hf : f.Monic) :
    ∑ P ∈ GFGStep.primesOf f, P.natDegree ≤ f.natDegree := by
  induction f using WellFounded.induction (measure (fun g : F[X] => g.natDegree)).wf with
  | h f ih =>
    by_cases hu : IsUnit f
    · rw [hf.eq_one_of_isUnit hu, primesOf_one, Finset.sum_empty]
      exact Nat.zero_le _
    obtain ⟨P, hP, hpi, w, rfl⟩ := exists_monic_irreducible_factor f hu
    have hp : GFGSeries.Good P := ⟨hP, hpi⟩
    have hw : w.Monic := hP.of_mul_monic_left hf
    have hdeg : (P * w).natDegree = P.natDegree + w.natDegree := hP.natDegree_mul hw
    have hlt : w.natDegree < (P * w).natDegree := by have := hp.pos; omega
    have hi := ih w hlt hw
    rw [primesOf_mul_prime hp hw]
    by_cases hm : P ∈ GFGStep.primesOf w
    · rw [Finset.insert_eq_of_mem hm]; omega
    · rw [Finset.sum_insert hm, hdeg]; omega

/-- Uniform field-only constant `C_ω(F)` for the `2^ω(N) ≤ C_ω(F) * screenBase ^ d` bound. -/
def omegaConst (F : Type) [Field F] [Fintype F] : ℝ :=
  (2 : ℝ) ^ (100001 * Fintype.card F ^ 100000)

theorem omegaConst_pos (F : Type) [Field F] [Fintype F] : 0 < omegaConst F := by
  unfold omegaConst; positivity

/-- Separate the bounded-degree primes before specializing the numerical cutoff. -/
private theorem primesOf_card_le [Fintype F] {d : ℕ} {N : F[X]}
    (hN : IsMonicOfDegree N d) (R : ℕ) :
    (GFGStep.primesOf N).card ≤ (R + 1) * Fintype.card F ^ R + d / (R + 1) := by
  let S := GFGStep.primesOf N
  let S_lo := S.filter (fun P => P.natDegree ≤ R)
  let S_hi := S.filter (fun P => ¬ P.natDegree ≤ R)
  have hS_split : S.card = S_lo.card + S_hi.card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun P => P.natDegree ≤ R)).symm
  have hlo_sub : S_lo ⊆ (Finset.range (R + 1)).biUnion (fun m => GFG.M F m) := by
    intro P hP
    obtain ⟨hPS, hdeg⟩ := Finset.mem_filter.mp hP
    obtain ⟨hPg, _⟩ := (GFGStep.in_primes hN.monic).mp hPS
    exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_range.mpr (Nat.lt_succ_of_le hdeg),
      GFG.mem_M.mpr ⟨rfl, hPg.1⟩⟩
  have hcard_M (m : ℕ) : (GFG.M F m).card = Fintype.card F ^ m := by
    unfold GFG.M
    rw [Finset.card_image_of_injective _ (GFG.monicOf_inj m), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]
  have hlo_le : S_lo.card ≤ (R + 1) * Fintype.card F ^ R := by
    have hq_pos : 1 ≤ Fintype.card F := Fintype.card_pos
    calc
      S_lo.card ≤ ((Finset.range (R + 1)).biUnion (fun m => GFG.M F m)).card :=
        Finset.card_le_card hlo_sub
      _ ≤ ∑ m ∈ Finset.range (R + 1), (GFG.M F m).card := Finset.card_biUnion_le
      _ = ∑ m ∈ Finset.range (R + 1), Fintype.card F ^ m :=
        Finset.sum_congr rfl fun m _ => hcard_M m
      _ ≤ ∑ _m ∈ Finset.range (R + 1), Fintype.card F ^ R :=
        Finset.sum_le_sum fun m hm => Nat.pow_le_pow_right hq_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
      _ = (R + 1) * Fintype.card F ^ R := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hhi_le : S_hi.card ≤ d / (R + 1) := by
    have hsum : (R + 1) * S_hi.card ≤ d := by
      calc
        (R + 1) * S_hi.card = ∑ _P ∈ S_hi, (R + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ P ∈ S_hi, P.natDegree := Finset.sum_le_sum fun P hP => by
            exact Nat.lt_of_not_ge (Finset.mem_filter.mp hP).2
        _ ≤ ∑ P ∈ S, P.natDegree := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ N.natDegree := sum_natDegree_primesOf_le hN.monic
        _ = d := hN.natDegree_eq
    exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact hsum)
  exact hS_split.le.trans (Nat.add_le_add hlo_le hhi_le)

set_option maxRecDepth 4096 in
/-- **Uniform `2^ω(N)` bound**: for any finite field `F` and any `N ∈ M F d`, the number of
squarefree monic divisors of `N` is at most `omegaConst F * screenBase ^ d`, where
`screenBase = 100001 / 100000` (`1.00001`). -/
theorem squarefree_monDiv_card_le [Fintype F] {d : ℕ} {N : F[X]} (hN : IsMonicOfDegree N d) :
    (((GFG.monDiv d N).filter Squarefree).card : ℝ) ≤ omegaConst F * screenBase ^ d := by
  -- Step 1: `((monDiv d N).filter Squarefree).card ≤ 2 ^ (primesOf N).card`
  have hsub : (GFG.monDiv d N).filter Squarefree ⊆
      (GFGStep.primesOf N).powerset.image (fun T => ∏ P ∈ T, P) := by
    intro D hD
    obtain ⟨hDm, hDs⟩ := Finset.mem_filter.mp hD
    obtain ⟨hDmon, hDdvd⟩ := (GFG.mem_monDiv hN).mp hDm
    rw [Finset.mem_image]
    refine ⟨GFGStep.primesOf D, Finset.mem_powerset.mpr ?_,
      (eq_prod_primesOf_of_squarefree hDmon hDs).symm⟩
    intro P hP
    obtain ⟨hPg, hPd⟩ := (GFGStep.in_primes hDmon).mp hP
    exact (GFGStep.in_primes hN.monic).mpr ⟨hPg, hPd.trans hDdvd⟩
  have hcard1 : ((GFG.monDiv d N).filter Squarefree).card ≤ 2 ^ (GFGStep.primesOf N).card := by
    calc
      ((GFG.monDiv d N).filter Squarefree).card
        ≤ ((GFGStep.primesOf N).powerset.image (fun T => ∏ P ∈ T, P)).card :=
          Finset.card_le_card hsub
      _ ≤ (GFGStep.primesOf N).powerset.card := Finset.card_image_le
      _ = 2 ^ (GFGStep.primesOf N).card := Finset.card_powerset _
  -- Step 2: `(primesOf N).card ≤ 100001 * q_F ^ 100000 + d / 100001`
  let R : ℕ := 100000
  let S := GFGStep.primesOf N
  have hS_le := primesOf_card_le hN R
  -- Step 3: `2 ≤ screenBase ^ (R + 1)` via 1-line Bernoulli `one_add_mul_le_pow`
  have h2_le_sb : (2 : ℝ) ≤ screenBase ^ (R + 1) := by
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ (1 : ℝ) / 100000 by norm_num) (R + 1)
    have hsb_eq : (1 : ℝ) + (1 : ℝ) / 100000 = screenBase := by unfold screenBase; norm_num
    rw [hsb_eq] at hbern
    have hlin : (2 : ℝ) ≤ 1 + ((R + 1 : ℕ) : ℝ) * ((1 : ℝ) / 100000) := by
      unfold R; norm_num
    exact hlin.trans hbern
  have hcard1_r : (((GFG.monDiv d N).filter Squarefree).card : ℝ) ≤ (2 : ℝ) ^ S.card := by
    exact_mod_cast hcard1
  calc
    (((GFG.monDiv d N).filter Squarefree).card : ℝ)
      ≤ (2 : ℝ) ^ S.card := hcard1_r
    _ ≤ (2 : ℝ) ^ ((R + 1) * Fintype.card F ^ R + d / (R + 1)) :=
        pow_le_pow_right₀ (by norm_num) hS_le
    _ = omegaConst F * (2 : ℝ) ^ (d / (R + 1)) := by
        rw [pow_add]; rfl
    _ ≤ omegaConst F * (screenBase ^ (R + 1)) ^ (d / (R + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2_le_sb _) (omegaConst_pos F).le
    _ = omegaConst F * screenBase ^ ((R + 1) * (d / (R + 1))) := by rw [← pow_mul]
    _ ≤ omegaConst F * screenBase ^ d :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ screenBase_gt_one.le (Nat.mul_div_le d (R + 1)))
          (omegaConst_pos F).le

end SquarefreeDivisorsBound
end LongDivisor
end

/- Adapted from RootTransfer.FinalGrid. -/
noncomputable section
open scoped Classical BigOperators
open Polynomial Finset GFG GFGStep LongDivisor

namespace RootTransfer.Budget

def arch (L : ℕ) : ℝ := 3 * (L : ℝ) / 4 + 3

def cost (L j k : ℕ) : ℝ := bill L j k scale (arch L + 1) (arch L)

def fixedCost : ℝ := 16 * scale ^ 4

theorem fixedCost_pos : 0 < fixedCost := by
  have := scale_pos
  unfold fixedCost
  positivity

theorem cost_nn (L j k : ℕ) : 0 ≤ cost L j k :=
  bill_nonneg scale_gt (by unfold arch; positivity) (by linarith)

theorem cost_le {d L j k : ℕ} (he : j + k = d + L) (hL : L ≤ d) :
    cost L j k ≤ fixedCost * ((d : ℝ)+1) *
      (stateBase scale ^ d * (mask scale * scale ^ ((3 : ℝ)/4) * stateBase scale)^L) := by
  have hc := scale_pos
  have hL' : (L : ℝ) ≤ d := by exact_mod_cast hL
  have hr : (arch L + 1) / (arch L + 1 - arch L) ≤ 4 * ((d : ℝ) + 1) := by
    rw [add_sub_cancel_left,div_one]
    unfold arch
    linarith
  have hcR : scale ^ (arch L + 1) = scale^4 * (scale^((3 : ℝ)/4))^L := by
    rw [show arch L + 1 = ((4 : ℕ) : ℝ) + (3:ℝ)/4 * (L:ℝ) by unfold arch; push_cast; ring,
      Real.rpow_add hc,Real.rpow_natCast,Real.rpow_mul_natCast hc.le]
  calc
    _ ≤ 2 * (4 * ((d:ℝ)+1)) * mass scale (arch L+1) L (j+k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num))
        (mass_pos scale_gt _ _).le
    _ = _ := by
      unfold fixedCost mass
      rw [hcR,he,pow_add]
      simp only [mul_pow]
      ring

theorem absorb_cost {d L j k : ℕ} {q : ℝ} (hq : (10:ℝ)^12 ≤ q)
    (hd : 0 < d) (he : j+k = d+L) (hL : L ≤ d) (hlo : (5:ℝ)/8 * d ≤ L) :
    screenBase^d * cost L j k ≤
      fixedCost * ((d : ℝ)+1) * ((9/10:ℝ)^d * q^((L:ℝ)/4 - (d:ℝ)/24)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq0 : 0 < q := by linarith
  have hsb := screenBase_pos
  have hfc := fixedCost_pos
  have hc := scale_pos
  have hw := mask_pos scale_gt
  have hE := stateBase_pos scale_gt
  let B := mask scale * scale ^ ((3:ℝ)/4) * stateBase scale
  have hb : 0 < B := by unfold B; positivity
  let u := (L:ℝ) / d
  have hu : (5:ℝ)/8 ≤ u := (le_div_iff₀ hd').mpr hlo
  have hud : u * (d:ℝ) = L := div_mul_cancel₀ _ hd'.ne'
  have hpow : (screenBase * (stateBase scale) * B ^ u)^d ≤ ((9/10:ℝ) * q ^ (u / 4 - 1 / 24))^d :=
    pow_le_pow_left₀ (by positivity) (price q hq u hu) _
  rw [mul_pow, mul_pow screenBase, ← Real.rpow_mul_natCast hb.le, hud, Real.rpow_natCast,
    mul_pow (9/10:ℝ), ← Real.rpow_mul_natCast hq0.le,
    show (u / 4 - 1 / 24) * d = (L:ℝ) / 4 - (d:ℝ) / 24 by linear_combination hud / 4] at hpow
  apply (mul_le_mul_of_nonneg_left (cost_le he hL) (pow_nonneg hsb.le d)).trans
  calc
    _ = fixedCost * ((d:ℝ)+1) * (screenBase^d * (stateBase scale)^d * B^L) := by unfold B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

theorem cell_price {n L j k : ℕ} {q Ω : ℝ} (hq : (10:ℝ)^12 ≤ q) (hΩ : 0 ≤ Ω)
    (he : j+k = n+1+L) (hj : j ≤ n+1) (hk : k ≤ n) (hlo : (5:ℝ)/8 * ((n+1:ℕ) : ℝ) ≤ L) :
    q^(n+1-j) * (q^(n-k) * (Ω * screenBase^(n+1) * cost L j k * q^(arch L))) ≤
      (Ω * fixedCost * q^3) * (((n+1:ℕ):ℝ)+1) * (9/10:ℝ)^(n+1) * GFG.target q n := by
  let d := n + 1
  have hL : L ≤ d := by omega
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hfc := fixedCost_pos
  have hc := cost_nn L j k
  have hsb := screenBase_pos
  have ha := absorb_cost hq (Nat.succ_pos n) he hL hlo
  have hout : q^(d-j) * q^(n-k) ≤ q^(d-L) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hq1 (by omega)
  have hq_eq : q^(d-L) * q^(arch L) * q^((L:ℝ)/4 - (d:ℝ)/24) =
      q^3 * GFG.target q n := by
    unfold GFG.target
    rw [← Real.rpow_natCast q (d-L), ← Real.rpow_add hq0, ← Real.rpow_add hq0,
      Nat.cast_sub hL, ← Real.rpow_natCast q 3, ← Real.rpow_add hq0]
    unfold arch d
    congr 1
    push_cast
    ring
  calc
    _ = Ω * (q^(d-j) * q^(n-k)) * q^(arch L) * (screenBase^d * cost L j k) := by
        unfold d; ring
    _ ≤ Ω * q^(d-L) * q^(arch L) *
        (fixedCost * ((d:ℝ)+1) * ((9/10:ℝ)^d * q^((L:ℝ)/4 - (d:ℝ)/24))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hout hΩ) (by positivity))
        ha (by positivity) (by positivity)
    _ = (Ω * fixedCost) * ((d:ℝ)+1) * (9/10:ℝ)^d *
        (q^(d-L) * q^(arch L) * q^((L:ℝ)/4 - (d:ℝ)/24)) := by ring
    _ = _ := by rw [hq_eq]; unfold d; ring

variable {F : Type} [Field F] [Fintype F]

theorem grid_bound (htwo : FourTargets.TwoClaim) (ho : Odd (Fintype.card F)) (hq : (10:ℝ)^12 ≤ GFG.q F)
    {n j k : ℕ} {N : F[X]} (hN : N ∈ GFG.M F (n+1))
    (hj_hi : j ≤ n+1) (hk_hi : k ≤ n) (hL4 : 4 ≤ j + k - (n+1))
    (hlo : (5:ℝ)/8 * ((n+1:ℕ) : ℝ) ≤ ((j+k-(n+1) : ℕ):ℝ)) :
    |GFG.grid n N j (n-k) true| ≤
      (omegaConst F * fixedCost * (GFG.q F)^3) * (((n+1:ℕ):ℝ)+1) *
        (9/10:ℝ)^(n+1) * GFG.target (GFG.q F) n := by
  let d := n + 1
  let L := j + k - d
  have hL_gt0 : d < j + k := by omega
  have he : j + k = d + L := by omega
  have hN_deg : IsMonicOfDegree N d := GFG.mem_M.mp hN
  have hqF_pos : 0 < GFG.q F := by linarith
  have hω := omegaConst_pos F
  have hsb := screenBase_pos
  have hcost := cost_nn L j k
  have harch : 0 ≤ arch L := by unfold arch; positivity
  have hjkr : ((j+k:ℕ):ℝ) * (1/8) ≤ arch L + 1 := by
    have hdl : (d:ℝ) ≤ 2 * (L:ℝ) := by
      have hu' : (5:ℝ)/8 * (d:ℝ) ≤ (L:ℝ) := hlo
      linarith
    rw [he,Nat.cast_add]
    unfold arch
    linarith
  apply le_trans _ (cell_price hq hω.le he hj_hi hk_hi hlo)
  unfold GFG.grid
  apply GFG.abs_monic_sum
  intro B hB
  apply GFG.abs_monic_sum
  intro Q hQ
  by_cases hg : GFG.Good N B Q
  · have hB_deg : IsMonicOfDegree B (n + 1 - j) := GFG.mem_M.mp hB
    have hQ_deg : IsMonicOfDegree Q (n - k) := GFG.mem_M.mp hQ
    obtain ⟨c₀, z₀, hc₀, hz₀, he₀⟩ :=
      grid2_center_exists hj_hi hk_hi hL_gt0 hN_deg hB_deg hQ_deg hg
    rw [grid2_cell_eq_affineSum hj_hi hk_hi hL_gt0 hB_deg hQ_deg hc₀ hz₀ hg he₀]
    have hfc := grid2_formDeg_c hj_hi hk_hi hL_gt0 hQ_deg hc₀
    have hfz := grid2_formDeg_z hj_hi hk_hi hL_gt0 hB_deg hz₀
    have hext := grid2_jointProduct_extension_bound htwo ho hj_hi hk_hi hL4
      hN_deg hB_deg hQ_deg hc₀ hz₀ hg he₀
    have hext' : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [Field E] [Fintype E] (ι : F →+* E),
        |GFGStep.jointProduct L (c₀.map ι) (Q.map ι) (z₀.map ι) (B.map ι)| ≤
          C * (GFG.q E) ^ (3 * (L : ℝ) / 4 + 3) := by
      obtain ⟨C, hC, hb⟩ := hext
      exact ⟨C, hC, fun E _ _ ι => hb E ι⟩
    have htw := through_tower ho hq hfc hfz hN_deg hg hQ_deg.monic hB_deg.monic he₀
      hext' scale_gt mask_ge harch (lt_add_one _) hjkr
    exact htw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (squarefree_monDiv_card_le hN_deg) hcost)
      (Real.rpow_pos_of_pos hqF_pos _).le)
  · rw [grid2_cell_bad hg,abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hω.le (pow_nonneg hsb.le _)) hcost)
      (Real.rpow_pos_of_pos hqF_pos _).le

end RootTransfer.Budget
end

/- Adapted from RootTransfer.Closure. -/
noncomputable section
open scoped Classical BigOperators
open Polynomial Finset GFG GFGStep LongDivisor

namespace RootTransfer.Budget

variable {F : Type} [Field F] [Fintype F]

/-- Sum the grid estimate, retaining the same field-dependent constant
for any subrange on the admissible slopes. -/
theorem sum_bound (htwo : FourTargets.TwoClaim)
    (ho : Odd (Fintype.card F)) (hq : (10:ℝ)^12 ≤ GFG.q F)
    (κ : ℕ → ℕ → Finset ℕ) (n₀ : ℕ)
    (hκ : ∀ n, n₀ ≤ n → ∀ j ∈ Finset.Icc (frozenK n + 1) (n+1), ∀ k ∈ κ n j,
      k ≤ n ∧ 4 ≤ j+k-(n+1) ∧ (5:ℝ)/8 * ((n+1:ℕ):ℝ) ≤ ((j+k-(n+1) : ℕ):ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n₀ ≤ n → ∀ N ∈ GFG.M F (n+1),
      |∑ j ∈ Finset.Icc (frozenK n + 1) (n+1), ∑ k ∈ κ n j,
        (j : ℝ) * (k : ℝ) * GFG.grid n N j (n-k) true| ≤ C * GFG.target (GFG.q F) n := by
  let C₀ := omegaConst F * fixedCost * (GFG.q F)^3
  have hqpos : 0 < GFG.q F := by linarith
  have hC₀ := mul_pos (mul_pos (omegaConst_pos F) fixedCost_pos) (pow_pos hqpos 3)
  have hratio : (0:ℝ) < 9/10 := by norm_num
  obtain ⟨C₁,hC₁,hpoly⟩ := poly_mul_geom_bounded hratio (by norm_num) 5
  refine ⟨C₀*C₁,mul_pos hC₀ hC₁,fun n hn N hN => ?_⟩
  let d := n+1
  let D := (d:ℝ) + 1
  let T := GFG.target (GFG.q F) n
  let M := C₀ * D * (9/10:ℝ)^d * T
  have hT : 0 < T := GFG.target_pos hqpos n
  have hD : 0 < D := by unfold D; positivity
  have hM : 0 < M := mul_pos (mul_pos (mul_pos hC₀ hD) (pow_pos hratio _)) hT
  have hD' : (d:ℝ) ≤ D := by unfold D; linarith
  have hjcard : ((Finset.Icc (frozenK n + 1) d).card:ℝ) ≤ D := by
    rw [Nat.card_Icc]
    unfold D
    exact_mod_cast (show d+1-(frozenK n+1) ≤ d+1 by omega)
  apply le_trans (b := D * (D * (D^2 * M)))
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ _ ∈ Finset.Icc (frozenK n+1) d, D * (D^2 * M))
    · refine Finset.sum_le_sum fun j hj => ?_
      have hkcard : ((κ n j).card:ℝ) ≤ D := by
        have hs : κ n j ⊆ Finset.range d := fun k hk =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hκ n hn j hj k hk).1)
        have ht := Finset.card_le_card hs
        rw [Finset.card_range] at ht
        exact (Nat.cast_le.mpr ht).trans hD'
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply le_trans (b := ∑ _ ∈ κ n j, D^2 * M)
      · refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨hk',hL4,hlo⟩ := hκ n hn j hj k hk
        have hj' := (Finset.mem_Icc.mp hj).2
        have hgrid : |GFG.grid n N j (n-k) true| ≤ M :=
          grid_bound htwo ho hq hN hj' hk' hL4 hlo
        rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg j),
          abs_of_nonneg (Nat.cast_nonneg k),sq]
        have hjD : (j:ℝ) ≤ D := (Nat.cast_le.mpr hj').trans hD'
        have hkD : (k:ℝ) ≤ D := (Nat.cast_le.mpr (hk'.trans (Nat.le_succ _))).trans hD'
        exact mul_le_mul (mul_le_mul hjD hkD (Nat.cast_nonneg _) hD.le)
          hgrid (abs_nonneg _) (by positivity)
      · rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hkcard (by positivity)
    · rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hjcard (by positivity)
  calc
    _ = C₀ * (D^5 * (9/10:ℝ)^d) * T := by unfold M; ring
    _ ≤ C₀ * C₁ * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpoly d) hC₀.le) hT.le

end RootTransfer.Budget

namespace LongDivisor

variable {F : Type} [Field F] [Fintype F]

/-- The complete third region at the original field threshold. -/
theorem region3_uniform_bound_10_12 (htwo : FourTargets.TwoClaim) (ho : Odd (Fintype.card F))
    (hq : (10:ℝ)^12 ≤ GFG.q F) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 100 ≤ n → ∀ N ∈ GFG.M F (n+1),
      |region3Sum n N (frozenK n) (4 * (n+1) / 5)| ≤ C * GFG.target (GFG.q F) n := by
  refine RootTransfer.Budget.sum_bound htwo ho hq (fun n _ => Finset.Icc (4 * (n+1) / 5 + 1) n) 100 ?_
  intro n hn j hj k hk
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
  obtain ⟨hk₁,hk₂⟩ := Finset.mem_Icc.mp hk
  unfold frozenK at hj₁
  refine ⟨hk₂,by omega,?_⟩
  have h : 5 * (n+1) ≤ 8 * (j+k-(n+1)) := by omega
  have h' : (5:ℝ) * ((n+1:ℕ):ℝ) ≤ 8 * ((j+k-(n+1):ℕ):ℝ) := by exact_mod_cast h
  linarith

/-- Every odd characteristic, all degrees, and the unchanged frozen exponent. -/
theorem signed_long_divisor_10_12 (htwo : FourTargets.TwoClaim) : SignedLongDivisorAbove (10 ^ 12) := by
  intro F _ _ q₀ ho hq_nat
  have hq : (10 : ℝ) ^ 12 ≤ GFG.q F := by
    unfold GFG.q; exact_mod_cast hq_nat
  have hq4 : 4 ≤ GFG.q F := by linarith
  obtain ⟨C₁, hC₁, hR₁⟩ := region1_uniform_bound (F := F) hq4
  obtain ⟨C₂, hC₂, hR₂⟩ := region2_uniform_bound_10_12 ho hq
  obtain ⟨C₃, hC₃, hR₃⟩ := region3_uniform_bound_10_12 htwo ho hq
  exact combine_three_regions F 100 (by omega) (fun n => 4 * (n + 1) / 5)
    (fun n hn => by unfold GFGStep.rayCut; omega)
    hC₁ hC₂ hC₃
    (fun n hn N hN => hR₁ n (by omega) N hN)
    (fun n hn N hN => hR₂ n (by omega) N hN)
    (fun n hn N hN => hR₃ n hn N hN)

end LongDivisor
end

set_option maxRecDepth 4096 in
theorem FourTargets.two_to_signed (h : (by
  classical
  exact
    ∀ (F : Type) [Field F] [Fintype F],
      let q : ℝ := Fintype.card F
      Odd (Fintype.card F) →
      let low := fun (L : ℕ) (c : Fin L → F) =>
        ∑ i : Fin L, Polynomial.monomial i.val (c i)
      let μ := fun f : Polynomial F => (UniqueFactorizationMonoid.moebius f : ℝ)
      ∀ (L : ℕ) (a₁ b₁ a₂ b₂ D : Polynomial F), 1 ≤ L →
        a₁ ≠ 0 → a₂ ≠ 0 → D ≠ 0 →
        b₁.Monic → b₂.Monic →
        a₁.natDegree + L ≤ b₁.natDegree →
        a₂.natDegree + L ≤ b₂.natDegree →
        IsCoprime a₁ a₂ → IsCoprime (a₁ * a₂) D → a₁ * b₂ - a₂ * b₁ = D →
        |∑ c : Fin L → F,
          let f₁ := a₁ * low L c + b₁
          let f₂ := a₂ * low L c + b₂
          if IsCoprime f₁ D ∧ IsCoprime f₂ D then μ f₁ * μ f₂ else 0| ≤
          (10 : ℝ) ^ (L + 2 * (b₁.natDegree + b₂.natDegree) + D.natDegree + 1) *
            q ^ (3 * (L : ℝ) / 4 + 3))) : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
    let q := Fintype.card F
    Odd q → 10^12 ≤ q →
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → F)).image (fun a =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.monomial i.1 (a i))
    let L := fun f : Polynomial F =>
      if h : ∃ (p : Polynomial F) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f=p^k then
        ((Classical.choose h).natDegree : ℝ) else 0
    let μ := fun f : Polynomial F =>
      if Squarefree f then (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card else 0
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 3 ≤ d → ∀ N ∈ M d,
      let n := d - 1
      let K := 5 * n / 6
      |∑ j ∈ Finset.Icc (K+1) d, (j : ℝ) *
        (∑ c ∈ (M j).filter (fun c => IsCoprime c N), μ c *
          (∑ f ∈ (M n).filter (fun f => IsCoprime f N ∧ c ∣ N-f), L f))|
        ≤ C * (q : ℝ)^((23 : ℝ)*d/24)) :=
  LongDivisor.signed_long_divisor_10_12 h
