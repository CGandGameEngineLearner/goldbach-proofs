import Mathlib
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VeluStrip
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VeluBridge
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.CoreFiveAdicAdditive
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.CoreFiveAdicDescent
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.CoreFiveAdicMain
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.CoreFiveAdicTorsion20
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.CoreTwoIso
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.CoreTwoIsoDrop

/-!
# CoreStripNoMazur

100 percent Mazur-free computable stripping loop returning `(A', B', xs)` with
`xs.length ≤ 15` (`|E'(ℚ)[tors]| ≤ 29`) and `Finite E ↔ Finite E'`.
Combines:
- Odd-prime `p ≥ 3` Vélu descent on split multiplicative curves at `5`
  (`CoreFiveAdicMain.velu_v5_j_step_split`),
- `1`-, `3`-, and `5`-step explicit rational `2`-isogeny chains
  (`CoreTwoIsoDrop.twoIso_drop_of_two_group_ge_30`),
- Elementary `5`-adic torsion bounds (`|E[tors]| ≤ 11` good, `≤ 12` non-split mult,
  `≤ 20` `5`-minimal additive, all `< 30 ≤ 2 * 16 - 2`).
-/

namespace CoreHilbert

open Conjectures.CenterManuscripts.PlaneCandidateTables
open Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz
open VeluStrip WeierstrassCurve.Affine

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ## Section 1: Computable `5`-Adic Valuation & `2`-Isogeny Helpers -/

def v5Nat (m : ℕ) : ℕ :=
  ((List.range m).filter (fun k => decide (m % 5 ^ (k + 1) = 0))).length

private lemma list_eq_of_mem_iff_pairwise_lt {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hm : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hm b).mpr List.mem_cons_self) (by simp)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hm a).mp List.mem_cons_self) (by simp)
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        rcases lt_trichotomy a b with hlt | heq | hgt
        · have ham : a ∈ b :: bs := (hm a).mp List.mem_cons_self
          rcases List.mem_cons.mp ham with rfl | hmem
          · omega
          · have := h₂.1 a hmem; omega
        · exact heq
        · have hbm : b ∈ a :: as := (hm b).mpr List.mem_cons_self
          rcases List.mem_cons.mp hbm with rfl | hmem
          · omega
          · have := h₁.1 b hmem; omega
      subst hab
      congr 1
      refine ih h₁.2 h₂.2 fun x => ?_
      have hx := hm x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxa
        rcases hx.mp (Or.inr hxa) with rfl | hxb
        · exact absurd (h₁.1 _ hxa) (lt_irrefl _)
        · exact hxb
      · intro hxb
        rcases hx.mpr (Or.inr hxb) with rfl | hxa
        · exact absurd (h₂.1 _ hxb) (lt_irrefl _)
        · exact hxa

lemma v5Nat_eq_multiplicity {m : ℕ} (hm : m ≠ 0) : v5Nat m = multiplicity 5 m := by
  have hv_le : multiplicity 5 m ≤ m := by
    have hle : 5 ^ multiplicity 5 m ≤ m :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (pow_multiplicity_dvd 5 m)
    have hlt : multiplicity 5 m < 5 ^ multiplicity 5 m := Nat.lt_pow_self (by decide : 1 < 5)
    omega
  have hfin : FiniteMultiplicity 5 m := Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero hm⟩
  have hfilt : (List.range m).filter (fun k => decide (m % 5 ^ (k + 1) = 0)) =
      List.range (multiplicity 5 m) :=
    list_eq_of_mem_iff_pairwise_lt (List.pairwise_lt_range.filter _) List.pairwise_lt_range fun k => by
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, ← Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨_, hdvd⟩
        have := hfin.pow_dvd_iff_le_multiplicity.mp hdvd; omega
      · intro hlt
        exact ⟨by omega, hfin.pow_dvd_iff_le_multiplicity.mpr (by omega)⟩
  unfold v5Nat; rw [hfilt, List.length_range]

def v5RatNeg (q : ℚ) : ℕ := v5Nat q.den - v5Nat q.num.natAbs

lemma v5RatNeg_eq_padicValRat {q : ℚ} (hq : q ≠ 0) :
    v5RatNeg q = (-padicValRat 5 q).toNat := by
  have hn0 : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hn0' : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn0
  have hd0 : q.den ≠ 0 := q.den_nz
  have hmult_int : multiplicity (5 : ℤ) q.num = multiplicity 5 q.num.natAbs := by
    have hdvd_iff : ∀ k : ℕ, ((5 : ℤ) ^ k ∣ q.num) ↔ (5 ^ k ∣ q.num.natAbs) := fun k => by
      have : ((5 ^ k : ℕ) : ℤ) = (5 : ℤ) ^ k := by push_cast; rfl
      rw [← this, Int.natCast_dvd]
    have hfin_z : FiniteMultiplicity (5 : ℤ) q.num :=
      ⟨q.num.natAbs, fun hd => by
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0') ((hdvd_iff _).mp hd)
        have hlt : q.num.natAbs + 1 < 5 ^ (q.num.natAbs + 1) := Nat.lt_pow_self (by decide : 1 < 5)
        omega⟩
    have hfin_n : FiniteMultiplicity 5 q.num.natAbs :=
      Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero hn0'⟩
    refine le_antisymm ?_ ?_
    · exact hfin_n.pow_dvd_iff_le_multiplicity.mp ((hdvd_iff _).mp (pow_multiplicity_dvd (5 : ℤ) q.num))
    · exact hfin_z.pow_dvd_iff_le_multiplicity.mp ((hdvd_iff _).mpr (pow_multiplicity_dvd 5 q.num.natAbs))
  have hval : padicValRat 5 q = (multiplicity 5 q.num.natAbs : ℤ) - (multiplicity 5 q.den : ℤ) := by
    rw [padicValRat.multiplicity_sub_multiplicity]; change (multiplicity (5 : ℤ) q.num : ℤ) - _ = _; rw [hmult_int]
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hfin_n : FiniteMultiplicity 5 q.num.natAbs := Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero hn0'⟩
  have hfin_d : FiniteMultiplicity 5 q.den := Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero hd0⟩
  have hzero : multiplicity 5 q.num.natAbs = 0 ∨ multiplicity 5 q.den = 0 := by
    by_contra hboth; push Not at hboth
    have h5n : 5 ∣ q.num.natAbs := by
      simpa using hfin_n.pow_dvd_iff_le_multiplicity.mpr (show 1 ≤ multiplicity 5 q.num.natAbs by omega)
    have h5d : 5 ∣ q.den := by
      simpa using hfin_d.pow_dvd_iff_le_multiplicity.mpr (show 1 ≤ multiplicity 5 q.den by omega)
    have h5g : 5 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h5n h5d
    rw [hcop.gcd_eq_one] at h5g; omega
  unfold v5RatNeg
  rw [v5Nat_eq_multiplicity hd0, v5Nat_eq_multiplicity hn0', hval]
  rcases hzero with h | h <;> rw [h] <;> omega

def v5NegQ (A B : ℚ) : ℕ := v5RatNeg (VeluBridge.shortJ A B)

lemma v5NegQ_of_mult {A B c : ℚ} {A₀ B₀ : ℤ} {n : ℕ}
    (hc : c ≠ 0) (hΔ : shortDisc A B ≠ 0)
    (hA0 : c ^ 4 * A = (A₀ : ℚ)) (hB0 : c ^ 6 * B = (B₀ : ℚ))
    (hA0_ne : ¬ D5 1 A₀) (hdisc : V5Eq n (4 * A₀ ^ 3 + 27 * B₀ ^ 2)) :
    v5NegQ A B = n := by
  have hnum_v : V5Eq 0 (1728 * (4 * A₀ ^ 3)) := by
    have hA3 : V5Eq 0 (A₀ ^ 3) := by
      have h0 := v5Eq_zero_of_not_d5 hA0_ne
      convert v5Eq_mul (v5Eq_mul h0 h0) h0 using 1; ring
    simpa using v5Eq_mul ⟨d5_zero_exp 1728, by norm_num [D5]⟩
      (v5Eq_mul ⟨d5_zero_exp 4, by norm_num [D5]⟩ hA3)
  have hnum_ne : ((1728 * (4 * A₀ ^ 3) : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (fun h0 => hnum_v.2 (by rw [h0]; exact d5_zero _))
  have hden_ne : ((4 * A₀ ^ 3 + 27 * B₀ ^ 2 : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (fun h0 => hdisc.2 (by rw [h0]; exact d5_zero _))
  have hd_ne : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := fun h0 => hΔ (by unfold shortDisc; simp [h0])
  have hj_eq : VeluBridge.shortJ A B =
      ((1728 * (4 * A₀ ^ 3) : ℤ) : ℚ) / ((4 * A₀ ^ 3 + 27 * B₀ ^ 2 : ℤ) : ℚ) := by
    unfold VeluBridge.shortJ; push_cast
    rw [← hA0, ← hB0]; field_simp [hc, hd_ne]
  have hj_ne : VeluBridge.shortJ A B ≠ 0 := by rw [hj_eq]; exact div_ne_zero hnum_ne hden_ne
  unfold v5NegQ
  rw [v5RatNeg_eq_padicValRat hj_ne, hj_eq, padicValRat.div hnum_ne hden_ne,
    padicValRat_five_int_eq hnum_v, padicValRat_five_int_eq hdisc]
  omega

private def pow5 : ℕ → ℕ
  | 0 => 1
  | k + 1 => 5 * pow5 k

private lemma pow5_eq (k : ℕ) : pow5 k = 5 ^ k := by
  induction k with | zero => rfl | succ k ih => rw [pow5, ih, pow_succ']

private lemma cPow5 : Computable pow5 := by
  have hmul : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) => 5 * p.2) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 5) (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.id (Computable.const 1) hmul).of_eq fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [id_eq] at ih ⊢
      change 5 * Nat.rec 1 (fun _ IH => 5 * IH) k = 5 * pow5 k
      rw [ih]

private lemma cV5Nat : Computable v5Nat := by
  have hstep : Computable₂ (fun m (p : ℕ × ℕ) =>
      cond (decide (m % pow5 (p.1 + 1) = 0)) (p.2 + 1) p.2) := by
    have hcond : Computable (fun q : ℕ × (ℕ × ℕ) => decide (q.1 % pow5 (q.2.1 + 1) = 0)) :=
      Primrec.beq.to_comp.comp
        (Primrec.nat_mod.to_comp.comp Computable.fst
          (cPow5.comp (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd))))
        (Computable.const 0)
    exact Computable.cond hcond
      (Primrec.succ.to_comp.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  have hfold := VeluBridge.cListFoldr Primrec.list_range.to_comp (Computable.const 0) hstep
  refine hfold.of_eq fun m => ?_
  have haux : ∀ l : List ℕ,
      l.foldr (fun k acc => cond (decide (m % pow5 (k + 1) = 0)) (acc + 1) acc) 0 =
      (l.filter (fun k => decide (m % 5 ^ (k + 1) = 0))).length := fun l => by
    induction l with
    | nil => rfl
    | cons k ks ih =>
      rw [List.foldr_cons, List.filter_cons, pow5_eq]
      cases h : decide (m % 5 ^ (k + 1) = 0)
      · rw [Bool.cond_false, ite_eq_right (by decide)]; exact ih
      · rw [Bool.cond_true, ite_eq_left rfl, List.length_cons, ih]
  exact haux (List.range m)

private lemma cShortJ : Computable (fun p : ℚ × ℚ => VeluBridge.shortJ p.1 p.2) := by
  have hA : Computable (fun p : ℚ × ℚ => p.1) := Computable.fst
  have hB : Computable (fun p : ℚ × ℚ => p.2) := Computable.snd
  have hA3 := VeluBridge.cRatMul.comp (VeluBridge.cRatMul.comp hA hA) hA
  have hB2 := VeluBridge.cRatMul.comp hB hB
  have h4A3 := VeluBridge.cRatMul.comp (Computable.const (4 : ℚ)) hA3
  have hnum := VeluBridge.cRatMul.comp (Computable.const (1728 : ℚ)) h4A3
  have hden := VeluBridge.cRatAdd.comp h4A3
    (VeluBridge.cRatMul.comp (Computable.const (27 : ℚ)) hB2)
  exact (VeluBridge.cRatDiv.comp hnum hden).of_eq fun p => by unfold VeluBridge.shortJ; ring

private lemma cShortDisc : Computable (fun p : ℚ × ℚ => shortDisc p.1 p.2) := by
  have hA : Computable (fun p : ℚ × ℚ => p.1) := Computable.fst
  have hB : Computable (fun p : ℚ × ℚ => p.2) := Computable.snd
  have hA3 := VeluBridge.cRatMul.comp (VeluBridge.cRatMul.comp hA hA) hA
  have hB2 := VeluBridge.cRatMul.comp hB hB
  have hsum := VeluBridge.cRatAdd.comp
    (VeluBridge.cRatMul.comp (Computable.const (4 : ℚ)) hA3)
    (VeluBridge.cRatMul.comp (Computable.const (27 : ℚ)) hB2)
  exact (VeluBridge.cRatMul.comp (Computable.const (-16 : ℚ)) hsum).of_eq fun p => by
    unfold shortDisc; ring

private lemma pIntNatAbs : Primrec Int.natAbs :=
  (Primrec.nat_div.comp (Primrec.succ.comp Primrec.encode) (Primrec.const 2)).of_eq fun z => by
    cases z with
    | ofNat n =>
      show (Encodable.encode (Int.ofNat n) + 1) / 2 = n
      change (2 * n + 1) / 2 = n; omega
    | negSucc n =>
      show (Encodable.encode (Int.negSucc n) + 1) / 2 = n + 1
      change (2 * n + 1 + 1) / 2 = n + 1; omega

private lemma cV5NegQ : Computable (fun p : ℚ × ℚ => v5NegQ p.1 p.2) := by
  have hd := cV5Nat.comp (NagellLutz.cRatDen.comp cShortJ)
  have hn := cV5Nat.comp (pIntNatAbs.to_comp.comp (NagellLutz.cRatNum.comp cShortJ))
  exact (Primrec.nat_sub.to_comp.comp hd hn).of_eq fun _ => rfl

private lemma cTwoIsoA : Computable (fun t : ℚ × ℚ => twoIsoA t.1 t.2) := by
  have hA : Computable (fun t : ℚ × ℚ => t.1) := Computable.fst
  have hx : Computable (fun t : ℚ × ℚ => t.2) := Computable.snd
  exact (VeluBridge.cRatSub.comp
    (VeluBridge.cRatMul.comp (Computable.const (-4 : ℚ)) hA)
    (VeluBridge.cRatMul.comp (Computable.const (15 : ℚ)) (VeluBridge.cRatMul.comp hx hx))).of_eq
      fun t => by unfold twoIsoA; ring

private lemma cTwoIsoB : Computable (fun t : (ℚ × ℚ) × ℚ => twoIsoB t.1.1 t.1.2 t.2) := by
  have hA : Computable (fun t : (ℚ × ℚ) × ℚ => t.1.1) := Computable.fst.comp Computable.fst
  have hB : Computable (fun t : (ℚ × ℚ) × ℚ => t.1.2) := Computable.snd.comp Computable.fst
  have hx : Computable (fun t : (ℚ × ℚ) × ℚ => t.2) := Computable.snd
  have hb := VeluBridge.cRatAdd.comp
    (VeluBridge.cRatMul.comp (Computable.const (3 : ℚ)) (VeluBridge.cRatMul.comp hx hx)) hA
  exact (VeluBridge.cRatSub.comp hB
    (VeluBridge.cRatMul.comp (VeluBridge.cRatMul.comp (Computable.const (7 : ℚ)) hx) hb)).of_eq
      fun t => by unfold twoIsoB; ring

private lemma cTwoIsoX : Computable (fun t : (ℚ × ℚ) × ℚ => twoIsoX t.1.1 t.1.2 t.2) := by
  have hA : Computable (fun t : (ℚ × ℚ) × ℚ => t.1.1) := Computable.fst.comp Computable.fst
  have hx0 : Computable (fun t : (ℚ × ℚ) × ℚ => t.1.2) := Computable.snd.comp Computable.fst
  have hx : Computable (fun t : (ℚ × ℚ) × ℚ => t.2) := Computable.snd
  have hb := VeluBridge.cRatAdd.comp
    (VeluBridge.cRatMul.comp (Computable.const (3 : ℚ)) (VeluBridge.cRatMul.comp hx0 hx0)) hA
  exact (VeluBridge.cRatAdd.comp hx
    (VeluBridge.cRatDiv.comp hb (VeluBridge.cRatSub.comp hx hx0))).of_eq
      fun t => by unfold twoIsoX; ring

private lemma cTwoIsoY : Computable (fun t : (ℚ × ℚ) × (ℚ × ℚ) => twoIsoY t.1.1 t.1.2 t.2.1 t.2.2) := by
  have hA : Computable (fun t : (ℚ × ℚ) × (ℚ × ℚ) => t.1.1) := Computable.fst.comp Computable.fst
  have hx0 : Computable (fun t : (ℚ × ℚ) × (ℚ × ℚ) => t.1.2) := Computable.snd.comp Computable.fst
  have hx : Computable (fun t : (ℚ × ℚ) × (ℚ × ℚ) => t.2.1) := Computable.fst.comp Computable.snd
  have hy : Computable (fun t : (ℚ × ℚ) × (ℚ × ℚ) => t.2.2) := Computable.snd.comp Computable.snd
  have hb := VeluBridge.cRatAdd.comp
    (VeluBridge.cRatMul.comp (Computable.const (3 : ℚ)) (VeluBridge.cRatMul.comp hx0 hx0)) hA
  have hd := VeluBridge.cRatSub.comp hx hx0
  exact (VeluBridge.cRatMul.comp hy
    (VeluBridge.cRatSub.comp (Computable.const (1 : ℚ))
      (VeluBridge.cRatDiv.comp hb (VeluBridge.cRatMul.comp hd hd)))).of_eq
      fun t => by unfold twoIsoY; ring

/-! ## Section 2: Scaling & Finiteness Soundness -/

private lemma ratCurveNsmul_scale {A B c : ℚ} (hΔ : shortDisc A B ≠ 0) (hc : c ≠ 0)
    {x y : ℚ} (hns : (VeluStrip.shortCurve A B).toAffine.Nonsingular x y) (n : ℕ) :
    VeluBridge.ratCurveNsmul (c ^ 4 * A) (c ^ 2 * x, c ^ 3 * y) n =
    (VeluBridge.ratCurveNsmul A (x, y) n).map fun q => (c ^ 2 * q.1, c ^ 3 * q.2) := by
  have hΔ' : shortDisc (c ^ 4 * A) (c ^ 6 * B) ≠ 0 := (shortDisc_scale hc).mpr hΔ
  have hns' : (VeluStrip.shortCurve (c ^ 4 * A) (c ^ 6 * B)).toAffine.Nonsingular (c ^ 2 * x) (c ^ 3 * y) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
      (by rw [VeluStrip.shortCurve_Δ]; exact hΔ'), VeluStrip.shortCurve_equation_iff]
    have heq := (VeluStrip.shortCurve_equation_iff ..).mp hns.1
    unfold shortEq at heq ⊢; linear_combination c ^ 6 * heq
  rw [VeluBridge.ratCurveNsmul_sound hns' n, VeluBridge.ratCurveNsmul_sound hns n]
  have hmap : scalePt (A := A) (B := B) hc (n • Point.some x y hns) =
      n • Point.some (c ^ 2 * x) (c ^ 3 * y) hns' := by
    simpa [scalePt] using map_nsmul (scalePt (A := A) (B := B) hc) n (Point.some x y hns)
  rw [← hmap]
  cases n • (Point.some x y hns : (VeluStrip.shortCurve A B).toAffine.Point) <;>
    simp [scalePt, VeluBridge.ptToOpt]

/-- Safe sound wrapper: checks `k = 0` directly and `P.1 ≠ Q.1` when `k ≥ 2`. -/
def twoIsoChainSafe : ℕ → ℚ → ℚ → ℚ × ℚ → Option (ℚ × ℚ)
  | 0, A, B, _ => some (A, B)
  | 1, A, B, P =>
    match VeluBridge.ratCurveNsmul A P 1 with
    | some Q => if Q.2 == 0 then some (twoIsoA A Q.1, twoIsoB A B Q.1) else none
    | none => none
  | k + 2, A, B, P =>
    match VeluBridge.ratCurveNsmul A P (2 ^ (k + 1)) with
    | some Q =>
      if (Q.2 == 0) && !(P.1 == Q.1) then
        twoIsoChainSafe (k + 1) (twoIsoA A Q.1) (twoIsoB A B Q.1)
          (twoIsoX A Q.1 P.1, twoIsoY A Q.1 P.1 P.2)
      else none
    | none => none

private lemma twoIsoChainSafe_scale {k : ℕ} {A B c : ℚ} (hΔ : shortDisc A B ≠ 0) (hc : c ≠ 0)
    {P : ℚ × ℚ} (hP : (VeluStrip.shortCurve A B).toAffine.Nonsingular P.1 P.2) :
    twoIsoChainSafe k (c ^ 4 * A) (c ^ 6 * B) (c ^ 2 * P.1, c ^ 3 * P.2) =
    (twoIsoChainSafe k A B P).map fun q => (c ^ 4 * q.1, c ^ 6 * q.2) := by
  induction k generalizing A B P with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero =>
      dsimp only [twoIsoChainSafe]
      rw [ratCurveNsmul_scale hΔ hc hP 1]
      cases h : VeluBridge.ratCurveNsmul A P 1 with
      | none => rfl
      | some Q =>
        have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
        have hye : (c ^ 3 * Q.2 == 0) = (Q.2 == 0) := by simp [hc3]
        dsimp only [Option.map_some]
        rw [hye]
        by_cases hy : Q.2 = 0
        · simp only [hy, beq_self_eq_true, ↓reduceIte, Option.map_some]
          have ⟨hA', hB'⟩ := twoIso_scale_AB (A := A) (B := B) (x₀ := Q.1) hc
          exact congrArg some (Prod.ext hA' hB')
        · simp [hy]
    | succ k =>
      dsimp only [twoIsoChainSafe]
      rw [ratCurveNsmul_scale hΔ hc hP (2 ^ (k + 1))]
      cases hr : VeluBridge.ratCurveNsmul A P (2 ^ (k + 1)) with
      | none => rfl
      | some Q =>
        have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
        have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
        have hcond_eq : ((c ^ 3 * Q.2 == 0) && !(c ^ 2 * P.1 == c ^ 2 * Q.1)) =
            ((Q.2 == 0) && !(P.1 == Q.1)) := by
          have h1 : (c ^ 3 * Q.2 == 0) = (Q.2 == 0) := by simp [hc3]
          have h2 : (c ^ 2 * P.1 == c ^ 2 * Q.1) = (P.1 == Q.1) := by
            simp [hc2]
          rw [h1, h2]
        dsimp only [Option.map_some]
        rw [hcond_eq]
        by_cases hcond : Q.2 = 0 ∧ P.1 ≠ Q.1
        · have hb : ((Q.2 == 0) && !(P.1 == Q.1)) = true := by simp [hcond.1, hcond.2]
          simp only [hb, ↓reduceIte]
          have hnsQ : (VeluStrip.shortCurve A B).toAffine.Nonsingular Q.1 Q.2 := by
            rw [VeluBridge.ratCurveNsmul_sound hP (2 ^ (k + 1))] at hr
            cases he : (2 ^ (k + 1)) • (Point.some P.1 P.2 hP : (VeluStrip.shortCurve A B).toAffine.Point) with
            | zero => rw [he] at hr; simp [VeluBridge.ptToOpt] at hr
            | some qx qy hq =>
              rw [he] at hr; simp only [VeluBridge.ptToOpt, Option.some.injEq] at hr
              rw [← hr]; exact hq
          have hroot : Q.1 ^ 3 + A * Q.1 + B = 0 := by
            have heq := (VeluStrip.shortCurve_equation_iff ..).mp hnsQ.1
            unfold shortEq at heq; rw [hcond.1] at heq; linarith
          have hΔ1 := twoIso_disc_ne_zero hΔ hroot
          have hns1 := twoIso_ns_of_ne hΔ hroot ((VeluStrip.shortCurve_equation_iff ..).mp hP.1) hcond.2
          have ⟨hA', hB'⟩ := twoIso_scale_AB (A := A) (B := B) (x₀ := Q.1) hc
          have ⟨hX', hY'⟩ := twoIso_scale_XY (A := A) (x₀ := Q.1) (x := P.1) (y := P.2) hc
          rw [hA', hB', hX', hY']
          exact @ih (twoIsoA A Q.1) (twoIsoB A B Q.1) hΔ1 (twoIsoX A Q.1 P.1, twoIsoY A Q.1 P.1 P.2) hns1
        · have hb : ((Q.2 == 0) && !(P.1 == Q.1)) = false := by
            by_cases hy : Q.2 = 0
            · have hx : P.1 = Q.1 := by tauto
              simp [hy, hx]
            · simp [hy]
          simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.map_none]

private lemma twoIsoChainSafe_eq_of_chainQ {k : ℕ} {A B A' B' : ℚ} {P : ℚ × ℚ}
    (hΔ : shortDisc A B ≠ 0)
    (hP : (VeluStrip.shortCurve A B).toAffine.Nonsingular P.1 P.2)
    (hch : twoIsoChainQ k A B P = some (A', B'))
    (hord : 1 ≤ k → addOrderOf (Point.some P.1 P.2 hP : (VeluStrip.shortCurve A B).toAffine.Point) = 2 ^ k) :
    twoIsoChainSafe k A B P = some (A', B') := by
  induction k generalizing A B P with
  | zero => exact hch
  | succ k ih =>
    cases k with
    | zero =>
      dsimp only [twoIsoChainSafe, twoIsoChainQ] at hch ⊢
      exact hch
    | succ k =>
      have hordP := hord (by omega)
      unfold twoIsoChainQ at hch
      cases hr : VeluBridge.ratCurveNsmul A P (2 ^ (k + 1)) with
      | none => rw [hr] at hch; simp at hch
      | some Q =>
        rw [hr] at hch
        by_cases hy : Q.2 = 0
        · simp only [hy, beq_self_eq_true, ↓reduceIte] at hch
          have hnsQ : (VeluStrip.shortCurve A B).toAffine.Nonsingular Q.1 0 := by
            rw [VeluBridge.ratCurveNsmul_sound hP (2 ^ (k + 1))] at hr
            cases he : (2 ^ (k + 1)) • (Point.some P.1 P.2 hP : (VeluStrip.shortCurve A B).toAffine.Point) with
            | zero => rw [he] at hr; simp [VeluBridge.ptToOpt] at hr
            | some qx qy hq =>
              rw [he] at hr; simp only [VeluBridge.ptToOpt, Option.some.injEq] at hr
              have hqx : qx = Q.1 := congrArg Prod.fst hr
              have hqy : qy = 0 := (congrArg Prod.snd hr).trans hy
              subst hqx; subst hqy; exact hq
          have hQeq : (2 ^ (k + 1)) • (Point.some P.1 P.2 hP : (VeluStrip.shortCurve A B).toAffine.Point) =
              .some Q.1 0 hnsQ := by
            rw [VeluBridge.ratCurveNsmul_sound hP (2 ^ (k + 1))] at hr
            cases he : (2 ^ (k + 1)) • (Point.some P.1 P.2 hP : (VeluStrip.shortCurve A B).toAffine.Point) with
            | zero => rw [he] at hr; simp [VeluBridge.ptToOpt] at hr
            | some qx qy hq =>
              rw [he] at hr; simp only [VeluBridge.ptToOpt, Option.some.injEq] at hr
              have hqx : qx = Q.1 := congrArg Prod.fst hr
              have hqy : qy = 0 := (congrArg Prod.snd hr).trans hy
              subst hqx; subst hqy; rfl
          have hroot : Q.1 ^ 3 + A * Q.1 + B = 0 := by
            have heq := (VeluStrip.shortCurve_equation_iff ..).mp hnsQ.1
            unfold shortEq at heq; linarith
          have hne : P.1 ≠ Q.1 := fun hx => by
            have heq := (VeluStrip.shortCurve_equation_iff ..).mp hP.1
            unfold shortEq at heq; rw [hx] at heq
            have hPy : P.2 = 0 := by nlinarith
            have h2z : (2 : ℕ) • (Point.some P.1 P.2 hP : (VeluStrip.shortCurve A B).toAffine.Point) = 0 := by
              rw [two_nsmul]; exact Point.add_of_Y_eq rfl (by rw [VeluStrip.shortCurve_negY, hPy]; ring)
            have hd := Nat.le_of_dvd (by decide) (addOrderOf_dvd_of_nsmul_eq_zero h2z)
            rw [hordP] at hd
            have h4 : 4 ≤ 2 ^ (k + 2) := le_trans (by decide : 4 ≤ 2 ^ 2)
              (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
            exact absurd (le_trans h4 hd) (by decide)
          have hΔ1 := twoIso_disc_ne_zero hΔ hroot
          have hns1 := twoIso_ns_of_ne hΔ hroot ((VeluStrip.shortCurve_equation_iff ..).mp hP.1) hne
          have hord1 : addOrderOf (Point.some (twoIsoX A Q.1 P.1) (twoIsoY A Q.1 P.1 P.2) hns1 :
              (VeluStrip.shortCurve (twoIsoA A Q.1) (twoIsoB A B Q.1)).toAffine.Point) = 2 ^ (k + 1) := by
            have hpt : twoIsoPt hΔ hroot (.some P.1 P.2 hP) =
                .some (twoIsoX A Q.1 P.1) (twoIsoY A Q.1 P.1 P.2) hns1 := by
              unfold twoIsoPt; simp [hne]
            rw [← hpt]
            simpa using twoIsoPt_order_two_pow hΔ hroot (by omega : 2 ≤ k + 2) hordP ⟨hnsQ, hQeq⟩
          have hb : ((Q.2 == 0) && !(P.1 == Q.1)) = true := by simp [hy, hne]
          change (match VeluBridge.ratCurveNsmul A P (2 ^ (k + 1)) with
            | some Q => if (Q.2 == 0) && !(P.1 == Q.1) then
                twoIsoChainSafe (k + 1) (twoIsoA A Q.1) (twoIsoB A B Q.1)
                  (twoIsoX A Q.1 P.1, twoIsoY A Q.1 P.1 P.2) else none
            | none => none) = some (A', B')
          rw [hr]; change (if ((Q.2 == 0) && !(P.1 == Q.1)) = true then _ else none) = _
          rw [hb]; exact ih hΔ1 hns1 hch (fun _ => hord1)
        · simp [hy] at hch

private def optRatPairNone : Option (ℚ × ℚ) → Bool
  | none => true
  | some _ => false

private lemma cOptRatPairNone : Computable optRatPairNone :=
  (VeluBridge.cOptionCasesOn Computable.id (Computable.const true)
    (show Computable₂ (fun (_ : Option (ℚ × ℚ)) (_ : ℚ × ℚ) => false) from
      Computable.const false)).of_eq fun o => by cases o <;> rfl

private def twoIsoBase1 (t : ((ℚ × ℚ) × (ℚ × ℚ)) × Option (ℚ × ℚ)) : Option (ℚ × ℚ) :=
  match t.2 with
  | none => none
  | some Q => cond (Q.2 == 0) (some (twoIsoA t.1.1.1 Q.1, twoIsoB t.1.1.1 t.1.1.2 Q.1)) none

private lemma cTwoIsoBase1 : Computable twoIsoBase1 := by
  let T := (ℚ × ℚ) × (ℚ × ℚ)
  have hsome : Computable₂ (fun (t : T × Option (ℚ × ℚ)) (Q : ℚ × ℚ) =>
      cond (Q.2 == 0) (some (twoIsoA t.1.1.1 Q.1, twoIsoB t.1.1.1 t.1.1.2 Q.1)) none) := by
    have hcond : Computable (fun q : (T × Option (ℚ × ℚ)) × (ℚ × ℚ) => q.2.2 == 0) :=
      Primrec.beq.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const (0 : ℚ))
    have hAB : Computable (fun q : (T × Option (ℚ × ℚ)) × (ℚ × ℚ) => q.1.1.1) :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    have hx0 : Computable (fun q : (T × Option (ℚ × ℚ)) × (ℚ × ℚ) => q.2.1) :=
      Computable.fst.comp Computable.snd
    have hA' := cTwoIsoA.comp ((Computable.fst.comp hAB).pair hx0)
    have hB' := cTwoIsoB.comp (hAB.pair hx0)
    exact Computable.cond hcond (VeluBridge.cOptionSome.comp (hA'.pair hB')) (Computable.const none)
  exact (VeluBridge.cOptionCasesOn Computable.snd (Computable.const none) hsome).of_eq fun t => by
    cases h : t.2 <;> simp [twoIsoBase1, h, Bool.cond_eq_ite]

private abbrev NsmulArgT := (ℚ × (ℚ × ℚ)) × ℕ

private lemma cTwoIsoChainSafe_succ {k : ℕ}
    (ih : Computable (fun t : (ℚ × ℚ) × (ℚ × ℚ) => twoIsoChainSafe (k + 1) t.1.1 t.1.2 t.2)) :
    Computable (fun t : (ℚ × ℚ) × (ℚ × ℚ) => twoIsoChainSafe (k + 2) t.1.1 t.1.2 t.2) := by
  let T := (ℚ × ℚ) × (ℚ × ℚ)
  have hA : Computable (fun t : T => t.1.1) := Computable.fst.comp Computable.fst
  have hP : Computable (fun t : T => t.2) := Computable.snd
  have harg : Computable (fun t : T => ((t.1.1, t.2), (2 ^ (k + 1) : ℕ))) :=
    (hA.pair hP).pair (Computable.const (2 ^ (k + 1)))
  have hopt : Computable (fun t : T => VeluBridge.ratCurveNsmul t.1.1 t.2 (2 ^ (k + 1))) :=
    (Computable.comp
      (f := fun s : NsmulArgT => VeluBridge.ratCurveNsmul s.1.1 s.1.2 s.2)
      (g := fun t : T => ((t.1.1, t.2), (2 ^ (k + 1) : ℕ)))
      VeluBridge.cRatCurveNsmul harg).of_eq fun _ => rfl
  have hsome : Computable₂ (fun (t : T) (Q : ℚ × ℚ) =>
      cond ((Q.2 == 0) && !(t.2.1 == Q.1))
        (twoIsoChainSafe (k + 1) (twoIsoA t.1.1 Q.1) (twoIsoB t.1.1 t.1.2 Q.1)
          (twoIsoX t.1.1 Q.1 t.2.1, twoIsoY t.1.1 Q.1 t.2.1 t.2.2))
        none) := by
    have hAB : Computable (fun q : T × (ℚ × ℚ) => q.1.1) := Computable.fst.comp Computable.fst
    have hPt : Computable (fun q : T × (ℚ × ℚ) => q.1.2) := Computable.snd.comp Computable.fst
    have hx0 : Computable (fun q : T × (ℚ × ℚ) => q.2.1) := Computable.fst.comp Computable.snd
    have hc1 : Computable (fun q : T × (ℚ × ℚ) => q.2.2 == 0) :=
      Primrec.beq.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const (0 : ℚ))
    have hc2 : Computable (fun q : T × (ℚ × ℚ) => !(q.1.2.1 == q.2.1)) :=
      VeluBridge.cBoolNot.comp (Primrec.beq.to_comp.comp (Computable.fst.comp hPt) hx0)
    have hcond := VeluBridge.cBoolAnd.comp hc1 hc2
    have hAx0 := (Computable.fst.comp hAB).pair hx0
    have hA' := cTwoIsoA.comp hAx0
    have hB' := cTwoIsoB.comp (hAB.pair hx0)
    have hX' := cTwoIsoX.comp (hAx0.pair (Computable.fst.comp hPt))
    have hY' := cTwoIsoY.comp (hAx0.pair hPt)
    have hthen := ih.comp ((hA'.pair hB').pair (hX'.pair hY'))
    exact Computable.cond hcond hthen (Computable.const none)
  exact (VeluBridge.cOptionCasesOn hopt (Computable.const none) hsome).of_eq fun t => by
    dsimp only [twoIsoChainSafe]
    cases VeluBridge.ratCurveNsmul t.1.1 t.2 (2 ^ (k + 1)) with
    | none => rfl
    | some Q => simp [Bool.cond_eq_ite]

private lemma cTwoIsoChainSafe1 :
    Computable (fun t : (ℚ × ℚ) × (ℚ × ℚ) => twoIsoChainSafe 1 t.1.1 t.1.2 t.2) := by
  let T := (ℚ × ℚ) × (ℚ × ℚ)
  have hA : Computable (fun t : T => t.1.1) := Computable.fst.comp Computable.fst
  have hP : Computable (fun t : T => t.2) := Computable.snd
  have harg : Computable (fun t : T => ((t.1.1, t.2), (1 : ℕ))) :=
    (hA.pair hP).pair (Computable.const 1)
  have hopt : Computable (fun t : T => VeluBridge.ratCurveNsmul t.1.1 t.2 1) :=
    (Computable.comp
      (f := fun s : NsmulArgT => VeluBridge.ratCurveNsmul s.1.1 s.1.2 s.2)
      (g := fun t : T => ((t.1.1, t.2), (1 : ℕ)))
      VeluBridge.cRatCurveNsmul harg).of_eq fun _ => rfl
  exact (cTwoIsoBase1.comp (Computable.id.pair hopt)).of_eq fun t => by
    dsimp only [twoIsoBase1, twoIsoChainSafe]
    cases VeluBridge.ratCurveNsmul t.1.1 t.2 1 with
    | none => rfl
    | some Q => simp [Bool.cond_eq_ite]

private lemma cTwoIsoChainSafe : ∀ k : ℕ,
    Computable (fun t : (ℚ × ℚ) × (ℚ × ℚ) => twoIsoChainSafe k t.1.1 t.1.2 t.2)
  | 0 => VeluBridge.cOptionSome.comp Computable.fst
  | 1 => cTwoIsoChainSafe1
  | k + 2 => cTwoIsoChainSafe_succ (cTwoIsoChainSafe (k + 1))

lemma twoIsoChainSafe_sound
    (hAlgHomFin : ∀ {A₁ B₁ A₂ B₂ : ℚ}
      [(VeluStrip.shortCurve A₁ B₁).IsElliptic] [(VeluStrip.shortCurve A₂ B₂).IsElliptic],
      ((VeluStrip.shortCurve A₁ B₁).toAffine.FunctionField →ₐ[ℚ]
        (VeluStrip.shortCurve A₂ B₂).toAffine.FunctionField) →
      Finite (VeluStrip.shortCurve A₂ B₂).toAffine.Point →
      Finite (VeluStrip.shortCurve A₁ B₁).toAffine.Point)
    {k : ℕ} {A B A' B' : ℚ} {P : ℚ × ℚ}
    (hΔ : shortDisc A B ≠ 0)
    (hP : (VeluStrip.shortCurve A B).toAffine.Nonsingular P.1 P.2)
    (hch : twoIsoChainSafe k A B P = some (A', B')) :
    shortDisc A' B' ≠ 0 ∧
    (Finite (VeluStrip.shortCurve A B).toAffine.Point ↔
      Finite (VeluStrip.shortCurve A' B').toAffine.Point) := by
  induction k generalizing A B P with
  | zero =>
    simp only [twoIsoChainSafe, Option.some.injEq, Prod.mk.injEq] at hch
    rcases hch with ⟨rfl, rfl⟩; exact ⟨hΔ, Iff.rfl⟩
  | succ k ih =>
    cases k with
    | zero =>
      unfold twoIsoChainSafe at hch
      cases hr : VeluBridge.ratCurveNsmul A P 1 with
      | none => rw [hr] at hch; simp at hch
      | some Q =>
        rw [hr] at hch
        by_cases hy : Q.2 = 0
        · simp only [hy, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hch
          have hnsQ : (VeluStrip.shortCurve A B).toAffine.Nonsingular Q.1 Q.2 := by
            rw [VeluBridge.ratCurveNsmul_sound hP 1, one_nsmul] at hr
            simp only [VeluBridge.ptToOpt, Option.some.injEq] at hr
            rw [← hr]; exact hP
          have hroot : Q.1 ^ 3 + A * Q.1 + B = 0 := by
            have heq := (VeluStrip.shortCurve_equation_iff ..).mp hnsQ.1
            unfold shortEq at heq; rw [hy] at heq; linarith
          rcases hch with ⟨rfl, rfl⟩
          exact ⟨twoIso_disc_ne_zero hΔ hroot, twoIso_finite_iff hAlgHomFin hΔ hroot⟩
        · simp [hy] at hch
    | succ k =>
      unfold twoIsoChainSafe at hch
      cases hr : VeluBridge.ratCurveNsmul A P (2 ^ (k + 1)) with
      | none => rw [hr] at hch; simp at hch
      | some Q =>
        rw [hr] at hch
        by_cases hcond : Q.2 = 0 ∧ P.1 ≠ Q.1
        · have hb : ((Q.2 == 0) && !(P.1 == Q.1)) = true := by
            simp [hcond.1, hcond.2]
          change (if ((Q.2 == 0) && !(P.1 == Q.1)) = true then _ else none) = some (A', B') at hch
          rw [hb] at hch; simp only [↓reduceIte] at hch
          have hnsQ : (VeluStrip.shortCurve A B).toAffine.Nonsingular Q.1 Q.2 := by
            rw [VeluBridge.ratCurveNsmul_sound hP (2 ^ (k + 1))] at hr
            cases he : (2 ^ (k + 1)) • (Point.some P.1 P.2 hP : (VeluStrip.shortCurve A B).toAffine.Point) with
            | zero => rw [he] at hr; simp [VeluBridge.ptToOpt] at hr
            | some qx qy hq =>
              rw [he] at hr; simp only [VeluBridge.ptToOpt, Option.some.injEq] at hr
              rw [← hr]; exact hq
          have hroot : Q.1 ^ 3 + A * Q.1 + B = 0 := by
            have heq := (VeluStrip.shortCurve_equation_iff ..).mp hnsQ.1
            unfold shortEq at heq; rw [hcond.1] at heq; linarith
          have hΔ1 := twoIso_disc_ne_zero hΔ hroot
          have hiff1 := twoIso_finite_iff hAlgHomFin hΔ hroot
          have hns1 := twoIso_ns_of_ne hΔ hroot ((VeluStrip.shortCurve_equation_iff ..).mp hP.1) hcond.2
          have hih := @ih (twoIsoA A Q.1) (twoIsoB A B Q.1) (twoIsoX A Q.1 P.1, twoIsoY A Q.1 P.1 P.2) hΔ1 hns1 hch
          exact ⟨hih.1, hiff1.trans hih.2⟩
        · have hb : ((Q.2 == 0) && !(P.1 == Q.1)) = false := by
            by_cases hy : Q.2 = 0
            · have hx : P.1 = Q.1 := by tauto
              simp [hy, hx]
            · simp [hy]
          change (if ((Q.2 == 0) && !(P.1 == Q.1)) = true then _ else none) = some (A', B') at hch
          rw [hb] at hch; simp at hch

/-- General odd-prime `veluStep_spec` (`3 ≤ p`, matching `VeluBridge.veluStep_spec`). -/
lemma veluStep_spec_odd {A B x₀ y₀ : ℚ} {p : ℕ}
    (_hΔ : shortDisc A B ≠ 0) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hns : (VeluStrip.shortCurve A B).toAffine.Nonsingular x₀ y₀)
    (hord : addOrderOf (Point.some x₀ y₀ hns :
      (VeluStrip.shortCurve A B).toAffine.Point) = p) :
    let G := VeluKernel.ofCyclic
      (Point.some x₀ y₀ hns) p
      (hp.odd_of_ne_two (by omega)) (hord ▸ addOrderOf_nsmul_eq_zero _)
    VeluBridge.veluStep A B x₀ y₀ p = (veluA A G.pos, veluB A B G.pos) := by
  intro G
  let P : (VeluStrip.shortCurve A B).toAffine.Point := Point.some x₀ y₀ hns
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let m : ℕ := p / 2
  have hp_eq : p = 2 * m + 1 := by rcases hodd with ⟨k, rfl⟩; omega
  have hcyc_ne : ∀ j : ℕ, 0 < j → j < p → j • P ≠ 0 := fun j hj1 hj2 hz => by
    have hd := Nat.le_of_dvd hj1 (addOrderOf_dvd_of_nsmul_eq_zero hz)
    rw [hord] at hd; omega
  have hpos_mem : ∀ k : ℕ, k < m → ∃ Q : ℚ × ℚ,
      VeluBridge.ratCurveNsmul A (x₀, y₀) (k + 1) = some Q ∧
      ∃ h : (VeluStrip.shortCurve A B).toAffine.Nonsingular Q.1 Q.2,
        (k + 1) • P = Point.some Q.1 Q.2 h := by
    intro k hk
    rw [VeluBridge.ratCurveNsmul_sound hns (k + 1)]
    cases heq : (k + 1) • P with
    | zero => exact False.elim (hcyc_ne (k + 1) (by omega) (by omega) heq)
    | some x y h => exact ⟨(x, y), rfl, h, rfl⟩
  have hx_inj_k : ∀ k₁ k₂ : ℕ, k₁ < m → k₂ < m →
      ∀ (x₁ y₁ x₂ y₂ : ℚ) (h₁ : (VeluStrip.shortCurve A B).toAffine.Nonsingular x₁ y₁)
        (h₂ : (VeluStrip.shortCurve A B).toAffine.Nonsingular x₂ y₂),
      (k₁ + 1) • P = .some x₁ y₁ h₁ → (k₂ + 1) • P = .some x₂ y₂ h₂ →
      x₁ = x₂ → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ x₁ y₁ x₂ y₂ h₁ h₂ he₁ he₂ hxeq
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep (P := Point.some x₁ y₁ h₁)
        (Q := Point.some x₂ y₂ h₂) (by simp [Point.xRep_some, hxeq]) with he | he
    · rw [← he₁, ← he₂] at he
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hcyc_ne (k₂ - k₁) (by omega) (by omega) (by
          rw [show k₂ + 1 = (k₂ - k₁) + (k₁ + 1) by omega, add_nsmul] at he
          exact add_right_cancel (b := (k₁ + 1) • P) (by rw [zero_add]; simpa only [add_nsmul, one_nsmul] using he.symm))
      · exact hcyc_ne (k₁ - k₂) (by omega) (by omega) (by
          rw [show k₁ + 1 = (k₁ - k₂) + (k₂ + 1) by omega, add_nsmul] at he
          exact add_right_cancel (b := (k₂ + 1) • P) (by rw [zero_add]; simpa only [add_nsmul, one_nsmul] using he))
    · exfalso; rw [← he₁, ← he₂] at he
      exact hcyc_ne (k₁ + k₂ + 2) (by omega) (by omega) (by
        rw [show k₁ + k₂ + 2 = (k₁ + 1) + (k₂ + 1) by omega, add_nsmul, he, neg_add_cancel])
  let orb := VeluBridge.posOrbitList A (x₀, y₀) m
  have hnd : orb.Nodup := by
    change ((List.range m).filterMap fun k => VeluBridge.ratCurveNsmul A (x₀, y₀) (k + 1)).Nodup
    have haux : ∀ (l : List ℕ), l.Nodup → (∀ k ∈ l, k < m) →
        (l.filterMap (fun k => VeluBridge.ratCurveNsmul A (x₀, y₀) (k + 1))).Nodup := by
      intro l hl hlt
      induction l with
      | nil => simp
      | cons k ks ih =>
        rw [List.nodup_cons] at hl
        have hks := ih hl.2 (fun j hj => hlt j (List.mem_cons_of_mem k hj))
        simp only [List.filterMap_cons]
        obtain ⟨Qk, hQk, hkns, hkpk⟩ := hpos_mem k (hlt k List.mem_cons_self)
        rw [hQk]; dsimp only; rw [List.nodup_cons]; refine ⟨?_, hks⟩
        rw [List.mem_filterMap]; rintro ⟨j, hj, hQj⟩
        obtain ⟨Qj, hQj', hjns, hkpj⟩ := hpos_mem j (hlt j (List.mem_cons_of_mem k hj))
        rw [hQj'] at hQj
        have heqQ : Qj = Qk := Option.some.inj hQj
        have hkj := hx_inj_k j k (hlt j (List.mem_cons_of_mem k hj)) (hlt k List.mem_cons_self)
          Qj.1 Qj.2 Qk.1 Qk.2 hjns hkns hkpj hkpk (congrArg Prod.fst heqQ)
        subst hkj; exact hl.1 hj
    exact haux (List.range m) List.nodup_range (fun k hk => List.mem_range.mp hk)
  let G' : VeluKernel A B :=
    { grp := AddSubgroup.zmultiples P
      pts := (Finset.range p).image (fun k : ℕ => k • P)
      mem_pts := G.mem_pts
      pos := orb.toFinset
      pos_ns := fun Q hQ => by
        rw [List.mem_toFinset] at hQ
        rcases List.mem_filterMap.mp hQ with ⟨k, hk, hopt⟩
        obtain ⟨Q', hQ', hns', _⟩ := hpos_mem k (List.mem_range.mp hk)
        rw [hQ'] at hopt; rw [← Option.some.inj hopt]; exact hns'
      pos_y_ne := fun Q hQ hy => by
        rw [List.mem_toFinset] at hQ
        rcases List.mem_filterMap.mp hQ with ⟨k, hk, hopt⟩
        obtain ⟨Q', hQ', _, hkp⟩ := hpos_mem k (List.mem_range.mp hk)
        rw [hQ'] at hopt; have heq : Q' = Q := Option.some.inj hopt; subst heq
        have h2 : (2 * (k + 1)) • P = 0 := by
          rw [mul_nsmul', hkp, two_nsmul]
          exact Point.add_of_Y_eq rfl (by rw [VeluStrip.shortCurve_negY, hy, neg_zero])
        have hkm : k < m := List.mem_range.mp hk
        exact hcyc_ne (2 * (k + 1)) (by omega) (by omega) h2
      pos_x_inj := fun Q₁ hQ₁ Q₂ hQ₂ hx => by
        rw [List.mem_toFinset] at hQ₁ hQ₂
        rcases List.mem_filterMap.mp hQ₁ with ⟨k₁, hk₁, ho₁⟩
        rcases List.mem_filterMap.mp hQ₂ with ⟨k₂, hk₂, ho₂⟩
        obtain ⟨Q₁', hQ₁', hn₁, hkp₁⟩ := hpos_mem k₁ (List.mem_range.mp hk₁)
        obtain ⟨Q₂', hQ₂', hn₂, hkp₂⟩ := hpos_mem k₂ (List.mem_range.mp hk₂)
        rw [hQ₁'] at ho₁; rw [hQ₂'] at ho₂
        have e₁ := Option.some.inj ho₁; have e₂ := Option.some.inj ho₂; subst e₁; subst e₂
        have hk := hx_inj_k k₁ k₂ (List.mem_range.mp hk₁) (List.mem_range.mp hk₂)
          Q₁'.1 Q₁'.2 Q₂'.1 Q₂'.2 hn₁ hn₂ hkp₁ hkp₂ hx
        subst hk; rw [hQ₁'] at hQ₂'; exact Option.some.inj hQ₂'
      pos_mem_grp := fun Q hQ => by
        rw [List.mem_toFinset] at hQ
        rcases List.mem_filterMap.mp hQ with ⟨k, hk, hopt⟩
        obtain ⟨Q', hQ', _, hkp⟩ := hpos_mem k (List.mem_range.mp hk)
        rw [hQ'] at hopt; have heq : Q' = Q := Option.some.inj hopt; subst heq
        exact ⟨((k + 1 : ℕ) : ℤ), by change ((k + 1 : ℕ) : ℤ) • P = _; rw [natCast_zsmul, hkp]⟩
      grp_cover := fun R hR => by
        have hmem := (G.mem_pts R).mpr hR
        rcases Finset.mem_image.mp hmem with ⟨k, hk, rfl⟩
        have hkp : k < p := Finset.mem_range.mp hk
        by_cases hk0 : k = 0
        · subst hk0; exact Or.inl (zero_nsmul P)
        · right
          by_cases hle : k ≤ m
          · obtain ⟨Qk, hQk, hns', hkp'⟩ := hpos_mem (k - 1) (by omega)
            rw [show k - 1 + 1 = k by omega] at hQk hkp'
            refine ⟨Qk, List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨k - 1,
              List.mem_range.mpr (by omega), by rw [show k - 1 + 1 = k by omega, hQk]⟩),
              hns', Or.inl hkp'⟩
          · let k' := p - k
            obtain ⟨Qk, hQk, hns', hkp'⟩ := hpos_mem (k' - 1) (by omega)
            rw [show k' - 1 + 1 = k' by omega] at hQk hkp'
            have hneg : k • P = -Point.some Qk.1 Qk.2 hns' := eq_neg_of_add_eq_zero_left (by
              rw [← hkp', ← add_nsmul, show k + k' = p by omega, ← hord, addOrderOf_nsmul_eq_zero P])
            exact ⟨Qk, List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨k' - 1,
              List.mem_range.mpr (by omega), by rw [show k' - 1 + 1 = k' by omega, hQk]⟩),
              hns', Or.inr hneg⟩ }
  unfold VeluBridge.veluStep
  dsimp only
  rw [show p / 2 = m from rfl, VeluBridge.veluAq_eq_veluA A hnd, VeluBridge.veluBq_eq_veluB A B hnd]
  exact Prod.ext (veluA_eq_of_grp_eq G' G rfl) (veluB_eq_of_grp_eq G' G rfl)

/-! ## Section 3: Computable `stripNoMazur` & Exact `hstrip` Theorem -/

private def isOddPrimeB (p : ℕ) : Bool :=
  decide (3 ≤ p) && ((List.range p).all fun d => decide (d < 2 ∨ p % d ≠ 0))

private lemma isOddPrimeB_eq_true_iff (p : ℕ) :
    isOddPrimeB p = true ↔ p.Prime ∧ 3 ≤ p := by
  unfold isOddPrimeB
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hp3, hdiv⟩
    refine ⟨(Nat.prime_def_lt'.mpr ⟨by omega, fun d hd2 hdp => ?_⟩), hp3⟩
    have h := of_decide_eq_true (hdiv d (List.mem_range.mpr hdp))
    rcases h with hlt | hne
    · omega
    · intro hdvd; exact hne (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨hp, hp3⟩
    refine ⟨hp3, fun d hd => decide_eq_true ?_⟩
    by_cases hlt : d < 2
    · exact Or.inl hlt
    · right; intro hmod
      have hdp : d < p := List.mem_range.mp hd
      exact (Nat.prime_def_lt'.mp hp).2 d (by omega) hdp (Nat.dvd_of_mod_eq_zero hmod)

private def acceptDrop (v0 : ℕ) (opt : Option (ℚ × ℚ)) : Option (ℚ × ℚ) :=
  match opt with
  | none => none
  | some q => if !(shortDisc q.1 q.2 == 0) && decide (v5NegQ q.1 q.2 < v0) then some q else none

private def oddDropCands (A B : ℚ) (T : List (ℚ × ℚ)) (v0 : ℕ) : List (ℚ × ℚ) :=
  T.flatMap fun Q =>
    (List.range (T.length + 2)).filterMap fun p =>
      if isOddPrimeB p && (VeluBridge.ratCurveNsmul A Q p == none) then
        acceptDrop v0 (some (VeluBridge.veluStep A B Q.1 Q.2 p))
      else none

private def twoDropCands (A B : ℚ) (T : List (ℚ × ℚ)) (v0 : ℕ) : List (ℚ × ℚ) :=
  T.flatMap fun Q =>
    ([1, 3, 5] : List ℕ).filterMap fun k =>
      acceptDrop v0 (twoIsoChainSafe k A B Q)

def stripOneStepNoMazur (p : ℚ × ℚ) : ℚ × ℚ :=
  let T := (NagellLutz.shortTorsionList p.1 p.2).dedup
  if (T.map Prod.fst).dedup.length ≤ 15 then p
  else
    let v0 := v5NegQ p.1 p.2
    match (oddDropCands p.1 p.2 T v0 ++ twoDropCands p.1 p.2 T v0).head? with
    | some q => q
    | none => p

def stripIterNoMazur : ℕ → ℚ × ℚ → ℚ × ℚ
  | 0, p => p
  | k + 1, p => stripOneStepNoMazur (stripIterNoMazur k p)

def stripNoMazur (p : ℚ × ℚ) : ℚ × ℚ × List ℚ :=
  let q := stripIterNoMazur (v5NegQ p.1 p.2) p
  (q.1, q.2, ((NagellLutz.shortTorsionList q.1 q.2).dedup.map Prod.fst).dedup)

private lemma cIsOddPrimeB : Computable isOddPrimeB := by
  have hp3 : Primrec (fun p : ℕ => decide (3 ≤ p)) :=
    (Primrec.nat_le.comp (Primrec.const 3) Primrec.id).decide
  have hpred : Primrec₂ (fun p d : ℕ => decide (d < 2 ∨ p % d ≠ 0)) := by
    have h1 : Primrec (fun q : ℕ × ℕ => decide (q.2 < 2)) :=
      (Primrec.nat_lt.comp Primrec.snd (Primrec.const 2)).decide
    have h2 : Primrec (fun q : ℕ × ℕ => decide (q.1 % q.2 ≠ 0)) :=
      Primrec.not.comp ((Primrec.eq.comp Primrec.nat_mod (Primrec.const 0)).decide)
    exact (Primrec.or.comp h1 h2).of_eq fun q => by simp
  have hall : Primrec (fun p : ℕ => (List.range p).all fun d => decide (d < 2 ∨ p % d ≠ 0)) :=
    Primrec.list_all Primrec.list_range hpred
  exact (Primrec.and.comp hp3 hall).to_comp.of_eq fun _ => rfl

private lemma cAcceptDrop : Computable₂ acceptDrop := by
  have hsome : Computable₂ (fun (q : ℕ × Option (ℚ × ℚ)) (r : ℚ × ℚ) =>
      if !(shortDisc r.1 r.2 == 0) && decide (v5NegQ r.1 r.2 < q.1) then some r else none) := by
    have hc1 : Computable (fun t : (ℕ × Option (ℚ × ℚ)) × (ℚ × ℚ) => !(shortDisc t.2.1 t.2.2 == 0)) :=
      VeluBridge.cBoolNot.comp (Primrec.beq.to_comp.comp
        (cShortDisc.comp Computable.snd) (Computable.const (0 : ℚ)))
    have hc2 : Computable (fun t : (ℕ × Option (ℚ × ℚ)) × (ℚ × ℚ) => decide (v5NegQ t.2.1 t.2.2 < t.1.1)) :=
      Primrec.nat_lt.decide.to_comp.comp (cV5NegQ.comp Computable.snd) (Computable.fst.comp Computable.fst)
    exact (Computable.cond (VeluBridge.cBoolAnd.comp hc1 hc2)
      (VeluBridge.cOptionSome.comp Computable.snd) (Computable.const none)).of_eq fun t => by
        simp [Bool.cond_eq_ite]
  exact (VeluBridge.cOptionCasesOn Computable.snd (Computable.const none) hsome).of_eq fun q => by
    cases q.2 <;> rfl

private lemma cOddDropCands :
    Computable (fun s : (ℚ × ℚ) × (List (ℚ × ℚ) × ℕ) =>
      oddDropCands s.1.1 s.1.2 s.2.1 s.2.2) := by
  let S := (ℚ × ℚ) × (List (ℚ × ℚ) × ℕ)
  let X := (S × (ℚ × ℚ)) × ℕ
  have hinner : Computable₂ (fun (sq : S × (ℚ × ℚ)) (p : ℕ) =>
      cond (isOddPrimeB p && optRatPairNone (VeluBridge.ratCurveNsmul sq.1.1.1 sq.2 p))
        (acceptDrop sq.1.2.2 (some (VeluBridge.veluStep sq.1.1.1 sq.1.1.2 sq.2.1 sq.2.2 p)))
        none) := by
    have hAB : Computable (fun t : X => t.1.1.1) :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    have hQ : Computable (fun t : X => t.1.2) :=
      Computable.snd.comp Computable.fst
    have hp : Computable (fun t : X => t.2) := Computable.snd
    have hc1 := cIsOddPrimeB.comp hp
    have hnsArg : Computable (fun t : X => ((t.1.1.1.1, t.1.2), t.2)) :=
      ((Computable.fst.comp hAB).pair hQ).pair hp
    have hns : Computable (fun t : X => VeluBridge.ratCurveNsmul t.1.1.1.1 t.1.2 t.2) :=
      (Computable.comp
        (f := fun s : NsmulArgT => VeluBridge.ratCurveNsmul s.1.1 s.1.2 s.2)
        (g := fun t : X => ((t.1.1.1.1, t.1.2), t.2))
        VeluBridge.cRatCurveNsmul hnsArg).of_eq fun _ => rfl
    have hc2 := cOptRatPairNone.comp hns
    have hvsArg : Computable (fun t : X => ((t.1.1.1.1, t.1.1.1.2), (t.1.2, t.2))) :=
      hAB.pair (hQ.pair hp)
    have hvs : Computable (fun t : X => VeluBridge.veluStep t.1.1.1.1 t.1.1.1.2 t.1.2.1 t.1.2.2 t.2) :=
      (Computable.comp
        (f := fun s : (ℚ × ℚ) × (ℚ × ℚ) × ℕ => VeluBridge.veluStep s.1.1 s.1.2 s.2.1.1 s.2.1.2 s.2.2)
        (g := fun t : X => ((t.1.1.1.1, t.1.1.1.2), (t.1.2, t.2)))
        VeluBridge.veluStep_computable hvsArg).of_eq fun _ => rfl
    have hacc := cAcceptDrop.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
      (VeluBridge.cOptionSome.comp hvs)
    exact Computable.cond (VeluBridge.cBoolAnd.comp hc1 hc2) hacc (Computable.const none)
  have hinner' : Computable₂ (fun (sq : S × (ℚ × ℚ)) (p : ℕ) =>
      if isOddPrimeB p && (VeluBridge.ratCurveNsmul sq.1.1.1 sq.2 p == none) then
        acceptDrop sq.1.2.2 (some (VeluBridge.veluStep sq.1.1.1 sq.1.1.2 sq.2.1 sq.2.2 p))
      else none) := hinner.of_eq fun t => by
    cases h : VeluBridge.ratCurveNsmul t.1.1.1.1 t.1.2 t.2 <;> simp [optRatPairNone, h, Bool.cond_eq_ite]
  have hlenArg : Computable (fun sq : S × (ℚ × ℚ) => sq.1.2.1.length + 2) :=
    Primrec.succ.to_comp.comp (Primrec.succ.to_comp.comp
      (VeluBridge.cListLen.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))))
  have hrangeArg : Computable (fun sq : S × (ℚ × ℚ) => List.range (sq.1.2.1.length + 2)) :=
    VeluBridge.cListRange.comp hlenArg
  have hmid : Computable₂ (fun (s : S) (Q : ℚ × ℚ) =>
      (List.range (s.2.1.length + 2)).filterMap fun p =>
        if isOddPrimeB p && (VeluBridge.ratCurveNsmul s.1.1 Q p == none) then
          acceptDrop s.2.2 (some (VeluBridge.veluStep s.1.1 s.1.2 Q.1 Q.2 p))
        else none) :=
    VeluBridge.cListFilterMap hrangeArg hinner'
  have hstep : Computable₂ (fun (s : S) (p : (ℚ × ℚ) × List (ℚ × ℚ)) =>
      ((List.range (s.2.1.length + 2)).filterMap fun k =>
        if isOddPrimeB k && (VeluBridge.ratCurveNsmul s.1.1 p.1 k == none) then
          acceptDrop s.2.2 (some (VeluBridge.veluStep s.1.1 s.1.2 p.1.1 p.1.2 k))
        else none) ++ p.2) :=
    Computable.list_append.comp (hmid.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  exact (VeluBridge.cListFoldr (Computable.fst.comp Computable.snd) (Computable.const []) hstep).of_eq
    fun s => by
      unfold oddDropCands
      have haux : ∀ (l : List (ℚ × ℚ)) (N : ℕ),
          l.foldr (fun b c =>
            ((List.range N).filterMap fun k =>
              if isOddPrimeB k && (VeluBridge.ratCurveNsmul s.1.1 b k == none) then
                acceptDrop s.2.2 (some (VeluBridge.veluStep s.1.1 s.1.2 b.1 b.2 k))
              else none) ++ c) [] =
          l.flatMap fun Q =>
            (List.range N).filterMap fun p =>
              if isOddPrimeB p && (VeluBridge.ratCurveNsmul s.1.1 Q p == none) then
                acceptDrop s.2.2 (some (VeluBridge.veluStep s.1.1 s.1.2 Q.1 Q.2 p))
              else none := fun l N => by
        induction l with | nil => rfl | cons Q Qs ih => simp only [List.foldr_cons, List.flatMap_cons, ih]
      exact haux s.2.1 (s.2.1.length + 2)

private lemma cTwoDropCands :
    Computable (fun s : (ℚ × ℚ) × (List (ℚ × ℚ) × ℕ) =>
      twoDropCands s.1.1 s.1.2 s.2.1 s.2.2) := by
  let S := (ℚ × ℚ) × (List (ℚ × ℚ) × ℕ)
  let T := (ℚ × ℚ) × (ℚ × ℚ)
  have harg : Computable (fun t : S × (ℚ × ℚ) => (t.1.1, t.2)) :=
    (Computable.fst.comp Computable.fst).pair Computable.snd
  have hv0 : Computable (fun t : S × (ℚ × ℚ) => t.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have h1 : Computable (fun t : S × (ℚ × ℚ) => acceptDrop t.1.2.2 (twoIsoChainSafe 1 t.1.1.1 t.1.1.2 t.2)) :=
    cAcceptDrop.comp hv0
      ((Computable.comp (f := fun u : T => twoIsoChainSafe 1 u.1.1 u.1.2 u.2)
        (g := fun t : S × (ℚ × ℚ) => (t.1.1, t.2)) (cTwoIsoChainSafe 1) harg).of_eq fun _ => rfl)
  have h3 : Computable (fun t : S × (ℚ × ℚ) => acceptDrop t.1.2.2 (twoIsoChainSafe 3 t.1.1.1 t.1.1.2 t.2)) :=
    cAcceptDrop.comp hv0
      ((Computable.comp (f := fun u : T => twoIsoChainSafe 3 u.1.1 u.1.2 u.2)
        (g := fun t : S × (ℚ × ℚ) => (t.1.1, t.2)) (cTwoIsoChainSafe 3) harg).of_eq fun _ => rfl)
  have h5 : Computable (fun t : S × (ℚ × ℚ) => acceptDrop t.1.2.2 (twoIsoChainSafe 5 t.1.1.1 t.1.1.2 t.2)) :=
    cAcceptDrop.comp hv0
      ((Computable.comp (f := fun u : T => twoIsoChainSafe 5 u.1.1 u.1.2 u.2)
        (g := fun t : S × (ℚ × ℚ) => (t.1.1, t.2)) (cTwoIsoChainSafe 5) harg).of_eq fun _ => rfl)
  let optCons : Option (ℚ × ℚ) × List (ℚ × ℚ) → List (ℚ × ℚ) := fun t =>
    match t.1 with | none => t.2 | some x => x :: t.2
  have hconsFn : Computable₂ (fun (t : Option (ℚ × ℚ) × List (ℚ × ℚ)) (x : ℚ × ℚ) => x :: t.2) :=
    Computable.list_cons.comp Computable.snd (Computable.snd.comp Computable.fst)
  have hcons : Computable optCons :=
    (VeluBridge.cOptionCasesOn Computable.fst Computable.snd hconsFn).of_eq fun t => by
      cases h : t.1 <;> simp [optCons, h]
  have hstep : Computable₂ (fun (s : S) (Q : ℚ × ℚ) =>
      ([1, 3, 5] : List ℕ).filterMap fun k => acceptDrop s.2.2 (twoIsoChainSafe k s.1.1 s.1.2 Q)) := by
    have hc3 := hcons.comp (h5.pair (Computable.const ([] : List (ℚ × ℚ))))
    have hc2 := hcons.comp (h3.pair hc3)
    have hc1 := hcons.comp (h1.pair hc2)
    exact hc1.of_eq fun t => by
      simp only [List.filterMap_cons, List.filterMap_nil, optCons]
      cases acceptDrop t.1.2.2 (twoIsoChainSafe 1 t.1.1.1 t.1.1.2 t.2) <;>
      cases acceptDrop t.1.2.2 (twoIsoChainSafe 3 t.1.1.1 t.1.1.2 t.2) <;>
      cases acceptDrop t.1.2.2 (twoIsoChainSafe 5 t.1.1.1 t.1.1.2 t.2) <;> rfl
  have hfoldStep : Computable₂ (fun (s : S) (p : (ℚ × ℚ) × List (ℚ × ℚ)) =>
      (([1, 3, 5] : List ℕ).filterMap fun k => acceptDrop s.2.2 (twoIsoChainSafe k s.1.1 s.1.2 p.1)) ++ p.2) :=
    Computable.list_append.comp (hstep.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  exact (VeluBridge.cListFoldr (Computable.fst.comp Computable.snd) (Computable.const []) hfoldStep).of_eq
    fun s => by
      unfold twoDropCands
      induction s.2.1 with
      | nil => rfl
      | cons Q Qs ih => simp only [List.foldr_cons, List.flatMap_cons, ih]

private lemma cShortTorsDedup :
    Computable (fun p : ℚ × ℚ => (NagellLutz.shortTorsionList p.1 p.2).dedup) := by
  have hTraw : Computable (fun p : ℚ × ℚ => NagellLutz.shortTorsionList p.1 p.2) :=
    NagellLutz.computable_shortTorsionList.comp Computable.fst Computable.snd
  exact Computable.comp (f := List.dedup) (g := fun p : ℚ × ℚ => NagellLutz.shortTorsionList p.1 p.2)
    VeluBridge.cDedup hTraw

private lemma cShortXs :
    Computable (fun p : ℚ × ℚ => ((NagellLutz.shortTorsionList p.1 p.2).dedup.map Prod.fst).dedup) := by
  have hmapFst : Computable (fun l : List (ℚ × ℚ) => l.map Prod.fst) :=
    ((Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂).to_comp).of_eq fun _ => rfl
  have hmapped : Computable (fun p : ℚ × ℚ => (NagellLutz.shortTorsionList p.1 p.2).dedup.map Prod.fst) :=
    Computable.comp (f := List.map Prod.fst)
      (g := fun p : ℚ × ℚ => (NagellLutz.shortTorsionList p.1 p.2).dedup)
      hmapFst cShortTorsDedup
  exact Computable.comp (f := List.dedup)
    (g := fun p : ℚ × ℚ => (NagellLutz.shortTorsionList p.1 p.2).dedup.map Prod.fst)
    VeluBridge.cDedup hmapped

lemma cStripOneStepNoMazur : Computable stripOneStepNoMazur := by
  let S := (ℚ × ℚ) × (List (ℚ × ℚ) × ℕ)
  let Tfn : ℚ × ℚ → List (ℚ × ℚ) := fun p => (NagellLutz.shortTorsionList p.1 p.2).dedup
  have hlen : Computable (fun p : ℚ × ℚ => (Tfn p |>.map Prod.fst).dedup.length) :=
    Computable.comp (f := List.length) VeluBridge.cListLen cShortXs
  have hcond : Computable (fun p : ℚ × ℚ => decide ((Tfn p |>.map Prod.fst).dedup.length ≤ 15)) :=
    Primrec.nat_le.decide.to_comp.comp hlen (Computable.const 15)
  have hS : Computable (fun p : ℚ × ℚ => (p, (Tfn p, v5NegQ p.1 p.2))) :=
    Computable.id.pair (cShortTorsDedup.pair cV5NegQ)
  have hodd : Computable (fun p : ℚ × ℚ => oddDropCands p.1 p.2 (Tfn p) (v5NegQ p.1 p.2)) :=
    (Computable.comp (f := fun s : S => oddDropCands s.1.1 s.1.2 s.2.1 s.2.2)
      cOddDropCands hS).of_eq fun _ => rfl
  have htwo : Computable (fun p : ℚ × ℚ => twoDropCands p.1 p.2 (Tfn p) (v5NegQ p.1 p.2)) :=
    (Computable.comp (f := fun s : S => twoDropCands s.1.1 s.1.2 s.2.1 s.2.2)
      cTwoDropCands hS).of_eq fun _ => rfl
  have happ : Computable (fun p : ℚ × ℚ =>
      oddDropCands p.1 p.2 (Tfn p) (v5NegQ p.1 p.2) ++
      twoDropCands p.1 p.2 (Tfn p) (v5NegQ p.1 p.2)) :=
    Computable.list_append.comp hodd htwo
  have hhead : Computable (fun p : ℚ × ℚ =>
      (oddDropCands p.1 p.2 (Tfn p) (v5NegQ p.1 p.2) ++
       twoDropCands p.1 p.2 (Tfn p) (v5NegQ p.1 p.2)).head?) :=
    Computable.comp (f := List.head?) VeluBridge.cListHead? happ
  have hsomeId : Computable₂ (fun (_ : ℚ × ℚ) (q : ℚ × ℚ) => q) := Computable.snd
  have helse := VeluBridge.cOptionCasesOn hhead Computable.id hsomeId
  exact (Computable.cond hcond Computable.id helse).of_eq fun p => by
    dsimp only [stripOneStepNoMazur, Tfn]
    by_cases h : (((NagellLutz.shortTorsionList p.1 p.2).dedup.map Prod.fst).dedup.length ≤ 15)
    · simp [h]
    · simp only [decide_eq_false h, Bool.cond_false, ite_eq_right h]
      cases (oddDropCands p.1 p.2 (NagellLutz.shortTorsionList p.1 p.2).dedup (v5NegQ p.1 p.2) ++
        twoDropCands p.1 p.2 (NagellLutz.shortTorsionList p.1 p.2).dedup (v5NegQ p.1 p.2)).head? <;> rfl

lemma cStripNoMazur : Computable stripNoMazur := by
  have hstep : Computable₂ (fun (_ : ℕ × (ℚ × ℚ)) (u : ℕ × (ℚ × ℚ)) => stripOneStepNoMazur u.2) :=
    Computable.comp (f := stripOneStepNoMazur) (g := fun q : (ℕ × (ℚ × ℚ)) × (ℕ × (ℚ × ℚ)) => q.2.2)
      cStripOneStepNoMazur (Computable.snd.comp Computable.snd)
  have hiter : Computable (fun t : ℕ × (ℚ × ℚ) => stripIterNoMazur t.1 t.2) :=
    (Computable.nat_rec Computable.fst Computable.snd hstep).of_eq fun t => by
      induction t.1 with
      | zero => rfl
      | succ k ih =>
        change stripOneStepNoMazur (Nat.rec t.2 (fun _ acc => stripOneStepNoMazur acc) k) =
          stripOneStepNoMazur (stripIterNoMazur k t.2)
        rw [ih]
  have hq := hiter.comp (cV5NegQ.pair Computable.id)
  exact (Computable.fst.comp hq).pair ((Computable.snd.comp hq).pair (cShortXs.comp hq))

/-! ## Section 4: Main Mazur-Free `strip_to_16_no_mazur` Theorem -/

private def ptEquiv_eq {W₁ W₂ : WeierstrassCurve.Affine ℚ} (h : W₁ = W₂) :
    W₁.Point ≃+ W₂.Point := by
  cases h; exact AddEquiv.refl _

private lemma ptEquiv_eq_some {W₁ W₂ : WeierstrassCurve.Affine ℚ} (h : W₁ = W₂)
    (x y : ℚ) (hns : W₁.Nonsingular x y) :
    ptEquiv_eq h (.some x y hns) = .some x y (h ▸ hns) := by
  cases h; rfl

private lemma shortTorsion_card_ge_30 {A B : ℚ} (hΔ : shortDisc A B ≠ 0)
    (hlen : 16 ≤ ((NagellLutz.shortTorsionList A B).dedup.map Prod.fst).dedup.length) :
    30 ≤ (NagellLutz.shortTorsionList A B).dedup.length + 1 := by
  have : (VeluStrip.shortCurve A B).IsElliptic := (VeluBridge.shortDisc_ne_zero_iff_isElliptic A B).mp hΔ
  have : (NagellLutz.shortCurve A B).IsElliptic := (VeluBridge.shortDisc_ne_zero_iff_isElliptic A B).mp hΔ
  let T := (NagellLutz.shortTorsionList A B).dedup
  have h := xs_length_le_of_tors_card (A := A) (B := B) T (List.nodup_dedup _)
    (fun q hq => ((NagellLutz.mem_shortTorsionList_iff A B q.1 q.2).mp (List.mem_dedup.mp hq)).1)
    (fun q hq => by
      obtain ⟨hns, k, hk, h0⟩ := (NagellLutz.mem_shortTorsionList_iff A B q.1 q.2).mp (List.mem_dedup.mp hq)
      have hns_v : (VeluStrip.shortCurve A B).toAffine.Nonsingular q.1 q.2 := hns
      have hnsn_v : (VeluStrip.shortCurve A B).toAffine.Nonsingular q.1 (-q.2) := by
        have := ((VeluStrip.shortCurve A B).toAffine.nonsingular_neg q.1 q.2).mpr hns_v
        rwa [VeluStrip.shortCurve_negY] at this
      have hneg_eq : (Point.some q.1 (-q.2) hnsn_v : (VeluStrip.shortCurve A B).toAffine.Point) =
          -.some q.1 q.2 hns_v := by
        rw [Point.neg_some, Point.some.injEq]; exact ⟨rfl, by rw [VeluStrip.shortCurve_negY]⟩
      have h0_v : k • (Point.some q.1 q.2 hns_v : (VeluStrip.shortCurve A B).toAffine.Point) = 0 := h0
      exact List.mem_dedup.mpr ((NagellLutz.mem_shortTorsionList_iff A B q.1 (-q.2)).mpr
        ⟨hnsn_v, k, hk, by
          show k • (Point.some q.1 (-q.2) hnsn_v : (VeluStrip.shortCurve A B).toAffine.Point) = 0
          rw [hneg_eq, ← natCast_zsmul, zsmul_neg, natCast_zsmul, h0_v, neg_zero]⟩))
  dsimp only [T] at h; omega

open scoped Classical in
/-- Exact `hstrip` theorem required by `QueryReduction.hgen_of_strip` — ZERO Mazur imports! -/
theorem strip_to_16_no_mazur
    (hAlgHomFin : ∀ {A₁ B₁ A₂ B₂ : ℚ}
      [(VeluStrip.shortCurve A₁ B₁).IsElliptic] [(VeluStrip.shortCurve A₂ B₂).IsElliptic],
      ((VeluStrip.shortCurve A₁ B₁).toAffine.FunctionField →ₐ[ℚ]
        (VeluStrip.shortCurve A₂ B₂).toAffine.FunctionField) →
      Finite (VeluStrip.shortCurve A₂ B₂).toAffine.Point →
      Finite (VeluStrip.shortCurve A₁ B₁).toAffine.Point) :
    ∃ strip : ℚ × ℚ → ℚ × ℚ × List ℚ,
      Computable strip ∧
      ∀ (A B : ℚ), shortDisc A B ≠ 0 →
        let (A', B', xs) := strip (A, B)
        shortDisc A' B' ≠ 0 ∧
        (Finite (VeluStrip.shortCurve A B).toAffine.Point ↔
          Finite (VeluStrip.shortCurve A' B').toAffine.Point) ∧
        xs.Nodup ∧ xs.length ≤ 15 ∧
        ∀ (x y : ℚ) (hns : (VeluStrip.shortCurve A' B').toAffine.Nonsingular x y),
          (∃ n : ℕ, 0 < n ∧ n • (Point.some x y hns :
            (VeluStrip.shortCurve A' B').toAffine.Point) = 0) → x ∈ xs := by
  have hstep : ∀ (A B : ℚ) (hΔ : shortDisc A B ≠ 0)
      (hlen : 16 ≤ ((NagellLutz.shortTorsionList A B).dedup.map Prod.fst).dedup.length),
      let q := stripOneStepNoMazur (A, B)
      shortDisc q.1 q.2 ≠ 0 ∧
      (Finite (VeluStrip.shortCurve A B).toAffine.Point ↔
        Finite (VeluStrip.shortCurve q.1 q.2).toAffine.Point) ∧
      v5NegQ q.1 q.2 < v5NegQ A B := by
    intro A B hΔ hlen
    have : (VeluStrip.shortCurve A B).IsElliptic := (VeluBridge.shortDisc_ne_zero_iff_isElliptic A B).mp hΔ
    have : (NagellLutz.shortCurve A B).IsElliptic := (VeluBridge.shortDisc_ne_zero_iff_isElliptic A B).mp hΔ
    let T := (NagellLutz.shortTorsionList A B).dedup
    let v0 := v5NegQ A B
    have h30 : 30 ≤ T.length + 1 := shortTorsion_card_ge_30 hΔ hlen
    -- Obtain `5`-minimal integral model `(c, A₀, B₀)` and build matching torsion finset `T₀`.
    obtain ⟨c, A₀, B₀, hc, hA0, hB0, hmin⟩ := exists_five_minimal_int A B hΔ
    have hAff : (VeluStrip.shortCurve (c ^ 4 * A) (c ^ 6 * B)).toAffine =
        (intCurve A₀ B₀).toAffine := by
      change (VeluStrip.shortCurve (c ^ 4 * A) (c ^ 6 * B)).toAffine =
        (VeluStrip.shortCurve (A₀ : ℚ) (B₀ : ℚ)).toAffine
      rw [hA0, hB0]
    let e := (ptEquiv_eq hAff).toAddMonoidHom.comp (scalePt (A := A) (B := B) hc)
    have he_inj : Function.Injective e :=
      (ptEquiv_eq hAff).injective.comp (scalePt_injective (A := A) (B := B) hc)
    have he_surj : Function.Surjective e := fun P => by
      cases hQ : (ptEquiv_eq hAff).symm P with
      | zero =>
        refine ⟨0, ?_⟩
        rw [map_zero]
        exact ((ptEquiv_eq hAff).symm.injective (by rw [map_zero, hQ]; rfl)).symm
      | some u v hns =>
        have hns' : (VeluStrip.shortCurve A B).toAffine.Nonsingular (u / c ^ 2) (v / c ^ 3) := by
          rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
            (by rw [VeluStrip.shortCurve_Δ]; exact hΔ), VeluStrip.shortCurve_equation_iff]
          have heq := (VeluStrip.shortCurve_equation_iff ..).mp hns.1
          unfold shortEq at heq ⊢
          have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
          have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
          field_simp [hc2, hc3]; linear_combination heq
        refine ⟨.some (u / c ^ 2) (v / c ^ 3) hns', ?_⟩
        apply (ptEquiv_eq hAff).symm.injective
        change (ptEquiv_eq hAff).symm ((ptEquiv_eq hAff) (scalePt hc _)) = _
        rw [AddEquiv.symm_apply_apply, hQ]
        simp only [scalePt, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        congr 1 <;> field_simp [hc]
    let toInt : ℚ × ℚ → (intCurve A₀ B₀).Point := fun q =>
      if h : (VeluStrip.shortCurve A B).toAffine.Nonsingular q.1 q.2 then e (.some q.1 q.2 h) else 0
    let T₀ : Finset (intCurve A₀ B₀).Point := insert 0 (T.toFinset.image toInt)
    have hT₀_mem : ∀ P : (intCurve A₀ B₀).Point, (∃ k : ℕ, 0 < k ∧ k • P = 0) → P ∈ T₀ := by
      intro P ⟨k, hk, h0⟩
      obtain ⟨Q, rfl⟩ := he_surj P
      cases Q with
      | zero =>
        change e 0 ∈ T₀; rw [map_zero]; exact Finset.mem_insert_self _ _
      | some x y hns =>
        have hQt : k • (Point.some x y hns : (VeluStrip.shortCurve A B).toAffine.Point) = 0 :=
          he_inj (by rw [map_nsmul, h0, map_zero])
        have hm := (NagellLutz.mem_shortTorsionList_iff A B x y).mpr ⟨hns, k, hk, hQt⟩
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨(x, y), List.mem_toFinset.mpr (List.mem_dedup.mpr hm), dite_eq_left hns⟩)
    have hT₀_tors : ∀ P ∈ T₀, ∃ k : ℕ, 0 < k ∧ k • P = 0 := fun P hP => by
      rcases Finset.mem_insert.mp hP with rfl | hm
      · exact ⟨1, by decide, by simp⟩
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hns, k, hk, h0⟩ := (NagellLutz.mem_shortTorsionList_iff A B q.1 q.2).mp
          (List.mem_dedup.mp (List.mem_toFinset.mp hq))
        have hns_v : (VeluStrip.shortCurve A B).toAffine.Nonsingular q.1 q.2 := hns
        have h0_v : k • (Point.some q.1 q.2 hns_v : (VeluStrip.shortCurve A B).toAffine.Point) = 0 := h0
        refine ⟨k, hk, ?_⟩
        rw [show toInt q = e (.some q.1 q.2 hns_v) from dite_eq_left hns_v, ← map_nsmul, h0_v, map_zero]
    have hT₀_card : 30 ≤ T₀.card := by
      have hinj : Set.InjOn toInt (T.toFinset : Set (ℚ × ℚ)) := fun q₁ h₁ q₂ h₂ heq => by
        obtain ⟨hn1, _⟩ := (NagellLutz.mem_shortTorsionList_iff A B q₁.1 q₁.2).mp
          (List.mem_dedup.mp (List.mem_toFinset.mp h₁))
        obtain ⟨hn2, _⟩ := (NagellLutz.mem_shortTorsionList_iff A B q₂.1 q₂.2).mp
          (List.mem_dedup.mp (List.mem_toFinset.mp h₂))
        have hn1_v : (VeluStrip.shortCurve A B).toAffine.Nonsingular q₁.1 q₁.2 := hn1
        have hn2_v : (VeluStrip.shortCurve A B).toAffine.Nonsingular q₂.1 q₂.2 := hn2
        rw [show toInt q₁ = e (.some q₁.1 q₁.2 hn1_v) from dite_eq_left hn1_v,
          show toInt q₂ = e (.some q₂.1 q₂.2 hn2_v) from dite_eq_left hn2_v] at heq
        have hs := (Point.some.injEq ..).mp (he_inj heq)
        exact Prod.ext hs.1 hs.2
      have hnot0 : (0 : (intCurve A₀ B₀).Point) ∉ T.toFinset.image toInt := fun hm => by
        obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hm
        obtain ⟨hns, _⟩ := (NagellLutz.mem_shortTorsionList_iff A B q.1 q.2).mp
          (List.mem_dedup.mp (List.mem_toFinset.mp hq))
        have hns_v : (VeluStrip.shortCurve A B).toAffine.Nonsingular q.1 q.2 := hns
        rw [show toInt q = e (.some q.1 q.2 hns_v) from dite_eq_left hns_v] at heq
        exact Point.some_ne_zero hns_v (he_inj (by rw [heq, map_zero]))
      have hcard_eq : T₀.card = T.length + 1 := by
        rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injOn hinj,
          List.toFinset_card_of_nodup (List.nodup_dedup _)]
      omega
    -- Rule out good, additive, and non-split multiplicative reduction at `5`!
    have hdisc0_ne : 4 * A₀ ^ 3 + 27 * B₀ ^ 2 ≠ 0 := by
      have hΔ0 := (shortDisc_scale hc).mpr hΔ
      rw [hA0, hB0] at hΔ0
      intro h0; apply hΔ0; unfold shortDisc
      exact_mod_cast (by simp [h0] : (-16 : ℤ) * (4 * A₀ ^ 3 + 27 * B₀ ^ 2) = 0)
    have hdisc0_d1 : D5 1 (4 * A₀ ^ 3 + 27 * B₀ ^ 2) := by
      by_contra hgood
      have := good_at_5_card_le_11 hgood T₀ hT₀_tors; omega
    have hA0_ne : ¬ D5 1 A₀ := fun hA5 => by
      have hB5 : D5 1 B₀ := d5_one_of_sq (d5_cancel_left
        (⟨d5_zero_exp 27, by norm_num [D5]⟩ : V5Eq 0 27)
        (by simpa using d5_sub hdisc0_d1 (d5_mul (d5_zero_exp 4) (d5_of_le (j := 1) (by omega) (d5_pow hA5 3)))))
      have := additive_at_5_card_le_20 hA5 hB5 hmin T₀ hT₀_tors; omega
    have hB0_ne : ¬ D5 1 B₀ := fun hB5 => hA0_ne (by
      have h3 : D5 1 (A₀ ^ 3) := d5_cancel_left
        (⟨d5_zero_exp 4, by norm_num [D5]⟩ : V5Eq 0 4)
        (by simpa using d5_sub hdisc0_d1 (d5_mul (d5_zero_exp 27) (d5_of_le (j := 1) (by omega) (d5_pow hB5 2))))
      simpa [D5] using (show Prime (5 : ℤ) by norm_num).dvd_of_dvd_pow (by simpa [D5] using h3))
    obtain ⟨n, hn_v⟩ := v5Eq_of_ne_zero hdisc0_ne
    have hn1 : 1 ≤ n := by
      by_contra h0; have : n = 0 := by omega
      exact hn_v.2 (this ▸ hdisc0_d1)
    obtain ⟨r₀, c₀, hr0, he, hc0_eq, hc0⟩ := hensel_deriv_root hA0_ne hn1 hn_v
    have hsplit : ∃ α : ZMod 5, α ^ 2 = ((3 * r₀ : ℤ) : ZMod 5) := by
      by_contra hns; push Not at hns
      have := nonsplit_mult_card_le_12 hn1 hr0 he hc0_eq hc0 hns T₀ hT₀_tors; omega
    have hv0_eq : v0 = n := v5NegQ_of_mult hc hΔ hA0 hB0 hA0_ne hn_v
    -- Show candidate list is NONEMPTY (odd prime `p ≥ 3` OR `2`-group chain `k ∈ {1, 3, 5}`)!
    have hne_cands : (oddDropCands A B T v0 ++ twoDropCands A B T v0) ≠ [] := by
      by_cases hex_odd : ∃ P ∈ T₀, ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ addOrderOf P = p
      · obtain ⟨P₀, _, p, hp, hp3, hord0⟩ := hex_odd
        obtain ⟨Q, hQ_eq⟩ := he_surj P₀
        have hordQ : addOrderOf Q = p := by
          have := addOrderOf_injective e he_inj Q; rw [hQ_eq, hord0] at this; exact this.symm
        have hQ0 : Q ≠ 0 := fun h0 => by simp [h0] at hordQ; omega
        cases hQc : Q with
        | zero => exact absurd hQc hQ0
        | some x₀ y₀ hns =>
          rw [hQc] at hordQ
          have hmemT : (x₀, y₀) ∈ T := List.mem_dedup.mpr
            ((NagellLutz.mem_shortTorsionList_iff A B x₀ y₀).mpr
              ⟨hns, p, hp.pos, by rw [← hordQ]; exact addOrderOf_nsmul_eq_zero _⟩)
          have hp_le : p ≤ T.length + 1 := by
            have hinj_p : Function.Injective (fun i : Fin (p - 1) => ((i.val + 1) • (Point.some x₀ y₀ hns : (VeluStrip.shortCurve A B).toAffine.Point))) := by
              intro i j hij
              dsimp only at hij
              by_contra hne
              have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
              rcases lt_or_gt_of_ne hval with hlt | hgt
              · have h0 : (j.val - i.val) • (Point.some x₀ y₀ hns : (VeluStrip.shortCurve A B).toAffine.Point) = 0 := by
                  rw [show j.val + 1 = (j.val - i.val) + (i.val + 1) by omega, add_nsmul] at hij
                  exact add_right_cancel (b := (i.val + 1) • _) (by rw [zero_add]; simpa only [add_nsmul, one_nsmul] using hij.symm)
                have hd := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
                rw [hordQ] at hd; omega
              · have h0 : (i.val - j.val) • (Point.some x₀ y₀ hns : (VeluStrip.shortCurve A B).toAffine.Point) = 0 := by
                  rw [show i.val + 1 = (i.val - j.val) + (j.val + 1) by omega, add_nsmul] at hij
                  exact add_right_cancel (b := (j.val + 1) • _) (by rw [zero_add]; simpa only [add_nsmul, one_nsmul] using hij)
                have hd := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
                rw [hordQ] at hd; omega
            have hmaps_p : ∀ i : Fin (p - 1),
                ∃ q ∈ T, ∃ hq, (i.val + 1) • (Point.some x₀ y₀ hns : (VeluStrip.shortCurve A B).toAffine.Point) = .some q.1 q.2 hq := fun i => by
              cases he : (i.val + 1) • (Point.some x₀ y₀ hns : (VeluStrip.shortCurve A B).toAffine.Point) with
              | zero =>
                have hd := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero he)
                rw [hordQ] at hd; omega
              | some qx qy hq =>
                have hpp : p • (Point.some x₀ y₀ hns : (VeluStrip.shortCurve A B).toAffine.Point) = 0 := by
                  rw [← hordQ]; exact addOrderOf_nsmul_eq_zero _
                have hp_v : p • (Point.some qx qy hq : (VeluStrip.shortCurve A B).toAffine.Point) = 0 := by
                  rw [← he, ← mul_nsmul', mul_comm p _, mul_nsmul', hpp, nsmul_zero]
                have hm := (NagellLutz.mem_shortTorsionList_iff A B qx qy).mpr ⟨hq, p, hp.pos, hp_v⟩
                exact ⟨(qx, qy), List.mem_dedup.mpr hm, hq, rfl⟩
            let f : Fin (p - 1) → T.toFinset := fun i =>
              ⟨(hmaps_p i).choose, List.mem_toFinset.mpr (hmaps_p i).choose_spec.1⟩
            have hfinj : Function.Injective f := fun i j hij => hinj_p (by
              dsimp only
              have hi := (hmaps_p i).choose_spec.2.2
              have hj := (hmaps_p j).choose_spec.2.2
              have hqeq : (hmaps_p i).choose = (hmaps_p j).choose := congrArg Subtype.val hij
              rw [hi, hj]; simp only [hqeq])
            have hle := Fintype.card_le_of_injective f hfinj
            have hTlen : T.toFinset.card = T.length := List.toFinset_card_of_nodup (List.nodup_dedup _)
            rw [Fintype.card_fin, Fintype.card_coe, hTlen] at hle
            have hp1 : 1 ≤ p := hp.pos; omega
          let G := VeluKernel.ofCyclic (Point.some x₀ y₀ hns) p
            (hp.odd_of_ne_two (by omega)) (by rw [← hordQ]; exact addOrderOf_nsmul_eq_zero _)
          have hvs_eq := veluStep_spec_odd hΔ hp hp3 hns hordQ
          have hsplit_arg : ∃ r₀' : ℤ, ¬ D5 1 r₀' ∧ D5 1 (3 * r₀' ^ 2 + A₀) ∧
              D5 1 (r₀' ^ 3 + A₀ * r₀' + B₀) ∧ ∃ α : ZMod 5, α ^ 2 = ((3 * r₀' : ℤ) : ZMod 5) :=
            ⟨r₀, hr0, d5_of_le (by omega) he, by rw [← hc0_eq]; exact d5_of_le hn1 hc0.1, hsplit⟩
          have ⟨hvl, hvr, hvrel⟩ := velu_v5_j_step_split hA0_ne hB0_ne hn1 hn_v hsplit_arg
            hc hΔ hA0 hB0 p hp hp3 (Point.some x₀ y₀ hns) hordQ
          have hΔ' : shortDisc (veluA A G.pos) (veluB A B G.pos) ≠ 0 := velu_disc_ne_zero G hΔ
          have hlt : v5NegQ (veluA A G.pos) (veluB A B G.pos) < v0 := by
            have hj_ne : VeluBridge.shortJ A B ≠ 0 := fun h0 => by
              change padicValRat 5 (VeluBridge.shortJ A B) < 0 at hvl
              rw [h0, padicValRat.zero] at hvl; omega
            have hj'_ne : VeluBridge.shortJ (veluA A G.pos) (veluB A B G.pos) ≠ 0 := fun h0 => by
              change padicValRat 5 (VeluBridge.shortJ (veluA A G.pos) (veluB A B G.pos)) < 0 at hvr
              rw [h0, padicValRat.zero] at hvr; omega
            change v5RatNeg (VeluBridge.shortJ (veluA A G.pos) (veluB A B G.pos)) <
              v5RatNeg (VeluBridge.shortJ A B)
            rw [v5RatNeg_eq_padicValRat hj'_ne, v5RatNeg_eq_padicValRat hj_ne]
            have hvl_z : padicValRat 5 (VeluBridge.shortJ A B) < 0 := hvl
            have hvr_z : padicValRat 5 (VeluBridge.shortJ (veluA A G.pos) (veluB A B G.pos)) < 0 := hvr
            have hvrel_z : (p : ℤ) * padicValRat 5 (VeluBridge.shortJ (veluA A G.pos) (veluB A B G.pos)) =
                padicValRat 5 (VeluBridge.shortJ A B) := hvrel
            have hp_z : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
            have hlt_z : -padicValRat 5 (VeluBridge.shortJ (veluA A G.pos) (veluB A B G.pos)) <
                -padicValRat 5 (VeluBridge.shortJ A B) := by nlinarith
            exact (Int.toNat_lt (by omega : 0 ≤ -padicValRat 5 (VeluBridge.shortJ (veluA A G.pos) (veluB A B G.pos)))).mpr
              (by simpa [Int.toNat_of_nonneg (by omega : 0 ≤ -padicValRat 5 (VeluBridge.shortJ A B))] using hlt_z)
          have hmem_odd : (veluA A G.pos, veluB A B G.pos) ∈ oddDropCands A B T v0 := by
            unfold oddDropCands; rw [List.mem_flatMap]
            refine ⟨(x₀, y₀), hmemT, List.mem_filterMap.mpr ⟨p, List.mem_range.mpr (by omega), ?_⟩⟩
            have hns_none : VeluBridge.ratCurveNsmul A (x₀, y₀) p = none := by
              rw [VeluBridge.ratCurveNsmul_sound hns p, ← hordQ, addOrderOf_nsmul_eq_zero]; rfl
            simp only [(isOddPrimeB_eq_true_iff p).mpr ⟨hp, hp3⟩, hns_none, beq_self_eq_true,
              Bool.true_and, ↓reduceIte, hvs_eq, acceptDrop]
            change (if (!(shortDisc (veluA A G.pos) (veluB A B G.pos) == 0) &&
                decide (v5NegQ (veluA A G.pos) (veluB A B G.pos) < v0)) = true
                then some (veluA A G.pos, veluB A B G.pos) else none) = some (veluA A G.pos, veluB A B G.pos)
            rw [ite_eq_left (by simp [hΔ', hlt])]
          intro hnil; rw [List.append_eq_nil_iff] at hnil; rw [hnil.1] at hmem_odd; simp at hmem_odd
      · -- Every torsion point has `2`-power order ⇒ `twoIso_drop_of_two_group_ge_30`!
        have h2pow : ∀ P ∈ T₀, ∃ r : ℕ, addOrderOf P = 2 ^ r := fun P hP => by
          obtain ⟨k, hk, h0⟩ := hT₀_tors P hP
          have hne0 : addOrderOf P ≠ 0 := by
            have := addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, h0⟩); omega
          by_contra hnot
          have hex_p : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ addOrderOf P := by
            by_contra hno; push Not at hno
            refine hnot ⟨(addOrderOf P).factorization 2, ?_⟩
            have hprod : (addOrderOf P).factorization.prod (· ^ ·) = addOrderOf P :=
              Nat.prod_factorization_pow_eq_self hne0
            have hsub : (addOrderOf P).factorization.support ⊆ {2} := fun p hp =>
              Finset.mem_singleton.mpr (by
                by_contra hne
                have hpf : p ∈ (addOrderOf P).primeFactors := by rwa [← Nat.support_factorization]
                exact hno p (Nat.prime_of_mem_primeFactors hpf) hne (Nat.dvd_of_mem_primeFactors hpf))
            rw [Finsupp.prod] at hprod
            rw [Finset.prod_subset hsub (fun p _ hp => by
              rw [Finsupp.notMem_support_iff.mp hp, pow_zero]), Finset.prod_singleton] at hprod
            exact hprod.symm
          obtain ⟨p, hp, hp2, q, hq⟩ := hex_p
          have hord_q : addOrderOf (q • P) = p := by
            have hkill : p • (q • P) = 0 := by
              rw [← mul_nsmul', ← hq, addOrderOf_nsmul_eq_zero]
            have hne_q : q • P ≠ 0 := fun hz => by
              have hq_pos : 0 < q := by
                by_contra hq0
                have hq_eq : q = 0 := by omega
                rw [hq_eq, mul_zero] at hq
                exact hne0 hq
              have hd := Nat.le_of_dvd hq_pos (addOrderOf_dvd_of_nsmul_eq_zero hz)
              rw [hq] at hd; have := hp.two_le; nlinarith
            rcases (Nat.dvd_prime hp).mp (addOrderOf_dvd_of_nsmul_eq_zero hkill) with h1 | hp'
            · exfalso; apply hne_q
              have hz := addOrderOf_nsmul_eq_zero (q • P); rwa [h1, one_nsmul] at hz
            · exact hp'
          exact hex_odd ⟨q • P, hT₀_mem _ ⟨p, hp.pos, by rw [← hord_q]; exact addOrderOf_nsmul_eq_zero _⟩,
            p, hp, by have := hp.two_le; omega, hord_q⟩
        let M : MultFiveModel := ⟨A₀, B₀, r₀, c₀, n, hA0_ne, hB0_ne, hn1, hn_v, hr0, he, hc0_eq, hc0⟩
        obtain ⟨k, x₀, y₀, M', hk, ⟨hns0, hmem0, hord0⟩, hch0, hlt_n⟩ :=
          twoIso_drop_of_two_group_ge_30 M hsplit T₀ hT₀_mem hT₀_tors hT₀_card h2pow
        -- Map `(x₀, y₀)` back to `(x, y) := (x₀ / c^2, y₀ / c^3) ∈ T`!
        have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
        have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
        have hnsQ : (VeluStrip.shortCurve A B).toAffine.Nonsingular (x₀ / c ^ 2) (y₀ / c ^ 3) := by
          rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
            (by rw [VeluStrip.shortCurve_Δ]; exact hΔ), VeluStrip.shortCurve_equation_iff]
          have heq := (VeluStrip.shortCurve_equation_iff ..).mp hns0.1
          change shortEq (A₀ : ℚ) (B₀ : ℚ) x₀ y₀ at heq
          rw [← hA0, ← hB0] at heq; unfold shortEq at heq ⊢
          field_simp [hc2, hc3]; linear_combination heq
        have heq_e : e (.some (x₀ / c ^ 2) (y₀ / c ^ 3) hnsQ) = .some x₀ y₀ hns0 := by
          change (ptEquiv_eq hAff) (scalePt hc (.some (x₀ / c ^ 2) (y₀ / c ^ 3) hnsQ)) = _
          simp only [scalePt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ptEquiv_eq_some, Point.some.injEq]
          exact ⟨by field_simp [hc2], by field_simp [hc3]⟩
        have hQ_mem : (x₀ / c ^ 2, y₀ / c ^ 3) ∈ T := by
          obtain ⟨kt, hkt, h0⟩ := hT₀_tors _ hmem0
          have hkt_v : kt • (Point.some (x₀ / c ^ 2) (y₀ / c ^ 3) hnsQ :
              (VeluStrip.shortCurve A B).toAffine.Point) = 0 :=
            he_inj (by rw [map_nsmul, heq_e, h0, map_zero])
          exact List.mem_dedup.mpr ((NagellLutz.mem_shortTorsionList_iff A B _ _).mpr
            ⟨hnsQ, kt, hkt, hkt_v⟩)
        have hns0_s : (VeluStrip.shortCurve (A₀ : ℚ) (B₀ : ℚ)).toAffine.Nonsingular x₀ y₀ := hns0
        have hord_eq : 1 ≤ k →
            addOrderOf (Point.some x₀ y₀ hns0_s : (VeluStrip.shortCurve (A₀ : ℚ) (B₀ : ℚ)).toAffine.Point) = 2 ^ k := fun _ => hord0
        have hch_safe0 : twoIsoChainSafe k (A₀ : ℚ) (B₀ : ℚ) (x₀, y₀) = some ((M'.A : ℚ), (M'.B : ℚ)) :=
          twoIsoChainSafe_eq_of_chainQ M.hΔ hns0_s hch0 hord_eq
        have hch_safe : twoIsoChainSafe k A B (x₀ / c ^ 2, y₀ / c ^ 3) =
            some ((M'.A : ℚ) / c ^ 4, (M'.B : ℚ) / c ^ 6) := by
          have hs := twoIsoChainSafe_scale (k := k) (A := A) (B := B) hΔ hc (P := (x₀ / c ^ 2, y₀ / c ^ 3)) hnsQ
          dsimp only at hs
          have hx_s : c ^ 2 * (x₀ / c ^ 2) = x₀ := by field_simp [hc2]
          have hy_s : c ^ 3 * (y₀ / c ^ 3) = y₀ := by field_simp [hc3]
          rw [hx_s, hy_s, hA0, hB0, hch_safe0] at hs
          cases hq : twoIsoChainSafe k A B (x₀ / c ^ 2, y₀ / c ^ 3) with
          | none => rw [hq] at hs; simp only [Option.map_none] at hs; exact absurd hs (by simp)
          | some ab =>
            rw [hq] at hs
            have hab : (c ^ 4 * ab.1, c ^ 6 * ab.2) = ((M'.A : ℚ), (M'.B : ℚ)) :=
              Option.some.inj hs.symm
            have h1 : c ^ 4 * ab.1 = (M'.A : ℚ) := congrArg Prod.fst hab
            have h2 : c ^ 6 * ab.2 = (M'.B : ℚ) := congrArg Prod.snd hab
            have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
            have hc6 : c ^ 6 ≠ 0 := pow_ne_zero 6 hc
            exact congrArg some (Prod.ext (by field_simp [hc4]; linarith) (by field_simp [hc6]; linarith))
        have hΔ' : shortDisc ((M'.A : ℚ) / c ^ 4) ((M'.B : ℚ) / c ^ 6) ≠ 0 :=
          (shortDisc_scale hc).mp (by
            rw [show c ^ 4 * ((M'.A : ℚ) / c ^ 4) = (M'.A : ℚ) by field_simp [pow_ne_zero 4 hc],
              show c ^ 6 * ((M'.B : ℚ) / c ^ 6) = (M'.B : ℚ) by field_simp [pow_ne_zero 6 hc]]
            exact M'.hΔ)
        have hvn' : v5NegQ ((M'.A : ℚ) / c ^ 4) ((M'.B : ℚ) / c ^ 6) = M'.n :=
          v5NegQ_of_mult hc hΔ'
            (by field_simp [pow_ne_zero 4 hc]) (by field_simp [pow_ne_zero 6 hc]) M'.hA M'.hdisc
        have hmem_two : ((M'.A : ℚ) / c ^ 4, (M'.B : ℚ) / c ^ 6) ∈ twoDropCands A B T v0 := by
          unfold twoDropCands; rw [List.mem_flatMap]
          refine ⟨(x₀ / c ^ 2, y₀ / c ^ 3), hQ_mem, List.mem_filterMap.mpr ⟨k, ?_, ?_⟩⟩
          · rcases hk with rfl | rfl | rfl <;> decide
          · simp only [hch_safe, acceptDrop, beq_eq_false_iff_ne.mpr hΔ',
              Bool.not_false, Bool.true_and, decide_eq_true (show v5NegQ _ _ < v0 by rw [hvn', hv0_eq]; exact hlt_n),
              ↓reduceIte]
        intro hnil; rw [List.append_eq_nil_iff] at hnil; rw [hnil.2] at hmem_two; simp at hmem_two
    -- Unpack whichever candidate `q` sits at `head?`!
    cases hhd : (oddDropCands A B T v0 ++ twoDropCands A B T v0).head? with
    | none =>
      exact absurd (List.head?_eq_none_iff.mp hhd) hne_cands
    | some q =>
      have hstep_eq : stripOneStepNoMazur (A, B) = q := by
        unfold stripOneStepNoMazur
        have hnotle : ¬ (T.map Prod.fst).dedup.length ≤ 15 := by dsimp only [T]; omega
        change (if (T.map Prod.fst).dedup.length ≤ 15 then (A, B) else
          match (oddDropCands A B T v0 ++ twoDropCands A B T v0).head? with
          | some r => r | none => (A, B)) = q
        rw [ite_eq_right hnotle, hhd]
      have hmem := List.mem_of_mem_head? hhd
      rw [hstep_eq]
      rcases List.mem_append.mp hmem with hm_odd | hm_two
      · unfold oddDropCands at hm_odd
        rcases List.mem_flatMap.mp hm_odd with ⟨Q, hQT, hm_p⟩
        rcases List.mem_filterMap.mp hm_p with ⟨p, _, hp_opt⟩
        by_cases hb : (isOddPrimeB p && (VeluBridge.ratCurveNsmul A Q p == none)) = true
        · rw [ite_eq_left hb] at hp_opt
          obtain ⟨hbp, hzn⟩ := Bool.and_eq_true_iff.mp hb
          obtain ⟨hp, hp3⟩ := (isOddPrimeB_eq_true_iff p).mp hbp
          have hz : VeluBridge.ratCurveNsmul A Q p = none := beq_iff_eq.mp hzn
          obtain ⟨hns, _, _, _⟩ := (NagellLutz.mem_shortTorsionList_iff A B Q.1 Q.2).mp (List.mem_dedup.mp hQT)
          have hpP : p • (Point.some Q.1 Q.2 hns : (VeluStrip.shortCurve A B).toAffine.Point) = 0 := by
            rw [VeluBridge.ratCurveNsmul_sound hns p] at hz
            cases he : p • (Point.some Q.1 Q.2 hns : (VeluStrip.shortCurve A B).toAffine.Point) with
            | zero => rfl
            | some _ _ _ => rw [he] at hz; simp [VeluBridge.ptToOpt] at hz
          have hord : addOrderOf (Point.some Q.1 Q.2 hns : (VeluStrip.shortCurve A B).toAffine.Point) = p :=
            (hp.eq_one_or_self_of_dvd _ (addOrderOf_dvd_of_nsmul_eq_zero hpP)).resolve_left fun h1 =>
              Point.some_ne_zero hns (by rw [← one_nsmul (Point.some Q.1 Q.2 hns), ← h1]; exact addOrderOf_nsmul_eq_zero _)
          dsimp only [acceptDrop] at hp_opt
          by_cases hacc : (!(shortDisc (VeluBridge.veluStep A B Q.1 Q.2 p).1 (VeluBridge.veluStep A B Q.1 Q.2 p).2 == 0) &&
              decide (v5NegQ (VeluBridge.veluStep A B Q.1 Q.2 p).1 (VeluBridge.veluStep A B Q.1 Q.2 p).2 < v0)) = true
          · rw [ite_eq_left hacc] at hp_opt
            have hqeq : VeluBridge.veluStep A B Q.1 Q.2 p = q := Option.some.inj hp_opt
            obtain ⟨hΔb, hltb⟩ := Bool.and_eq_true_iff.mp hacc
            have hΔ' : shortDisc q.1 q.2 ≠ 0 := by
              rw [← hqeq]
              intro h0; rw [h0] at hΔb; simp at hΔb
            have hlt : v5NegQ q.1 q.2 < v0 := by rw [← hqeq]; exact of_decide_eq_true hltb
            let G := VeluKernel.ofCyclic (Point.some Q.1 Q.2 hns) p
              (hp.odd_of_ne_two (by omega)) hpP
            have hvs := veluStep_spec_odd hΔ hp hp3 hns hord
            have hq_velu : q = (veluA A G.pos, veluB A B G.pos) := hqeq.symm.trans hvs
            refine ⟨hΔ', ?_, hlt⟩
            rw [hq_velu]; exact VeluBridge.velu_finite_iff_of_algHom_finite hAlgHomFin hΔ G
          · rw [ite_eq_right hacc] at hp_opt; simp at hp_opt
        · rw [ite_eq_right hb] at hp_opt; simp at hp_opt
      · unfold twoDropCands at hm_two
        rcases List.mem_flatMap.mp hm_two with ⟨Q, hQT, hm_k⟩
        rcases List.mem_filterMap.mp hm_k with ⟨k, _, hk_opt⟩
        cases hch : twoIsoChainSafe k A B Q with
        | none => rw [hch] at hk_opt; simp [acceptDrop] at hk_opt
        | some r =>
          rw [hch] at hk_opt
          dsimp only [acceptDrop] at hk_opt
          by_cases hacc : (!(shortDisc r.1 r.2 == 0) && decide (v5NegQ r.1 r.2 < v0)) = true
          · rw [ite_eq_left hacc] at hk_opt
            have hrq : r = q := Option.some.inj hk_opt
            subst hrq
            obtain ⟨hns, _, _, _⟩ := (NagellLutz.mem_shortTorsionList_iff A B Q.1 Q.2).mp (List.mem_dedup.mp hQT)
            obtain ⟨_, hltb⟩ := Bool.and_eq_true_iff.mp hacc
            have ⟨hΔ', hiff⟩ := twoIsoChainSafe_sound hAlgHomFin hΔ hns hch
            exact ⟨hΔ', hiff, of_decide_eq_true hltb⟩
          · rw [ite_eq_right hacc] at hk_opt; simp at hk_opt
  have hiter : ∀ (k : ℕ) (p : ℚ × ℚ), shortDisc p.1 p.2 ≠ 0 → v5NegQ p.1 p.2 ≤ k →
      let q := stripIterNoMazur k p
      shortDisc q.1 q.2 ≠ 0 ∧
      (Finite (VeluStrip.shortCurve p.1 p.2).toAffine.Point ↔
        Finite (VeluStrip.shortCurve q.1 q.2).toAffine.Point) ∧
      ((NagellLutz.shortTorsionList q.1 q.2).dedup.map Prod.fst).dedup.length ≤ 15 := by
    intro k
    induction k with
    | zero =>
      intro p hΔ hv0
      change shortDisc p.1 p.2 ≠ 0 ∧ _ ∧ _
      refine ⟨hΔ, Iff.rfl, ?_⟩
      by_contra hgt; push Not at hgt
      have ⟨_, _, hlt⟩ := hstep p.1 p.2 hΔ hgt; omega
    | succ k ih =>
      intro p hΔ hv0
      by_cases hle : ((NagellLutz.shortTorsionList p.1 p.2).dedup.map Prod.fst).dedup.length ≤ 15
      · have hfix : stripIterNoMazur (k + 1) p = p := by
          have h1 : stripOneStepNoMazur p = p := by unfold stripOneStepNoMazur; simp [hle]
          have hall : ∀ j : ℕ, stripIterNoMazur j p = p := fun j => by
            induction j with | zero => rfl | succ j ij => change stripOneStepNoMazur _ = _; rw [ij, h1]
          exact hall (k + 1)
        dsimp only; rw [hfix]; exact ⟨hΔ, Iff.rfl, hle⟩
      · have ⟨hΔ', hiff', hlt⟩ := hstep p.1 p.2 hΔ (by omega)
        have hcomm : ∀ (j : ℕ) (q : ℚ × ℚ), stripIterNoMazur (j + 1) q = stripIterNoMazur j (stripOneStepNoMazur q) := fun j => by
          induction j with
          | zero => intro _; rfl
          | succ j ij => intro q; change stripOneStepNoMazur _ = stripOneStepNoMazur _; rw [ij q]
        dsimp only; rw [hcomm k p]
        have hlt' : v5NegQ (stripOneStepNoMazur p).1 (stripOneStepNoMazur p).2 < v5NegQ p.1 p.2 := hlt
        have ⟨hΔf, hifff, hlef⟩ := ih (stripOneStepNoMazur p) hΔ' (by omega)
        exact ⟨hΔf, hiff'.trans hifff, hlef⟩
  refine ⟨stripNoMazur, cStripNoMazur, fun A B hΔ => ?_⟩
  have ⟨hΔ', hiff', hle'⟩ := hiter (v5NegQ A B) (A, B) hΔ le_rfl
  dsimp only [stripNoMazur]
  refine ⟨hΔ', hiff', List.nodup_dedup _, hle', fun x y hns ht => ?_⟩
  have : (VeluStrip.shortCurve (stripIterNoMazur (v5NegQ A B) (A, B)).1
      (stripIterNoMazur (v5NegQ A B) (A, B)).2).IsElliptic :=
    (VeluBridge.shortDisc_ne_zero_iff_isElliptic _ _).mp hΔ'
  have : (NagellLutz.shortCurve (stripIterNoMazur (v5NegQ A B) (A, B)).1
      (stripIterNoMazur (v5NegQ A B) (A, B)).2).IsElliptic :=
    (VeluBridge.shortDisc_ne_zero_iff_isElliptic _ _).mp hΔ'
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨(x, y),
    List.mem_dedup.mpr ((NagellLutz.mem_shortTorsionList_iff _ _ x y).mpr ⟨hns, ht⟩), rfl⟩)

end CoreHilbert
