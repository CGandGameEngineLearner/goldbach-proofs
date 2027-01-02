-- Adapted from community proof Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.GL1PicardAndSUnits.
-- Source revision 320bd10fe89b69df796163865f1c9823acce835a, original SHA256 06b6b716b3a81aa480bce47e6b477f8dbe2a95b91cfc57bd8e5944c8e11e296d.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Degree
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.PicardFinite
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1LocalAndReduction

/-!
Global divisor finiteness, trivialization of `Pic(O_S)`, finite `Pic^0` exponent,
and the Dirichlet S-unit structure theorem + quotient cardinalities over global
function fields.
-/

namespace GL1PicardAndSUnits
noncomputable section

open LB4Liuxiv
open LB4Liuxiv.FunctionFieldIdeleTopology
open LB4Liuxiv.FunctionFieldIdeleDivisor
open LB4Liuxiv.FunctionFieldIdeleDegree
open LB4Liuxiv.FunctionFieldRiemannRochBounds
open LB4Liuxiv.FunctionFieldPrincipalDegree
open GL1LocalAndReduction

section CyclicHelper

/-- In any finite cyclic group `G` of order divisible by `m > 0`,
`Nat.card (G ⧸ (powMonoidHom m).range) = m`. -/
theorem cyclic_pow_quotient_card {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    {m : ℕ} (hm : 0 < m) (hdvd : m ∣ Nat.card G) :
    Nat.card (G ⧸ (powMonoidHom m : G →* G).range) = m := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨g, hg⟩ := (inferInstance : IsCyclic G)
  have hord : orderOf g = Nat.card G := by
    rw [← Nat.card_zpowers]
    have htop : Subgroup.zpowers g = ⊤ := by
      ext x
      simp only [Subgroup.mem_top, iff_true]
      obtain ⟨t, ht⟩ := hg x
      exact ⟨t, ht⟩
    rw [htop]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ Nat.card_pos)
  have hord_pos : 0 < orderOf g := hord ▸ Nat.card_pos
  have hex (x : G) : ∃ r : ℕ, r < orderOf g ∧ g ^ r = x := by
    obtain ⟨t, ht⟩ := hg x
    have ht' : g ^ t = x := ht
    have hnn := Int.emod_nonneg t (Int.natCast_ne_zero.mpr hord_pos.ne')
    have hlt := Int.emod_lt_of_pos t (Int.natCast_pos.mpr hord_pos)
    refine ⟨(t % (orderOf g : ℤ)).toNat, by omega, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_mod_orderOf, ht']
  have : NeZero m := ⟨hm.ne'⟩
  let e : ZMod m ≃ (powMonoidHom m : G →* G).ker :=
    { toFun := fun i => ⟨g ^ (q * i.val), by
        change (g ^ (q * i.val)) ^ m = 1
        rw [← pow_mul, show q * i.val * m = (m * q) * i.val by ring,
          pow_mul, ← hq, ← hord, pow_orderOf_eq_one, one_pow]⟩
      invFun := fun x => (((hex x.val).choose / q : ℕ) : ZMod m)
      left_inv := fun i => by
        dsimp only
        have hspec := (hex (g ^ (q * i.val))).choose_spec
        have hlt2 : q * i.val < orderOf g := by
          rw [hord, hq, mul_comm m q]
          exact Nat.mul_lt_mul_of_pos_left i.val_lt hq_pos
        have heq : (hex (g ^ (q * i.val))).choose = q * i.val := by
          have h2 := pow_eq_pow_iff_modEq.mp hspec.2
          rw [Nat.ModEq, Nat.mod_eq_of_lt hspec.1, Nat.mod_eq_of_lt hlt2] at h2
          exact h2
        rw [heq, Nat.mul_div_cancel_left _ hq_pos, ZMod.natCast_zmod_val]
      right_inv := fun x => by
        apply Subtype.ext
        dsimp only
        set r := (hex x.val).choose
        have hspec := (hex x.val).choose_spec
        have hdvd_r : orderOf g ∣ r * m :=
          orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hspec.2]; exact x.property)
        rw [hord, hq] at hdvd_r
        have hq_dvd : q ∣ r := (Nat.mul_dvd_mul_iff_right hm).mp (by rwa [mul_comm])
        have hlt_mq : r < m * q := by rw [← hq, ← hord]; exact hspec.1
        have hdiv_lt : r / q < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hlt_mq)
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt, Nat.mul_div_cancel' hq_dvd, hspec.2] }
  have hker_card : Nat.card (powMonoidHom m : G →* G).ker = m := by
    rw [← Nat.card_congr e, Nat.card_zmod]
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (powMonoidHom m : G →* G).range
  have hrange_card : Nat.card (powMonoidHom m : G →* G).range *
      Nat.card (powMonoidHom m : G →* G).ker = Nat.card G := by
    have hq1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (powMonoidHom m : G →* G).ker
    have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange (powMonoidHom m : G →* G)).toEquiv
    rw [← heq, ← hq1]
  rw [hker_card] at hrange_card
  have h2 : Nat.card (G ⧸ (powMonoidHom m : G →* G).range) *
      Nat.card (powMonoidHom m : G →* G).range =
      m * Nat.card (powMonoidHom m : G →* G).range := by
    rw [← hmul, ← hrange_card, mul_comm]
  exact Nat.mul_right_cancel Nat.card_pos h2

end CyclicHelper

section PicTrivialAndSUnits

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]

/-- Public finiteness of effective divisors of bounded degree. -/
theorem finite_effective_le_pub (h : IsGlobalFunctionField k F) (N : ℤ) :
    {E : GlobalFunctionFieldPlace k F →₀ ℤ | 0 ≤ E ∧ weighted E ≤ N}.Finite := by
  have hsingle (v : GlobalFunctionFieldPlace k F) (D : GlobalFunctionFieldPlace k F →₀ ℤ)
      (hD : 0 ≤ D) : (v.degree : ℤ) * D v ≤ weighted D := by
    by_cases hv : v ∈ D.support
    · rw [weighted_apply]
      exact Finset.single_le_sum (f := fun w => (w.degree : ℤ) * D w)
        (fun w _ => mul_nonneg (Int.natCast_nonneg _) (hD w)) hv
    · rw [Finsupp.notMem_support_iff.mp hv, mul_zero, weighted_apply]
      exact Finset.sum_nonneg fun w _ => mul_nonneg (Int.natCast_nonneg _) (hD w)
  have hdeg_bd (v : GlobalFunctionFieldPlace k F) (D : GlobalFunctionFieldPlace k F →₀ ℤ)
      (hD : 0 ≤ D) (hv : v ∈ D.support) : (v.degree : ℤ) ≤ weighted D := by
    have hp : 0 < D v := lt_of_le_of_ne (hD v) (Finsupp.mem_support_iff.mp hv).symm
    have hb := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hp) (Int.natCast_nonneg v.degree)
    rw [zero_add, mul_one] at hb
    exact hb.trans (hsingle v D hD)
  have hfin_deg (n : ℕ) : {w : GlobalFunctionFieldPlace k F | w.degree = n}.Finite := by
    by_cases hn : 0 < n
    · have : Finite k := h.1
      have hm : 1 < Nat.card k ^ n := one_lt_pow₀ Finite.one_lt_card hn.ne'
      have hx := parameter_transcendental k F h
      set x := algebraMap (RatFunc k) F RatFunc.X
      have hne : x ^ (Nat.card k ^ n) - x ≠ 0 := by
        intro he
        have he' : (Polynomial.X : Polynomial k) ^ (Nat.card k ^ n) = Polynomial.X := by
          apply transcendental_iff_injective.mp hx
          rw [Polynomial.aeval_X_pow, Polynomial.aeval_X]
          exact sub_eq_zero.mp he
        have hnd := congrArg Polynomial.natDegree he'
        rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hnd
        exact hm.ne' hnd
      refine ((finite_not_mem_valSubring h x hx.ne_zero).union
        (finite_valuation_ne_one h _ hne)).subset ?_
      intro w hw
      by_cases hg : x ∈ w.valSubring
      · refine Or.inr ?_
        change w.valSubring.valuation (x ^ (Nat.card k ^ n) - x) ≠ 1
        have hw' : w.degree = n := hw
        rw [← hw']
        have := finiteDimensional_residueField w h
        have : Finite w.residueField := Module.finite_of_finite k
        let _ := Fintype.ofFinite w.residueField
        have hc : Nat.card w.residueField = Nat.card k ^ w.degree :=
          Module.natCard_eq_pow_finrank (K := k)
        have hres : ∀ a : w.residueField, a ^ (Nat.card k ^ w.degree) = a := fun a => by
          rw [← hc, Nat.card_eq_fintype_card]; exact FiniteField.pow_card a
        have hlt : w.valSubring.valuation (x ^ (Nat.card k ^ w.degree) - x) < 1 := by
          let a : w.valSubring := ⟨x, hg⟩
          apply (w.valSubring.valuation_lt_one_iff (a ^ (Nat.card k ^ w.degree) - a)).mp
          apply (IsLocalRing.residue_eq_zero_iff _).mp
          rw [map_sub, map_pow, hres, sub_self]
        exact hlt.ne
      · exact Or.inl hg
    · refine Set.finite_empty.subset ?_
      intro w hw
      exact False.elim (hn ((show w.degree = n from hw) ▸ degree_pos w h))
  have hfin_le : {w : GlobalFunctionFieldPlace k F | w.degree ≤ N.toNat}.Finite := by
    refine ((Set.finite_Iic N.toNat).biUnion (fun i _ => hfin_deg i)).subset ?_
    intro w hw
    exact Set.mem_biUnion hw rfl
  let S := {w : GlobalFunctionFieldPlace k F | w.degree ≤ N.toNat}
  have : Finite S := hfin_le.to_subtype
  have hcoeff (v : GlobalFunctionFieldPlace k F) (D : GlobalFunctionFieldPlace k F →₀ ℤ)
      (hD : 0 ≤ D) : D v ≤ weighted D := by
    have hb := mul_le_mul_of_nonneg_right
      (show 1 ≤ (v.degree : ℤ) from Int.natCast_pos.mpr (degree_pos v h)) (hD v)
    rw [one_mul] at hb
    exact hb.trans (hsingle v D hD)
  refine Set.Finite.of_injOn (f := fun (E : GlobalFunctionFieldPlace k F →₀ ℤ) (i : S) => E i.val)
    ?_ ?_ (Set.Finite.pi (fun _ : S => Set.finite_Icc 0 N))
  · intro E he w _
    exact ⟨he.1 w.val, (hcoeff w.val E he.1).trans he.2⟩
  · intro E he B hb heq
    ext w
    by_cases hw : w ∈ S
    · exact congrFun heq ⟨w, hw⟩
    · have hz (D : GlobalFunctionFieldPlace k F →₀ ℤ) (hD : 0 ≤ D ∧ weighted D ≤ N) : D w = 0 := by
        apply Finsupp.notMem_support_iff.mp
        intro hm
        have hb' := (hdeg_bd w D hD.1 hm).trans hD.2
        apply hw
        change w.degree ≤ N.toNat
        omega
      rw [hz E he, hz B hb]

/-- For any finite set of places `S₀`, there exists a nonempty finite superset `S ⊇ S₀`
with trivial S-class group `Pic(O_S) = 0`: every divisor has a principal translate
supported in `S`. -/
theorem exists_trivial_pic_set (h : IsGlobalFunctionField k F)
    (S₀ : Finset (GlobalFunctionFieldPlace k F)) :
    ∃ S : Finset (GlobalFunctionFieldPlace k F),
      S.Nonempty ∧ S₀ ⊆ S ∧
      ∀ D : GlobalFunctionFieldPlace k F →₀ ℤ,
        ∃ x : Fˣ, ∀ v ∉ S, (D + divisor h (diagonalUnitsEmbedding h x)) v = 0 := by
  classical
  obtain ⟨C, hC0, hC⟩ := defect_bounded h
  obtain ⟨v₀⟩ := nonempty_place h
  have hd₀ : 0 < (v₀.degree : ℤ) := Int.natCast_pos.mpr (degree_pos v₀ h)
  let T : Set (GlobalFunctionFieldPlace k F →₀ ℤ) :=
    {E | 0 ≤ E ∧ weighted E ≤ C + (v₀.degree : ℤ)}
  have hT_fin : T.Finite := finite_effective_le_pub h (C + (v₀.degree : ℤ))
  let S : Finset (GlobalFunctionFieldPlace k F) :=
    S₀ ∪ {v₀} ∪ hT_fin.toFinset.biUnion Finsupp.support
  refine ⟨S, ⟨v₀, by simp [S]⟩, fun v hv => by simp [S, hv], fun D => ?_⟩
  let d : ℤ := v₀.degree
  let m : ℤ := (C - weighted D) / d + 1
  have hdiv : d * ((C - weighted D) / d) + (C - weighted D) % d = C - weighted D :=
    Int.mul_ediv_add_emod (C - weighted D) d
  have hm_lo : C ≤ weighted D + m * d := by
    have hrem_lt : (C - weighted D) % d < d := Int.emod_lt_of_pos _ hd₀
    have hm_mul : m * d = d * ((C - weighted D) / d) + d := by ring
    linarith
  have hm_hi : weighted D + m * d ≤ C + d := by
    have hrem_nn : 0 ≤ (C - weighted D) % d := Int.emod_nonneg _ hd₀.ne'
    have hm_mul : m * d = d * ((C - weighted D) / d) + d := by ring
    linarith
  let D' : GlobalFunctionFieldPlace k F →₀ ℤ := D + Finsupp.single v₀ m
  have hD'_w : weighted D' = weighted D + m * d := by
    rw [map_add, weighted_single]
    ring
  have hpos : 0 < ell h D' := by
    have hdef := hC D'
    rw [defect] at hdef
    omega
  have := space_finiteDimensional h D'
  have hne : space h D' ≠ ⊥ :=
    Submodule.nontrivial_iff_ne_bot.mp (Module.finrank_pos_iff.mp hpos)
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp hne
  let x : Fˣ := Units.mk0 a ha0
  let E : GlobalFunctionFieldPlace k F →₀ ℤ := D' + divisor h (diagonalUnitsEmbedding h x)
  have hE_nn : 0 ≤ E := (mem_space_unit h D' x).mp ha
  have hE_w : weighted E ≤ C + d := by
    change weighted (D' + divisor h (diagonalUnitsEmbedding h x)) ≤ C + d
    rw [map_add, show weighted (divisor h (diagonalUnitsEmbedding h x)) = 0 from degree_principal h x, add_zero, hD'_w]
    exact hm_hi
  have hE_mem : E ∈ hT_fin.toFinset := hT_fin.mem_toFinset.mpr ⟨hE_nn, hE_w⟩
  refine ⟨x, fun v hv => ?_⟩
  have hv_ne : v₀ ≠ v := fun he => hv (by simp [S, he])
  have hv_not_supp : v ∉ E.support := fun hs =>
    hv (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨E, hE_mem, hs⟩))
  have hEv : E v = 0 := Finsupp.notMem_support_iff.mp hv_not_supp
  have hs0 : Finsupp.single v₀ m v = 0 := by
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.mpr fun h => (hv_ne h).elim
  change D v + divisor h (diagonalUnitsEmbedding h x) v = 0
  have hEv' : D v + Finsupp.single v₀ m v + divisor h (diagonalUnitsEmbedding h x) v = 0 := hEv
  rw [hs0, add_zero] at hEv'
  exact hEv'

/-- Every global function field has finite degree-zero divisor class group, so
there exists a positive integer `N` annihilating every degree-zero divisor modulo
principal divisors. -/
theorem exists_pic_zero_exponent (h : IsGlobalFunctionField k F) :
    ∃ N : ℕ, 0 < N ∧ ∀ D : GlobalFunctionFieldPlace k F →₀ ℤ,
      weighted D = 0 → ∃ x : Fˣ, N • D = divisor h (diagonalUnitsEmbedding h x) := by
  classical
  obtain ⟨C, hC0, hC⟩ := defect_bounded h
  obtain ⟨v₀⟩ := nonempty_place h
  let D₀ : GlobalFunctionFieldPlace k F →₀ ℤ := Finsupp.single v₀ C
  have hD₀_w : C ≤ weighted D₀ := by
    rw [weighted_single]
    have hv : (1 : ℤ) ≤ (v₀.degree : ℤ) := Int.natCast_pos.mpr (degree_pos v₀ h)
    nlinarith
  let T : Set (GlobalFunctionFieldPlace k F →₀ ℤ) := {E | 0 ≤ E ∧ weighted E ≤ weighted D₀}
  have hT_fin : T.Finite := finite_effective_le_pub h (weighted D₀)
  let M : ℕ := hT_fin.toFinset.card
  have hrep (D : GlobalFunctionFieldPlace k F →₀ ℤ) (hD : weighted D = 0) :
      ∃ r : ℕ, 0 < r ∧ r ≤ M ∧ ∃ x : Fˣ, r • D = divisor h (diagonalUnitsEmbedding h x) := by
    have hstep (n : ℕ) : ∃ u : Fˣ, 0 ≤ (D₀ + n • D) + divisor h (diagonalUnitsEmbedding h u) := by
      have hpos : 0 < ell h (D₀ + n • D) := by
        have hdef := hC (D₀ + n • D)
        rw [defect, map_add, map_nsmul, nsmul_eq_mul, hD, mul_zero, add_zero] at hdef
        omega
      have := space_finiteDimensional h (D₀ + n • D)
      have hne : space h (D₀ + n • D) ≠ ⊥ :=
        Submodule.nontrivial_iff_ne_bot.mp (Module.finrank_pos_iff.mp hpos)
      obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp hne
      exact ⟨Units.mk0 a ha0, (mem_space_unit h _ (Units.mk0 a ha0)).mp ha⟩
    choose u hu using hstep
    let f : Fin (M + 1) → hT_fin.toFinset := fun n =>
      ⟨(D₀ + n.val • D) + divisor h (diagonalUnitsEmbedding h (u n.val)),
        hT_fin.mem_toFinset.mpr ⟨hu n.val, by
          rw [map_add, map_add, map_nsmul, nsmul_eq_mul, hD, mul_zero, add_zero,
            show weighted (divisor h (diagonalUnitsEmbedding h (u n.val))) = 0 from degree_principal h _, add_zero]⟩⟩
    have hcard_lt : Fintype.card hT_fin.toFinset < Fintype.card (Fin (M + 1)) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      omega
    obtain ⟨n₁, n₂, hne, heq_sub⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
    have heq : (D₀ + n₁.val • D) + divisor h (diagonalUnitsEmbedding h (u n₁.val)) =
        (D₀ + n₂.val • D) + divisor h (diagonalUnitsEmbedding h (u n₂.val)) :=
      congrArg Subtype.val heq_sub
    have hsub (a b : ℕ) (hab : a < b) (hbM : b ≤ M)
        (he : (D₀ + a • D) + divisor h (diagonalUnitsEmbedding h (u a)) =
          (D₀ + b • D) + divisor h (diagonalUnitsEmbedding h (u b))) :
        ∃ r : ℕ, 0 < r ∧ r ≤ M ∧ ∃ x : Fˣ, r • D = divisor h (diagonalUnitsEmbedding h x) := by
      refine ⟨b - a, Nat.sub_pos_of_lt hab, by omega, u a * (u b)⁻¹, ?_⟩
      rw [map_mul, map_inv, divisor_mul, divisor_inv]
      ext v
      have hv := DFunLike.congr_fun he v
      have hba : (b : ℤ) - (a : ℤ) = ((b - a : ℕ) : ℤ) := by omega
      simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, nsmul_eq_mul] at hv ⊢
      have : ((b - a : ℕ) : ℤ) * D v = (b : ℤ) * D v - (a : ℤ) * D v := by rw [← hba]; ring
      linarith
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hsub n₁.val n₂.val hlt (Nat.le_of_lt_succ n₂.isLt) heq
    · exact hsub n₂.val n₁.val hgt (Nat.le_of_lt_succ n₁.isLt) heq.symm
  refine ⟨Nat.factorial M, Nat.factorial_pos M, fun D hD => ?_⟩
  obtain ⟨r, hr0, hrM, x, hx⟩ := hrep D hD
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hr0 hrM
  refine ⟨x ^ q, ?_⟩
  rw [hq, mul_comm, mul_smul, hx, map_pow]
  have hpow (a : (FunctionFieldAdeleRing k F)ˣ) (n : ℕ) : divisor h (a ^ n) = n • divisor h a := by
    induction n with
    | zero => rw [pow_zero, divisor_one, zero_smul]
    | succ n ih => rw [pow_succ, divisor_mul, ih, succ_nsmul]
  rw [hpow]

/-- The subgroup of `S`-units in `Fˣ`: elements with zero valuation outside `S`. -/
def sUnits (h : IsGlobalFunctionField k F) (S : Finset (GlobalFunctionFieldPlace k F)) :
    Subgroup Fˣ where
  carrier := {x : Fˣ | ∀ v ∉ S, divisor h (diagonalUnitsEmbedding h x) v = 0}
  mul_mem' {x y} hx hy v hv := by
    rw [map_mul, divisor_mul, Finsupp.add_apply, hx v hv, hy v hv, add_zero]
  one_mem' v _ := by rw [map_one, divisor_one, Finsupp.zero_apply]
  inv_mem' {x} hx v hv := by
    rw [map_inv, divisor_inv, Finsupp.neg_apply, hx v hv, neg_zero]

/-- Constant units embed into `sUnits h S` and equal the kernel of the divisor map. -/
theorem divisor_eq_zero_iff_mem_const (h : IsGlobalFunctionField k F) (x : Fˣ) :
    (∀ v : GlobalFunctionFieldPlace k F, divisor h (diagonalUnitsEmbedding h x) v = 0) ↔
      ∃ c : kˣ, algebraMap k F c.val = x.val := by
  constructor
  · intro hx
    have halg : IsAlgebraic k x.val := by
      by_contra htr
      have htr' : Transcendental k x.val := htr
      have : FunctionField k F := h.2.2.1
      have : IsScalarTower k (RatFunc k) F := h.2.1
      have := FunctionField.finiteDimensional_of_adjoin_transcendental htr'
      have hpos : 0 < Module.finrank (IntermediateField.adjoin k {x.val}) F := Module.finrank_pos
      have hpole := pole_lower_bound h x htr'
      have hP0 : (-divisor h (diagonalUnitsEmbedding h x) ⊔ 0) = 0 := by
        ext v; simp [hx v]
      rw [hP0, map_zero] at hpole
      omega
    obtain ⟨c, hc⟩ := h.2.2.2 x.val halg
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hc
      exact x.ne_zero hc.symm
    exact ⟨Units.mk0 c hc0, hc⟩
  · rintro ⟨c, hc⟩ v
    rw [divisor_apply, ordAt_eq_zero_iff]
    have hval1 : v.valSubring.valuation x.val = 1 := by
      rw [← hc]
      exact v.isTrivialOn.eq_one c.val c.ne_zero
    have hval1_inv : v.valSubring.valuation x.inv = 1 := by
      have : x.val * x.inv = 1 := x.mul_inv
      have h1 := congrArg v.valSubring.valuation this
      rw [map_mul, map_one, hval1, one_mul] at h1
      exact h1
    refine ⟨(v.mem_localIntegers_iff x.val).mpr ((v.valSubring.valuation_le_one_iff _).mp hval1.le),
      (v.mem_localIntegers_iff x.inv).mpr ((v.valSubring.valuation_le_one_iff _).mp hval1_inv.le)⟩

/-- Dirichlet S-unit structure theorem for global function fields:
`sUnits h S ≃* kˣ × Multiplicative (Fin (S.card - 1) → ℤ)` for any nonempty finite `S`. -/
theorem sUnits_mulEquiv (h : IsGlobalFunctionField k F)
    (S : Finset (GlobalFunctionFieldPlace k F)) (hS : S.Nonempty) :
    Nonempty (sUnits h S ≃* kˣ × Multiplicative (Fin (S.card - 1) → ℤ)) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hS
  let S' : Finset (GlobalFunctionFieldPlace k F) := S.erase v₀
  have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hv₀
  let φ : sUnits h S →* Multiplicative (S' → ℤ) :=
    { toFun := fun u => Multiplicative.ofAdd (fun w : S' =>
        divisor h (diagonalUnitsEmbedding h u.val) w.val)
      map_one' := by
        apply Multiplicative.toAdd.injective
        ext w
        simp [divisor_one]
      map_mul' := fun u₁ u₂ => by
        apply Multiplicative.toAdd.injective
        ext w
        simp [map_mul, divisor_mul] }
  let M : Submodule ℤ (S' → ℤ) :=
    { carrier := {d | ∃ u : sUnits h S, Multiplicative.toAdd (φ u) = d}, add_mem' := by
        rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
        exact ⟨u₁ * u₂, by simp [map_mul]⟩
      zero_mem' := ⟨1, by simp⟩
      smul_mem' := by
        rintro n _ ⟨u, rfl⟩
        refine ⟨u ^ n, ?_⟩
        rw [map_zpow, toAdd_zpow] }
  obtain ⟨N, hN_pos, hN⟩ := exists_pic_zero_exponent h
  let d₀ : ℕ := v₀.degree
  have hd₀_pos : 0 < d₀ := degree_pos v₀ h
  let N₁ : ℕ := N * d₀
  have hN₁_pos : 0 < N₁ := Nat.mul_pos hN_pos hd₀_pos
  have hN₁_mem (c : S' → ℤ) : (N₁ : ℤ) • c ∈ M := by
    have hfs_apply : ∀ (T : Finset S') (f : S' → GlobalFunctionFieldPlace k F →₀ ℤ)
        (v : GlobalFunctionFieldPlace k F), (∑ w ∈ T, f w) v = ∑ w ∈ T, f w v := by
      intro T f v
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha _ => simp [Finset.sum_insert ha]
    let D : GlobalFunctionFieldPlace k F →₀ ℤ :=
      (∑ w : S', Finsupp.single w.val ((d₀ : ℤ) * c w)) -
        Finsupp.single v₀ (∑ w : S', (w.val.degree : ℤ) * c w)
    have hD_deg : weighted D = 0 := by
      simp only [D, map_sub, map_sum, weighted_single]
      have hsum : ∑ w : S', (w.val.degree : ℤ) * ((d₀ : ℤ) * c w) =
          (d₀ : ℤ) * ∑ w : S', (w.val.degree : ℤ) * c w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
      rw [hsum]
      ring
    obtain ⟨x, hx⟩ := hN D hD_deg
    have hx_mem : x ∈ sUnits h S := by
      intro v hv
      have hDv : D v = 0 := by
        have hv0 : v₀ ≠ v := fun he => hv (he ▸ hv₀)
        change (∑ w : S', Finsupp.single w.val ((d₀ : ℤ) * c w)) v -
          Finsupp.single v₀ (∑ w : S', (w.val.degree : ℤ) * c w) v = 0
        rw [hfs_apply, Finsupp.single_apply, ite_eq_right_iff.mpr fun h => (hv0 h).elim, sub_zero]
        apply Finset.sum_eq_zero
        intro w _
        have hne : w.val ≠ v := fun he => hv (he ▸ Finset.mem_of_mem_erase w.property)
        rw [Finsupp.single_apply]
        exact ite_eq_right_iff.mpr fun h => (hne h).elim
      have hxv := DFunLike.congr_fun hx v
      rw [Finsupp.smul_apply, hDv, smul_zero] at hxv
      exact hxv.symm
    refine ⟨⟨x, hx_mem⟩, ?_⟩
    ext w
    change divisor h (diagonalUnitsEmbedding h x) w.val = (N₁ : ℤ) * c w
    rw [← hx, Finsupp.smul_apply, nsmul_eq_mul]
    have hDw : D w.val = (d₀ : ℤ) * c w := by
      have hw0 : v₀ ≠ w.val := (Finset.ne_of_mem_erase w.property).symm
      change (∑ w' : S', Finsupp.single w'.val ((d₀ : ℤ) * c w')) w.val -
        Finsupp.single v₀ (∑ w' : S', (w'.val.degree : ℤ) * c w') w.val = (d₀ : ℤ) * c w
      rw [hfs_apply, Finsupp.single_apply, ite_eq_right_iff.mpr fun h => (hw0 h).elim, sub_zero,
        Finset.sum_eq_single w]
      · exact Finsupp.single_eq_same
      · intro w' _ hne
        rw [Finsupp.single_apply]
        exact ite_eq_right_iff.mpr fun he => (hne (Subtype.ext he)).elim
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hDw]
    push_cast [N₁]
    ring
  have : Module.Finite ℤ M := inferInstance
  have : Module.IsTorsionFree ℤ M := inferInstance
  have : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  have hle : Module.finrank ℤ M ≤ Fintype.card S' := by
    have h1 := LinearMap.finrank_le_finrank_of_injective M.subtype_injective
    simpa [Module.finrank_pi] using h1
  have hge : Fintype.card S' ≤ Module.finrank ℤ M := by
    let g : (S' → ℤ) →ₗ[ℤ] M :=
      { toFun := fun c => ⟨(N₁ : ℤ) • c, hN₁_mem c⟩
        map_add' := fun c₁ c₂ => Subtype.ext (smul_add _ _ _)
        map_smul' := fun r c => Subtype.ext (smul_comm r (N₁ : ℤ) c).symm }
    have hg_inj : Function.Injective g := by
      intro c₁ c₂ he
      ext w
      have hw := congrFun (congrArg Subtype.val he) w
      change (N₁ : ℤ) * c₁ w = (N₁ : ℤ) * c₂ w at hw
      exact mul_left_cancel₀ (by exact_mod_cast hN₁_pos.ne') hw
    have h1 := LinearMap.finrank_le_finrank_of_injective hg_inj
    simpa [Module.finrank_pi] using h1
  have hrank : Module.finrank ℤ M = S.card - 1 := by
    have heq : Module.finrank ℤ M = Fintype.card S' := le_antisymm hle hge
    rw [heq, Fintype.card_coe, hS'_card]
  let b := Module.Free.chooseBasis ℤ M
  have hb_card : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) = S.card - 1 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hrank]
  let e_idx : Module.Free.ChooseBasisIndex ℤ M ≃ Fin (S.card - 1) :=
    Fintype.equivFinOfCardEq hb_card
  let eM : M ≃ₗ[ℤ] (Fin (S.card - 1) → ℤ) :=
    b.equivFun.trans (LinearEquiv.funCongrLeft ℤ ℤ e_idx.symm)
  have hsurj (m : M) : ∃ u : sUnits h S, Multiplicative.toAdd (φ u) = m.val := m.property
  choose sec hsec using fun i : Fin (S.card - 1) => hsurj (eM.symm (Pi.single i 1))
  let ψ : sUnits h S →* Multiplicative (Fin (S.card - 1) → ℤ) :=
    { toFun := fun u => Multiplicative.ofAdd (eM ⟨Multiplicative.toAdd (φ u), ⟨u, rfl⟩⟩)
      map_one' := by
        apply Multiplicative.toAdd.injective
        have h0 : (⟨Multiplicative.toAdd (φ 1), ⟨1, rfl⟩⟩ : M) = 0 :=
          Subtype.ext (by change Multiplicative.toAdd (φ 1) = 0; rw [map_one, toAdd_one])
        change eM ⟨Multiplicative.toAdd (φ 1), ⟨1, rfl⟩⟩ = 0
        rw [h0, map_zero]
      map_mul' := fun u₁ u₂ => by
        apply Multiplicative.toAdd.injective
        change eM ⟨Multiplicative.toAdd (φ (u₁ * u₂)), _⟩ =
          eM ⟨Multiplicative.toAdd (φ u₁), _⟩ + eM ⟨Multiplicative.toAdd (φ u₂), _⟩
        rw [← map_add]
        congr 1
        apply Subtype.ext
        change Multiplicative.toAdd (φ (u₁ * u₂)) =
          Multiplicative.toAdd (φ u₁) + Multiplicative.toAdd (φ u₂)
        rw [map_mul, toAdd_mul] }
  let σ : Multiplicative (Fin (S.card - 1) → ℤ) →* sUnits h S :=
    { toFun := fun z => ∏ i : Fin (S.card - 1), sec i ^ (Multiplicative.toAdd z i)
      map_one' := by simp
      map_mul' := fun z₁ z₂ => by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [toAdd_mul, Pi.add_apply, zpow_add] }
  have hψσ (z : Multiplicative (Fin (S.card - 1) → ℤ)) : ψ (σ z) = z := by
    apply Multiplicative.toAdd.injective
    have h1 : Multiplicative.toAdd (ψ (σ z)) =
        ∑ i : Fin (S.card - 1), (Multiplicative.toAdd z i) • (Pi.single i 1) := by
      change Multiplicative.toAdd (ψ (∏ i, sec i ^ (Multiplicative.toAdd z i))) = _
      rw [map_prod, toAdd_prod]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zpow, toAdd_zpow]
      congr 1
      change eM ⟨Multiplicative.toAdd (φ (sec i)), _⟩ = Pi.single i 1
      have : (⟨Multiplicative.toAdd (φ (sec i)), ⟨sec i, rfl⟩⟩ : M) = eM.symm (Pi.single i 1) :=
        Subtype.ext (hsec i)
      rw [this, eM.apply_symm_apply]
    rw [h1]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hker (u : sUnits h S) : ψ u = 1 ↔ ∃ c : kˣ, algebraMap k F c.val = u.val.val := by
    rw [← divisor_eq_zero_iff_mem_const h u.val]
    constructor
    · intro hψ1 v
      have hM0 : (⟨Multiplicative.toAdd (φ u), ⟨u, rfl⟩⟩ : M) = 0 := by
        apply eM.injective
        rw [map_zero]
        exact congrArg Multiplicative.toAdd hψ1
      have hS'0 : ∀ w : S', divisor h (diagonalUnitsEmbedding h u.val) w.val = 0 := fun w =>
        congrFun (congrArg Subtype.val hM0) w
      by_cases hvS : v ∈ S
      · by_cases hv0 : v = v₀
        · rw [hv0]
          have hdeg : weighted (divisor h (diagonalUnitsEmbedding h u.val)) = 0 :=
            degree_principal h u.val
          rw [weighted_apply] at hdeg
          have hsub_S : (divisor h (diagonalUnitsEmbedding h u.val)).support ⊆ S := by
            intro w hw
            by_contra hn
            exact (Finsupp.mem_support_iff.mp hw) (u.property w hn)
          have hsum_S : ∑ w ∈ S, (w.degree : ℤ) * divisor h (diagonalUnitsEmbedding h u.val) w = 0 := by
            rw [← hdeg]
            symm
            apply Finset.sum_subset hsub_S
            intro w _ hw
            rw [Finsupp.notMem_support_iff.mp hw, mul_zero]
          rw [← Finset.add_sum_erase _ _ hv₀] at hsum_S
          have hrest : ∑ w ∈ S.erase v₀, (w.degree : ℤ) * divisor h (diagonalUnitsEmbedding h u.val) w = 0 := by
            apply Finset.sum_eq_zero
            intro w hw
            rw [hS'0 ⟨w, hw⟩, mul_zero]
          rw [hrest, add_zero] at hsum_S
          exact (mul_eq_zero.mp hsum_S).resolve_left (by exact_mod_cast hd₀_pos.ne')
        · exact hS'0 ⟨v, Finset.mem_erase.mpr ⟨hv0, hvS⟩⟩
      · exact u.property v hvS
    · intro hall
      apply Multiplicative.toAdd.injective
      rw [toAdd_one]
      change eM ⟨Multiplicative.toAdd (φ u), _⟩ = 0
      rw [show (⟨Multiplicative.toAdd (φ u), _⟩ : M) = 0 from Subtype.ext (funext fun w => hall w.val)]
      exact map_zero eM
  let ιk : kˣ →* sUnits h S :=
    { toFun := fun c => ⟨Units.map (algebraMap k F).toMonoidHom c, fun v _ =>
        (divisor_eq_zero_iff_mem_const h _).mpr ⟨c, rfl⟩ v⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun c₁ c₂ => Subtype.ext (map_mul _ _ _) }
  have hιk_inj : Function.Injective ιk := fun c₁ c₂ he =>
    Units.ext ((algebraMap k F).injective (congrArg (fun x : sUnits h S => x.val.val) he))
  have hψιk (c : kˣ) : ψ (ιk c) = 1 := (hker (ιk c)).mpr ⟨c, rfl⟩
  let e : kˣ × Multiplicative (Fin (S.card - 1) → ℤ) →* sUnits h S :=
    { toFun := fun p => ιk p.1 * σ p.2
      map_one' := by simp
      map_mul' := fun p₁ p₂ => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        ac_rfl }
  have he_bij : Function.Bijective e := by
    constructor
    · intro p₁ p₂ hpe
      have h2 : p₁.2 = p₂.2 := by
        have hψe := congrArg ψ hpe
        change ψ (ιk p₁.1 * σ p₁.2) = ψ (ιk p₂.1 * σ p₂.2) at hψe
        rw [map_mul, map_mul, hψιk, hψιk, one_mul, one_mul, hψσ, hψσ] at hψe
        exact hψe
      have h1 : p₁.1 = p₂.1 := by
        apply hιk_inj
        change ιk p₁.1 * σ p₁.2 = ιk p₂.1 * σ p₂.2 at hpe
        rw [h2] at hpe
        exact mul_right_cancel hpe
      exact Prod.ext h1 h2
    · intro u
      have hker_mem : ψ (u * (σ (ψ u))⁻¹) = 1 := by
        rw [map_mul, map_inv, hψσ, mul_inv_cancel]
      obtain ⟨c, hc⟩ := (hker _).mp hker_mem
      refine ⟨(c, ψ u), ?_⟩
      change ιk c * σ (ψ u) = u
      have h1 : ιk c = u * (σ (ψ u))⁻¹ := Subtype.ext (Units.ext hc)
      rw [h1, inv_mul_cancel_right]
  exact ⟨(MulEquiv.ofBijective e he_bij).symm⟩

/-- Quotient by `m`-th powers is multiplicative across a direct product decomposition. -/
theorem pow_quotient_card_of_mulEquiv {G A B : Type*} [CommGroup G] [CommGroup A] [CommGroup B]
    (e : G ≃* A × B) (m : ℕ) :
    Nat.card (G ⧸ (powMonoidHom m : G →* G).range) =
      Nat.card (A ⧸ (powMonoidHom m : A →* A).range) *
      Nat.card (B ⧸ (powMonoidHom m : B →* B).range) := by
  let PG : Subgroup G := (powMonoidHom m : G →* G).range
  let PA : Subgroup A := (powMonoidHom m : A →* A).range
  let PB : Subgroup B := (powMonoidHom m : B →* B).range
  let φ : G →* (A ⧸ PA) × (B ⧸ PB) :=
    MonoidHom.prod ((QuotientGroup.mk' PA).comp ((MonoidHom.fst A B).comp e.toMonoidHom))
      ((QuotientGroup.mk' PB).comp ((MonoidHom.snd A B).comp e.toMonoidHom))
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨qa, qb⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective PA qa
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective PB qb
    refine ⟨e.symm (a, b), ?_⟩
    ext
    · change QuotientGroup.mk' PA (e (e.symm (a, b))).1 = _
      rw [e.apply_symm_apply]
    · change QuotientGroup.mk' PB (e (e.symm (a, b))).2 = _
      rw [e.apply_symm_apply]
  have hφ_ker : φ.ker = PG := by
    ext u
    have hmem : u ∈ φ.ker ↔ QuotientGroup.mk' PA (e u).1 = 1 ∧ QuotientGroup.mk' PB (e u).2 = 1 :=
      Prod.mk_eq_one
    rw [hmem, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩
      refine ⟨e.symm (a₀, b₀), ?_⟩
      apply e.injective
      change e (e.symm (a₀, b₀) ^ m) = e u
      rw [map_pow, e.apply_symm_apply]
      exact Prod.ext ha₀ hb₀
    · rintro ⟨w, rfl⟩
      change (e (w ^ m)).1 ∈ PA ∧ (e (w ^ m)).2 ∈ PB
      rw [map_pow]
      exact ⟨⟨(e w).1, rfl⟩, ⟨(e w).2, rfl⟩⟩
  let eqv := (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  rw [Nat.card_congr eqv.toEquiv, Nat.card_prod]

/-- Cardinality of `Multiplicative (Fin d → ℤ)` modulo `m`-th powers is `m ^ d`. -/
theorem pow_quotient_card_int_pi (d : ℕ) {m : ℕ} (hm : 0 < m) :
    Nat.card (Multiplicative (Fin d → ℤ) ⧸
      (powMonoidHom m : Multiplicative (Fin d → ℤ) →* Multiplicative (Fin d → ℤ)).range) = m ^ d := by
  classical
  let Z := Multiplicative (Fin d → ℤ)
  let PZ : Subgroup Z := (powMonoidHom m : Z →* Z).range
  let ψZ : Z →* (Fin d → Multiplicative (ZMod m)) :=
    { toFun := fun z i => Multiplicative.ofAdd ((Multiplicative.toAdd z i : ℤ) : ZMod m)
      map_one' := by ext i; simp
      map_mul' := fun z₁ z₂ => by
        ext i
        change Multiplicative.ofAdd ((Multiplicative.toAdd (z₁ * z₂) i : ℤ) : ZMod m) =
          Multiplicative.ofAdd ((Multiplicative.toAdd z₁ i : ℤ) : ZMod m) *
          Multiplicative.ofAdd ((Multiplicative.toAdd z₂ i : ℤ) : ZMod m)
        rw [toAdd_mul, Pi.add_apply, Int.cast_add]
        rfl }
  have hψZ_surj : Function.Surjective ψZ := by
    intro f
    let v : Fin d → ℤ := fun i => ((Multiplicative.toAdd (f i)).val : ℤ)
    refine ⟨Multiplicative.ofAdd v, ?_⟩
    ext i
    change Multiplicative.ofAdd (((Multiplicative.toAdd (f i)).val : ℤ) : ZMod m) = f i
    have : NeZero m := ⟨hm.ne'⟩
    simp
  have hψZ_ker : ψZ.ker = PZ := by
    ext z
    simp only [MonoidHom.mem_ker, ψZ, MonoidHom.coe_mk, OneHom.coe_mk, PZ,
      MonoidHom.mem_range, powMonoidHom_apply]
    constructor
    · intro hz
      have hdvd (i : Fin d) : (m : ℤ) ∣ Multiplicative.toAdd z i := by
        have hi := congrArg Multiplicative.toAdd (congrFun hz i)
        simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hi
      choose q hq using hdvd
      refine ⟨Multiplicative.ofAdd q, ?_⟩
      apply Multiplicative.toAdd.injective
      ext i
      rw [toAdd_pow, toAdd_ofAdd, Pi.smul_apply, nsmul_eq_mul, ← hq i]
    · rintro ⟨w, rfl⟩
      ext i
      change Multiplicative.ofAdd (((m : ℤ) * Multiplicative.toAdd w i : ℤ) : ZMod m) = 1
      simp
  let eqvZ := (QuotientGroup.quotientMulEquivOfEq hψZ_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψZ hψZ_surj)
  have : NeZero m := ⟨hm.ne'⟩
  rw [Nat.card_congr eqvZ.toEquiv, Nat.card_pi]
  simp

/-- Cardinality of `sUnits h S / (sUnits h S)^m` equals `|kˣ / (kˣ)^m| * m ^ (S.card - 1)`. -/
theorem sUnits_pow_quotient_card (h : IsGlobalFunctionField k F)
    (S : Finset (GlobalFunctionFieldPlace k F)) (hS : S.Nonempty)
    {m : ℕ} (hm : 0 < m) :
    Nat.card (sUnits h S ⧸ (powMonoidHom m : sUnits h S →* sUnits h S).range) =
      Nat.card (kˣ ⧸ (powMonoidHom m : kˣ →* kˣ).range) * m ^ (S.card - 1) := by
  obtain ⟨e⟩ := sUnits_mulEquiv h S hS
  rw [pow_quotient_card_of_mulEquiv e m, pow_quotient_card_int_pi (S.card - 1) hm]

/-- In characteristic `p`, `|O_Sˣ / (O_Sˣ)^p| = p ^ (S.card - 1)`. -/
theorem sUnits_pow_quotient_card_char_p (h : IsGlobalFunctionField k F)
    {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (S : Finset (GlobalFunctionFieldPlace k F)) (hS : S.Nonempty) :
    Nat.card (sUnits h S ⧸ (powMonoidHom p : sUnits h S →* sUnits h S).range) =
      p ^ (S.card - 1) := by
  have : Finite k := h.1
  let _ := Fintype.ofFinite k
  rw [sUnits_pow_quotient_card h S hS hp.out.pos]
  have h1 : Nat.card (kˣ ⧸ (powMonoidHom p : kˣ →* kˣ).range) = 1 := by
    have hsurj : Function.Surjective (powMonoidHom p : kˣ →* kˣ) := by
      have hinj : Function.Injective (powMonoidHom p : kˣ →* kˣ) := fun a b hab =>
        Units.ext (frobenius_inj k p (congrArg Units.val hab))
      exact Finite.injective_iff_surjective.mp hinj
    have htop : (powMonoidHom p : kˣ →* kˣ).range = ⊤ :=
      MonoidHom.range_eq_top.mpr hsurj
    rw [htop]
    exact Nat.card_eq_one_iff_unique.mpr ⟨QuotientGroup.subsingleton_quotient_top, ⟨1⟩⟩
  rw [h1, one_mul]

/-- For a prime `ℓ` dividing `|kˣ|`, `|O_Sˣ / (O_Sˣ)^ℓ| = ℓ ^ S.card`. -/
theorem sUnits_pow_quotient_card_kummer (h : IsGlobalFunctionField k F)
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hdvd : ℓ ∣ Nat.card kˣ)
    (S : Finset (GlobalFunctionFieldPlace k F)) (hS : S.Nonempty) :
    Nat.card (sUnits h S ⧸ (powMonoidHom ℓ : sUnits h S →* sUnits h S).range) =
      ℓ ^ S.card := by
  have : Finite k := h.1
  rw [sUnits_pow_quotient_card h S hS hℓ.pos, cyclic_pow_quotient_card hℓ.pos hdvd,
    ← pow_succ', Nat.sub_add_cancel hS.card_pos]

end PicTrivialAndSUnits

end
end GL1PicardAndSUnits
