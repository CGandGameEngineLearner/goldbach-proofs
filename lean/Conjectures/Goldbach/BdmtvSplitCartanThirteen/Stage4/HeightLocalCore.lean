import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.Divisors
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.FiniteFields
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskSeries
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.PadicIntegrals
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalBaseChange

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Local Height Core: Disk Embeddings, Mod-7 Avoidance, and Squarefree Splitting

Connects `Disk11` residue disks with `Stage2.QfPoint`:
1. `diskPt7 : Disk11 → Stage2.QfPoint (ZMod 7)` (bijection) and
   `diskParamPt : Disk11 → ℤ_[7] → Stage2.QfPoint ℚ_[7]` (bijection with `Disk11 × ℤ_[7]`).
2. `exists_avoiding_hom_mod7`: exact vanishing order control on any finite set of `𝔽_7`-places.
3. `diskEmbF7`: local Laurent series embedding of `QfFuncField (ZMod 7)` at each `Q : Disk11`,
   giving `split_eff_of_squarefree_red` via `powerSeries_hensel_unique_root`.
4. `DiskTriple` and the three pairwise disjoint noncollinear triples `B3_A`, `B3_B`, `B3_C`
   with `DiskTriple.existsUnique_tiny_rep`.
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical

/-! ## Section 0: General Laurent / `V d` / `Pic0` Helpers -/

theorem ofPS_coeff_nat {k : Type*} [Field k] (s : PowerSeries k) (n : ℕ) :
    (HahnSeries.ofPowerSeries ℤ k s).coeff (n : ℤ) = PowerSeries.coeff n s :=
  LaurentSeries.coeff_coe_powerSeries s n

theorem ofPS_coeff_neg {k : Type*} [Field k] (s : PowerSeries k) {m : ℤ} (hm : m < 0) :
    (HahnSeries.ofPowerSeries ℤ k s).coeff m = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, hn⟩; change (n : ℤ) = m at hn; omega

theorem ofPS_injective {k : Type*} [Field k] :
    Function.Injective (HahnSeries.ofPowerSeries ℤ k) := by
  intro a b h
  ext n
  have := congrArg (fun s : LaurentSeries k => s.coeff (n : ℤ)) h
  simpa only [ofPS_coeff_nat] using this

theorem ofPS_C {k : Type*} [Field k] (c : k) :
    HahnSeries.ofPowerSeries ℤ k (PowerSeries.C c) = HahnSeries.C c := by
  ext n; cases n with
  | ofNat j =>
    rw [Int.ofNat_eq_natCast, ofPS_coeff_nat, HahnSeries.C_apply, HahnSeries.coeff_single]
    cases j with
    | zero => simp
    | succ m =>
      rw [if_neg (by omega), PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero m)]
  | negSucc j =>
    rw [ofPS_coeff_neg _ (Int.negSucc_lt_zero j), HahnSeries.C_apply, HahnSeries.coeff_single,
      if_neg (by omega)]

theorem ofPS_order_nonneg {k : Type*} [Field k] (s : PowerSeries k) :
    0 ≤ (HahnSeries.ofPowerSeries ℤ k s).order := by
  by_contra hlt; push Not at hlt
  have hne : HahnSeries.ofPowerSeries ℤ k s ≠ 0 := fun h0 => by
    rw [h0, HahnSeries.order_zero] at hlt; omega
  exact HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hne).symm
    (ofPS_coeff_neg s hlt)

theorem mapV_sub {R S : Type*} [CommRing R] [CommRing S] (d : ℕ) (f : R →+* S)
    (u v : Stage2.V d R) :
    Stage2.mapV d f (u - v) = Stage2.mapV d f u - Stage2.mapV d f v := by
  ext m; simp [Stage2.mapV]

theorem evalV_sub {R : Type*} [CommRing R] (d : ℕ) (u v : Stage2.V d R) (x y z : R) :
    Stage2.evalV d (u - v) x y z = Stage2.evalV d u x y z - Stage2.evalV d v x y z := by
  have h := Stage2.evalV_add d (u - v) v x y z
  rw [sub_add_cancel] at h; linear_combination -h

theorem mkPic0_congr {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {A B : Stage2.Div F} (h : A = B)
    (hA : Stage2.degDiv A = 0) (hB : Stage2.degDiv B = 0) :
    Stage2.mkPic0 A hA = Stage2.mkPic0 B hB := by
  subst h; rfl

/-! ## Section 1: `Disk11` Points over `ZMod 7` and `ℚ_[7]` -/

theorem diskF7Pt_ne (Q : Disk11) :
    (diskF7Pt Q).1 ≠ 0 ∨ (diskF7Pt Q).2.1 ≠ 0 ∨ (diskF7Pt Q).2.2 ≠ 0 := by
  cases Q <;> decide

theorem diskF7Pt_qfPoly (Q : Disk11) :
    qfPoly (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2 = 0 := by
  cases Q <;> decide

/-- The `𝔽_7`-point on `Q_f(ZMod 7)` corresponding to disk `Q : Disk11`. -/
def diskPt7 (Q : Disk11) : Stage2.QfPoint (ZMod 7) :=
  Stage2.mkPt (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2
    (diskF7Pt_ne Q) (diskF7Pt_qfPoly Q)

theorem diskParam_prim (Q : Disk11) (m : ℤ_[7]) :
    PadicInt.toZMod (diskParam Q m).1 ≠ 0 ∨
    PadicInt.toZMod (diskParam Q m).2.1 ≠ 0 ∨
    PadicInt.toZMod (diskParam Q m).2.2 ≠ 0 := by
  have h1 := (diskSpec Q).paramAt_toZMod (7 * m) (dvd_mul_right 7 m)
  rw [(diskSpec Q).paramAt_seven_mul] at h1
  have h2 := diskSpec_toZMod_projEq_diskF7Pt Q
  rcases h2 with ⟨t, ht, hx, hy, hz⟩
  change PadicInt.toZMod ((diskSpec Q).param m).1 ≠ 0 ∨
    PadicInt.toZMod ((diskSpec Q).param m).2.1 ≠ 0 ∨
    PadicInt.toZMod ((diskSpec Q).param m).2.2 ≠ 0
  rcases diskF7Pt_ne Q with h | h | h
  · left; rw [h1.1, hx]; exact mul_ne_zero ht h
  · right; left; rw [h1.2.1, hy]; exact mul_ne_zero ht h
  · right; right; rw [h1.2.2, hz]; exact mul_ne_zero ht h

theorem diskParam_coe_ne (Q : Disk11) (m : ℤ_[7]) :
    ((diskParam Q m).1 : ℚ_[7]) ≠ 0 ∨
    ((diskParam Q m).2.1 : ℚ_[7]) ≠ 0 ∨
    ((diskParam Q m).2.2 : ℚ_[7]) ≠ 0 := by
  rcases diskParam_prim Q m with h | h | h
  · left; intro h0; exact h (by rw [PadicInt.coe_eq_zero.mp h0, map_zero])
  · right; left; intro h0; exact h (by rw [PadicInt.coe_eq_zero.mp h0, map_zero])
  · right; right; intro h0; exact h (by rw [PadicInt.coe_eq_zero.mp h0, map_zero])

theorem diskParam_coe_qfPoly (Q : Disk11) (m : ℤ_[7]) :
    qfPoly ((diskParam Q m).1 : ℚ_[7]) ((diskParam Q m).2.1 : ℚ_[7]) ((diskParam Q m).2.2 : ℚ_[7]) = 0 := by
  have h := qfPoly_diskParam Q m
  have hcoe := congrArg (algebraMap ℤ_[7] ℚ_[7]) h
  simpa [Stage2.map_qfPoly] using hcoe

/-- The 7-adic point `diskParamPt Q m : QfPoint ℚ_[7]` at parameter `t = 7 * m` in disk `Q`. -/
noncomputable def diskParamPt (Q : Disk11) (m : ℤ_[7]) : Stage2.QfPoint ℚ_[7] :=
  Stage2.mkPt ((diskParam Q m).1 : ℚ_[7]) ((diskParam Q m).2.1 : ℚ_[7]) ((diskParam Q m).2.2 : ℚ_[7])
    (diskParam_coe_ne Q m) (diskParam_coe_qfPoly Q m)

theorem diskPt7_injective : Function.Injective diskPt7 := by
  intro Q1 Q2 h
  rw [diskPt7, diskPt7, Stage2.mkPt_eq_iff] at h
  exact (diskF7Pt_projEq_iff Q1 Q2).mp h

theorem diskPt7_surjective : Function.Surjective diskPt7 := by
  intro P
  induction P using Quotient.inductionOn with
  | h t =>
    have hf7 := (Stage2.qf_F7_points_iff t.hne).mp t.hQ
    rcases hf7 with h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨.P0, Quotient.sound (Stage2.projEq_symm h)⟩
    · exact ⟨.P1, Quotient.sound (Stage2.projEq_symm h)⟩
    · exact ⟨.P2, Quotient.sound (Stage2.projEq_symm h)⟩
    · exact ⟨.P3, Quotient.sound (Stage2.projEq_symm h)⟩
    · exact ⟨.P4, Quotient.sound (Stage2.projEq_symm h)⟩
    · exact ⟨.P5, Quotient.sound (Stage2.projEq_symm h)⟩
    · exact ⟨.P6, Quotient.sound (Stage2.projEq_symm h)⟩
    · exact ⟨.V0, Quotient.sound (Stage2.projEq_symm h)⟩
    · exact ⟨.V1, Quotient.sound (Stage2.projEq_symm h)⟩
    · exact ⟨.V2, Quotient.sound (Stage2.projEq_symm h)⟩
    · exact ⟨.V3, Quotient.sound (Stage2.projEq_symm h)⟩

theorem redPt7_diskParamPt (Q : Disk11) (m : ℤ_[7]) :
    redPt7 (diskParamPt Q m) = diskPt7 Q := by
  have h1 := Stage2.specPt_mkPt_primitive (R := ℤ_[7]) (K := ℚ_[7]) PadicInt.toZMod
    (qfPoly_diskParam Q m) (diskParam_prim Q m)
  dsimp only at h1
  change Stage2.specPt ℤ_[7] PadicInt.toZMod (diskParamPt Q m) = diskPt7 Q
  rw [show diskParamPt Q m = Stage2.mkPt (algebraMap ℤ_[7] ℚ_[7] (diskParam Q m).1)
    (algebraMap ℤ_[7] ℚ_[7] (diskParam Q m).2.1) (algebraMap ℤ_[7] ℚ_[7] (diskParam Q m).2.2) _ _ from rfl, h1]
  rw [diskPt7, Stage2.mkPt_eq_iff]
  have hp := (diskSpec Q).paramAt_toZMod (7 * m) (dvd_mul_right 7 m)
  rw [(diskSpec Q).paramAt_seven_mul] at hp
  change ProjEq (PadicInt.toZMod ((diskSpec Q).param m).1)
    (PadicInt.toZMod ((diskSpec Q).param m).2.1) (PadicInt.toZMod ((diskSpec Q).param m).2.2) _ _ _
  rw [hp.1, hp.2.1, hp.2.2]
  exact diskSpec_toZMod_projEq_diskF7Pt Q

theorem diskParamPt_injective :
    Function.Injective (fun p : Disk11 × ℤ_[7] => diskParamPt p.1 p.2) := by
  rintro ⟨Q1, m1⟩ ⟨Q2, m2⟩ h
  dsimp only at h
  have hQ : Q1 = Q2 := by
    apply diskPt7_injective
    rw [← redPt7_diskParamPt Q1 m1, ← redPt7_diskParamPt Q2 m2, h]
  subst hQ
  unfold diskParamPt at h
  rw [Stage2.mkPt_eq_iff] at h
  rcases h with ⟨t, ht, hx, hy, hz⟩
  have hnorm_t : ‖t‖ = 1 := by
    have hp1 := diskParam_prim Q1 m1
    have hp2 := diskParam_prim Q1 m2
    have hnorm_eq : ∀ a : ℤ_[7], PadicInt.toZMod a ≠ 0 → ‖(a : ℚ_[7])‖ = 1 := fun a ha => by
      rw [PadicInt.norm_coe]; exact PadicInt.isUnit_iff.mp ((isUnit_iff_toZMod_ne_zero a).mpr ha)
    have hle1 : ‖t‖ ≤ 1 := by
      rcases hp2 with h2 | h2 | h2
      · have := congrArg norm hx; rw [norm_mul, hnorm_eq _ h2, mul_one, PadicInt.norm_coe] at this
        rw [← this]; exact PadicInt.norm_le_one _
      · have := congrArg norm hy; rw [norm_mul, hnorm_eq _ h2, mul_one, PadicInt.norm_coe] at this
        rw [← this]; exact PadicInt.norm_le_one _
      · have := congrArg norm hz; rw [norm_mul, hnorm_eq _ h2, mul_one, PadicInt.norm_coe] at this
        rw [← this]; exact PadicInt.norm_le_one _
    have hge1 : 1 ≤ ‖t‖ := by
      rcases hp1 with h1 | h1 | h1
      · have := congrArg norm hx; rw [norm_mul, hnorm_eq _ h1, PadicInt.norm_coe] at this
        have h2 := PadicInt.norm_le_one (diskParam Q1 m2).1
        nlinarith [norm_nonneg t]
      · have := congrArg norm hy; rw [norm_mul, hnorm_eq _ h1, PadicInt.norm_coe] at this
        have h2 := PadicInt.norm_le_one (diskParam Q1 m2).2.1
        nlinarith [norm_nonneg t]
      · have := congrArg norm hz; rw [norm_mul, hnorm_eq _ h1, PadicInt.norm_coe] at this
        have h2 := PadicInt.norm_le_one (diskParam Q1 m2).2.2
        nlinarith [norm_nonneg t]
    exact le_antisymm hle1 hge1
  let uZ : ℤ_[7] := ⟨t, le_of_eq hnorm_t⟩
  have hu_unit : IsUnit uZ := PadicInt.isUnit_iff.mpr hnorm_t
  have hu_coe : ((hu_unit.unit.1 : ℤ_[7]) : ℚ_[7]) = t := by
    rw [hu_unit.unit_spec]
  have hproj : ProjEq (PadicInt.toZMod (diskParam Q1 m1).1)
      (PadicInt.toZMod (diskParam Q1 m1).2.1) (PadicInt.toZMod (diskParam Q1 m1).2.2)
      (diskF7Pt Q1).1 (diskF7Pt Q1).2.1 (diskF7Pt Q1).2.2 := by
    have hp := (diskSpec Q1).paramAt_toZMod (7 * m1) (dvd_mul_right 7 m1)
    rw [(diskSpec Q1).paramAt_seven_mul] at hp
    change ProjEq (PadicInt.toZMod ((diskSpec Q1).param m1).1)
      (PadicInt.toZMod ((diskSpec Q1).param m1).2.1) (PadicInt.toZMod ((diskSpec Q1).param m1).2.2) _ _ _
    rw [hp.1, hp.2.1, hp.2.2]
    exact diskSpec_toZMod_projEq_diskF7Pt Q1
  have hm := (diskParam_surj_unique Q1 (qfPoly_diskParam Q1 m1) hproj).unique
    ⟨1, (one_mul _).symm, (one_mul _).symm, (one_mul _).symm⟩
    ⟨hu_unit.unit,
      PadicInt.coe_inj.mp (by rw [PadicInt.coe_mul, hu_coe]; exact hx),
      PadicInt.coe_inj.mp (by rw [PadicInt.coe_mul, hu_coe]; exact hy),
      PadicInt.coe_inj.mp (by rw [PadicInt.coe_mul, hu_coe]; exact hz)⟩
  rw [hm]

theorem diskParamPt_inj {Q1 Q2 : Disk11} {m1 m2 : ℤ_[7]}
    (h : diskParamPt Q1 m1 = diskParamPt Q2 m2) : Q1 = Q2 ∧ m1 = m2 :=
  Prod.mk.inj (@diskParamPt_injective (Q1, m1) (Q2, m2) h)

theorem ptPlace_diskParamPt_inj {Q1 Q2 : Disk11} {m1 m2 : ℤ_[7]}
    (h : Stage2.ptPlace (diskParamPt Q1 m1) = Stage2.ptPlace (diskParamPt Q2 m2)) :
    Q1 = Q2 ∧ m1 = m2 :=
  diskParamPt_inj (Stage2.ptPlace_injective ℚ_[7] h)

/-- Every `ℚ_[7]`-point on `Q_f` lies in a unique disk `Q : Disk11` with a unique parameter `m : ℤ_[7]`. -/
theorem existsUnique_diskParamPt (P : Stage2.QfPoint ℚ_[7]) :
    ∃! p : Disk11 × ℤ_[7], P = diskParamPt p.1 p.2 := by
  obtain ⟨x, y, z, hQ, hprim, hP⟩ := Stage2.exists_primitive_pt (R := ℤ_[7]) (K := ℚ_[7]) PadicInt.toZMod P
  rcases (qf_padic_existsUnique_disk hprim hQ).exists with ⟨Q, hm⟩
  rcases hm.exists with ⟨m, u, hx, hy, hz⟩
  have hEq : P = diskParamPt Q m := by
    rw [hP]
    unfold diskParamPt
    rw [Stage2.mkPt_eq_iff]
    refine ⟨(u.1 : ℚ_[7]), ?_, ?_, ?_, ?_⟩
    · intro h0
      have hu0 : u.1 = 0 := PadicInt.coe_eq_zero.mp h0
      exact one_ne_zero (by have := u.mul_inv; rw [hu0, zero_mul] at this; exact this.symm)
    · simpa [PadicInt.coe_mul] using congrArg (algebraMap ℤ_[7] ℚ_[7]) hx
    · simpa [PadicInt.coe_mul] using congrArg (algebraMap ℤ_[7] ℚ_[7]) hy
    · simpa [PadicInt.coe_mul] using congrArg (algebraMap ℤ_[7] ℚ_[7]) hz
  exact ⟨(Q, m), hEq, fun ⟨Q', m'⟩ h' => diskParamPt_injective (h'.symm.trans hEq)⟩

/-! ## Section 2: Mod-7 Place Avoidance Lemma -/

private theorem div_sum_apply {F : Type*} [Field F] {α : Type*} (s : Finset α)
    (f : α → Stage2.Div F) (u : Stage2.Place F) :
    (∑ a ∈ s, f a) u = ∑ a ∈ s, f a u := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

/-- **Mod-7 Place Avoidance Lemma**:
For ANY effective divisor `D0 : Div (ZMod 7)` and ANY finite set `S` of places of `Q_f / ZMod 7`,
at degree `d` with `(degDiv D0).toNat + ∑ v ∈ S, placeDeg v + 7 ≤ 4 * d`, there exists a nonzero
`g ∈ homSpace d D0` whose vanishing order at EVERY `v ∈ S` equals `D0 v` EXACTLY! -/
theorem exists_avoiding_hom_mod7 (D0 : Stage2.Div (ZMod 7)) (hD0 : 0 ≤ D0)
    (S : Finset (Stage2.Place (ZMod 7))) (d : ℕ)
    (hd : (Stage2.degDiv D0).toNat + (∑ v ∈ S, Stage2.placeDeg v) + 7 ≤ 4 * d) :
    ∃ (g : Stage2.V d (ZMod 7)) (hg : g ≠ 0),
      g ∈ Stage2.homSpace d D0 ∧ ∀ v ∈ S, Stage2.divHom d g hg v = D0 v := by
  let D_all : Stage2.Div (ZMod 7) := D0 + ∑ v ∈ S, Finsupp.single v 1
  have hS_nn : 0 ≤ ∑ v ∈ S, Finsupp.single v (1 : ℤ) :=
    Finset.sum_nonneg fun v _ => Finsupp.single_nonneg.mpr (by norm_num)
  have hDall_nn : 0 ≤ D_all := add_nonneg hD0 hS_nn
  have hD0_deg_nn := Stage2.degDiv_nonneg_of_nonneg hD0
  have hDall_deg : Stage2.degDiv D_all = Stage2.degDiv D0 + (∑ v ∈ S, Stage2.placeDeg v : ℕ) := by
    simp only [D_all, map_add, map_sum, Stage2.degDiv_single, mul_one, Nat.cast_sum]
  have hS_apply : ∀ (u : Stage2.Place (ZMod 7)),
      (∑ w ∈ S, Finsupp.single w (1 : ℤ)) u = if u ∈ S then 1 else 0 := fun u => by
    rw [div_sum_apply]
    by_cases hu : u ∈ S
    · rw [if_pos hu, Finset.sum_eq_single u]
      · exact Finsupp.single_eq_same
      · intro w _ hwu; exact Finsupp.single_eq_of_ne hwu.symm
      · intro h; exact absurd hu h
    · rw [if_neg hu]
      exact Finset.sum_eq_zero fun w hw => Finsupp.single_eq_of_ne (fun h => hu (h ▸ hw))
  have hex_v : ∀ v ∈ S, ∃ gv : Stage2.V d (ZMod 7),
      gv ∈ Stage2.homSpace d (D_all - Finsupp.single v 1) ∧ gv ∉ Stage2.homSpace d D_all := by
    intro v hv
    let Dv : Stage2.Div (ZMod 7) := D_all - Finsupp.single v 1
    have hDv_nn : 0 ≤ Dv := fun u => by
      have hDu : 0 ≤ D0 u := hD0 u
      change 0 ≤ D0 u + (∑ w ∈ S, Finsupp.single w (1 : ℤ)) u - (Finsupp.single v (1 : ℤ)) u
      rw [hS_apply u, Finsupp.single_apply]
      by_cases huS : u ∈ S <;> by_cases hvu : v = u
      · rw [if_pos huS, if_pos hvu]; omega
      · rw [if_pos huS, if_neg hvu]; omega
      · subst hvu; exact absurd hv huS
      · rw [if_neg huS, if_neg hvu]; omega
    have hDv_deg : Stage2.degDiv Dv = Stage2.degDiv D_all - Stage2.placeDeg v := by
      simp [Dv, map_sub, Stage2.degDiv_single]
    have hpos := Stage2.placeDeg_pos v
    have hfin_lt : Module.finrank (ZMod 7) (Stage2.homSpace d D_all) <
        Module.finrank (ZMod 7) (Stage2.homSpace d Dv) := by
      rw [Stage2.finrank_homSpace_eq d hDall_nn (by rw [hDall_deg]; omega),
        Stage2.finrank_homSpace_eq d hDv_nn (by rw [hDv_deg, hDall_deg]; omega),
        hDv_deg, hDall_deg]
      have hle_S : Stage2.placeDeg v ≤ ∑ w ∈ S, Stage2.placeDeg w :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
      omega
    by_contra hall; push Not at hall
    have heq : Stage2.homSpace d Dv ≤ Stage2.homSpace d D_all := fun f hf => hall f hf
    have hfin_le := Submodule.finrank_mono heq
    omega
  by_cases hS : S = ∅
  · subst hS
    have hdim : 0 < Module.finrank (ZMod 7) (Stage2.homSpace d D0) := by
      rw [Stage2.finrank_homSpace_eq d hD0 (by simp at hd; omega)]; simp at hd; omega
    have hne : Stage2.homSpace d D0 ≠ ⊥ := fun h => by rw [h, finrank_bot] at hdim; omega
    obtain ⟨g, hg_mem, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨g, hg_ne, hg_mem, fun _ hv => absurd hv (Finset.notMem_empty _)⟩
  · let gv : Stage2.Place (ZMod 7) → Stage2.V d (ZMod 7) :=
      fun v => if hv : v ∈ S then Classical.choose (hex_v v hv) else 0
    have hgv_spec : ∀ v (hv : v ∈ S),
        gv v ∈ Stage2.homSpace d (D_all - Finsupp.single v 1) ∧ gv v ∉ Stage2.homSpace d D_all := by
      intro v hv
      simp only [gv, hv, ↓reduceDIte]
      exact Classical.choose_spec (hex_v v hv)
    let g : Stage2.V d (ZMod 7) := ∑ v ∈ S, gv v
    have hgv_D0 : ∀ v ∈ S, gv v ∈ Stage2.homSpace d D0 := by
      intro v hv
      have hm := (hgv_spec v hv).1
      intro hg0 u
      have h1 := hm hg0 u
      simp only [D_all, Finsupp.sub_apply, Finsupp.add_apply, hS_apply u, Finsupp.single_apply] at h1
      by_cases huS : u ∈ S <;> by_cases hvu : v = u
      · rw [if_pos huS, if_pos hvu] at h1; omega
      · rw [if_pos huS, if_neg hvu] at h1; omega
      · subst hvu; exact absurd hv huS
      · rw [if_neg huS, if_neg hvu] at h1; omega
    have hg_D0 : g ∈ Stage2.homSpace d D0 := Submodule.sum_mem _ hgv_D0
    have hg_not_plus : ∀ v ∈ S, g ∉ Stage2.homSpace d (D0 + Finsupp.single v 1) := by
      intro v hv hmem
      have hother : ∑ w ∈ S.erase v, gv w ∈ Stage2.homSpace d (D0 + Finsupp.single v 1) := by
        refine Submodule.sum_mem _ fun w hw => ?_
        have hwS : w ∈ S := Finset.mem_of_mem_erase hw
        have hwv : w ≠ v := Finset.ne_of_mem_erase hw
        have hm := (hgv_spec w hwS).1
        intro h0 u
        have h1 := hm h0 u
        simp only [D_all, Finsupp.sub_apply, Finsupp.add_apply, hS_apply u, Finsupp.single_apply] at h1 ⊢
        by_cases hvu : v = u
        · subst hvu
          simp only [hv, hwv, ↓reduceIte] at h1 ⊢
          omega
        · rw [if_neg hvu, add_zero]
          by_cases huS : u ∈ S <;> by_cases hwu : w = u
          · rw [if_pos huS, if_pos hwu] at h1; omega
          · rw [if_pos huS, if_neg hwu] at h1; omega
          · subst hwu; exact absurd hwS huS
          · rw [if_neg huS, if_neg hwu] at h1; omega
      have hgv_mem : gv v ∈ Stage2.homSpace d (D0 + Finsupp.single v 1) := by
        have hsplit : g = gv v + ∑ w ∈ S.erase v, gv w := (Finset.add_sum_erase S gv hv).symm
        have hsub : gv v = g - ∑ w ∈ S.erase v, gv w := by rw [hsplit]; abel
        rw [hsub]; exact Submodule.sub_mem _ hmem hother
      have hgv_v := (hgv_spec v hv).1
      have hgv_all : gv v ∈ Stage2.homSpace d D_all := fun h0 u => by
        by_cases huv : v = u
        · subst huv
          have h1 := hgv_mem h0 v
          simp only [D_all, Finsupp.add_apply, hS_apply v, hv, ↓reduceIte, Finsupp.single_eq_same] at h1 ⊢
          exact h1
        · have h1 := hgv_v h0 u
          simpa [Finsupp.sub_apply, Finsupp.single_eq_of_ne (Ne.symm huv)] using h1
      exact (hgv_spec v hv).2 hgv_all
    obtain ⟨v0, hv0⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hg_ne : g ≠ 0 := by
      intro h0; exact hg_not_plus v0 hv0 (h0 ▸ Submodule.zero_mem _)
    refine ⟨g, hg_ne, hg_D0, fun v hv => ?_⟩
    have hge : D0 v ≤ Stage2.divHom d g hg_ne v := hg_D0 hg_ne v
    by_contra hne_ord
    have hgt : D0 v + 1 ≤ Stage2.divHom d g hg_ne v := by omega
    apply hg_not_plus v hv
    intro _ u
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs with huv
    · rw [← huv]; exact hgt
    · rw [add_zero]; exact hg_D0 hg_ne u

/-! ## Section 3: Local `𝔽_7`-Laurent Embedding and Squarefree Effective-Divisor Splitting -/

/-- Any nonconstant Laurent series over a field `k` is transcendental over `k`. -/
theorem laurent_trans_of_not_const {k : Type*} [Field k] (yL : LaurentSeries k)
    (hnc : ∀ c : k, yL ≠ HahnSeries.C c) (p : Polynomial k) (hp : p ≠ 0) :
    Polynomial.eval₂ (HahnSeries.C (Γ := ℤ)) yL p ≠ 0 := by
  intro hev
  have hC_ne : ∀ c : k, c ≠ 0 → HahnSeries.C (Γ := ℤ) c ≠ 0 := fun c hc h0 =>
    hc (by simpa using congrArg (fun s : LaurentSeries k => s.coeff 0) h0)
  have hpow_ord : ∀ (u : LaurentSeries k), u ≠ 0 → ∀ n : ℕ, (u ^ n).order = (n : ℤ) * u.order := by
    intro u hu n
    induction n with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, HahnSeries.order_mul (pow_ne_zero r hu) hu, ih]
      push_cast; ring
  have hord_nn : 0 ≤ yL.order := by
    by_contra hlt; push Not at hlt
    have hyL_ne : yL ≠ 0 := fun h0 => by rw [h0, HahnSeries.order_zero] at hlt; omega
    have hdeg_pos : 1 ≤ p.natDegree := by
      by_contra h0
      have hpC := Polynomial.eq_C_of_natDegree_eq_zero (p := p) (by omega)
      rw [hpC, Polynomial.eval₂_C] at hev
      have hc0 : p.coeff 0 = 0 := by
        simpa using congrArg (fun s : LaurentSeries k => s.coeff 0) hev
      exact hp (by rw [hpC, hc0, map_zero])
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hp
    have hlead_ne : HahnSeries.C (Γ := ℤ) p.leadingCoeff * yL ^ p.natDegree ≠ 0 :=
      mul_ne_zero (hC_ne _ hlc) (pow_ne_zero _ hyL_ne)
    have hlead_ord : (HahnSeries.C (Γ := ℤ) p.leadingCoeff * yL ^ p.natDegree).order =
        (p.natDegree : ℤ) * yL.order := by
      rw [HahnSeries.order_mul (hC_ne _ hlc) (pow_ne_zero _ hyL_ne),
        HahnSeries.C_apply, HahnSeries.order_single hlc, zero_add, hpow_ord yL hyL_ne]
    have hcoeff0 := congrArg (fun s : LaurentSeries k => s.coeff ((p.natDegree : ℤ) * yL.order)) hev
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, HahnSeries.coeff_add,
      HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hcoeff0
    have hrest0 : ∑ j ∈ Finset.range p.natDegree,
        (HahnSeries.C (p.coeff j) * yL ^ j).coeff ((p.natDegree : ℤ) * yL.order) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        by_cases hcj : p.coeff j = 0
        · rw [hcj, map_zero, zero_mul, HahnSeries.coeff_zero]
        · have hj_lt : j < p.natDegree := Finset.mem_range.mp hj
          have hord_j : (HahnSeries.C (Γ := ℤ) (p.coeff j) * yL ^ j).order = (j : ℤ) * yL.order := by
            rw [HahnSeries.order_mul (hC_ne _ hcj) (pow_ne_zero _ hyL_ne),
              HahnSeries.C_apply, HahnSeries.order_single hcj, zero_add, hpow_ord yL hyL_ne]
          exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hord_j]; nlinarith)
    rw [hrest0, zero_add] at hcoeff0
    have htop := HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hlead_ne).symm
    rw [hlead_ord] at htop; exact htop hcoeff0
  set c0 := yL.coeff 0
  set u := yL - HahnSeries.C c0
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr (hnc c0)
  have hu_pos : 1 ≤ u.order := by
    by_contra hle; push Not at hle
    have hu_nn : 0 ≤ u.order := by
      by_contra hneg; push Not at hneg
      have hc_lt : u.coeff u.order = 0 := by
        have h1 : yL.coeff u.order = 0 := HahnSeries.coeff_eq_zero_of_lt_order (by omega)
        have h2 : (HahnSeries.C (Γ := ℤ) c0).coeff u.order = 0 := by
          rw [HahnSeries.C_apply, HahnSeries.coeff_single, if_neg (ne_of_lt hneg)]
        change (yL - HahnSeries.C c0).coeff u.order = 0
        rw [HahnSeries.coeff_sub, h1, h2, sub_self]
      exact HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hu_ne).symm hc_lt
    have hu0 : u.order = 0 := by omega
    have hc0 : u.coeff 0 = 0 := by
      show (yL - HahnSeries.C c0).coeff 0 = 0
      rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single, if_pos rfl]
      exact sub_self _
    exact HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hu_ne).symm (by rw [hu0]; exact hc0)
  let q : Polynomial k := p.comp (Polynomial.X + Polynomial.C c0)
  have hq_ne : q ≠ 0 := by
    intro hq0
    have h1 := congrArg (fun f : Polynomial k => f.comp (Polynomial.X - Polynomial.C c0)) hq0
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      sub_add_cancel, Polynomial.comp_X, Polynomial.zero_comp] at h1
    exact hp h1
  have hq_ev : Polynomial.eval₂ (HahnSeries.C (Γ := ℤ)) u q = 0 := by
    have hcomp : Polynomial.eval₂ (HahnSeries.C (Γ := ℤ)) u q =
        Polynomial.eval₂ (HahnSeries.C (Γ := ℤ)) (u + HahnSeries.C c0) p := by
      dsimp only [q]
      rw [Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
    rw [hcomp, show u + HahnSeries.C c0 = yL by simp [u], hev]
  have hex_k : ∃ j : ℕ, q.coeff j ≠ 0 := by
    by_contra hall; push Not at hall
    exact hq_ne (Polynomial.ext fun j => by simp [hall j])
  let k0 := Nat.find hex_k
  have hk0 : q.coeff k0 ≠ 0 := Nat.find_spec hex_k
  have hk0_min : ∀ j < k0, q.coeff j = 0 := fun j hj => not_not.mp (Nat.find_min hex_k hj)
  have h0 := congrArg (fun s : LaurentSeries k => s.coeff ((k0 : ℤ) * u.order)) hq_ev
  rw [Polynomial.eval₂_eq_sum_range, HahnSeries.coeff_sum, HahnSeries.coeff_zero] at h0
  have hk0_lt : k0 < q.natDegree + 1 := Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hk0)
  rw [Finset.sum_eq_single k0] at h0
  · have hterm_ne : HahnSeries.C (Γ := ℤ) (q.coeff k0) * u ^ k0 ≠ 0 :=
      mul_ne_zero (hC_ne _ hk0) (pow_ne_zero k0 hu_ne)
    have hterm_ord : (HahnSeries.C (Γ := ℤ) (q.coeff k0) * u ^ k0).order = (k0 : ℤ) * u.order := by
      rw [HahnSeries.order_mul (hC_ne _ hk0) (pow_ne_zero k0 hu_ne),
        HahnSeries.C_apply, HahnSeries.order_single hk0, zero_add, hpow_ord u hu_ne]
    have htop := HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hterm_ne).symm
    rw [hterm_ord] at htop; exact htop h0
  · intro j _ hjne
    by_cases hlt : j < k0
    · rw [hk0_min j hlt, map_zero, zero_mul, HahnSeries.coeff_zero]
    · by_cases hcj : q.coeff j = 0
      · rw [hcj, map_zero, zero_mul, HahnSeries.coeff_zero]
      · have hgt : k0 < j := by omega
        have hord : (HahnSeries.C (Γ := ℤ) (q.coeff j) * u ^ j).order = (j : ℤ) * u.order := by
          rw [HahnSeries.order_mul (hC_ne _ hcj) (pow_ne_zero j hu_ne),
            HahnSeries.C_apply, HahnSeries.order_single hcj, zero_add, hpow_ord u hu_ne]
        exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hord]; nlinarith)
  · intro hnot; exact absurd (Finset.mem_range.mpr hk0_lt) hnot

private theorem disk_z7_ne_zero (Q : Disk11) :
    PowerSeries.map PadicInt.toZMod (diskSpec Q).zPS ≠ 0 := by
  intro hz0
  have h5 : toDualZ7 (diskSpec Q).zPS = modSer5ToDualZ7 (diskZ5 Q) :=
    congrArg modSer5ToDualZ7 (toModSer5_coords Q).2.2
  have h5' : toDualZ7 (diskSpec Q).zPS = 0 := by
    apply DualZ7.ext
    · rw [toDualZ7_c0]; exact congrArg (PowerSeries.coeff 0) hz0
    · rw [toDualZ7_c1]; exact congrArg (PowerSeries.coeff 1) hz0
  rw [h5'] at h5
  cases Q with
  | P0 =>
    have hc2 : PowerSeries.coeff 2 (PowerSeries.map PadicInt.toZMod (diskSpec .P0).zPS) = 0 := by
      rw [hz0, map_zero]
    have h2' : PadicInt.toZModPow 5 (PowerSeries.coeff 2 (diskSpec .P0).zPS) = 1 :=
      congrArg ModSer5.c2 (toModSer5_coords .P0).2.2
    have h2 : PadicInt.toZMod (PowerSeries.coeff 2 (diskSpec .P0).zPS) = 1 := by
      rw [← toZMod_comp_toZModPow 5 (by omega), h2']; decide
    rw [PowerSeries.coeff_map, h2] at hc2; exact one_ne_zero hc2
  | P1 => revert h5; decide
  | P2 => revert h5; decide
  | P3 => revert h5; decide
  | P4 => revert h5; decide
  | P5 => revert h5; decide
  | P6 => revert h5; decide
  | V0 => revert h5; decide
  | V1 => revert h5; decide
  | V2 => revert h5; decide
  | V3 => revert h5; decide

private def zmod5To7 : ZMod (7 ^ 5) →+* ZMod 7 :=
  ZMod.castHom (dvd_pow_self 7 (by omega)) (ZMod 7)

theorem disk_yz_linIndep_mod7 (Q : Disk11) (a b : ZMod 7) (hab : a ≠ 0 ∨ b ≠ 0)
    (h0 : a * zmod5To7 (diskY5 Q).c0 = b * zmod5To7 (diskZ5 Q).c0)
    (h1 : a * zmod5To7 (diskY5 Q).c1 = b * zmod5To7 (diskZ5 Q).c1)
    (h2 : a * zmod5To7 (diskY5 Q).c2 = b * zmod5To7 (diskZ5 Q).c2) : False := by
  cases Q <;> (revert a b hab h0 h1 h2; decide)

theorem disk_yz_not_proportional_mod7 (Q : Disk11) (a b : ZMod 7) (hab : a ≠ 0 ∨ b ≠ 0)
    (heq : PowerSeries.C a * PowerSeries.map PadicInt.toZMod (diskSpec Q).yPS =
           PowerSeries.C b * PowerSeries.map PadicInt.toZMod (diskSpec Q).zPS) : False := by
  have hy := (toModSer5_coords Q).2.1
  have hz := (toModSer5_coords Q).2.2
  have hc : ∀ (k : ℕ) (f : PowerSeries ℤ_[7]) (m : ModSer5)
      (h : toModSer5 f = m) (sel : ModSer5 → ZMod (7 ^ 5))
      (hsel : sel (toModSer5 f) = PadicInt.toZModPow 5 (PowerSeries.coeff k f)),
      PadicInt.toZMod (PowerSeries.coeff k f) = zmod5To7 (sel m) := fun k f m h sel hsel => by
    rw [← h, hsel]; exact (toZMod_comp_toZModPow 5 (by omega) _).symm
  have h0 := congrArg (PowerSeries.coeff 0) heq
  have h1 := congrArg (PowerSeries.coeff 1) heq
  have h2 := congrArg (PowerSeries.coeff 2) heq
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_map] at h0 h1 h2
  rw [hc 0 _ _ hy ModSer5.c0 rfl, hc 0 _ _ hz ModSer5.c0 rfl] at h0
  rw [hc 1 _ _ hy ModSer5.c1 rfl, hc 1 _ _ hz ModSer5.c1 rfl] at h1
  rw [hc 2 _ _ hy ModSer5.c2 rfl, hc 2 _ _ hz ModSer5.c2 rfl] at h2
  exact disk_yz_linIndep_mod7 Q a b hab h0 h1 h2

private theorem disk_yL_not_const_F7 (Q : Disk11) :
    ∀ c : ZMod 7,
      HahnSeries.ofPowerSeries ℤ (ZMod 7) (PowerSeries.map PadicInt.toZMod (diskSpec Q).yPS) /
      HahnSeries.ofPowerSeries ℤ (ZMod 7) (PowerSeries.map PadicInt.toZMod (diskSpec Q).zPS) ≠
        HahnSeries.C c := by
  intro c hc
  let ofPS7 := HahnSeries.ofPowerSeries ℤ (ZMod 7)
  let y7 := PowerSeries.map PadicInt.toZMod (diskSpec Q).yPS
  let z7 := PowerSeries.map PadicInt.toZMod (diskSpec Q).zPS
  have hz_ne : ofPS7 z7 ≠ 0 := fun h0 => disk_z7_ne_zero Q (ofPS_injective (by rwa [map_zero]))
  have heq_ps : PowerSeries.C (1 : ZMod 7) * y7 = PowerSeries.C c * z7 := by
    rw [map_one, one_mul]
    exact ofPS_injective (by rw [map_mul, ofPS_C, ← hc, div_mul_cancel₀ _ hz_ne])
  exact disk_yz_not_proportional_mod7 Q 1 c (Or.inl one_ne_zero) heq_ps

/-- Local Laurent series embedding `QfFuncField (ZMod 7) →+* LaurentSeries (ZMod 7)` at disk `Q`. -/
noncomputable def diskEmbF7 (Q : Disk11) :
    Stage2.QfFuncField (ZMod 7) →+* LaurentSeries (ZMod 7) := by
  let ofPS7 := HahnSeries.ofPowerSeries ℤ (ZMod 7)
  let x7 := PowerSeries.map PadicInt.toZMod (diskSpec Q).xPS
  let y7 := PowerSeries.map PadicInt.toZMod (diskSpec Q).yPS
  let z7 := PowerSeries.map PadicInt.toZMod (diskSpec Q).zPS
  let xL : LaurentSeries (ZMod 7) := ofPS7 x7 / ofPS7 z7
  let yL : LaurentSeries (ZMod 7) := ofPS7 y7 / ofPS7 z7
  let polyEmb : Polynomial (ZMod 7) →+* LaurentSeries (ZMod 7) :=
    Polynomial.eval₂RingHom (HahnSeries.C (Γ := ℤ)) yL
  have hpoly_inj : Function.Injective polyEmb := by
    rw [injective_iff_map_eq_zero]
    intro p hp; by_contra hne
    exact laurent_trans_of_not_const yL (disk_yL_not_const_F7 Q) p hne hp
  let rfEmb : RatFunc (ZMod 7) →+* LaurentSeries (ZMod 7) := IsFractionRing.lift hpoly_inj
  refine AdjoinRoot.lift rfEmb xL ?_
  have hrf : ∀ p : Polynomial (ZMod 7),
      rfEmb (algebraMap (Polynomial (ZMod 7)) (RatFunc (ZMod 7)) p) = polyEmb p :=
    IsFractionRing.lift_algebraMap hpoly_inj
  have hC : ∀ c : ZMod 7, polyEmb (Polynomial.C c) = HahnSeries.C c :=
    fun c => Polynomial.eval₂_C _ _
  have hX : polyEmb Polynomial.X = yL := Polynomial.eval₂_X _ _
  unfold Stage2.qfPolyY_ratFunc Stage2.qfPolyY
  simp only [Polynomial.eval₂_map, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_neg,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
    Polynomial.eval₂_one, Polynomial.eval₂_ofNat, RingHom.comp_apply,
    hrf, map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat, hC, hX]
  have hzq : qfPoly xL yL 1 = 0 := by
    have hz_ne : ofPS7 z7 ≠ 0 := fun h0 => disk_z7_ne_zero Q (ofPS_injective (by rwa [map_zero]))
    have hQ7 : qfPoly x7 y7 z7 = 0 := by
      rw [← Stage2.map_qfPoly, (diskSpec Q).qfPoly_PS, map_zero]
    have h1 : (ofPS7 z7) ^ 4 * qfPoly xL yL 1 = qfPoly (ofPS7 x7) (ofPS7 y7) (ofPS7 z7) := by
      have hhom := Stage2.qfPoly_homog (ofPS7 z7) xL yL 1
      rw [mul_one, show ofPS7 z7 * xL = ofPS7 x7 from mul_div_cancel₀ _ hz_ne,
        show ofPS7 z7 * yL = ofPS7 y7 from mul_div_cancel₀ _ hz_ne] at hhom
      exact hhom.symm
    rw [← Stage2.map_qfPoly, hQ7, map_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 4 hz_ne)
  unfold qfPoly at hzq; linear_combination hzq

theorem diskEmbF7_toFuncField (Q : Disk11) (k : ℕ) (v : Stage2.V k (ZMod 7)) :
    diskEmbF7 Q (Stage2.toFuncField k v) =
      HahnSeries.ofPowerSeries ℤ (ZMod 7)
        (Stage2.evalV k (Stage2.mapV k PowerSeries.C v)
          (PowerSeries.map PadicInt.toZMod (diskSpec Q).xPS)
          (PowerSeries.map PadicInt.toZMod (diskSpec Q).yPS)
          (PowerSeries.map PadicInt.toZMod (diskSpec Q).zPS)) /
      (HahnSeries.ofPowerSeries ℤ (ZMod 7)
        (PowerSeries.map PadicInt.toZMod (diskSpec Q).zPS)) ^ k := by
  let ofPS7 := HahnSeries.ofPowerSeries ℤ (ZMod 7)
  let x7 := PowerSeries.map PadicInt.toZMod (diskSpec Q).xPS
  let y7 := PowerSeries.map PadicInt.toZMod (diskSpec Q).yPS
  let z7 := PowerSeries.map PadicInt.toZMod (diskSpec Q).zPS
  have hz_ne : ofPS7 z7 ≠ 0 := fun h0 => disk_z7_ne_zero Q (ofPS_injective (by rwa [map_zero]))
  change diskEmbF7 Q (Stage2.affToFuncField (ZMod 7) (Stage2.toAffFunc k v)) = _
  rw [Stage2.toAffFunc_apply, map_sum, map_sum, Stage2.evalV, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hdeg := m.2.1
  have haffX : diskEmbF7 Q (Stage2.affToFuncField (ZMod 7) (Stage2.affX (ZMod 7))) =
      ofPS7 x7 / ofPS7 z7 := by
    change diskEmbF7 Q (Stage2.affToFuncField (ZMod 7) (AdjoinRoot.root (Stage2.qfPolyY (ZMod 7)))) = _
    rw [Stage2.affToFuncField_root]
    unfold diskEmbF7; dsimp only
    exact AdjoinRoot.lift_root _
  have haffY : diskEmbF7 Q (Stage2.affToFuncField (ZMod 7) (Stage2.affY (ZMod 7))) =
      ofPS7 y7 / ofPS7 z7 := by
    change diskEmbF7 Q (Stage2.affToFuncField (ZMod 7) (AdjoinRoot.of (Stage2.qfPolyY (ZMod 7)) Polynomial.X)) = _
    rw [Stage2.affToFuncField_of]
    unfold diskEmbF7; dsimp only
    rw [AdjoinRoot.lift_of, IsFractionRing.lift_algebraMap]; exact Polynomial.eval₂_X _ _
  have hc : diskEmbF7 Q (Stage2.affToFuncField (ZMod 7)
      (algebraMap (ZMod 7) (Stage2.QfAffRing (ZMod 7)) (v m))) = HahnSeries.C (v m) := by
    change diskEmbF7 Q (Stage2.affToFuncField (ZMod 7)
      (AdjoinRoot.of (Stage2.qfPolyY (ZMod 7)) (Polynomial.C (v m)))) = _
    rw [Stage2.affToFuncField_of]
    unfold diskEmbF7; dsimp only
    rw [AdjoinRoot.lift_of, IsFractionRing.lift_algebraMap]; exact Polynomial.eval₂_C _ _
  rw [Algebra.smul_def, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    hc, haffX, haffY, Stage2.mapV, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, ofPS_C]
  simp only [div_pow]
  have hpow : (ofPS7 z7) ^ k = (ofPS7 z7) ^ m.1.1 * (ofPS7 z7) ^ m.1.2.1 * (ofPS7 z7) ^ m.1.2.2 := by
    rw [← pow_add, ← pow_add, hdeg]
  rw [hpow]; field_simp [hz_ne]; rfl

def diskLch7 (Q : Disk11) : Stage2.V 1 (ZMod 7) := match Q with
  | .P1 => Stage2.monToV 1 0 1 0
  | _ => Stage2.monToV 1 1 0 0

def diskPowV17 (Q : Disk11) (d : ℕ) : Stage2.V d (ZMod 7) := match Q with
  | .P1 => Stage2.monToV d 0 d 0
  | _ => Stage2.monToV d d 0 0

noncomputable def diskLpar7 (Q : Disk11) : Stage2.V 1 (ZMod 7) := match Q with
  | .P1 => Stage2.monToV 1 0 0 1
  | .P6 => Stage2.monToV 1 0 0 1 - (PadicInt.toZMod (diskSpec .P6).z0) • Stage2.monToV 1 1 0 0
  | _ => Stage2.monToV 1 0 1 0 - (PadicInt.toZMod (diskSpec Q).y0) • Stage2.monToV 1 1 0 0

theorem diskLch7_ps (Q : Disk11) :
    Stage2.evalV 1 (Stage2.mapV 1 PowerSeries.C (diskLch7 Q))
      (PowerSeries.map PadicInt.toZMod (diskSpec Q).xPS)
      (PowerSeries.map PadicInt.toZMod (diskSpec Q).yPS)
      (PowerSeries.map PadicInt.toZMod (diskSpec Q).zPS) = 1 := by
  have hQ7 : qfPoly (PowerSeries.map PadicInt.toZMod (diskSpec Q).xPS)
      (PowerSeries.map PadicInt.toZMod (diskSpec Q).yPS)
      (PowerSeries.map PadicInt.toZMod (diskSpec Q).zPS) = 0 := by
    rw [← Stage2.map_qfPoly, (diskSpec Q).qfPoly_PS, map_zero]
  cases Q <;> (
    dsimp only [diskLch7]
    rw [Stage2.mapV_monToV, Stage2.evalV_monToV (by decide) _ _ _ hQ7]
    simp [diskSpec, DiskSpec.xPS, DiskSpec.yPS, DiskSpec.coordsFromW])

theorem diskPowV17_ps (Q : Disk11) (d : ℕ) :
    Stage2.evalV d (Stage2.mapV d PowerSeries.C (diskPowV17 Q d))
      (PowerSeries.map PadicInt.toZMod (diskSpec Q).xPS)
      (PowerSeries.map PadicInt.toZMod (diskSpec Q).yPS)
      (PowerSeries.map PadicInt.toZMod (diskSpec Q).zPS) = 1 := by
  have hQ7 : qfPoly (PowerSeries.map PadicInt.toZMod (diskSpec Q).xPS)
      (PowerSeries.map PadicInt.toZMod (diskSpec Q).yPS)
      (PowerSeries.map PadicInt.toZMod (diskSpec Q).zPS) = 0 := by
    rw [← Stage2.map_qfPoly, (diskSpec Q).qfPoly_PS, map_zero]
  cases Q <;> (
    dsimp only [diskPowV17]
    rw [Stage2.mapV_monToV, Stage2.evalV_monToV (by omega) _ _ _ hQ7]
    simp [diskSpec, DiskSpec.xPS, DiskSpec.yPS, DiskSpec.coordsFromW])

theorem diskLpar7_ps (Q : Disk11) :
    Stage2.evalV 1 (Stage2.mapV 1 PowerSeries.C (diskLpar7 Q))
      (PowerSeries.map PadicInt.toZMod (diskSpec Q).xPS)
      (PowerSeries.map PadicInt.toZMod (diskSpec Q).yPS)
      (PowerSeries.map PadicInt.toZMod (diskSpec Q).zPS) = PowerSeries.X := by
  have hQ7 : qfPoly (PowerSeries.map PadicInt.toZMod (diskSpec Q).xPS)
      (PowerSeries.map PadicInt.toZMod (diskSpec Q).yPS)
      (PowerSeries.map PadicInt.toZMod (diskSpec Q).zPS) = 0 := by
    rw [← Stage2.map_qfPoly, (diskSpec Q).qfPoly_PS, map_zero]
  cases Q <;> (
    dsimp only [diskLpar7]
    try rw [mapV_sub, Stage2.mapV_smul, evalV_sub, Stage2.evalV_smul]
    try rw [Stage2.mapV_monToV, Stage2.evalV_monToV (by decide) _ _ _ hQ7]
    try rw [Stage2.mapV_monToV, Stage2.evalV_monToV (by decide) _ _ _ hQ7]
    simp [diskSpec, DiskSpec.xPS, DiskSpec.yPS, DiskSpec.zPS, DiskSpec.coordsFromW,
      PowerSeries.map_C, PowerSeries.map_X])

theorem diskLch7_ev_ne_zero (Q : Disk11) :
    Stage2.evalV 1 (diskLch7 Q) (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2 ≠ 0 := by
  cases Q <;> (
    dsimp only [diskLch7]
    rw [Stage2.evalV_monToV (by decide) _ _ _ (diskF7Pt_qfPoly _)]
    decide)

theorem diskPowV17_ev_ne_zero (Q : Disk11) (d : ℕ) :
    Stage2.evalV d (diskPowV17 Q d) (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2 ≠ 0 := by
  cases Q <;> (
    dsimp only [diskPowV17]
    rw [Stage2.evalV_monToV (by omega) _ _ _ (diskF7Pt_qfPoly _)]
    simp only [diskF7Pt, pow_zero, mul_one, one_mul]
    exact pow_ne_zero d (by decide))

private theorem evalV_scale {R : Type*} [CommRing R] (d : ℕ) (v : Stage2.V d R) (t x y z : R) :
    Stage2.evalV d v (t * x) (t * y) (t * z) = t ^ d * Stage2.evalV d v x y z := by
  simp only [Stage2.evalV, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hdeg := m.2.1
  calc v m * (t * x) ^ m.1.1 * (t * y) ^ m.1.2.1 * (t * z) ^ m.1.2.2
      = t ^ (m.1.1 + m.1.2.1 + m.1.2.2) * (v m * x ^ m.1.1 * y ^ m.1.2.1 * z ^ m.1.2.2) := by
        rw [pow_add, pow_add]; ring
    _ = _ := by rw [hdeg]

/-- If `gbar ∈ V d (ZMod 7)` has order EXACTLY `1` at `diskPt7 Q`, then the coefficient of `T^1`
in its power series expansion on disk `Q` is nonzero mod 7. -/
theorem evalV_PS_coeff1_ne_zero_of_ord_one (Q : Disk11) (d : ℕ)
    (g : Stage2.V d ℤ_[7]) (gbar : Stage2.V d (ZMod 7)) (hg_red : Stage2.mapV d PadicInt.toZMod g = gbar)
    (hgbar_ne : gbar ≠ 0) (hord : Stage2.divHom d gbar hgbar_ne (Stage2.ptPlace (diskPt7 Q)) = 1) :
    PadicInt.toZMod (PowerSeries.coeff 1
      (Stage2.evalV d (Stage2.mapV d PowerSeries.C g)
        (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)) ≠ 0 := by
  intro hc1_zero
  let F : PowerSeries ℤ_[7] :=
    Stage2.evalV d (Stage2.mapV d PowerSeries.C g) (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS
  let map7 : PowerSeries ℤ_[7] →+* PowerSeries (ZMod 7) := PowerSeries.map PadicInt.toZMod
  let ofPS7 := HahnSeries.ofPowerSeries ℤ (ZMod 7)
  let x7 := map7 (diskSpec Q).xPS
  let y7 := map7 (diskSpec Q).yPS
  let z7 := map7 (diskSpec Q).zPS
  have hz_ne : ofPS7 z7 ≠ 0 := fun h0 => disk_z7_ne_zero Q (ofPS_injective (by rwa [map_zero]))
  have hQ7 : qfPoly x7 y7 z7 = 0 := by
    rw [← Stage2.map_qfPoly, (diskSpec Q).qfPoly_PS, map_zero]
  have hF7 : map7 F = Stage2.evalV d (Stage2.mapV d PowerSeries.C gbar) x7 y7 z7 := by
    simp only [F, Stage2.mapV_evalV]
    congr 1; ext m; simp [Stage2.mapV, map7, ← hg_red]
  have hF7_c0 : PowerSeries.coeff 0 (map7 F) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, hF7, Stage2.mapV_evalV]
    have hx0' : PowerSeries.constantCoeff x7 = PadicInt.toZMod (diskSpec Q).x0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [x7, map7, (diskSpec Q).coeff0_coords.1]
    have hy0' : PowerSeries.constantCoeff y7 = PadicInt.toZMod (diskSpec Q).y0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [y7, map7, (diskSpec Q).coeff0_coords.2.1]
    have hz0' : PowerSeries.constantCoeff z7 = PadicInt.toZMod (diskSpec Q).z0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [z7, map7, (diskSpec Q).coeff0_coords.2.2]
    rw [hx0', hy0', hz0']
    rcases diskSpec_toZMod_projEq_diskF7Pt Q with ⟨t, _, tx, ty, tz⟩
    rw [tx, ty, tz]
    have h0 := (Stage2.divHom_ptPlace_pos_iff d gbar hgbar_ne _ _ _ (diskF7Pt_ne Q) (diskF7Pt_qfPoly Q)).mp
      (by change 0 < Stage2.divHom d gbar hgbar_ne (Stage2.ptPlace (diskPt7 Q)); omega)
    have hmapC : Stage2.mapV d PowerSeries.constantCoeff (Stage2.mapV d PowerSeries.C gbar) = gbar := by
      ext m; simp [Stage2.mapV]
    rw [hmapC, evalV_scale, h0, mul_zero]
  let Lch := diskLch7 Q
  let Lpar := diskLpar7 Q
  let powV1 := diskPowV17 Q d
  have hLch_ps : Stage2.evalV 1 (Stage2.mapV 1 PowerSeries.C Lch) x7 y7 z7 = 1 := diskLch7_ps Q
  have hLch_d_ps : Stage2.evalV d (Stage2.mapV d PowerSeries.C powV1) x7 y7 z7 = 1 := diskPowV17_ps Q d
  have hLpar_ps : Stage2.evalV 1 (Stage2.mapV 1 PowerSeries.C Lpar) x7 y7 z7 = PowerSeries.X := diskLpar7_ps Q
  have hLch_ne : Lch ≠ 0 := by
    intro h0; rw [h0, Stage2.mapV_zero, Stage2.evalV_zero] at hLch_ps; exact zero_ne_one hLch_ps
  have hLpar_ne : Lpar ≠ 0 := by
    intro h0; rw [h0, Stage2.mapV_zero, Stage2.evalV_zero] at hLpar_ps
    have h1 := congrArg (PowerSeries.coeff 1) hLpar_ps
    simp at h1
  have hLch_d_ne : powV1 ≠ 0 := by
    intro h0; rw [h0, Stage2.mapV_zero, Stage2.evalV_zero] at hLch_d_ps; exact zero_ne_one hLch_d_ps
  have hLch_ev : Stage2.evalV 1 Lch (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2 ≠ 0 :=
    diskLch7_ev_ne_zero Q
  have hLch_d_ev : Stage2.evalV d powV1 (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2 ≠ 0 :=
    diskPowV17_ev_ne_zero Q d
  have hLpar_ev : Stage2.evalV 1 Lpar (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2 = 0 := by
    have h0 := congrArg (PowerSeries.coeff 0) hLpar_ps
    simp only [PowerSeries.coeff_X, OfNat.zero_ne_ofNat, ↓reduceIte] at h0
    rw [PowerSeries.coeff_zero_eq_constantCoeff, Stage2.mapV_evalV] at h0
    have hx0' : PowerSeries.constantCoeff x7 = PadicInt.toZMod (diskSpec Q).x0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [x7, map7, (diskSpec Q).coeff0_coords.1]
    have hy0' : PowerSeries.constantCoeff y7 = PadicInt.toZMod (diskSpec Q).y0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [y7, map7, (diskSpec Q).coeff0_coords.2.1]
    have hz0' : PowerSeries.constantCoeff z7 = PadicInt.toZMod (diskSpec Q).z0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [z7, map7, (diskSpec Q).coeff0_coords.2.2]
    have hmapC : Stage2.mapV 1 PowerSeries.constantCoeff (Stage2.mapV 1 PowerSeries.C Lpar) = Lpar := by
      ext m; simp [Stage2.mapV]
    rw [hx0', hy0', hz0', hmapC] at h0
    rcases diskSpec_toZMod_projEq_diskF7Pt Q with ⟨t, ht, tx, ty, tz⟩
    rw [tx, ty, tz, evalV_scale, pow_one] at h0
    exact (mul_eq_zero.mp h0).resolve_left ht
  let u : (Stage2.QfFuncField (ZMod 7))ˣ :=
    (Stage2.toFuncFieldUnit 1 Lpar hLpar_ne / Stage2.toFuncFieldUnit 1 Lch hLch_ne) /
    (Stage2.toFuncFieldUnit d gbar hgbar_ne / Stage2.toFuncFieldUnit d powV1 hLch_d_ne)
  have hu_ord : 0 ≤ Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) u := by
    have hord_lch : Stage2.divHom 1 Lch hLch_ne (Stage2.ptPlace (diskPt7 Q)) = 0 := by
      have hnn := Stage2.divHom_nonneg 1 Lch hLch_ne (Stage2.ptPlace (diskPt7 Q))
      simp only [Finsupp.zero_apply] at hnn
      have hnot := (Stage2.divHom_ptPlace_pos_iff 1 Lch hLch_ne _ _ _ (diskF7Pt_ne Q) (diskF7Pt_qfPoly Q)).not.mpr hLch_ev
      change ¬ (0 < Stage2.divHom 1 Lch hLch_ne (Stage2.ptPlace (diskPt7 Q))) at hnot; omega
    have hord_lch_d : Stage2.divHom d powV1 hLch_d_ne (Stage2.ptPlace (diskPt7 Q)) = 0 := by
      have hnn := Stage2.divHom_nonneg d powV1 hLch_d_ne (Stage2.ptPlace (diskPt7 Q))
      simp only [Finsupp.zero_apply] at hnn
      have hnot := (Stage2.divHom_ptPlace_pos_iff d powV1 hLch_d_ne _ _ _ (diskF7Pt_ne Q) (diskF7Pt_qfPoly Q)).not.mpr hLch_d_ev
      change ¬ (0 < Stage2.divHom d powV1 hLch_d_ne (Stage2.ptPlace (diskPt7 Q))) at hnot; omega
    have hord_lpar : 1 ≤ Stage2.divHom 1 Lpar hLpar_ne (Stage2.ptPlace (diskPt7 Q)) := by
      have hpos := (Stage2.divHom_ptPlace_pos_iff 1 Lpar hLpar_ne _ _ _ (diskF7Pt_ne Q) (diskF7Pt_qfPoly Q)).mpr hLpar_ev
      change 0 < Stage2.divHom 1 Lpar hLpar_ne (Stage2.ptPlace (diskPt7 Q)) at hpos; omega
    simp only [u, Stage2.ordAt_div]
    have h1 : Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) (Stage2.toFuncFieldUnit 1 Lpar hLpar_ne) -
        Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) (Stage2.toFuncFieldUnit 1 Lch hLch_ne) =
        Stage2.divHom 1 Lpar hLpar_ne (Stage2.ptPlace (diskPt7 Q)) -
        Stage2.divHom 1 Lch hLch_ne (Stage2.ptPlace (diskPt7 Q)) := by
      simp [Stage2.divHom, Stage2.divFuncRaw_apply]
    have h2 : Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) (Stage2.toFuncFieldUnit d gbar hgbar_ne) -
        Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) (Stage2.toFuncFieldUnit d powV1 hLch_d_ne) =
        Stage2.divHom d gbar hgbar_ne (Stage2.ptPlace (diskPt7 Q)) -
        Stage2.divHom d powV1 hLch_d_ne (Stage2.ptPlace (diskPt7 Q)) := by
      simp [Stage2.divHom, Stage2.divFuncRaw_apply]
    omega
  -- Write `u = Av / Bv` with `Bv(diskPt7 Q) ≠ 0`, showing `(diskEmbF7 Q u).order ≥ 0`.
  have hemb_u_nn : 0 ≤ (diskEmbF7 Q u.val).order := by
    let Bdiv := Stage2.divNegPart (Stage2.divFuncRaw u)
    have hB_nn : 0 ≤ Bdiv := Stage2.divNegPart_nonneg _
    have hB_Q : Bdiv (Stage2.ptPlace (diskPt7 Q)) = 0 := by
      simp only [Bdiv, Stage2.divNegPart, Finsupp.mapRange_apply, Stage2.divFuncRaw_apply]; omega
    let degB : ℕ := (Stage2.degDiv Bdiv).toNat + 5
    obtain ⟨Bv, hBv_ne, hBv_mem, hBv_ord⟩ := exists_avoiding_hom_mod7 Bdiv hB_nn
      {Stage2.ptPlace (diskPt7 Q)} degB (by
        have := Stage2.degDiv_nonneg_of_nonneg hB_nn
        simp only [Finset.sum_singleton, Stage2.placeDeg_ptPlace]; omega)
    have hBv_Q0 : Stage2.divHom degB Bv hBv_ne (Stage2.ptPlace (diskPt7 Q)) = 0 := by
      rw [hBv_ord _ (Finset.mem_singleton_self _), hB_Q]
    have huB_mem : u.val * Stage2.toFuncField degB Bv ∈ Stage2.rrSpace (degB • Stage2.H_Z (ZMod 7)) := by
      intro h0 p
      have hu_eq : Units.mk0 (u.val * Stage2.toFuncField degB Bv) h0 = u * Stage2.toFuncFieldUnit degB Bv hBv_ne := by
        ext; rfl
      rw [hu_eq, Stage2.ordAt_mul]
      have h1 := hBv_mem hBv_ne p
      have h2 := congrFun (congrArg DFunLike.coe (Stage2.divPosPart_sub_divNegPart (Stage2.divFuncRaw u))) p
      have h3 : 0 ≤ Stage2.divPosPart (Stage2.divFuncRaw u) p := Stage2.divPosPart_nonneg _ p
      dsimp only [Bdiv] at h1
      simp only [Stage2.divHom, Finsupp.add_apply, Finsupp.sub_apply, Stage2.divFuncRaw_apply,
        Finsupp.smul_apply, nsmul_eq_mul] at h1 h2 ⊢
      omega
    obtain ⟨Av, hAv_eq⟩ := Stage2.toFuncField_surj_rrSpace degB huB_mem
    have hu_div : u.val = Stage2.toFuncField degB Av / Stage2.toFuncField degB Bv :=
      eq_div_of_mul_eq (Stage2.toFuncFieldUnit degB Bv hBv_ne).ne_zero hAv_eq.symm
    have hB_ev_ne : Stage2.evalV degB Bv (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2 ≠ 0 :=
      (Stage2.divHom_ptPlace_pos_iff degB Bv hBv_ne _ _ _ (diskF7Pt_ne Q) (diskF7Pt_qfPoly Q)).not.mp
        (by change ¬ (0 < Stage2.divHom degB Bv hBv_ne (Stage2.ptPlace (diskPt7 Q))); omega)
    have hB_ps_c0 : PowerSeries.coeff 0 (Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Bv) x7 y7 z7) ≠ 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, Stage2.mapV_evalV]
      have hx0' : PowerSeries.constantCoeff x7 = PadicInt.toZMod (diskSpec Q).x0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [x7, map7, (diskSpec Q).coeff0_coords.1]
      have hy0' : PowerSeries.constantCoeff y7 = PadicInt.toZMod (diskSpec Q).y0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [y7, map7, (diskSpec Q).coeff0_coords.2.1]
      have hz0' : PowerSeries.constantCoeff z7 = PadicInt.toZMod (diskSpec Q).z0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [z7, map7, (diskSpec Q).coeff0_coords.2.2]
      have hmapC : Stage2.mapV degB PowerSeries.constantCoeff (Stage2.mapV degB PowerSeries.C Bv) = Bv := by
        ext m; simp [Stage2.mapV]
      rw [hx0', hy0', hz0', hmapC]
      rcases diskSpec_toZMod_projEq_diskF7Pt Q with ⟨t, ht, tx, ty, tz⟩
      rw [tx, ty, tz, evalV_scale]
      exact mul_ne_zero (pow_ne_zero degB ht) hB_ev_ne
    have hB_unit : IsUnit (Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Bv) x7 y7 z7) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (by
        rwa [← PowerSeries.coeff_zero_eq_constantCoeff]))
    let qPS : PowerSeries (ZMod 7) :=
      Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Av) x7 y7 z7 * hB_unit.unit⁻¹.1
    have hemb_q : diskEmbF7 Q u.val = ofPS7 qPS := by
      have hemb_u : diskEmbF7 Q u.val =
          ofPS7 (Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Av) x7 y7 z7) /
          ofPS7 (Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Bv) x7 y7 z7) := by
        rw [hu_div, map_div₀, diskEmbF7_toFuncField Q degB Av, diskEmbF7_toFuncField Q degB Bv,
          div_div_div_cancel_right₀ (pow_ne_zero degB hz_ne)]
      rw [hemb_u, div_eq_iff (fun h0 => hB_unit.ne_zero (ofPS_injective (by rwa [map_zero]))),
        ← map_mul]
      congr 1; dsimp only [qPS]; rw [mul_assoc, hB_unit.val_inv_mul, mul_one]
    rw [hemb_q]
    exact ofPS_order_nonneg qPS
  -- On the other hand `diskEmbF7 Q u.val = ofPS7 X / ofPS7 (map7 F)` has order `≤ -1`!
  have hemb_u_eq : diskEmbF7 Q u.val = ofPS7 PowerSeries.X / ofPS7 (map7 F) := by
    have hu_val : u.val = (Stage2.toFuncField 1 Lpar / Stage2.toFuncField 1 Lch) /
        (Stage2.toFuncField d gbar / Stage2.toFuncField d powV1) := by
      simp [u, Stage2.toFuncFieldUnit]
    rw [hu_val, map_div₀, map_div₀, map_div₀, diskEmbF7_toFuncField Q 1 Lpar, diskEmbF7_toFuncField Q 1 Lch,
      diskEmbF7_toFuncField Q d gbar, diskEmbF7_toFuncField Q d powV1,
      div_div_div_cancel_right₀ (pow_ne_zero 1 hz_ne),
      div_div_div_cancel_right₀ (pow_ne_zero d hz_ne), hLpar_ps, hLch_ps, hLch_d_ps,
      ← hF7, map_one, div_one, div_one]
  have hF7_ne : ofPS7 (map7 F) ≠ 0 := by
    intro h0
    have hu0 : diskEmbF7 Q u.val = 0 := by rw [hemb_u_eq, h0, div_zero]
    exact u.ne_zero ((diskEmbF7 Q).injective (hu0.trans (map_zero _).symm))
  have hF7_ord2 : 2 ≤ (ofPS7 (map7 F)).order := by
    by_contra hlt; push Not at hlt
    have hF7_nn : 0 ≤ (ofPS7 (map7 F)).order := ofPS_order_nonneg (map7 F)
    have hcases : (ofPS7 (map7 F)).order = 0 ∨ (ofPS7 (map7 F)).order = 1 := by omega
    rcases hcases with h0 | h1
    · exact HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hF7_ne).symm
        (by rw [h0]; show (ofPS7 (map7 F)).coeff (0 : ℕ) = 0; rw [ofPS_coeff_nat]; exact hF7_c0)
    · have hc1' : (ofPS7 (map7 F)).coeff 1 = 0 := by
        show (ofPS7 (map7 F)).coeff (1 : ℕ) = 0
        rw [ofPS_coeff_nat, PowerSeries.coeff_map]; exact hc1_zero
      exact HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hF7_ne).symm
        (by rw [h1]; exact hc1')
  have hX_ord : (ofPS7 (PowerSeries.X : PowerSeries (ZMod 7))).order = 1 :=
    Stage2.laurent_order_eq (by
        show (ofPS7 (PowerSeries.X : PowerSeries (ZMod 7))).coeff (1 : ℕ) ≠ 0
        rw [ofPS_coeff_nat]; simp)
      (fun j hj => by
        cases j with
        | ofNat k =>
          rw [Int.ofNat_eq_natCast] at hj ⊢
          have hk0 : k = 0 := by omega
          subst hk0
          rw [ofPS_coeff_nat]; simp
        | negSucc k => exact ofPS_coeff_neg _ (Int.negSucc_lt_zero k))
  have hmul : diskEmbF7 Q u.val * ofPS7 (map7 F) = ofPS7 PowerSeries.X := by
    rw [hemb_u_eq, div_mul_cancel₀ _ hF7_ne]
  have hu_ne_emb : diskEmbF7 Q u.val ≠ 0 :=
    fun h0 => u.ne_zero ((diskEmbF7 Q).injective (h0.trans (map_zero _).symm))
  have hord_mul := congrArg HahnSeries.order hmul
  rw [HahnSeries.order_mul hu_ne_emb hF7_ne, hX_ord] at hord_mul
  omega

/-- **Squarefree Effective-Divisor Splitting over `ℚ_[7]`**:
If `E : Div ℚ_[7]` is effective (`0 ≤ E`) and `redDiv7 E` is a sum of distinct `𝔽_7`-points
`∑ Q ∈ S, ptPlace (diskPt7 Q)`, then `E` splits uniquely into `ℚ_[7]`-rational tiny points
`E = ∑ Q ∈ S, ptPlace (diskParamPt Q (m Q))`! -/
theorem split_eff_of_squarefree_red {E : Stage2.Div ℚ_[7]} (hE : 0 ≤ E)
    (S : Finset Disk11)
    (hred : redDiv7 E = ∑ Q ∈ S, Finsupp.single (Stage2.ptPlace (diskPt7 Q)) 1) :
    ∃ m : Disk11 → ℤ_[7],
      E = ∑ Q ∈ S, Finsupp.single (Stage2.ptPlace (diskParamPt Q (m Q))) 1 := by
  let D0 : Stage2.Div (ZMod 7) := ∑ Q ∈ S, Finsupp.single (Stage2.ptPlace (diskPt7 Q)) 1
  have hD0_nn : 0 ≤ D0 := Finset.sum_nonneg fun Q _ => Finsupp.single_nonneg.mpr (by norm_num)
  have hD0_deg : Stage2.degDiv D0 = S.card := by
    simp [D0, map_sum, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
  have hE_deg : Stage2.degDiv E = S.card := by
    rw [← degDiv_redDiv7 E, hred, hD0_deg]
  have hD0_apply : ∀ Q ∈ S, D0 (Stage2.ptPlace (diskPt7 Q)) = 1 := fun Q hQ => by
    change (∑ Q' ∈ S, Finsupp.single (Stage2.ptPlace (diskPt7 Q')) (1 : ℤ)) (Stage2.ptPlace (diskPt7 Q)) = 1
    rw [div_sum_apply, Finset.sum_eq_single Q]
    · exact Finsupp.single_eq_same
    · intro Q' _ hne
      exact Finsupp.single_eq_of_ne (fun h => hne (diskPt7_injective (Stage2.ptPlace_injective (ZMod 7) h)).symm)
    · intro h; exact absurd hQ h
  let S_pl : Finset (Stage2.Place (ZMod 7)) := S.image (fun Q => Stage2.ptPlace (diskPt7 Q))
  have hSpl_deg : ∑ v ∈ S_pl, Stage2.placeDeg v = S.card := by
    rw [Finset.sum_image (fun _ _ _ _ h => diskPt7_injective (Stage2.ptPlace_injective (ZMod 7) h))]
    simp [Stage2.placeDeg_ptPlace]
  let d : ℕ := S.card + 3
  obtain ⟨gbar, hgbar_ne, hgbar_mem, hgbar_ord⟩ :=
    exists_avoiding_hom_mod7 D0 hD0_nn S_pl d (by rw [hD0_deg, hSpl_deg]; omega)
  have hsp_eq : Stage2.specSubspace ℤ_[7] PadicInt.toZMod d (Stage2.homSpace d E) =
      Stage2.homSpace d D0 := by
    have h1 := Stage2.specSubspace_homSpace_eq (R := ℤ_[7]) PadicInt.toZMod hE
      (by rw [hE_deg]; omega : (Stage2.degDiv E).toNat + 3 ≤ d)
    rwa [← Stage2.specDiv_of_nonneg (R := ℤ_[7]) PadicInt.toZMod hE, ← redDiv7, hred] at h1
  have hgbar_sp : gbar ∈ Stage2.specSubspace ℤ_[7] PadicInt.toZMod d (Stage2.homSpace d E) :=
    hsp_eq.symm ▸ hgbar_mem
  have hlift : ∃ g : Stage2.V d ℤ_[7],
      g ∈ Stage2.satLattice ℤ_[7] d (Stage2.homSpace d E) ∧
      Stage2.mapV d PadicInt.toZMod g = gbar := by
    refine Submodule.span_induction (p := fun w _ =>
      ∃ g : Stage2.V d ℤ_[7], g ∈ Stage2.satLattice ℤ_[7] d (Stage2.homSpace d E) ∧
        Stage2.mapV d PadicInt.toZMod g = w) ?_ ?_ ?_ ?_ hgbar_sp
    · rintro _ ⟨g, hg, rfl⟩; exact ⟨g, hg, rfl⟩
    · exact ⟨0, Submodule.zero_mem _, Stage2.mapV_zero d _⟩
    · rintro _ _ _ _ ⟨g1, hg1, rfl⟩ ⟨g2, hg2, rfl⟩
      exact ⟨g1 + g2, Submodule.add_mem _ hg1 hg2, Stage2.mapV_add d _ g1 g2⟩
    · rintro c _ _ ⟨g, hg, rfl⟩
      refine ⟨(c.val : ℤ_[7]) • g, Submodule.smul_mem _ _ hg, ?_⟩
      rw [Stage2.mapV_smul, map_natCast, ZMod.natCast_zmod_val]
  rcases hlift with ⟨g, hg_lat, hg_red⟩
  let gQ7 : Stage2.V d ℚ_[7] := Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g
  have hgQ7_ne : gQ7 ≠ 0 := by
    intro h0; apply hgbar_ne; rw [← hg_red]; ext t
    have ht : ((g t : ℤ_[7]) : ℚ_[7]) = 0 := congrFun h0 t
    simp [Stage2.mapV, PadicInt.coe_eq_zero.mp ht]
  have hE_le_g : E ≤ Stage2.divHom d gQ7 hgQ7_ne := hg_lat hgQ7_ne
  have hex_m : ∀ Q ∈ S, ∃ m : ℤ_[7],
      Stage2.evalV d g (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 = 0 := by
    intro Q hQ
    let F : PowerSeries ℤ_[7] :=
      Stage2.evalV d (Stage2.mapV d PowerSeries.C g)
        (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS
    have hord_Q : Stage2.divHom d gbar hgbar_ne (Stage2.ptPlace (diskPt7 Q)) = 1 := by
      rw [hgbar_ord _ (Finset.mem_image_of_mem _ hQ), hD0_apply Q hQ]
    have hc0 : (7 : ℤ_[7]) ∣ PowerSeries.coeff 0 F := by
      rw [← toZMod_eq_zero_iff_dvd_seven, PowerSeries.coeff_zero_eq_constantCoeff]
      have h0 := (Stage2.divHom_ptPlace_pos_iff d gbar hgbar_ne _ _ _ (diskF7Pt_ne Q) (diskF7Pt_qfPoly Q)).mp
        (by change 0 < Stage2.divHom d gbar hgbar_ne (Stage2.ptPlace (diskPt7 Q)); omega)
      rcases (diskSpec Q).coeff0_coords with ⟨hx0, hy0, hz0⟩
      rcases diskSpec_toZMod_projEq_diskF7Pt Q with ⟨t, _, tx, ty, tz⟩
      have hF0 : PowerSeries.constantCoeff F =
          Stage2.evalV d g (diskSpec Q).x0 (diskSpec Q).y0 (diskSpec Q).z0 := by
        simp only [F, Stage2.mapV_evalV, ← PowerSeries.coeff_zero_eq_constantCoeff, hx0, hy0, hz0]
        have hmap : Stage2.mapV d PowerSeries.constantCoeff (Stage2.mapV d PowerSeries.C g) = g := by
          ext t; simp [Stage2.mapV]
        rw [hmap]
      rw [hF0, Stage2.mapV_evalV, hg_red, tx, ty, tz, evalV_scale, h0, mul_zero]
    have hc1 := evalV_PS_coeff1_ne_zero_of_ord_one Q d g gbar hg_red hgbar_ne hord_Q
    rcases (powerSeries_hensel_unique_root F hc0 hc1).exists with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hev : evalPS (7 * m) (dvd_mul_right 7 m) F =
        Stage2.evalV d g (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 := by
      simp only [F, Stage2.mapV_evalV]
      have hmap : Stage2.mapV d (evalPS (7 * m) (dvd_mul_right 7 m)) (Stage2.mapV d PowerSeries.C g) = g := by
        ext t; simp [Stage2.mapV, evalPS_C]
      rw [hmap]; rfl
    rwa [← hev]
  let m : Disk11 → ℤ_[7] := fun Q => if hQ : Q ∈ S then Classical.choose (hex_m Q hQ) else 0
  have hm_van : ∀ Q ∈ S,
      Stage2.evalV d gQ7 ((diskParam Q (m Q)).1 : ℚ_[7]) ((diskParam Q (m Q)).2.1 : ℚ_[7])
        ((diskParam Q (m Q)).2.2 : ℚ_[7]) = 0 := by
    intro Q hQ
    have h0 : Stage2.evalV d g (diskParam Q (m Q)).1 (diskParam Q (m Q)).2.1 (diskParam Q (m Q)).2.2 = 0 := by
      simp only [m, hQ, ↓reduceDIte]; exact Classical.choose_spec (hex_m Q hQ)
    have h1 := congrArg (algebraMap ℤ_[7] ℚ_[7]) h0
    rw [Stage2.mapV_evalV, map_zero] at h1; exact h1
  have hQ_mem_E : ∀ Q ∈ S, 1 ≤ E (Stage2.ptPlace (diskParamPt Q (m Q))) := by
    intro Q hQ
    set P_Q := Stage2.ptPlace (diskParamPt Q (m Q))
    have hpos_g : 1 ≤ Stage2.divHom d gQ7 hgQ7_ne P_Q := by
      have hpos := (Stage2.divHom_ptPlace_pos_iff d gQ7 hgQ7_ne _ _ _
        (diskParam_coe_ne Q (m Q)) (diskParam_coe_qfPoly Q (m Q))).mpr (hm_van Q hQ)
      change 0 < Stage2.divHom d gQ7 hgQ7_ne P_Q at hpos; omega
    let R : Stage2.Div ℚ_[7] := Stage2.divHom d gQ7 hgQ7_ne - Finsupp.single P_Q 1
    have hR_nn : 0 ≤ R := fun u => by
      simp only [R, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.zero_apply]
      split_ifs with hu
      · rw [← hu]; omega
      · rw [sub_zero]; exact Stage2.divHom_nonneg d gQ7 hgQ7_ne u
    have hred_g : redDiv7 (Stage2.divHom d gQ7 hgQ7_ne) = Stage2.divHom d gbar hgbar_ne := by
      have h1 : redDiv7 (Stage2.divHom d gQ7 hgQ7_ne) =
          Stage2.divHom d (Stage2.mapV d PadicInt.toZMod g) (by rwa [hg_red]) :=
        Stage2.specDiv_divHom_primitive (R := ℤ_[7]) (K := ℚ_[7]) PadicInt.toZMod g
          (by rwa [hg_red])
      have h2 : Stage2.divHom d (Stage2.mapV d PadicInt.toZMod g) (by rwa [hg_red]) =
          Stage2.divHom d gbar hgbar_ne := by
        subst hg_red; rfl
      exact h1.trans h2
    have hred_R_Q : redDiv7 R (Stage2.ptPlace (diskPt7 Q)) = 0 := by
      have hsub : redDiv7 R = redDiv7 (Stage2.divHom d gQ7 hgQ7_ne) - redDiv7 (Finsupp.single P_Q 1) :=
        map_sub redDiv7 _ _
      rw [hred_g, redDiv7_ptPlace, redPt7_diskParamPt] at hsub
      have hv := congrFun (congrArg DFunLike.coe hsub) (Stage2.ptPlace (diskPt7 Q))
      simp only [Finsupp.sub_apply, Finsupp.single_eq_same] at hv
      rw [hgbar_ord _ (Finset.mem_image_of_mem _ hQ), hD0_apply Q hQ] at hv
      omega
    by_contra hlt; push Not at hlt
    have hE_PQ0 : E P_Q = 0 := by
      have h0 := hE P_Q; simp only [Finsupp.zero_apply] at h0; omega
    have hE_le_R : E ≤ R := fun u => by
      by_cases hu : u = P_Q
      · subst hu; rw [hE_PQ0]; exact hR_nn P_Q
      · simp only [R, Finsupp.sub_apply, Finsupp.single_eq_of_ne hu, sub_zero]
        exact hE_le_g u
    have hred_sub := redDiv7_nonneg (sub_nonneg.mpr hE_le_R) (Stage2.ptPlace (diskPt7 Q))
    rw [map_sub] at hred_sub
    have hred_sub' : (0 : ℤ) ≤ redDiv7 R (Stage2.ptPlace (diskPt7 Q)) -
        redDiv7 E (Stage2.ptPlace (diskPt7 Q)) := by
      simpa only [Finsupp.sub_apply, Finsupp.zero_apply] using hred_sub
    rw [hred_R_Q, hred] at hred_sub'
    have h1 := hD0_apply Q hQ
    change (0 : ℤ) ≤ 0 - D0 (Stage2.ptPlace (diskPt7 Q)) at hred_sub'
    omega
  let E_split : Stage2.Div ℚ_[7] := ∑ Q ∈ S, Finsupp.single (Stage2.ptPlace (diskParamPt Q (m Q))) 1
  have hle_E : E_split ≤ E := fun u => by
    change (∑ Q ∈ S, Finsupp.single (Stage2.ptPlace (diskParamPt Q (m Q))) (1 : ℤ)) u ≤ E u
    rw [div_sum_apply]
    by_cases hex : ∃ Q ∈ S, Stage2.ptPlace (diskParamPt Q (m Q)) = u
    · rcases hex with ⟨Q, hQ, rfl⟩
      rw [Finset.sum_eq_single Q]
      · rw [Finsupp.single_eq_same]; exact hQ_mem_E Q hQ
      · intro Q' _ hne
        have hpt_ne : Stage2.ptPlace (diskParamPt Q (m Q)) ≠ Stage2.ptPlace (diskParamPt Q' (m Q')) :=
          fun h => hne (ptPlace_diskParamPt_inj h).1.symm
        exact Finsupp.single_eq_of_ne hpt_ne
      · intro h; exact absurd hQ h
    · push Not at hex
      have h0 : ∑ Q ∈ S, Finsupp.single (Stage2.ptPlace (diskParamPt Q (m Q))) (1 : ℤ) u = 0 :=
        Finset.sum_eq_zero fun Q hQ => Finsupp.single_eq_of_ne (Ne.symm (hex Q hQ))
      rw [h0]; exact hE u
  have hdeg_split : Stage2.degDiv E_split = Stage2.degDiv E := by
    rw [hE_deg]; simp [E_split, map_sum, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
  exact ⟨m, (Stage2.eq_of_le_of_degDiv_eq hle_E hdeg_split).symm⟩

/-! ## Section 4: Noncollinear Triples `B3_A`, `B3_B`, `B3_C` and Unique Tiny Representations -/

/-- A noncollinear triple of 3 distinct `Disk11` disks over `𝔽_7`. -/
structure DiskTriple where
  q0 : Disk11
  q1 : Disk11
  q2 : Disk11
  h01 : q0 ≠ q1
  h02 : q0 ≠ q2
  h12 : q1 ≠ q2
  hdet : Matrix.det ![![(diskF7Pt q0).1, (diskF7Pt q0).2.1, (diskF7Pt q0).2.2],
                       ![(diskF7Pt q1).1, (diskF7Pt q1).2.1, (diskF7Pt q1).2.2],
                       ![(diskF7Pt q2).1, (diskF7Pt q2).2.1, (diskF7Pt q2).2.2]] ≠ 0

def B3_A : DiskTriple := ⟨.P1, .P2, .P3, by decide, by decide, by decide, by decide⟩
def B3_B : DiskTriple := ⟨.V0, .V1, .V2, by decide, by decide, by decide, by decide⟩
def B3_C : DiskTriple := ⟨.P0, .P4, .P5, by decide, by decide, by decide, by decide⟩

def DiskTriple.toFinset (T : DiskTriple) : Finset Disk11 := {T.q0, T.q1, T.q2}

noncomputable def DiskTriple.divMod7 (T : DiskTriple) : Stage2.Div (ZMod 7) :=
  Finsupp.single (Stage2.ptPlace (diskPt7 T.q0)) 1 +
  Finsupp.single (Stage2.ptPlace (diskPt7 T.q1)) 1 +
  Finsupp.single (Stage2.ptPlace (diskPt7 T.q2)) 1

noncomputable def DiskTriple.divQ7 (T : DiskTriple) (m0 m1 m2 : ℤ_[7]) : Stage2.Div ℚ_[7] :=
  Finsupp.single (Stage2.ptPlace (diskParamPt T.q0 m0)) 1 +
  Finsupp.single (Stage2.ptPlace (diskParamPt T.q1 m1)) 1 +
  Finsupp.single (Stage2.ptPlace (diskParamPt T.q2 m2)) 1

theorem DiskTriple.divMod7_nonneg (T : DiskTriple) : 0 ≤ T.divMod7 := by
  exact add_nonneg (add_nonneg (Finsupp.single_nonneg.mpr (by norm_num))
    (Finsupp.single_nonneg.mpr (by norm_num))) (Finsupp.single_nonneg.mpr (by norm_num))

theorem DiskTriple.divQ7_nonneg (T : DiskTriple) (m0 m1 m2 : ℤ_[7]) : 0 ≤ T.divQ7 m0 m1 m2 := by
  exact add_nonneg (add_nonneg (Finsupp.single_nonneg.mpr (by norm_num))
    (Finsupp.single_nonneg.mpr (by norm_num))) (Finsupp.single_nonneg.mpr (by norm_num))

theorem DiskTriple.degDiv_divMod7 (T : DiskTriple) : Stage2.degDiv T.divMod7 = 3 := by
  simp [DiskTriple.divMod7, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]

theorem DiskTriple.degDiv_divQ7 (T : DiskTriple) (m0 m1 m2 : ℤ_[7]) :
    Stage2.degDiv (T.divQ7 m0 m1 m2) = 3 := by
  simp [DiskTriple.divQ7, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]

theorem DiskTriple.redDiv7_divQ7 (T : DiskTriple) (m0 m1 m2 : ℤ_[7]) :
    redDiv7 (T.divQ7 m0 m1 m2) = T.divMod7 := by
  simp [DiskTriple.divQ7, DiskTriple.divMod7, redDiv7_ptPlace, redPt7_diskParamPt]

theorem DiskTriple.homSpace_one_divMod7_eq_bot (T : DiskTriple) :
    Stage2.homSpace 1 T.divMod7 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro L hL
  by_contra hL_ne
  let mx : Stage2.ReducedMon 1 := ⟨(1, 0, 0), by decide, by decide⟩
  let my : Stage2.ReducedMon 1 := ⟨(0, 1, 0), by decide, by decide⟩
  let mz : Stage2.ReducedMon 1 := ⟨(0, 0, 1), by decide, by decide⟩
  let v : Fin 3 → ZMod 7 := ![L mx, L my, L mz]
  have hev : ∀ Q : Disk11, Stage2.evalV 1 L (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2 =
      L mx * (diskF7Pt Q).1 + L my * (diskF7Pt Q).2.1 + L mz * (diskF7Pt Q).2.2 := fun Q => by
    have hfin : (Finset.univ : Finset (Stage2.ReducedMon 1)) = {mx, my, mz} := by
      ext ⟨⟨a, b, c⟩, hd, _⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      dsimp only at hd
      have hcases : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by omega
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hxy : mx ≠ my := by decide
    have hxz : mx ≠ mz := by decide
    have hyz : my ≠ mz := by decide
    rw [Stage2.evalV, hfin, Finset.sum_insert (by simp [hxy, hxz]),
      Finset.sum_insert (by simp [hyz]), Finset.sum_singleton]
    simp only [mx, my, mz, pow_one, pow_zero, mul_one]; ring
  have hvan : ∀ Q, (Q = T.q0 ∨ Q = T.q1 ∨ Q = T.q2) →
      L mx * (diskF7Pt Q).1 + L my * (diskF7Pt Q).2.1 + L mz * (diskF7Pt Q).2.2 = 0 := by
    intro Q hQ
    rw [← hev Q]
    refine (Stage2.divHom_ptPlace_pos_iff 1 L hL_ne _ _ _ (diskF7Pt_ne Q) (diskF7Pt_qfPoly Q)).mp ?_
    have hle := hL hL_ne (Stage2.ptPlace (diskPt7 Q))
    have hpos : 1 ≤ T.divMod7 (Stage2.ptPlace (diskPt7 Q)) := by
      rcases hQ with rfl | rfl | rfl <;>
        simp only [DiskTriple.divMod7, Finsupp.add_apply, Finsupp.single_apply] <;>
        split_ifs <;> omega
    change 0 < Stage2.divHom 1 L hL_ne (Stage2.ptPlace (diskPt7 Q)); omega
  let M : Matrix (Fin 3) (Fin 3) (ZMod 7) :=
    !![(diskF7Pt T.q0).1, (diskF7Pt T.q0).2.1, (diskF7Pt T.q0).2.2;
       (diskF7Pt T.q1).1, (diskF7Pt T.q1).2.1, (diskF7Pt T.q1).2.2;
       (diskF7Pt T.q2).1, (diskF7Pt T.q2).2.1, (diskF7Pt T.q2).2.2]
  have hMv : M.mulVec v = 0 := by
    ext i
    fin_cases i
    · simpa [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using hvan T.q0 (Or.inl rfl)
    · simpa [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using hvan T.q1 (Or.inr (Or.inl rfl))
    · simpa [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using hvan T.q2 (Or.inr (Or.inr rfl))
  have hv0 : v = 0 := by
    have h1 := congrArg (M.adjugate.mulVec) hMv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_left T.hdet
  apply hL_ne; ext ⟨⟨a, b, c⟩, hd, _⟩
  dsimp only at hd
  have hx0 : L mx = 0 := congrFun hv0 0
  have hy0 : L my = 0 := congrFun hv0 1
  have hz0 : L mz = 0 := congrFun hv0 2
  have hcases : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by omega
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hx0
  · exact hy0
  · exact hz0

theorem DiskTriple.homSpace_one_divQ7_eq_bot (T : DiskTriple) (m0 m1 m2 : ℤ_[7]) :
    Stage2.homSpace 1 (T.divQ7 m0 m1 m2) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro L hL
  by_contra hL_ne
  obtain ⟨c, g, hc, hcg, hg_red⟩ := Stage2.exists_primitive_rep_V (R := ℤ_[7]) 1 PadicInt.toZMod hL_ne
  let gQ7 := Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) g
  have hgQ7_ne : gQ7 ≠ 0 := by dsimp only [gQ7]; rw [← hcg]; exact smul_ne_zero hc hL_ne
  have hg_mem : gQ7 ∈ Stage2.homSpace 1 (T.divQ7 m0 m1 m2) := by
    rw [show gQ7 = c • L from hcg.symm]; exact Submodule.smul_mem _ c hL
  have hred_g : redDiv7 (Stage2.divHom 1 gQ7 hgQ7_ne) =
      Stage2.divHom 1 (Stage2.mapV 1 PadicInt.toZMod g) hg_red :=
    Stage2.specDiv_divHom_primitive (R := ℤ_[7]) (K := ℚ_[7]) PadicInt.toZMod g hg_red
  have hle : T.divMod7 ≤ Stage2.divHom 1 (Stage2.mapV 1 PadicInt.toZMod g) hg_red := by
    rw [← hred_g, ← T.redDiv7_divQ7 m0 m1 m2]
    have hnn := redDiv7_nonneg (sub_nonneg.mpr (hg_mem hgQ7_ne))
    rw [map_sub] at hnn
    intro u; have := hnn u; simp only [Finsupp.sub_apply, Finsupp.zero_apply] at this; omega
  have hmem7 : Stage2.mapV 1 PadicInt.toZMod g ∈ Stage2.homSpace 1 T.divMod7 := fun _ => hle
  rw [T.homSpace_one_divMod7_eq_bot] at hmem7
  exact hg_red hmem7

/-- **Unique Tiny Representation on a Noncollinear Triple**:
For ANY `x : Pic0 ℚ_[7]` with `redPic07 x = 0`, and ANY triple `T : DiskTriple` with base
parameters `(m0, m1, m2) : ℤ_[7]³`, there exist UNIQUE `(r0, r1, r2) : ℤ_[7]³` such that
`x = mkPic0 (T.divQ7 r0 r1 r2 - T.divQ7 m0 m1 m2)`. -/
theorem DiskTriple.existsUnique_tiny_rep (T : DiskTriple) (m0 m1 m2 : ℤ_[7])
    {x : Stage2.Pic0 ℚ_[7]} (hx7 : redPic07 x = 0) :
    ∃! r : ℤ_[7] × ℤ_[7] × ℤ_[7],
      x = Stage2.mkPic0 (T.divQ7 r.1 r.2.1 r.2.2 - T.divQ7 m0 m1 m2) (by
        rw [map_sub, T.degDiv_divQ7, T.degDiv_divQ7, sub_self]) := by
  let shift : Stage2.Pic0 ℚ_[7] :=
    Stage2.mkPic0 (T.divQ7 m0 m1 m2 - 3 • Finsupp.single (Stage2.Place.inf .P0) 1) (by
      rw [map_sub, map_nsmul, T.degDiv_divQ7, Stage2.degDiv_single]; simp [Stage2.placeDeg])
  obtain ⟨E, hE_nn, hE_deg, hE_eq⟩ := Stage2.exists_eff_deg3_rep (x + shift)
  have hxE : x = Stage2.mkPic0 (E - T.divQ7 m0 m1 m2) (by
      rw [map_sub, hE_deg, T.degDiv_divQ7, sub_self]) := by
    have h1 : x = (x + shift) - shift := by abel
    rw [h1, hE_eq]
    dsimp only [shift]
    rw [← Stage2.mkPic0_sub]
    exact mkPic0_congr (by abel) _ _
  have hred_E : redDiv7 E = T.divMod7 := by
    by_contra hne
    have hnz := Stage2.noncollinear_deg3_ne_zero T.divMod7_nonneg (redDiv7_nonneg hE_nn)
      T.degDiv_divMod7 (by rw [degDiv_redDiv7, hE_deg]) T.homSpace_one_divMod7_eq_bot (Ne.symm hne)
    apply hnz
    have h0 := congrArg redPic07 hxE
    rw [hx7, redPic07, Stage2.specPic0_mkPic0] at h0
    have h0' : Stage2.mkPic0 (redDiv7 E - T.divMod7)
        (by rw [map_sub, degDiv_redDiv7, hE_deg, T.degDiv_divMod7, sub_self]) = 0 :=
      (mkPic0_congr (by rw [← T.redDiv7_divQ7 m0 m1 m2, ← map_sub]; rfl) _ _).trans h0.symm
    have hneg := congrArg Neg.neg h0'
    rw [neg_zero, ← Stage2.mkPic0_neg] at hneg
    exact (mkPic0_congr (by abel) _ _).trans hneg
  have hsum_mod7 : T.divMod7 = ∑ Q ∈ T.toFinset, Finsupp.single (Stage2.ptPlace (diskPt7 Q)) 1 := by
    simp only [DiskTriple.toFinset, DiskTriple.divMod7]
    rw [Finset.sum_insert (by simp [T.h01, T.h02]), Finset.sum_insert (by simp [T.h12]),
      Finset.sum_singleton]; abel
  obtain ⟨rFun, hrFun⟩ := split_eff_of_squarefree_red hE_nn T.toFinset (hred_E.trans hsum_mod7)
  have hE_divQ7 : E = T.divQ7 (rFun T.q0) (rFun T.q1) (rFun T.q2) := by
    rw [hrFun]
    simp only [DiskTriple.toFinset, DiskTriple.divQ7]
    rw [Finset.sum_insert (by simp [T.h01, T.h02]), Finset.sum_insert (by simp [T.h12]),
      Finset.sum_singleton]; abel
  refine ⟨(rFun T.q0, rFun T.q1, rFun T.q2), ?_, ?_⟩
  · exact hxE.trans (mkPic0_congr (by rw [hE_divQ7]) _ _)
  · rintro ⟨a0, a1, a2⟩ ha
    have hEq_pic : Stage2.mkPic0 (T.divQ7 a0 a1 a2 - T.divQ7 (rFun T.q0) (rFun T.q1) (rFun T.q2))
        (by rw [map_sub, T.degDiv_divQ7, T.degDiv_divQ7, sub_self]) = 0 := by
      have h1 : Stage2.mkPic0 (T.divQ7 a0 a1 a2 - T.divQ7 m0 m1 m2)
          (by rw [map_sub, T.degDiv_divQ7, T.degDiv_divQ7, sub_self]) -
          Stage2.mkPic0 (T.divQ7 (rFun T.q0) (rFun T.q1) (rFun T.q2) - T.divQ7 m0 m1 m2)
          (by rw [map_sub, T.degDiv_divQ7, T.degDiv_divQ7, sub_self]) = 0 := by
        rw [← ha, ← (hxE.trans (mkPic0_congr (by rw [hE_divQ7]) _ _)), sub_self]
      rw [← Stage2.mkPic0_sub] at h1
      exact (mkPic0_congr (by abel) _ _).trans h1
    have hdiv_eq : T.divQ7 a0 a1 a2 = T.divQ7 (rFun T.q0) (rFun T.q1) (rFun T.q2) := by
      by_contra hne
      exact Stage2.noncollinear_deg3_ne_zero (T.divQ7_nonneg _ _ _) (T.divQ7_nonneg _ _ _)
        (T.degDiv_divQ7 _ _ _) (T.degDiv_divQ7 _ _ _) (T.homSpace_one_divQ7_eq_bot _ _ _) hne hEq_pic
    have hpt_ne_of_disk : ∀ (Q Q' : Disk11) (x y : ℤ_[7]), Q ≠ Q' →
        Stage2.ptPlace (diskParamPt Q x) ≠ Stage2.ptPlace (diskParamPt Q' y) :=
      fun _ _ _ _ hne h => hne (ptPlace_diskParamPt_inj h).1
    have hpt_eq_param : ∀ (Q : Disk11) (x y : ℤ_[7]),
        Stage2.ptPlace (diskParamPt Q x) = Stage2.ptPlace (diskParamPt Q y) → x = y :=
      fun _ _ _ h => (ptPlace_diskParamPt_inj h).2
    have ha0 : a0 = rFun T.q0 := by
      have h1 := congrFun (congrArg DFunLike.coe hdiv_eq) (Stage2.ptPlace (diskParamPt T.q0 a0))
      simp only [DiskTriple.divQ7, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (hpt_ne_of_disk T.q0 T.q1 a0 a1 T.h01),
        Finsupp.single_eq_of_ne (hpt_ne_of_disk T.q0 T.q2 a0 a2 T.h02),
        Finsupp.single_eq_of_ne (hpt_ne_of_disk T.q0 T.q1 a0 (rFun T.q1) T.h01),
        Finsupp.single_eq_of_ne (hpt_ne_of_disk T.q0 T.q2 a0 (rFun T.q2) T.h02), add_zero] at h1
      by_contra hne
      rw [Finsupp.single_eq_of_ne (fun h => hne (hpt_eq_param T.q0 a0 (rFun T.q0) h))] at h1
      omega
    have ha1 : a1 = rFun T.q1 := by
      have h1 := congrFun (congrArg DFunLike.coe hdiv_eq) (Stage2.ptPlace (diskParamPt T.q1 a1))
      simp only [DiskTriple.divQ7, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (hpt_ne_of_disk T.q1 T.q0 a1 a0 T.h01.symm),
        Finsupp.single_eq_of_ne (hpt_ne_of_disk T.q1 T.q2 a1 a2 T.h12),
        Finsupp.single_eq_of_ne (hpt_ne_of_disk T.q1 T.q0 a1 (rFun T.q0) T.h01.symm),
        Finsupp.single_eq_of_ne (hpt_ne_of_disk T.q1 T.q2 a1 (rFun T.q2) T.h12), zero_add, add_zero] at h1
      by_contra hne
      rw [Finsupp.single_eq_of_ne (fun h => hne (hpt_eq_param T.q1 a1 (rFun T.q1) h))] at h1
      omega
    have ha2 : a2 = rFun T.q2 := by
      have h1 := congrFun (congrArg DFunLike.coe hdiv_eq) (Stage2.ptPlace (diskParamPt T.q2 a2))
      simp only [DiskTriple.divQ7, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (hpt_ne_of_disk T.q2 T.q0 a2 a0 T.h02.symm),
        Finsupp.single_eq_of_ne (hpt_ne_of_disk T.q2 T.q1 a2 a1 T.h12.symm),
        Finsupp.single_eq_of_ne (hpt_ne_of_disk T.q2 T.q0 a2 (rFun T.q0) T.h02.symm),
        Finsupp.single_eq_of_ne (hpt_ne_of_disk T.q2 T.q1 a2 (rFun T.q1) T.h12.symm), zero_add] at h1
      by_contra hne
      rw [Finsupp.single_eq_of_ne (fun h => hne (hpt_eq_param T.q2 a2 (rFun T.q2) h))] at h1
      omega
    exact Prod.ext ha0 (Prod.ext ha1 ha2)

end BdmtvSplitCartan13.Stage4
