import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U51
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger052 for the common LinnikFiveUnconditional environment.

/- BlueIngot -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Holly (Fare)
def Reserve (u : Chart) (A : ℝ) : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
      Orbit.energy (Orbit.outer (wheel n.factorial) (univ.filter fun y => A < u d X y))
        (Half.P X) ≤ ε

lemma steel_protect (h : Reserve steel 3.2838) : Nonempty (Shield steel 3.2838 3.2839) := by
  obtain ⟨p⟩ := lens_exists (r:=3.2838/6) (s:=3.2839/6) (ε:=0.5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r,hr⟩ := exists_nat_gt (40000:ℝ)
  let B := max 1 (p.op.expense (metalFee r))
  have hB : 1 ≤ B := le_max_left ..
  let F : Chart := fun d X [_] => Finch.Laurel.applyPoly p.op (alloy r d X)
  have ha (d X : ℕ) [NeZero X] [NeZero d] (y : ZMod X) :
      alloy r d X y ∈ Set.Icc (0:ℝ) 1 := (alloy_safe r y).1
  have hf (d X : ℕ) [NeZero X] [NeZero d] (y : ZMod X) :
      F d X y ∈ Set.Icc (0:ℝ) 1 := p.safe _ (ha d X y)
  have hl (d X : ℕ) [NeZero X] (i : ℕ) : Level d (coat i (F d X)) := by
    have hh := alloy_level (X:=X) r d
    exact ⟨fun x => by simp only [F,coat,Finch.Laurel.applyPoly,hh.even x],
      fun hv x => by simp only [F,coat,Finch.Laurel.applyPoly,hh.fixed hv]⟩
  refine ⟨fun d X [_] i => variance d X * coat i (F d X),h,?_,?_,?_,?_,?_⟩
  · obtain ⟨m,hm⟩ := eventually_atTop.mp (charge_late hB)
    filter_upwards [eventually_ge_atTop m] with i hi
    intro d X _ _ _
    have hw : Fare (F d X) B := (Fare.rule X).mono
      (Finch.Laurel.run (Fare.rule X) (alloy_fare r) p.op) (le_max_right ..)
    refine Finch.Pecan.var_path (p:=fun j => coat j (F d X))
      ⟨fun j hj => ⟨(hl d X j).even,hm _ (hi.trans hj) _ _ hw,?_,?_⟩,
        fun j _ y => tint_step (hf _ _ y) j⟩
    · intro y
      have h := tint_safe (hf d X y) j
      exact (abs_of_nonneg h.1).le.trans h.2
    intro y hy
    have hy' : 0 ≤ mean d y := expect_nonneg fun _ _ => norm_nonneg _
    linarith only [hy,hy']
  · intro d X _ _ i
    exact (Level.var d X).times (hl _ _ _)
  · intro d X _ _ i y
    exact mul_nonneg (Orbit.intensity_unit 1 y).1 (tint_safe (hf d X y) i).1
  · intro d X _ _ i y hy
    exact var_upper (tint_safe (hf d X y) i).1
      (tint_low (hf d X y) (p.low _ (ha d X y)
        (by linarith only [(alloy_safe (d:=d) r y).2,hy])) i)
  filter_upwards [lowFee_tends.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<0.5/2))]
    with i hi
  intro d X _ _ y hy
  have hg := p.high _ (ha d X y) (steel d X y/6) (by linarith only [hy])
    (alloy_close hr y)
  exact var_lower (steel_high _ _ hy)
    ((tint_high (hf d X y) hg.1 i).trans ((add_le_add hg.2 hi).trans_eq (add_halves _)))

end
end Linnik2.Blue

end

/- FerricWeights -/
section
/-! Tilted pressure for the combined first and second moments.
Adapted from GBLin.Pressure in BlueLinnikSubpowerTripleVariance.BinaryPressure
and BinaryTransfer. The integer norm, scalar envelope and subdivision are new. -/
namespace Linnik2.Ferric
open GBLin.Pressure Finset
noncomputable section

def flWq (i : ℕ) : ℚ := (flWint.getD i 0 : ℤ) / 100

theorem baseW : flWq 0 = 1 := by decide +kernel

theorem posW (i : ℕ) : 0 ≤ flWq i := by
  by_cases hi : i < 10
  · exact (show ∀ j < 10, 0 ≤ flWq j by decide +kernel) i hi
  · have h : flWint.length ≤ i := by simpa [flWint] using le_of_not_gt hi
    simp [flWq,List.getD_eq_getElem?_getD,List.getElem?_eq_none h]

def rate (r : ℝ) := 29/2000 + (5/11)*(r-11/100)^2

theorem rate_nn (r : ℝ) : 0 ≤ rate r := by unfold rate; positivity

def fllam (r : ℝ) := ∑ k ∈ range 9, (2*rate r)^k / (k.factorial : ℝ)
/-- The finite matrix inequality `M(r)ᵀ W M(r) ≤ fllam r • W` on `[0, 4/3]`. -/
def flMatrixBound : Prop :=
  ∀ r : ℝ, 0 ≤ r → r ≤ 4 / 3 → ∀ v : ℕ → ℝ,
    ∑ i ∈ range 10, (flWq i : ℝ) * (∑ j ∈ range 10, Mm r i j * v j) ^ 2 ≤
      fllam r * ∑ i ∈ range 10, (flWq i : ℝ) * v i ^ 2

def flglobalOK : Bool :=
  (List.range 10).all (fun i => (List.range 10).all (fun j => decide ((flQint i j).length ≤ 21)))

theorem shape_ok : flglobalOK = true := by decide +kernel

end
end Linnik2.Ferric

end

/- FerricNet -/
section
namespace Linnik2.Ferric
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {d : ℕ}

def power (a : ℝ) := a+5*a^2

def slope (a : ℝ) := 11/100 + 11/10*a

def gain (s z : Fin d → ℂ) : ℝ :=
  (𝔼 a, (s a * z a).re) - (𝔼 a, rate ‖s a‖)

def dual (z : Fin d → ℂ) (a : Fin d) : ℂ :=
  if z a = 0 then (slope 0 : ℝ) else (slope ‖z a‖ : ℂ) * (conj (z a) / (‖z a‖:ℂ))

lemma dual_size (z : Fin d → ℂ) (a : Fin d) :
    ‖dual z a‖ = slope ‖z a‖ := by
  unfold dual
  split_ifs with h
  · simp [h,slope]
  have hp : 0 ≤ slope ‖z a‖ := by unfold slope; positivity
  rw [norm_mul,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hp,Complex.norm_real,Real.norm_eq_abs,abs_norm,
    div_self (norm_ne_zero_iff.mpr h),mul_one]

lemma dual_bound (z : Fin d → ℂ) (h : ∀ a, ‖z a‖ ≤ 1) (a : Fin d) :
    ‖dual z a‖ ≤ 4/3 := by
  rw [dual_size,slope]
  linarith only [h a]

lemma dual_gain [NeZero d] (z : Fin d → ℂ) :
    gain (dual z) z = (11/100:ℝ) * (𝔼 a, power ‖z a‖) - 29/2000 := by
  rw [gain, mul_expect, ← expect_sub_distrib]
  have hu : (𝔼 _a : Fin d, (29:ℝ)/2000) = 29/2000 := expect_const univ_nonempty _
  conv_rhs => rw [← hu,← expect_sub_distrib]
  refine expect_congr rfl fun a _ => ?_
  rw [dual_size]
  suffices (dual z a * z a).re = slope ‖z a‖ * ‖z a‖ by
    rw [this,rate,power,slope]
    ring
  unfold dual
  split_ifs with h
  · simp [h]
  have ht : (‖z a‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  rw [mul_assoc,div_mul_eq_mul_div,Complex.conj_mul',←Complex.ofReal_pow,Complex.ofReal_pow,
    sq,mul_div_cancel_right₀ _ ht,←Complex.ofReal_mul,Complex.ofReal_re]

theorem finite (d : ℕ) [NeZero d] :
    ∃ S : Finset (Fin d → ℂ), (∀ s ∈ S, ∀ a, ‖s a‖ ≤ 4/3) ∧
      ∀ z : Fin d → ℂ, (∀ a, ‖z a‖ ≤ 1) → (32837:ℝ)/10000 ≤ (𝔼 a, power ‖z a‖) →
        ∃ s ∈ S, (3467:ℝ) / 10000 < gain s z := by
  let K := Metric.closedBall (0 : Fin d → ℂ) 1 ∩
    {z : Fin d → ℂ | (32837:ℝ)/10000 ≤ (𝔼 a, power ‖z a‖)}
  have hK : IsCompact K := by
    apply (isCompact_closedBall _ _).inter_right
    apply isClosed_le continuous_const
    simp only [power,Fintype.expect_eq_sum_div_card]
    fun_prop
  let E := {s : Fin d → ℂ // ∀ a, ‖s a‖ ≤ 4/3}
  let U (s : E) := {z : Fin d → ℂ | (3467:ℝ)/10000 < gain s.val z}
  have hU (s : E) : IsOpen (U s) := by
    apply isOpen_lt continuous_const
    change Continuous (fun z => gain s.val z)
    simp only [gain, Fintype.expect_eq_sum_div_card]
    fun_prop
  have hball (z : Fin d → ℂ) : z ∈ Metric.closedBall (0 : Fin d → ℂ) 1 ↔ ∀ a, ‖z a‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  have hsub : K ⊆ ⋃ s, U s := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨⟨dual z, dual_bound z ((hball z).mp hz.1)⟩, ?_⟩
    change (3467:ℝ)/10000 < gain (dual z) z
    have h := show (32837:ℝ)/10000 ≤ (𝔼 a, power ‖z a‖) from hz.2
    rw [dual_gain]
    linarith only [h]
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U hU hsub
  refine ⟨S.image Subtype.val, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, _, rfl⟩ := mem_image.mp hs
    exact t.property
  intro z hz h
  obtain ⟨s, hs, hz'⟩ := Set.mem_iUnion₂.mp (hS ⟨(hball z).mpr hz, h⟩)
  exact ⟨s.val, mem_image_of_mem _ hs, hz'⟩

end
end Linnik2.Ferric

end

/- FerricQuadratic -/
section
/-! Tilted pressure for the combined first and second moments.
Adapted from GBLin.Pressure in BlueLinnikSubpowerTripleVariance.BinaryPressure
and BinaryTransfer. The integer norm, scalar envelope and subdivision are new. -/
namespace Linnik2.Ferric
open GBLin.Pressure Finset
noncomputable section

private theorem qd_ev_padd (p q : List ℤ) (x : ℝ) : ev (padd p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [padd, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, ev]
    | cons b q => simp only [padd, ev, ih]; push_cast; ring

private theorem qd_ev_psmul (c : ℤ) (p : List ℤ) (x : ℝ) : ev (psmul c p) x = c * ev p x := by
  induction p with
  | nil => simp [psmul, ev]
  | cons a p ih => simp only [psmul, ev, ih]; push_cast; ring

private theorem qd_ev_pmul (p q : List ℤ) (x : ℝ) : ev (pmul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [pmul, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [pmul, ev]
    | cons b q =>
      simp only [pmul]
      split_ifs with ha
      · simp only [ev, ih, ha]; push_cast; ring
      · rw [qd_ev_padd, qd_ev_psmul]; simp only [ev, ih]; push_cast; ring

/-- `ev` of a list of length at most `N` as a coefficient sum. -/
private theorem qd_ev_eq_sum (p : List ℤ) (x : ℝ) (N : ℕ) (hp : p.length ≤ N) :
    ev p x = ∑ k ∈ range N, ((p.getD k 0 : ℤ) : ℝ) * x ^ k := by
  induction p generalizing N with
  | nil => simp [ev]
  | cons a p ih =>
    cases N with
    | zero => simp at hp
    | succ N =>
      rw [Finset.sum_range_succ', ev, ih N (by simpa using hp), Finset.mul_sum]
      simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring

private theorem qd_foldr (F : ℕ → List ℤ) (x : ℝ) (n : ℕ) (init : List ℤ) :
    ev ((List.range n).foldr (fun h acc => padd (F h) acc) init) x =
      ∑ h ∈ range n, ev (F h) x + ev init x := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldr_append, ih, Finset.sum_range_succ]
    simp only [List.foldr_cons, List.foldr_nil, qd_ev_padd]
    ring

/-! ### Finite tables (kernel computation) -/

private theorem qd_table : ∀ n < 37, ∀ k < 11,
    (((bnumL.getD n []).getD k 0 : ℤ) : ℚ) = (Db : ℚ) * bq ((n : ℤ) - 9) k := by
  decide +kernel

private theorem qd_len : ∀ n < 37, (bnumL.getD n []).length ≤ 11 := by
  decide +kernel

private theorem qd_WintQ : ∀ h < 10, ((flWint.getD h 0 : ℤ) : ℚ) = 100 * flWq h := by
  decide +kernel

private theorem qd_WintR (h : ℕ) (hh : h < 10) : ((flWint.getD h 0 : ℤ) : ℝ) = 100 * (flWq h : ℝ) := by
  exact_mod_cast qd_WintQ h hh

/-! ### Rows, matrix entries and `fllam` -/

private theorem qd_brow (h : ℤ) (h1 : -9 ≤ h) (h2 : h ≤ 27) (r : ℝ) :
    ev (brow h) r = (Db : ℝ) * bR h r := by
  obtain ⟨n, hn, rfl⟩ : ∃ n : ℕ, n < 37 ∧ h = (n : ℤ) - 9 :=
    ⟨(h + 9).toNat, by omega, by omega⟩
  have hb : brow ((n : ℤ) - 9) = bnumL.getD n [] := by simp [brow]
  rw [hb, qd_ev_eq_sum _ r 11 (qd_len n hn), bR, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hq : (((bnumL.getD n []).getD k 0 : ℤ) : ℝ) = (Db : ℝ) * (bq ((n : ℤ) - 9) k : ℝ) := by
    exact_mod_cast qd_table n hn k (Finset.mem_range.mp hk)
  rw [hq]
  ring

private theorem qd_Mint (i j : ℕ) (hi : i < 10) (hj : j < 10) (r : ℝ) :
    ev (Mint i j) r = (Db : ℝ) * Mm r i j := by
  unfold Mint Mm
  rw [qd_ev_padd, qd_brow _ (by omega) (by omega)]
  split_ifs with h0
  · rw [qd_brow _ (by omega) (by omega)]
    ring
  · simp [ev]

private theorem qd_lint (r : ℝ) : ev fllintL r = (flDl : ℝ) * fllam r := by
  simp only [fllam, rate, Finset.sum_range_succ, Finset.sum_range_zero, fllintL, ev, flDl]
  norm_num [Nat.factorial]
  ring

/-- Entry formula for `flQint`. -/
private theorem qd_Qint (i j : ℕ) (hi : i < 10) (hj : j < 10) (r : ℝ) :
    ev (flQint i j) r = 100 * (Db : ℝ) ^ 2 * (flDl : ℝ) *
      ((if i = j then (flWq i : ℝ) * fllam r else 0) -
        ∑ h ∈ range 10, (flWq h : ℝ) * Mm r h i * Mm r h j) := by
  have hs : ∑ h ∈ range 10, ev (psmul (flWint.getD h 0) (pmul (Mint h i) (Mint h j))) r =
      100 * (Db : ℝ) ^ 2 * ∑ h ∈ range 10, (flWq h : ℝ) * Mm r h i * Mm r h j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    have hh' := Finset.mem_range.mp hh
    rw [qd_ev_psmul, qd_ev_pmul, qd_Mint h i hh' hi, qd_Mint h j hh' hj, qd_WintR h hh']
    ring
  unfold flQint
  rw [qd_ev_padd, qd_ev_psmul, qd_foldr, hs]
  split_ifs with hij
  · rw [qd_ev_psmul, qd_lint]
    push_cast
    rw [qd_WintR i hi]
    simp only [ev]
    ring
  · simp only [ev]
    push_cast
    ring

/-! ### The quadratic form -/

private theorem qd_alg (A L : ℝ) (W v : ℕ → ℝ) (M Q : ℕ → ℕ → ℝ)
    (hQ : ∀ i ∈ range 10, ∀ j ∈ range 10,
      Q i j = A * ((if i = j then W i * L else 0) - ∑ h ∈ range 10, W h * M h i * M h j)) :
    ∑ i ∈ range 10, ∑ j ∈ range 10, Q i j * v i * v j =
      A * (L * ∑ i ∈ range 10, W i * v i ^ 2 -
        ∑ i ∈ range 10, W i * (∑ j ∈ range 10, M i j * v j) ^ 2) := by
  have e1 : ∑ i ∈ range 10, W i * (∑ j ∈ range 10, M i j * v j) ^ 2 =
      ∑ i ∈ range 10, ∑ j ∈ range 10, ∑ h ∈ range 10, W h * M h i * M h j * v i * v j := by
    calc ∑ h ∈ range 10, W h * (∑ j ∈ range 10, M h j * v j) ^ 2
        = ∑ h ∈ range 10, ∑ i ∈ range 10, ∑ j ∈ range 10, W h * M h i * M h j * v i * v j := by
          apply Finset.sum_congr rfl
          intro h _
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = ∑ i ∈ range 10, ∑ h ∈ range 10, ∑ j ∈ range 10, W h * M h i * M h j * v i * v j :=
          Finset.sum_comm
      _ = ∑ i ∈ range 10, ∑ j ∈ range 10, ∑ h ∈ range 10, W h * M h i * M h j * v i * v j := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
  have e2 : L * ∑ i ∈ range 10, W i * v i ^ 2 =
      ∑ i ∈ range 10, ∑ j ∈ range 10, (if i = j then W i * L * v i * v j else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_ite_eq_of_mem _ _ _ hi]
    ring
  rw [e1, e2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hQ i hi j hj, ← Finset.sum_mul, ← Finset.sum_mul]
  split_ifs <;> ring

theorem flquad_identity (r : ℝ) (v : ℕ → ℝ) :
    ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ev (flQint i j) r * v i * v j =
      100 * (Db : ℝ) ^ 2 * flDl * (fllam r * ∑ i ∈ Finset.range 10, (flWq i : ℝ) * v i ^ 2 -
        ∑ i ∈ Finset.range 10, (flWq i : ℝ) * (∑ j ∈ Finset.range 10, Mm r i j * v j) ^ 2) :=
  qd_alg _ _ (fun i => (flWq i : ℝ)) v (fun i j => Mm r i j) (fun i j => ev (flQint i j) r)
    (fun i hi j hj => qd_Qint i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) r)

end
end Linnik2.Ferric

end

/- FerricCheck0 -/
section
/-! Tilted pressure for the combined first and second moments.
Adapted from GBLin.Pressure in BlueLinnikSubpowerTripleVariance.BinaryPressure
and BinaryTransfer. The integer norm, scalar envelope and subdivision are new. -/
namespace Linnik2.Ferric
open GBLin.Pressure Finset
noncomputable section

end
end Linnik2.Ferric

end

/- FerricCheck1 -/
section
/-! Tilted pressure for the combined first and second moments.
Adapted from GBLin.Pressure in BlueLinnikSubpowerTripleVariance.BinaryPressure
and BinaryTransfer. The integer norm, scalar envelope and subdivision are new. -/
namespace Linnik2.Ferric
open GBLin.Pressure Finset
noncomputable section

end
end Linnik2.Ferric

end

/- FerricCheck2 -/
section
/-! Tilted pressure for the combined first and second moments.
Adapted from GBLin.Pressure in BlueLinnikSubpowerTripleVariance.BinaryPressure
and BinaryTransfer. The integer norm, scalar envelope and subdivision are new. -/
namespace Linnik2.Ferric
open GBLin.Pressure Finset
noncomputable section

end
end Linnik2.Ferric

end

/- FerricTransfer -/
section
/-! Tilted pressure for the combined first and second moments.
Adapted from GBLin.Pressure in BlueLinnikSubpowerTripleVariance.BinaryPressure
and BinaryTransfer. The integer norm, scalar envelope and subdivision are new. -/
namespace Linnik2.Ferric
open GBLin.Pressure Finset
noncomputable section

private theorem pc_mat_kmat (a d : ℤ) (k i j : ℕ) (hi : i < 10) (hj : j < 10) :
    mat (flkmat (flcmat a d) k) i j = (bern 20 (flcpoly a d i j)).getD k 0 := by
  simp only [mat, flkmat, flcmat, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, List.getElem?_range hj, Option.map_some, Option.getD_some]

private theorem pc_interval
    (hC : ∀ (e a d : ℤ), e ≠ 0 → ∀ (N : ℕ) (p : List ℤ), p.length ≤ N + 1 →
      ∀ t : ℝ, ev (hcomp e a d N p) t = (e : ℝ) ^ N * ev p ((a + d * t) / e))
    (hB : ∀ (N : ℕ) (p : List ℤ), p.length ≤ N + 1 → ∀ t : ℝ,
      ev p t = ∑ k ∈ Finset.range (N + 1), ((bern N p).getD k 0 : ℝ) * (t ^ k * (1 - t) ^ (N - k)))
    (hP : ∀ (n : ℕ) (p : ℤ) (H : List (List ℤ)), 0 < p → symOK n H = true → bpsd n p H = true →
      ∀ y : ℕ → ℝ, 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (mat H i j : ℝ) * y i * y j)
    (hL : ∀ i j : ℕ, i < 10 → j < 10 → (flQint i j).length ≤ 21)
    (a d : ℤ) (hOK : flintervalOK a d = true) (hd : 0 < d) (r : ℝ)
    (h1 : (a : ℝ) ≤ 60 * r) (h2 : 60 * r ≤ a + d) (y : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range 10, ∑ j ∈ range 10, ev (flQint i j) r * y i * y j := by
  unfold flintervalOK at hOK
  rw [Bool.and_eq_true] at hOK
  obtain ⟨hOK1, hOK2⟩ := hOK
  have hlc : ∀ i j : ℕ, i < 10 → j < 10 → (flcpoly a d i j).length ≤ 21 := by
    intro i j hi hj
    have h := List.all_eq_true.mp (List.all_eq_true.mp hOK1 i (List.mem_range.mpr hi)) j
      (List.mem_range.mpr hj)
    simp only [decide_eq_true_eq] at h
    exact h
  have hk : ∀ k : ℕ, k < 21 →
      symOK 10 (flkmat (flcmat a d) k) = true ∧ bpsd 10 1 (flkmat (flcmat a d) k) = true := by
    intro k hk
    have h := List.all_eq_true.mp hOK2 k (List.mem_range.mpr hk)
    simp only [Bool.and_eq_true] at h
    exact h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := hd'.ne'
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (60 * r - a) / d := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith) hd'.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one₀ hd']; linarith
  have hr : ((a : ℝ) + d * t) / 60 = r := by
    rw [ht, mul_div_cancel₀ _ hdne]; ring
  have key : ∀ i ∈ range 10, ∀ j ∈ range 10, (60 : ℝ) ^ 20 * ev (flQint i j) r =
      ∑ k ∈ range 21, ((mat (flkmat (flcmat a d) k) i j : ℤ) : ℝ) * (t ^ k * (1 - t) ^ (20 - k)) := by
    intro i hi j hj
    rw [mem_range] at hi hj
    have e1 := hC 60 a d (by norm_num) 20 (flQint i j) (hL i j hi hj) t
    have e2 := hB 20 (flcpoly a d i j) (hlc i j hi hj) t
    have h6 : ((60 : ℤ) : ℝ) = 60 := by norm_num
    rw [h6, hr] at e1
    rw [← e1, show ev (hcomp 60 a d 20 (flQint i j)) t = ev (flcpoly a d i j) t from rfl, e2]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [pc_mat_kmat a d k i j hi hj]
  have hsum : (60 : ℝ) ^ 20 * ∑ i ∈ range 10, ∑ j ∈ range 10, ev (flQint i j) r * y i * y j =
      ∑ k ∈ range 21, (t ^ k * (1 - t) ^ (20 - k)) *
        ∑ i ∈ range 10, ∑ j ∈ range 10, ((mat (flkmat (flcmat a d) k) i j : ℤ) : ℝ) * y i * y j := by
    calc (60 : ℝ) ^ 20 * ∑ i ∈ range 10, ∑ j ∈ range 10, ev (flQint i j) r * y i * y j
        = ∑ i ∈ range 10, ∑ j ∈ range 10, ∑ k ∈ range 21,
            (t ^ k * (1 - t) ^ (20 - k)) *
              (((mat (flkmat (flcmat a d) k) i j : ℤ) : ℝ) * y i * y j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [show (60 : ℝ) ^ 20 * (ev (flQint i j) r * y i * y j) =
            ((60 : ℝ) ^ 20 * ev (flQint i j) r) * (y i * y j) by ring, key i hi j hj, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun k _ => by ring)
      _ = ∑ i ∈ range 10, ∑ k ∈ range 21, ∑ j ∈ range 10,
            (t ^ k * (1 - t) ^ (20 - k)) *
              (((mat (flkmat (flcmat a d) k) i j : ℤ) : ℝ) * y i * y j) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ k ∈ range 21, ∑ i ∈ range 10, ∑ j ∈ range 10,
            (t ^ k * (1 - t) ^ (20 - k)) *
              (((mat (flkmat (flcmat a d) k) i j : ℤ) : ℝ) * y i * y j) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
  have hpos : 0 ≤ ∑ k ∈ range 21, (t ^ k * (1 - t) ^ (20 - k)) *
      ∑ i ∈ range 10, ∑ j ∈ range 10, ((mat (flkmat (flcmat a d) k) i j : ℤ) : ℝ) * y i * y j := by
    refine Finset.sum_nonneg (fun k hk' => mul_nonneg
      (mul_nonneg (pow_nonneg ht0 _) (pow_nonneg (by linarith) _)) ?_)
    obtain ⟨hs, hb⟩ := hk k (mem_range.mp hk')
    exact hP 10 1 _ one_pos hs hb y
  rw [← hsum] at hpos
  exact (mul_nonneg_iff_of_pos_left (by norm_num)).mp hpos

theorem flmatrixBound : flMatrixBound := by
  intro r hr0 hr1 v
  have hL : ∀ i j : ℕ, i < 10 → j < 10 → (flQint i j).length ≤ 21 := by
    intro i j hi hj
    have h := List.all_eq_true.mp (List.all_eq_true.mp shape_ok i (List.mem_range.mpr hi)) j
      (List.mem_range.mpr hj)
    exact of_decide_eq_true h
  have hM := pc_interval ev_hcomp ev_bern bpsd_sound hL
  have hnn : 0 ≤ ∑ i ∈ range 10, ∑ j ∈ range 10, ev (flQint i j) r * v i * v j := by
    rcases le_total (60*r) 42 with h | h
    · exact hM 0 42 pass0 (by norm_num) r (by push_cast; linarith) (by push_cast; linarith) v
    rcases le_total (60*r) 55 with h' | h'
    · exact hM 42 13 pass1 (by norm_num) r (by push_cast; linarith) (by push_cast; linarith) v
    · exact hM 55 25 pass2 (by norm_num) r (by push_cast; linarith) (by push_cast; linarith) v
  rw [flquad_identity r v] at hnn
  have hS : (0 : ℝ) < 100 * (Db : ℝ) ^ 2 * flDl := by norm_num [Db, flDl]
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hS).mp hnn)

end
end Linnik2.Ferric

end

/- FerricTilt -/
section
/-! Tilted pressure for the combined first and second moments.
Adapted from GBLin.Pressure in BlueLinnikSubpowerTripleVariance.BinaryPressure
and BinaryTransfer. The integer norm, scalar envelope and subdivision are new. -/
namespace Linnik2.Ferric
open GBLin.Pressure Finset
noncomputable section

private theorem fl_nonneg (r : ℝ) : 0 ≤ fllam r :=
  Finset.sum_nonneg fun _ _ => by have := rate_nn r; positivity

theorem fl_le_exp (r : ℝ) : fllam r ≤ Real.exp (2 * rate r) :=
  Real.sum_le_exp_of_nonneg (by have := rate_nn r; positivity) 9

private theorem dom_Mm_nonneg {r : ℝ} (hr : 0 ≤ r) (i j : ℕ) : 0 ≤ Mm r i j := by
  unfold Mm
  refine add_nonneg (bR_nonneg _ hr) ?_
  split_ifs
  · exact bR_nonneg _ hr
  · exact le_rfl

/-- Splitting a sum over `[-9, 9]` into the frequencies `0..9` and their negatives. -/
private theorem dom_sum_Icc (f : ℤ → ℝ) :
    ∑ i ∈ Icc (-9 : ℤ) 9, f i =
      ∑ j ∈ range 10, (f j + if 0 < j then f (-(j : ℤ)) else 0) := by
  have h1 : ∑ i ∈ Icc (-9 : ℤ) 9, f i = ∑ k ∈ range 19, f ((k : ℤ) - 9) := by
    refine Finset.sum_nbij' (fun x => (x + 9).toNat) (fun k => (k : ℤ) - 9) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Icc, Finset.mem_range] at *
      omega
    · intro a ha
      simp only [Finset.mem_Icc, Finset.mem_range] at *
      omega
    · intro a ha
      simp only [Finset.mem_Icc] at *
      omega
    · intro a ha
      simp only [Finset.mem_range] at *
      omega
    · intro a ha
      simp only [Finset.mem_Icc] at *
      congr 1
      omega
  rw [h1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

/-- Folding the `[-9, 9]` convolution into the matrix `Mm`. -/
private theorem dom_fold (r : ℝ) (u : ℕ → ℝ) (m : ℤ) :
    ∑ i ∈ Icc (-9 : ℤ) 9, u i.natAbs * bR (2 * m - i) r =
      ∑ j ∈ range 10, Mm r m.natAbs j * u j := by
  rw [dom_sum_Icc]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold Mm
  obtain ⟨a, rfl | rfl⟩ : ∃ a : ℕ, m = a ∨ m = -a := ⟨m.natAbs, Int.natAbs_eq m⟩
  · simp only [Int.natAbs_natCast, Int.natAbs_neg, sub_neg_eq_add]
    split_ifs <;> ring
  · have e1 : 2 * (-(a : ℤ)) - (j : ℤ) = -(2 * a + j) := by ring
    have e2 : 2 * (-(a : ℤ)) - -(j : ℤ) = -(2 * a - j) := by ring
    simp only [Int.natAbs_natCast, Int.natAbs_neg, e1, e2, bR_neg]
    split_ifs with hj
    · ring
    · have hj0 : j = 0 := by omega
      subst hj0
      simp only [Nat.cast_zero, add_zero, sub_zero]
      ring

private theorem dom_T (r : ℝ) (hr : 0 ≤ r) (β c : ℤ → ℂ)
    (hβ : ∀ h ∈ Icc (-9 : ℤ) 9, ‖β h‖ ≤ bR h r) (u : ℕ → ℝ)
    (hc : ∀ i ∈ Icc (-9 : ℤ) 9, ‖c i‖ ≤ u i.natAbs) (m : ℤ) :
    ‖T β c m‖ ≤ ∑ j ∈ range 10, Mm r m.natAbs j * u j := by
  rw [← dom_fold r u m]
  unfold T
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul]
  have hb : ‖(if -9 ≤ 2 * m - i ∧ 2 * m - i ≤ 9 then β (2 * m - i) else 0)‖ ≤
      bR (2 * m - i) r := by
    split_ifs with h
    · exact hβ _ (Finset.mem_Icc.mpr h)
    · rw [norm_zero]
      exact bR_nonneg _ hr
  exact mul_le_mul (hc i hi) hb (norm_nonneg _) ((norm_nonneg _).trans (hc i hi))

/-- The dominating vectors `v_k = M(r_k) ⋯ M(r_1) e_0`. -/
private noncomputable def domV (r : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun i => if i = 0 then 1 else 0
  | k + 1 => fun i => ∑ j ∈ range 10, Mm (r (k + 1)) i j * domV r k j

private theorem domV_nonneg (n : ℕ) (r : ℕ → ℝ) (hr : ∀ j ∈ Icc 1 n, 0 ≤ r j) :
    ∀ k ≤ n, ∀ i, 0 ≤ domV r k i := by
  intro k
  induction k with
  | zero =>
    intro _ i
    simp only [domV]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  | succ k ih =>
    intro hk i
    simp only [domV]
    refine Finset.sum_nonneg fun j _ =>
      mul_nonneg (dom_Mm_nonneg (hr (k + 1) ?_) i j) (ih (by omega) j)
    exact Finset.mem_Icc.mpr ⟨by omega, hk⟩

private theorem dom_chain (n : ℕ) (r : ℕ → ℝ) (hr : ∀ j ∈ Icc 1 n, 0 ≤ r j)
    (β : ℕ → ℤ → ℂ) (hβ : ∀ j ∈ Icc 1 n, ∀ h ∈ Icc (-9 : ℤ) 9, ‖β j h‖ ≤ bR h (r j)) :
    ∀ k ≤ n, ∀ m ∈ Icc (-9 : ℤ) 9, ‖chain β d0 k m‖ ≤ domV r k m.natAbs := by
  intro k
  induction k with
  | zero =>
    intro _ m _
    simp only [chain, d0, domV]
    by_cases hm : m = 0
    · subst hm
      simp
    · simp [hm]
  | succ k ih =>
    intro hk m _
    have hj : k + 1 ∈ Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hk⟩
    simp only [chain, domV]
    exact dom_T (r (k + 1)) (hr _ hj) (β (k + 1)) _ (hβ _ hj) _ (ih (by omega)) m

private theorem dom_energy (hM : flMatrixBound) (n : ℕ) (r : ℕ → ℝ)
    (hr : ∀ j ∈ Icc 1 n, 0 ≤ r j ∧ r j ≤ 4 / 3) :
    ∀ k ≤ n, ∑ i ∈ range 10, (flWq i : ℝ) * domV r k i ^ 2 ≤ ∏ j ∈ Icc 1 k, fllam (r j) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [domV, baseW]
  | succ k ih =>
    intro hk
    have hj : k + 1 ∈ Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hk⟩
    rw [Finset.prod_Icc_succ_top (show 1 ≤ k + 1 by omega)]
    calc ∑ i ∈ range 10, (flWq i : ℝ) * domV r (k + 1) i ^ 2
        ≤ fllam (r (k + 1)) * ∑ i ∈ range 10, (flWq i : ℝ) * domV r k i ^ 2 :=
          hM _ (hr _ hj).1 (hr _ hj).2 _
      _ ≤ fllam (r (k + 1)) * ∏ j ∈ Icc 1 k, fllam (r j) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (fl_nonneg _)
      _ = (∏ j ∈ Icc 1 k, fllam (r j)) * fllam (r (k + 1)) := mul_comm _ _

theorem flchain_bound (hM : flMatrixBound) (n : ℕ) (r : ℕ → ℝ)
    (hr : ∀ j ∈ Finset.Icc 1 n, 0 ≤ r j ∧ r j ≤ 4 / 3) (β : ℕ → ℤ → ℂ)
    (hβ : ∀ j ∈ Finset.Icc 1 n, ∀ h ∈ Finset.Icc (-9 : ℤ) 9, ‖β j h‖ ≤ bR h (r j)) :
    ‖chain β d0 n 0‖ ≤ Real.exp (∑ j ∈ Finset.Icc 1 n, rate (r j)) := by
  have hr0 : ∀ j ∈ Icc 1 n, 0 ≤ r j := fun j hj => (hr j hj).1
  have h1 : ‖chain β d0 n 0‖ ≤ domV r n 0 :=
    dom_chain n r hr0 β hβ n le_rfl 0 (by simp)
  have h2 : domV r n 0 ^ 2 ≤ ∑ i ∈ range 10, (flWq i : ℝ) * domV r n i ^ 2 := by
    have h := Finset.single_le_sum (s := range 10) (f := fun i => (flWq i : ℝ) * domV r n i ^ 2)
      (fun i _ => mul_nonneg (Rat.cast_nonneg.mpr (posW i)) (sq_nonneg _))
      (Finset.mem_range.mpr (by norm_num : 0 < 10))
    simpa [baseW] using h
  have e : ∏ j ∈ Icc 1 n, Real.exp (2 * rate (r j)) =
      Real.exp (∑ j ∈ Icc 1 n, rate (r j)) ^ 2 := by
    rw [← Real.exp_sum, sq, ← Real.exp_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h4 : ∏ j ∈ Icc 1 n, fllam (r j) ≤
      Real.exp (∑ j ∈ Icc 1 n, rate (r j)) ^ 2 :=
    (Finset.prod_le_prod₀ (fun _ _ => fl_nonneg _) (fun _ _ => fl_le_exp _)).trans e.le
  have h5 := (h2.trans (dom_energy hM n r hr n le_rfl)).trans h4
  exact h1.trans ((sq_le_sq₀ (domV_nonneg n r hr0 n le_rfl 0) (Real.exp_pos _).le).mp h5)
private theorem pa_ph_continuous : Continuous GBLin.ph := by
  unfold GBLin.ph
  fun_prop

private theorem pa_TB_continuous (s : ℂ) : Continuous (fun x : ℝ => TB s x) := by
  unfold TB GBLin.ph
  fun_prop

theorem flmgf_of_parts
    (hexp : ∀ (s : ℂ) (x : ℝ), ‖s‖ ≤ 4 / 3 → Real.exp ((s * GBLin.ph x).re) ≤ TB s x)
    (beta : ℂ → ℤ → ℂ)
    (hTB : ∀ (s : ℂ) (x : ℝ), ((TB s x : ℝ) : ℂ) = E (beta s) x)
    (hbeta : ∀ (s : ℂ) (h : ℤ), ‖beta s h‖ ≤ bR h ‖s‖)
    (hint : ∀ (n : ℕ) (β : ℕ → ℤ → ℂ),
      ∫ t in (0:ℝ)..1, ∏ j ∈ Finset.Icc 1 n, E (β j) (((2 ^ j : ℕ) : ℝ) * t) = chain β d0 n 0)
    (hchain : ∀ (n : ℕ) (r : ℕ → ℝ), (∀ j ∈ Finset.Icc 1 n, 0 ≤ r j ∧ r j ≤ 4 / 3) →
      ∀ (β : ℕ → ℤ → ℂ), (∀ j ∈ Finset.Icc 1 n, ∀ h ∈ Finset.Icc (-9 : ℤ) 9, ‖β j h‖ ≤ bR h (r j)) →
      ‖chain β d0 n 0‖ ≤ Real.exp (∑ j ∈ Finset.Icc 1 n, rate (r j)))
    (n : ℕ) (s : ℕ → ℂ) (hs : ∀ j ∈ Finset.Icc 1 n, ‖s j‖ ≤ 4 / 3) :
    (∫ t in (0:ℝ)..1, Real.exp (∑ j ∈ Finset.Icc 1 n, (s j * GBLin.ph (((2 ^ j : ℕ) : ℝ) * t)).re)) ≤
      Real.exp (∑ j ∈ Finset.Icc 1 n, rate ‖s j‖) := by
  have hph := pa_ph_continuous
  have hF : Continuous (fun t : ℝ => ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t)) :=
    continuous_finsetProd _
      (fun j _ => (pa_TB_continuous (s j)).comp (continuous_const.mul continuous_id))
  have hG : Continuous (fun t : ℝ =>
      Real.exp (∑ j ∈ Icc 1 n, (s j * GBLin.ph (((2 ^ j : ℕ) : ℝ) * t)).re)) :=
    Real.continuous_exp.comp (continuous_finsetSum _ (fun j _ =>
      Complex.continuous_re.comp
        (continuous_const.mul (hph.comp (continuous_const.mul continuous_id)))))
  have hmono :
      (∫ t in (0:ℝ)..1, Real.exp (∑ j ∈ Icc 1 n, (s j * GBLin.ph (((2 ^ j : ℕ) : ℝ) * t)).re)) ≤
        ∫ t in (0:ℝ)..1, ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t) := by
    refine intervalIntegral.integral_mono_on zero_le_one (hG.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _) (fun t _ => ?_)
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) (fun j hj => hexp _ _ (hs j hj))
  have hIc : (((∫ t in (0:ℝ)..1, ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t) : ℝ)) : ℂ) =
      chain (fun j => beta (s j)) d0 n 0 := by
    rw [← intervalIntegral.integral_ofReal, ← hint n (fun j => beta (s j))]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [Complex.ofReal_prod]
    exact prod_congr rfl (fun j _ => hTB _ _)
  have hbound := hchain n (fun j => ‖s j‖) (fun j hj => ⟨norm_nonneg _, hs j hj⟩)
    (fun j => beta (s j)) (fun j _ h _ => hbeta (s j) h)
  calc _ ≤ ∫ t in (0:ℝ)..1, ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t) := hmono
    _ ≤ ‖(((∫ t in (0:ℝ)..1, ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t) : ℝ)) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ = ‖chain (fun j => beta (s j)) d0 n 0‖ := by rw [hIc]
    _ ≤ _ := hbound

theorem tilt (n : ℕ) (s : ℕ → ℂ) (hs : ∀ j ∈ Icc 1 n, ‖s j‖ ≤ 4/3) :
    (∫ t in (0:ℝ)..1, Real.exp (∑ j ∈ Icc 1 n, (s j * GBLin.ph (((2 ^ j : ℕ) : ℝ) * t)).re)) ≤
      Real.exp (∑ j ∈ Icc 1 n, rate ‖s j‖) :=
  flmgf_of_parts exp_re_le_TB beta TB_eq_E norm_beta_le integral_prod_E (flchain_bound flmatrixBound) n s hs

end
end Linnik2.Ferric

end

/- FerricMoment -/
section
namespace Linnik2.Ferric
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

/- Regroup the integral along residue classes, following OrbitPressure. -/
variable {d m : ℕ} [NeZero d] [NeZero m]

private def label (d : ℕ) [NeZero d] (j : ℕ) : Fin d :=
  ⟨(j-1) % d, Nat.mod_lt _ (NeZero.pos _)⟩

private theorem label_idx (a : Fin d) (i : ℕ) :
    label d (a.val + 1 + d*i) = a := by
  apply Fin.ext
  change (a.val + 1 + d*i - 1) % d = a.val
  rw [show a.val + 1 + d*i - 1 = a.val + d*i by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]

private theorem uniform {d m : ℕ} [NeZero d] [NeZero m] (f : Fin d → ℝ) :
    ((d*m:ℕ):ℝ) * (𝔼 a, f a) = ∑ a, (m:ℝ) * f a := by
  rw [Nat.cast_mul, mul_comm (d:ℝ), mul_assoc, ← Finset.mul_sum]
  exact congrArg ((m:ℝ) * ·) (by simpa using Fintype.card_mul_expect f)

private theorem costSum (s : Fin d → ℂ) :
    ((d*m:ℕ):ℝ) * (𝔼 a, rate ‖s a‖) = ∑ j ∈ Icc 1 (d*m), rate ‖s (label d j)‖ := by
  rw [uniform,Net.sum_classes]
  simp [label_idx]

private theorem expand (d m : ℕ) [NeZero d] [NeZero m] (s : Fin d → ℂ) (t : ℝ) :
    ((d*m:ℕ):ℝ) * gain s (fun a => zz d m a t) =
      (∑ j ∈ Icc 1 (d*m), (s (label d j) * ph (((2^j : ℕ):ℝ)*t)).re) -
      (∑ j ∈ Icc 1 (d*m), rate ‖s (label d j)‖) := by
  have hE (f : Fin d → ℝ) : ((d*m:ℕ):ℝ) * (𝔼 a, f a) = ∑ a, (m:ℝ) * f a := by
    rw [Nat.cast_mul, mul_comm (d:ℝ), mul_assoc, ← Finset.mul_sum]
    exact congrArg ((m:ℝ) * ·) (by simpa using Fintype.card_mul_expect f)
  rw [gain, mul_sub,costSum,hE]
  congr 1
  rw [Net.sum_classes]
  refine sum_congr rfl fun a _ => ?_
  simp only [label_idx]
  have hZ : (m:ℂ) * zz d m a t =
      ∑ i : Fin m, ph (((2^(a.val+1+d*i.val) : ℕ):ℝ)*t) := by
    unfold zz
    simpa using Fintype.card_mul_expect
      (fun i : Fin m => ph (((2^(a.val+1+d*i.val) : ℕ):ℝ)*t))
  rw [← Complex.re_sum, ← Finset.mul_sum, ← hZ, mul_left_comm (s a)]
  simp [Complex.mul_re]

def moment (m : ℕ) [NeZero m] (s : Fin d → ℂ) (t : ℝ) : ℝ :=
  Real.exp (((d*m:ℕ):ℝ) * gain s (fun a => zz d m a t))

theorem moment_pos (s : Fin d → ℂ) (t : ℝ) : 0 < moment m s t := Real.exp_pos _

theorem moment_continuous (s : Fin d → ℂ) : Continuous (moment m s) := by
  unfold moment
  simp only [gain, zz, Fintype.expect_eq_sum_div_card, ph]
  fun_prop

theorem moment_le (s : Fin d → ℂ) (hs : ∀ a, ‖s a‖ ≤ 4/3) :
    (∫ t in Set.Ioc (0:ℝ) 1, moment m s t) ≤ 1 := by
  have hm := tilt (d*m) (fun j => s (label d j)) (fun _ _ => hs _)
  rw [intervalIntegral.integral_of_le zero_le_one] at hm
  simp_rw [moment, expand d m, Real.exp_sub]
  rw [integral_div, div_le_one (Real.exp_pos _)]
  exact hm

end
end Linnik2.Ferric

end

/- FerricGrid -/
section
namespace Linnik2.Ferric
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

/- The LongArc grid argument as in OrbitNetBase, for the combined moment. -/
open GBLin.LongArc
open scoped ENNReal

def meanAbs (d m : ℕ) [NeZero d] [NeZero m] (t : ℝ) : ℝ :=
  𝔼 a : Fin d, power ‖zz d m a t‖

def heat (d m : ℕ) [NeZero d] [NeZero m] : Finset ℕ :=
  (range (LongArc.cells (d*m))).filter
    (fun j => ∃ t ∈ LongArc.cell (d*m) j, (32838:ℝ)/10000 < meanAbs d m t)

def heatSet (d m : ℕ) [NeZero d] [NeZero m] : Set ℝ :=
  ⋃ j ∈ heat d m, LongArc.cell (d*m) j

theorem meanAbs_lipschitz (d m : ℕ) [NeZero d] [NeZero m] (s t : ℝ) :
    |meanAbs d m s - meanAbs d m t| ≤ 88 * (2:ℝ)^(d*m) * |s-t| := by
  have he (u : ℝ) : meanAbs d m u = Rowan.meanAbs d m u + 5 * xx d m u := by
    simp only [meanAbs,Rowan.meanAbs,power,xx,expect_add_distrib,← mul_expect]
  rw [he,he]
  have h₁ := abs_le.mp (Rowan.meanAbs_lipschitz d m s t)
  have h₂ := abs_le.mp (xx_lipschitz d m s t)
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem heat_cover (d m : ℕ) [NeZero d] [NeZero m] :
    Set.Ioc (0:ℝ) 1 ∩ {t | (32838:ℝ)/10000 < meanAbs d m t} ⊆ heatSet d m := by
  let L := d*m
  have hL : 0 < L := Nat.mul_pos (NeZero.pos d) (NeZero.pos m)
  have h : (0 : ℝ) < cells L := by exact_mod_cast cells_pos hL
  rintro x ⟨⟨hx, hx'⟩, hb⟩
  have hx0 := mul_pos hx h
  have hu : ⌈x * cells L⌉₊ ≤ cells L :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left h.le hx')
  have hp : 0 < ⌈x * cells L⌉₊ := Nat.ceil_pos.mpr hx0
  let j := ⌈x * cells L⌉₊ - 1
  have he : (j:ℝ) + 1 = ⌈x * cells L⌉₊ := by
    exact_mod_cast (show j+1 = ⌈x * cells L⌉₊ by unfold j; omega)
  have hc : x ∈ cell L j := by
    rw [cell, Set.mem_Ioc, div_lt_iff₀ h, le_div_iff₀ h, he]
    exact ⟨by linarith [Nat.ceil_lt_add_one hx0.le], Nat.le_ceil _⟩
  have hj : j ∈ heat d m :=
    mem_filter.mpr ⟨mem_range.mpr (by change j < cells L; unfold j; omega), x, hc, hb⟩
  exact Set.mem_biUnion hj hc

theorem heat_inside {d m : ℕ} [NeZero d] [NeZero m] :
    heatSet d m ⊆ Set.Ioc (0:ℝ) 1 := by
  intro t ht
  obtain ⟨j, hj, ht⟩ := Set.mem_iUnion₂.mp ht
  have hj' := mem_range.mp (mem_filter.mp hj).1
  have h : (0 : ℝ) < cells (d*m) := by exact_mod_cast (Nat.zero_le j).trans_lt hj'
  refine ⟨lt_of_le_of_lt (by positivity : (0:ℝ) ≤ (j:ℝ)/cells (d*m)) ht.1, ht.2.trans ?_⟩
  rw [div_le_iff₀ h, one_mul]
  exact_mod_cast hj'

theorem heat_disjoint (d m : ℕ) [NeZero d] [NeZero m] :
    Set.PairwiseDisjoint (heat d m : Set ℕ) (cell (d*m)) := by
  intro i _ j _ hij
  have aux {i j : ℕ} (hij : i < j) : Disjoint (cell (d*m) i) (cell (d*m) j) := by
    rw [Set.disjoint_left]
    intro x hi hj
    have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact not_le.mpr hj.1 (hi.2.trans (div_le_div_of_nonneg_right h (by positivity)))
  exact (lt_or_gt_of_ne hij).elim aux fun h => (aux h).symm

theorem heat_measurable (d m : ℕ) [NeZero d] [NeZero m] : MeasurableSet (heatSet d m) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc

theorem heat_measure (d m : ℕ) [NeZero d] [NeZero m] :
    volume.real (heatSet d m) = (heat d m).card / (cells (d*m):ℝ) := by
  rw [heatSet, measureReal_biUnion_finset (heat_disjoint d m) (fun _ _ => measurableSet_Ioc)
    (fun _ _ => by rw [cell_volume]; exact ENNReal.ofReal_ne_top)]
  simp only [Measure.real, cell_volume, ENNReal.toReal_ofReal (by positivity :
    0 ≤ 1/(cells (d*m):ℝ)), sum_const, nsmul_eq_mul, mul_one_div]

theorem heat_lower {d m : ℕ} [NeZero d] [NeZero m] (hL : 50 ≤ d*m) {t : ℝ}
    (ht : t ∈ heatSet d m) : (32837:ℝ)/10000 ≤ meanAbs d m t := by
  obtain ⟨j, hj, ht⟩ := Set.mem_iUnion₂.mp ht
  obtain ⟨s, hs, hx⟩ := (mem_filter.mp hj).2
  have hsmall : 88 * (2:ℝ)^(d*m) * (1 / (cells (d*m):ℝ)) ≤ 1 / 10000 := by
    rw [cells_cast]
    have hl : (50 : ℝ) ≤ (↑(d*m:ℕ):ℝ) := by exact_mod_cast hL
    have hp : (0:ℝ) < (↑(d*m:ℕ):ℝ) := by linarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have hclose := (meanAbs_lipschitz d m s t).trans
    ((mul_le_mul_of_nonneg_left (cell_width hs ht) (by positivity)).trans hsmall)
  linarith only [hx, (abs_le.mp hclose).2]

end
end Linnik2.Ferric

end

/- FerricCover -/
section
namespace Linnik2.Ferric
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

open GBLin.LongArc
private theorem cover_measure {d m : ℕ} [NeZero d] [NeZero m] (hL : 50 ≤ d*m)
    (S : Finset (Fin d → ℂ)) (hs : ∀ s ∈ S, ∀ a, ‖s a‖ ≤ 4/3)
    (hcover : ∀ z : Fin d → ℂ, (∀ a, ‖z a‖ ≤ 1) → (32837:ℝ)/10000 ≤ (𝔼 a, power ‖z a‖) →
      ∃ s ∈ S, (3467:ℝ)/10000 < gain s z) :
    volume.real (heatSet d m) * Real.exp ((3467/10000) * ((d*m:ℕ):ℝ)) ≤ S.card := by
  let F (t : ℝ) := ∑ s ∈ S, moment m s t
  let T := Real.exp ((3467/10000) * ((d*m:ℕ):ℝ))
  have hcont : Continuous F :=
    continuous_finsetSum _ (fun s _ => moment_continuous s)
  have hi : IntegrableOn F (Set.Ioc (0:ℝ) 1) := hcont.integrableOn_Ioc
  have hn (t : ℝ) : 0 ≤ F t := sum_nonneg fun _ _ => (moment_pos _ _).le
  have ht (t : ℝ) (ht : t ∈ heatSet d m) : T ≤ F t := by
    obtain ⟨s, hs, hu⟩ := hcover (fun a => zz d m a t)
      (fun a => zz_le d m a t) (heat_lower hL ht)
    refine le_trans ?_ (single_le_sum (f := fun s => moment m s t)
      (fun _ _ => (moment_pos _ _).le) hs)
    refine Real.exp_le_exp.mpr ?_
    rw [mul_comm (3467/10000:ℝ)]
    exact mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)
  calc
    _ = ∫ _t in heatSet d m, T := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ t in heatSet d m, F t :=
      setIntegral_mono_on (continuous_const.integrableOn_Ioc.mono_set heat_inside)
        (hi.mono_set heat_inside) (heat_measurable d m) ht
    _ ≤ ∫ t in Set.Ioc (0:ℝ) 1, F t :=
      setIntegral_mono_set hi (ae_of_all _ hn) (ae_of_all _ fun _ => @heat_inside d m _ _ _)
    _ = ∑ s ∈ S, ∫ t in Set.Ioc (0:ℝ) 1, moment m s t :=
      integral_finsetSum _ (fun s _ => (moment_continuous s).integrableOn_Ioc)
    _ ≤ ∑ _s ∈ S, (1:ℝ) := sum_le_sum fun s hs' => moment_le _ (hs s hs')
    _ = _ := by simp

/-- A fixed number of residue classes costs only a fixed factor. -/
theorem heat_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m], 50 ≤ d*m →
      ((heat d m).card : ℝ) ≤ C * LongArc.cells (d*m) *
        Real.exp (-(3467/10000) * ((d*m:ℕ):ℝ)) := by
  obtain ⟨S, hs, hcover⟩ := finite d
  refine ⟨(S.card:ℝ) + 1, by positivity, ?_⟩
  intro m _ hL
  have hm := cover_measure hL S hs hcover
  have hC : (0:ℝ) < cells (d*m) := Nat.cast_pos.mpr (cells_pos (by omega))
  rw [heat_measure, div_mul_eq_mul_div, div_le_iff₀ hC] at hm
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact hm.trans (mul_le_mul_of_nonneg_right (by linarith) hC.le)

theorem eventually_heat_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
      ((heat d m).card : ℝ) ≤ C * LongArc.cells (d*m) *
        Real.exp (-(3467/10000) * ((d*m:ℕ):ℝ)) := by
  obtain ⟨C, hC, h⟩ := heat_bound d
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop 50] with m hm
  exact h m (hm.trans (Nat.le_mul_of_pos_left m (NeZero.pos d)))

end
end Linnik2.Ferric

end

/- FerricThin -/
section
namespace Linnik2.Ferric
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

open Orbit
open ZMod Model Spectral Real LinnikK3Outside.SteppedVariance
open scoped Interval
variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P

def spread (X d b : ℕ) [NeZero X] (y : ZMod X) :=
  𝔼 a : Fin d, power ‖symb (ray X d (b*2^a.val)) y‖

lemma spread_meanAbs [NeZero X] [NeZero d] [NeZero (span d X)] (b : ℕ) (y : ZMod X) :
    spread X d b y = meanAbs d (span d X) (ang ((b:ZMod X)*y)) := by
  simp only [spread,meanAbs,ray_zz,Complex.norm_conj]

def glow (X d b : ℕ) [NeZero X] :=
  univ.filter fun y : ZMod X => (32838:ℝ)/10000 < spread X d b y

def scopeSet (d m b : ℕ) [NeZero d] [NeZero m] :=
  centres b (d*m) (insert 0 (heat d m))

lemma heat_covering [NeZero X] [NeZero d] [NeZero (span d X)]
    (hb : 0 < b) (hl : 2 ≤ Orbit.steps d X) :
    Covered (gridJ (Orbit.steps d X)) (glow X d b) (scopeSet d (span d X) b) := by
  apply centres_cover hb
  intro y hy
  have he := (mem_filter.mp hy).2
  rw [spread_meanAbs] at he
  let t := ang ((b:ZMod X)*y)
  by_cases ht : t = 0
  · refine ⟨0,mem_insert_self ..,?_⟩
    change tight _ _ t
    simp [tight,ht]
  have h₁ : 0 < t := lt_of_le_of_ne (by unfold t ang; positivity) (Ne.symm ht)
  have h₂ : t ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (ZMod.val_lt _).le) (by positivity)
  have hu := heat_cover d (span d X) (show t ∈ _ from ⟨⟨h₁,h₂⟩,he⟩)
  obtain ⟨i,hi,hg⟩ := Set.mem_iUnion₂.mp hu
  exact ⟨i,mem_insert_of_mem hi,cells_tight hl hg⟩

def HeatLaw (d : ℕ) [NeZero d] :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
      ((heat d m).card : ℝ) ≤ C * cells (d*m) *
        Real.exp (-(3467/10000)*((d*m:ℕ):ℝ))

lemma scopeSet_bound [NeZero d] [NeZero m] (b : ℕ) (hl : 1 ≤ d*m)
    (hu : ((heat d m).card:ℝ) ≤ C*cells (d*m) * exp (-(3467/10000)*((d*m:ℕ):ℝ))) :
    ((scopeSet d m b).card:ℝ) ≤ b*(C+1)*cells (d*m) * exp (-(3467/10000)*((d*m:ℕ):ℝ)) := by
  have hn := (centres_card b (d*m) (insert 0 (heat d m))).trans
    (Nat.mul_le_mul_left b (card_insert_le ..))
  refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr hn) ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu,extra_slot hl]) (Nat.cast_nonneg _)

lemma scopeSet_thin [NeZero d] (h : HeatLaw d) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero (span d X)],
      Thin X (gridJ (Orbit.steps d X)) (scopeSet d (span d X) b) ε := by
  obtain ⟨C,hC,hu⟩ := h
  have hd := NeZero.pos d
  filter_upwards [steps_thin hd (show 0 < b*(C+1) by positivity) he,
    (span_grows hd).eventually hu] with X hv hs
  intro _
  exact hv _ (scopeSet_bound b (Nat.mul_pos hd (NeZero.pos _)) hs)

def Removed (d h b k : ℕ) (ε : ℝ) :=
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ W : ℕ, Encloses W Y → W ∣ X →
      ∀ T : Finset (ZMod X), T ⊆ glow X d b → Outside T W →
        score k h T (P X) ≤ ε

theorem reject [NeZero d] (ha : HeatLaw d) (hk : 0 < k) (hh : 0 < h)
    (hb : 0 < b) (he : 0 < ε) : Removed d h b k ε := by
  obtain ⟨δ,hδ,Y,hY,hu⟩ := thin_prime hk hh he
  refine ⟨Y,hY,?_⟩
  have hd := NeZero.pos d
  filter_upwards [hu,scopeSet_thin ha hb hδ,(steps_grow hd).eventually_ge_atTop 2,
    (span_grows hd).eventually_ge_atTop 1] with X hx ht hm hn
  intro _ W hw hwx T hT ho
  let : NeZero (span d X) := ⟨Nat.ne_of_gt hn⟩
  exact hx _ W T _ ht (fun y hy => heat_covering hb hm y (hT hy)) hw hwx ho

theorem wheel_rejected (hE : Removed d h b k ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
      score k h (outer (wheel n.factorial) (glow X d b)) (P X) ≤ ε := by
  obtain ⟨Y,_,hu⟩ := hE
  filter_upwards [eventually_ge_atTop Y] with n hn
  filter_upwards [hu] with X hx
  intro _ hw
  exact hx _ (wheel_encloses hn) hw _ (filter_subset ..) (fun y hy => (mem_filter.mp hy).2)

end
end Linnik2.Ferric

end

/- FerricMass -/
section
namespace Linnik2.Ferric
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

open Orbit
open ZMod Model Spectral Real LinnikK3Outside.SteppedVariance
open scoped Interval
variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P

lemma wide_ray [NeZero X] [NeZero d] {y : ZMod X} (hy : y ∈ glow X d b) :
    ∃ a : Fin d, (1:ℝ) ≤ 2^40 * ‖symb (ray X d (b * 2^a.val)) y‖^40 := by
  have he := (mem_filter.mp hy).2
  unfold spread at he
  obtain ⟨a,_,ha⟩ := exists_lt_of_lt_expect univ_nonempty he
  have hp : (1:ℝ) ≤ 2*‖symb (ray X d (b*2^a.val)) y‖ := by
    have h : 0 ≤ ‖symb (ray X d (b*2^a.val)) y‖ := norm_nonneg _
    unfold power at ha
    nlinarith only [ha,h]
  refine ⟨a,?_⟩
  simpa only [mul_pow] using (one_le_pow₀ hp (n:=40))

lemma noscore [NeZero X] [NeZero d] {T : Finset (ZMod X)} (ht : T ⊆ glow X d b)
    (f : ZMod X → ℝ) :
    energy T f ≤ 2^40 * ∑ a : Fin d, score d (b*2^a.val) T f := by
  unfold Orbit.energy score
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨a,ha⟩ := wide_ray (ht hy)
  let F : Fin d → ℝ := fun j => ‖symb (ray X d (b*2^j.val)) y‖^40 * ‖coeff f y‖^2
  have hu : F a ≤ ∑ i, F i := single_le_sum (fun j _ => by unfold F; positivity) (mem_univ a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 2^40 by positivity))
  unfold F
  rw [←mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) ha

def lit (X n d b : ℕ) [NeZero X] :=
  outer (wheel n.factorial) (glow X d b)

lemma join_mass [NeZero X] [NeZero d]
    (h : ∀ a : Fin d, score d (b*2^a.val) (lit X n d b) (P X) ≤ ε/(2^40*d)) :
    energy (lit X n d b) (P X) ≤ ε := by
  refine (noscore (b:=b) (d:=d) (show lit X n d b ⊆ _ from filter_subset ..) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => h a)) (by positivity : (0:ℝ) ≤ 2^40)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  exact mul_div_cancel₀ _ (by have := NeZero.pos d; positivity)

theorem mass_limit (hd : 0 < d) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
      energy (lit X n d b) (P X) ≤ ε := by
  let : NeZero d := ⟨hd.ne'⟩
  have ha : HeatLaw d := eventually_heat_bound d
  have hδ : 0 < ε/(2^40*d) := by positivity
  have hu (a : Fin d) := wheel_rejected (reject ha hd
    (by positivity : 0 < b*2^a.val) hb hδ)
  filter_upwards [eventually_all.mpr hu] with n hn
  filter_upwards [eventually_all.mpr hn] with X hx
  intro _ hw
  exact join_mass fun a => hx a hw

end
end Linnik2.Ferric

end

/- BlueStrata -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

def mixedFive : Program := fun d v => plain d v + 5*squared d v

lemma steel_identity [NeZero X] (d : ℕ) (y : ZMod X) :
    Ferric.spread X d 1 y = steel d X y := by
  simp only [Ferric.spread,Ferric.power,expect_add_distrib,←mul_expect,
    steel,mean,Finch.Lilt.pulse,Complex.norm_conj,variance,Orbit.intensity]

theorem steel_shield : Nonempty (Shield steel 3.2838 3.2839) := by
  refine steel_protect ?_
  intro d hd ε he
  filter_upwards [Ferric.mass_limit hd (by decide : 0 < 1) he] with n hn
  filter_upwards [hn] with X hx
  intro _ hw
  simpa only [Ferric.lit,Ferric.glow,steel_identity,
    show (32838:ℝ)/10000 = 3.2838 by norm_num] using hx hw

lemma high_steel : Pays (highGate mixedFive 3.2839) 0 := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  obtain ⟨H⟩ := steel_shield
  have hu (d X : ℕ) [NeZero X] :
      weightAt (highGate mixedFive 3.2839) d X = excess 3.2839 steel d X := by
    funext y
    simp only [weightAt,highGate,mixedFive,excess,steel,←first_eq]
    rfl
  simp only [hu]
  exact H.exact h hv (Nat.lt_succ_of_lt hk.2.1) hν

def upperTwo : Program := fun d z =>
  highGate squared 0.52206 d z + highGate mixedFive 3.2839 d z

lemma upperTwo_nn (d : ℕ) (v : Fin d → ℝ) : 0 ≤ upperTwo d v := add_nonneg (Finch.Pecan.gate_nn ..) (Finch.Pecan.gate_nn ..)

lemma upperTwo_cost : Pays upperTwo 0 := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk hk' ν hν
  filter_upwards [high_squared h hv hk hk' _ (half_pos hν),
    high_steel h hv hk hk' _ (half_pos hν)] with j hj hj'
  filter_upwards [hj,hj'] with q hq hq'
  intro w _ hw
  filter_upwards [hq w hw,hq' w hw] with x hx hx'
  obtain ⟨a,ha,h₁⟩ := hx
  obtain ⟨b,hb,h₂⟩ := hx'
  refine ⟨fun l => a l + b l,⟨fun l => add_nonneg (ha.1 _) (hb.1 _),?_⟩,?_⟩
  · rw [sum_add_distrib]
    linarith only [ha.2,hb.2]
  intro l
  specialize h₁ l
  specialize h₂ l
  simp only [Finch.Pecan.trace,weightAt,upperTwo,add_mul,sum_add_distrib,zero_add] at *
  exact add_le_add h₁ h₂

end
end Linnik2.Blue

end

/- BlueDocket -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

def bill (P : Program) (a : J → Fin d → ℝ) (g : J → (ZMod w)ˣ → ℝ) (b : (ZMod w)ˣ) :=
  ∑ y, P d (a y)*g y b^2

def Ticket [NeZero w] (ε : ℝ) (P : Program) (A : ℝ) (a : J → Fin d → ℝ) (g : J → (ZMod w)ˣ → ℝ) :=
  ∃ e : (ZMod w)ˣ → ℝ, (∀ b, 0 ≤ e b) ∧ (𝔼 b, e b) ≤ ε ∧
    ∀ b, bill P a g b ≤ A+e b

def signals (w : ℕ) [NeZero X] (f : ZMod X → ℝ) := fun y (b : (ZMod w)ˣ) => packet b f y
def rack (q : ℕ) := wheel q.factorial

instance rack_nz (q : ℕ) : NeZero (rack q) := ⟨(wheel_pos (Nat.factorial_pos q)).ne'⟩

lemma Pays.tickets {P : Program} (hp : Pays P A) [NeBot ℱ]
    {o : Run 2 (k+1) neutral 0.5} (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : Depth k) (hk' : 16384 < k+1) (he : 0 < ε) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      Ticket ε P A (envelope q.factorial) (signals (rack q) (L₁ j x)) := by
  filter_upwards [hp h hv hk hk' ε he] with j hj
  filter_upwards [hj] with q hq
  filter_upwards [hq (rack q) dvd_rfl] with x hx
  obtain ⟨e,he,h⟩ := hx
  refine ⟨e,he.1,small_error_mean he,fun b => ?_⟩
  specialize h b
  rw [fixedWeight,raw_eq_weight] at h
  change Finch.Pecan.trace (color b * wheelWeight (rack q) x.modulus) _ _ ≤ _ at h
  rw [←cell_eq] at h
  exact h

structure Account (L : I → Label) (a : J → Fin d → ℝ) (g : J → (ZMod w)ˣ → ℝ)
    (e : (ZMod w)ˣ → ℝ) (b : (ZMod w)ˣ) : Prop where
  nn : 0 ≤ e b
  mass : (∑ y, g y b^2) ≤ 4.09754 + e b
  first : bill (highGate plain 0.71652) a g b ≤ e b
  second : bill upperTwo a g b ≤ e b
  priced : ∀ i, bill (L i).test a g b ≤ (L i).price + e b

end
end Linnik2.Blue

end

/- BlueCollect -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

lemma combine_tickets [NeZero w]
    (h₀ : Ticket ε zeroCharge 4.09754 a g)
    (h₁ : Ticket ε (highGate plain 0.71652) 0 a g)
    (h₂ : Ticket ε upperTwo 0 a g)
    (h₃ : ∀ i, Ticket ε (L i).test (L i).price a g) :
    ∃ e : (ZMod w)ˣ → ℝ, (𝔼 b, e b) ≤ (3+Fintype.card I)*ε ∧ ∀ b, Account L a g e b := by
  obtain ⟨u,hu,hU,h0⟩ := h₀
  obtain ⟨v,hv,hV,h1⟩ := h₁
  obtain ⟨z,hz,hZ,h2⟩ := h₂
  simp only [bill,zeroCharge,one_mul] at h0
  simp only [zero_add] at h1 h2
  unfold Ticket at h₃
  choose f hf hF h3 using h₃
  refine ⟨fun b => u b + v b + z b + ∑ i, f i b,?_,?_⟩
  · simp only [expect_add_distrib,expect_sum_comm]
    have hs := sum_le_sum (s:=univ) (fun i _ => hF i)
    simp only [sum_const,card_univ,nsmul_eq_mul] at hs
    linarith only [hU,hV,hZ,hs]
  intro b
  have hn := sum_nonneg (s:=univ) fun i _ => hf i b
  have h₄ := hu b
  have h₅ := hv b
  have h₆ := hz b
  refine ⟨by linarith,by linarith [h0 b],by linarith [h1 b],by linarith [h2 b],fun i => ?_⟩
  have hi := single_le_sum (f:=fun i => f i b) (fun j _ => hf j b) (mem_univ i)
  linarith only [hi,h₄,h₅,h₆,h3 i b]

theorem collect [NeBot ℱ] {o : Run 2 (k+1) neutral 0.5}
    (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : Depth k) (hk' : 16384 < k+1)
    (L : I → Label) (he : 0 < ε) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱, ∃ e : (ZMod (rack q))ˣ → ℝ,
      (𝔼 b, e b) ≤ ε ∧ ∀ b, Account L (envelope q.factorial) (signals (rack q) (L₁ j x)) e b := by
  let τ := ε/(3+Fintype.card I)
  have ht : 0 < τ := by unfold τ;positivity
  have hh := eventually_all.mpr fun i => Pays.tickets (L i).cost h hv hk hk' ht
  filter_upwards [Pays.tickets volume_cost h hv hk hk' ht,Pays.tickets high_plain h hv hk hk' ht,
    Pays.tickets upperTwo_cost h hv hk hk' ht,hh] with j h₀ h₁ h₂ h₃
  filter_upwards [h₀,h₁,h₂,eventually_all.mpr h₃] with q h0 h1 h2 h3
  filter_upwards [h0,h1,h2,eventually_all.mpr h3] with x hu hl hr hs
  have ha := combine_tickets hu hl hr hs
  rwa [show ((3:ℝ)+Fintype.card I)*τ = ε by unfold τ; field_simp] at ha

end
end Linnik2.Blue

end

/- BlueReduce -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

def admissible (z : Fin d → ℝ) := plain d z ≤ 0.71652 ∧ squared d z ≤ 0.52206 ∧ mixedFive d z ≤ 3.2839

def reduce (a : J → Fin d → ℝ) (g : J → (ZMod w)ˣ → ℝ) (e : (ZMod w)ˣ → ℝ)
    (y : J) (b : (ZMod w)ˣ) := if admissible (a y) then g y b / (1+e b) else 0

omit [Fintype J] in
lemma reduce_le (h : 0 ≤ e b) {y : J} (hg : 0 ≤ g y b) :
    reduce a g e y b ∈ Set.Icc (0:ℝ) (g y b) := by
  unfold reduce
  split
  · exact ⟨by positivity,div_le_self hg (by linarith)⟩
  exact ⟨le_rfl,hg⟩

lemma reduce_charge {P : Program} (h : 0 ≤ e b) (hn : ∀ y, 0 ≤ P d (a y))
    (hA : 1 ≤ A) (hs : bill P a g b ≤ A + e b) :
    bill P a (reduce a g e) b ≤ A := by
  have hp : 0 < 1+e b := by positivity
  refine le_of_mul_le_mul_left ?_ (pow_pos hp 2)
  rw [bill,mul_sum]
  calc
    _ ≤ bill P a g b := by
      refine sum_le_sum fun y _ => ?_
      unfold reduce
      split
      · field_simp
        ring_nf
        exact le_rfl
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
      exact mul_nonneg (hn _) (sq_nonneg _)
    _ ≤ _ := by
      have ht := mul_le_mul_of_nonneg_left hA (show 0 ≤ (1+e b)^2-1 by nlinarith)
      nlinarith only [hs,h,ht,sq_nonneg (e b)]

omit [Fintype I] in
lemma Account.reduce_mass (h : Account L a g e b) :
    (∑ y, reduce a g e y b^2) ≤ 4.09754 := by
  have hc := reduce_charge (a:=a) (g:=g) (P:=zeroCharge) h.nn (fun _ => le_rfl.trans zero_le_one)
    (by norm_num : (1:ℝ) ≤ 4.09754) (by simpa only [bill,zeroCharge,one_mul] using h.mass)
  simpa only [bill,zeroCharge,one_mul] using hc

lemma reject_price {z : Fin d → ℝ} (hz : ¬admissible z) :
    1 ≤ highGate plain 0.71652 d z + upperTwo d z := by
  unfold upperTwo highGate Finch.Pecan.gate
  unfold admissible at hz
  split_ifs <;> norm_num1
  exact (hz ⟨by linarith,by linarith,by linarith⟩).elim

omit [Fintype J] in
lemma reduce_point (h : 0 ≤ e b) (y : J) :
    (g y b - reduce a g e y b)^2 ≤
      highGate plain 0.71652 d (a y)*g y b^2 +
      upperTwo d (a y)*g y b^2 + e b/(1+e b)*g y b^2 := by
  rw [←add_mul]
  unfold reduce
  split
  · have ht : (g y b - g y b / (1+e b))^2 = (e b/(1+e b))^2*g y b^2 := by
      field_simp
      ring
    rw [ht]
    have hu : 0 ≤ e b/(1+e b) := by positivity
    have hv : e b/(1+e b) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact le_add_of_nonneg_of_le (mul_nonneg
      (add_nonneg (Finch.Pecan.gate_nn ..) (upperTwo_nn ..)) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  next hz =>
    rw [sub_zero]
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (sq_nonneg _) (reject_price hz))
      (by positivity)

omit [Fintype I] in
lemma Account.loss (h : Account L a g e b) :
    (∑ y, (g y b - reduce a g e y b)^2) ≤ 7 * e b := by
  have ht := sum_le_sum (s:=univ) fun y _ => reduce_point (g:=g) (a:=a) h.nn y
  rw [sum_add_distrib,sum_add_distrib,←mul_sum] at ht
  have hx := h.first
  have hy := h.second
  unfold bill at hx hy
  have hn := h.nn
  have hp : e b/(1+e b) * (∑ y, g y b^2) ≤ 5 * e b := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h.mass hn,hn,sq_nonneg (e b)]
  linarith only [ht,hx,hy,hp]

end
end Linnik2.Blue

end

/- BlueBilateral -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

lemma board_difference [NeZero w] {z : Fin d → ℝ}
    {u v : (ZMod w)ˣ → ℝ} (h : ∀ i, z i ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ b, v b ∈ Set.Icc (0:ℝ) (u b)) (hδ : 0 ≤ δ) :
    δ*(board w z u - board w z v) ≤ 2*(𝔼 b, rowWeight d b*toll δ (u b) (v b)) := by
  rw [←full_both d (fun b => toll δ (u b) (v b))]
  simp only [board,←expect_sub_distrib,mul_expect]
  refine expect_le_expect fun p _ => expect_le_expect fun r _ =>
    expect_le_expect fun b _ => expect_le_expect fun c _ => ?_
  rw [←mul_sub,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pay_pair (mag_ok h p r) (hv _) (hv _) hδ) (edge_nn ..)

def massAt (g : J → (ZMod w)ˣ → ℝ) (b : (ZMod w)ˣ) := ∑ y, g y b^2

lemma mass_nonneg (g : J → (ZMod w)ˣ → ℝ) (b : (ZMod w)ˣ) : 0 ≤ massAt g b :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma band_difference [NeZero w] (ha : ∀ y i, a y i ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ y b, g' y b ∈ Set.Icc (0:ℝ) (g y b)) (hδ : 0 ≤ δ) :
    δ*((∑ y, board w (a y) (g y)) - (∑ y, board w (a y) (g' y))) ≤
      2*((𝔼 b, rowWeight d b*massAt (g-g') b) + δ^2 * (𝔼 b, rowWeight d b*massAt g b)) := by
  rw [←sum_sub_distrib,mul_sum]
  refine (sum_le_sum (s:=univ) (fun y _ => board_difference (ha y) (hv y) hδ)).trans_eq ?_
  rw [←mul_sum,←expect_sum_comm]
  conv_rhs => rw [mul_expect,←expect_add_distrib]
  refine congrArg (fun x : ℝ => 2*x) (expect_congr rfl fun b _ => ?_)
  rw [←mul_sum]
  simp only [toll,sum_add_distrib,←mul_sum,massAt,Pi.sub_apply]
  ring

lemma mass_smaller (hv : ∀ y b, g' y b ∈ Set.Icc (0:ℝ) (g y b)) (b : (ZMod w)ˣ) :
    massAt (g-g') b ≤ massAt g b := by
  refine sum_le_sum fun y _ => ?_
  simp only [Pi.sub_apply]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (hv _ _).2) (sub_le_self _ (hv _ _).1) _

end
end Linnik2.Blue

end

/- BlueLoad -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

lemma row_budget_trunc [Nonempty J] (z u : J → ℝ) (hn : ∀ b, 0 ≤ z b) (hR : 0 ≤ R)
    (hz : (𝔼 b, z b^2) ≤ A) (hu : (𝔼 b, u b^4) ≤ C) (ht : (𝔼 b, z b) ≤ ε) :
    R*((𝔼 b, u b*z b)-R*ε) ≤ A+C := by
  have h : R*((𝔼 b, u b*z b)-R*(𝔼 b, z b)) ≤ (𝔼 b, z b^2)+(𝔼 b, u b^4) := by
    rw [mul_expect,←expect_sub_distrib,mul_expect,←expect_add_distrib]
    refine expect_le_expect fun b _ => ?_
    have h₁ := mul_le_mul_of_nonneg_left (min_le_left R (u b)) (mul_nonneg hR (hn b))
    linarith only [trim_real hR (z b) (u b),h₁]
  exact le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left ht hR) _) hR) (h.trans (add_le_add hz hu))

lemma row_budget [Nonempty J] (z u : J → ℝ)
    (hz : (𝔼 b, z b^2) ≤ A) (hu : (𝔼 b, u b^4) ≤ C) :
    (𝔼 b, u b*z b) ≤ A+C+1 := by
  refine le_trans ?_ (add_le_add (add_le_add hz hu) le_rfl)
  have he : (1:ℝ) = 𝔼 _ : J, (1:ℝ) := (expect_const univ_nonempty _).symm
  rw [he,←expect_add_distrib,←expect_add_distrib]
  refine expect_le_expect fun b _ => ?_
  nlinarith only [sq_nonneg (u b-z b),sq_nonneg (u b^2-1),sq_nonneg (z b),sq_nonneg (u b^2)]

lemma mass_budget [NeZero w] [NeZero X]
    (h : (𝔼 b : (ZMod w)ˣ, overflow f b^2) ≤ 1) :
    (𝔼 b, massAt (signals w f) b ^ 2) ≤ 24202 := by
  calc
    _ ≤ 𝔼 b : (ZMod w)ˣ, (2*overflow f b^2 + 24200) := by
      refine expect_le_expect fun b _ => ?_
      have hn : 0 ≤ massAt (signals w f) b := mass_nonneg ..
      have hu : massAt (signals w f) b - 110 ≤ overflow f b := le_max_right ..
      nlinarith only [sq_nonneg (overflow f b-110),
        pow_le_pow_left₀ hn (show massAt (signals w f) b ≤ 110+overflow f b by linarith only [hu]) 2]
    _ ≤ _ := by
      rw [expect_add_distrib,expect_const univ_nonempty,←mul_expect]
      linarith only [h]

end
end Linnik2.Blue

end

/- BlueSlack -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

structure Slack (A C ε δ R ν : ℝ) : Prop where
  hδ : 0 < δ
  hr : 0 < R
  head : R*(δ*ε/4 - R*(7*ν)) = A+C
  tail : δ*(A+C+1) = ε/4

theorem slack (hA : 0 < A) (hC : 0 < C) (he : 0 < ε) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ δ R, Slack A C ε δ R ν := by
  let δ := ε/4/(A+C+1)
  have hd : 0 < δ := by unfold δ;positivity
  let R := (A+C)/(δ*ε/8)
  have hr : 0 < R := by unfold R;positivity
  let ν := (δ*ε/8)/(R*7)
  refine ⟨ν,by unfold ν;positivity,δ,R,hd,hr,?_,div_mul_cancel₀ _ (by positivity)⟩
  have ha : R*(7*ν) = δ*ε/8 := by rw [←mul_assoc];exact mul_div_cancel₀ _ (by positivity)
  rw [ha,show δ*ε/4-δ*ε/8 = δ*ε/8 by ring]
  exact div_mul_cancel₀ _ (by positivity)

lemma Slack.approx [NeZero w] (hs : Slack A C ε δ R ν)
    (ha : ∀ y i, a y i ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ y b, g' y b ∈ Set.Icc (0:ℝ) (g y b))
    (hr : (𝔼 b : (ZMod w)ˣ, rowWeight d b^4) ≤ C)
    (hm : (𝔼 b, massAt g b^2) ≤ A)
    (hd : (𝔼 b, massAt (g-g') b) ≤ 7*ν) :
    (∑ y, board w (a y) (g y)) ≤ (∑ y, board w (a y) (g' y)) + ε := by
  have hz : (𝔼 b, massAt (g-g') b ^2) ≤ A :=
    le_trans (expect_le_expect fun b _ => pow_le_pow_left₀
      (mass_nonneg _ _) (mass_smaller hv b) 2) hm
  have h₀ := row_budget_trunc _ _ (mass_nonneg _) hs.hr.le hz hr hd
  rw [←hs.head] at h₀
  have h₁ := le_of_mul_le_mul_left h₀ hs.hr
  have h₂ := (mul_le_mul_of_nonneg_left (row_budget _ _ hm hr) hs.hδ.le).trans_eq hs.tail
  have h₃ := band_difference ha hv hs.hδ.le
  apply le_of_mul_le_mul_left _ hs.hδ
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ hs.hδ.le]

omit [Fintype I] in
lemma Slack.removal [NeZero w] (hs : Slack A C ε δ R ν)
    (ha : ∀ y i, a y i ∈ Set.Icc (0:ℝ) 1) (hg : ∀ y b, 0 ≤ g y b)
    (hr : (𝔼 b : (ZMod w)ˣ, rowWeight d b^4) ≤ C)
    (hm : (𝔼 b, massAt g b^2) ≤ A)
    (he : (𝔼 b, e b) ≤ ν) (hp : ∀ b, Account L a g e b) :
    (∑ y, board w (a y) (g y)) ≤ (∑ y, board w (a y) (reduce a g e y)) + ε := by
  apply hs.approx ha (fun y b => reduce_le (hp b).nn (hg y b)) hr hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 7))
  rw [mul_expect]
  exact expect_le_expect fun b _ => (hp b).loss

end
end Linnik2.Blue

end

/- BlueTwist -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Half Spectral
open scoped ComplexConjugate

lemma exp_triangle (z : I → ℂ) : ‖𝔼 i, z i‖ ≤ 𝔼 i, ‖z i‖ := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

lemma deviation [Nonempty I] (z : I → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (𝔼 i, ‖z i - (𝔼 j, z j)‖^2) = 1 - ‖𝔼 i, z i‖^2 := by
  have hu (i) : Complex.normSq (z i) = 1 := by rw [Complex.normSq_eq_norm_sq,hz,one_pow]
  simp only [Complex.sq_norm,Complex.normSq_sub,hu,expect_sub_distrib,
    expect_const univ_nonempty,← mul_expect,← Complex.re_expect,← expect_mul,Complex.mul_conj,
    Complex.ofReal_re]
  ring

lemma pair_square [Nonempty I] (z : I → ℂ) :
    (𝔼 i, (z i - (𝔼 j, z j))^2) = (𝔼 i, (z i)^2) - (𝔼 j, z j)^2 := by
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib,expect_const univ_nonempty,
    ← expect_mul,← mul_expect]
  ring

theorem orbit_square [Nonempty I] (z : I → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    2*‖𝔼 i, z i‖^2 - 1 ≤ ‖𝔼 i, z i^2‖ := by
  have h := exp_triangle (fun i => (z i - (𝔼 j, z j))^2)
  rw [pair_square] at h
  simp_rw [norm_pow] at h
  rw [deviation z hz,norm_sub_rev] at h
  have hh := norm_sub_norm_le ((𝔼 i, z i)^2) (𝔼 i, z i^2)
  rw [norm_pow] at hh
  linarith only [h,hh]

end
end Linnik2.Blue

end

/- BlueBend -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Half Spectral Skew.Band.Mean
open scoped ComplexConjugate

def PathRule (v : Fin d → ℝ) :=
  ∀ (i j : Fin d), j.val = i.val+1 → 2*v i ^ 2 - 1 ≤ v j

lemma twice_ray (X d h : ℕ) (u : Fin (span d X)) :
    ray X d (1*2^(h+1)) u = ray X d (1*2^h) u + ray X d (1*2^h) u := by
  simp only [ray,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,pow_succ (2 : ZMod X) h]
  ring

lemma symbol_step [NeZero X] (y : ZMod X) (d h : ℕ) :
    2 * ‖symb (ray X d (1*2^h)) y‖ ^ 2 - 1 ≤ ‖symb (ray X d (1*2^(h+1))) y‖ := by
  by_cases hs : Nonempty (Fin (span d X))
  · let z := fun i => ZMod.stdAddChar (-(y * ray X d (1*2^h) i))
    have e : (𝔼 i, z i) = symb (ray X d (1*2^h)) y := by
      rw [expect_eq_sum_div_card,card_univ]; rfl
    have f : (𝔼 i, z i^2) = symb (ray X d (1*2^(h+1))) y := by
      rw [expect_eq_sum_div_card,card_univ,symb]
      simp only [twice_ray,mul_add,neg_add,AddChar.map_add_eq_mul,z,sq]
    have hu (i) : ‖z i‖ = 1 := by simp [z,ZMod.stdAddChar_apply]
    rw [← e,← f]
    exact orbit_square z hu
  have : IsEmpty (Fin (span d X)) := not_nonempty_iff.mp hs
  simp [symb]

theorem envelope_path [NeZero X] (y : ZMod X) (d : ℕ) : PathRule (envelope d y) := by
  intro i j hij
  rw [envelope,envelope,hij]
  exact symbol_step y d _

end
end Linnik2.Blue

end

/- BlueFinite -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

structure Allowed (L : I → Label) (a : J → Fin d → ℝ) (g : J → (ZMod w)ˣ → ℝ) : Prop where
  box : ∀ y i, a y i ∈ Set.Icc (0:ℝ) 1
  path : ∀ y, PathRule (a y)
  nn : ∀ y b, 0 ≤ g y b
  low : ∀ y b, 0 < g y b → admissible (a y)
  mass : ∀ b, massAt g b ≤ 4.09754
  priced : ∀ i b, bill (L i).test a g b ≤ (L i).price

def FiniteCost (L : I → Label) (d w : ℕ) [NeZero w] (T ε : ℝ) :=
  ∀ {J : Type} [Fintype J] {a : J → Fin d → ℝ} {g : J → (ZMod w)ˣ → ℝ},
    Allowed L a g → (∑ y, board w (a y) (g y)) ≤ T*board w (1 : Fin d → ℝ) 1 + ε

def FiniteStep (T : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (I : Type) (_ : Fintype I) (L : I → Label),
    ∀ᶠ q : ℕ in atTop, FiniteCost L q.factorial (rack q) T ε

omit [Fintype I] in
theorem cleared [NeZero X] [NeZero d]
    (hp : ∀ b, Account L (envelope d) (signals w f) e b) :
    Allowed L (envelope d) (reduce (envelope d) (signals w f) e) := by
  refine ⟨envelope_mem _,fun y => envelope_path y d,fun y b => (reduce_le (a:=envelope d) (g:=signals w f) (y:=y) (hp b).nn (norm_nonneg _)).1,?_,
    fun b => (hp b).reduce_mass,?_⟩
  · intro y b h
    by_contra hh
    rw [reduce,ite_eq_right hh] at h
    exact lt_irrefl _ h
  exact fun i b => reduce_charge (a:=envelope d) (P:=(L i).test) (g:=signals w f) (hp b).nn ((L i).nn d X) (L i).lower ((hp b).priced i)

omit [Fintype I] in
lemma FiniteCost.transfer [NeZero X] [NeZero (span q.factorial X)] {T : ℝ}
    (hc : FiniteCost L q.factorial (rack q) T ε)
    (hw : rack q ∣ X)
    (hr : (𝔼 b : (ZMod (rack q))ˣ, rowWeight q.factorial b^4) ≤ C)
    (hs : Slack 24202 C ε δ R ν)
    (hm : (𝔼 b : (ZMod (rack q))ˣ, overflow f b^2) ≤ 1)
    {e : (ZMod (rack q))ˣ → ℝ} (he : (𝔼 b, e b) ≤ ν)
    (hp : ∀ b, Account L (envelope q.factorial) (signals (rack q) f) e b) :
    runCost q.factorial (wheelRaw q X * f) ≤ T*runCost q.factorial (wheelRaw q X) + 2*ε := by
  have ha := hs.removal (a:=envelope q.factorial) (g:=signals (rack q) f) (envelope_mem _) (fun _ _ => norm_nonneg _) hr (mass_budget hm) he hp
  have hb := hc (cleared hp)
  have hh : wheelRaw q X = wheelWeight (rack q) X := raw_eq_weight q X
  rw [hh,board_base (w:=rack q) (d:=q.factorial) (show rack q ∣ wheel q.factorial from dvd_rfl) hw]
  refine (spectral_board (w:=rack q) (d:=q.factorial) (show rack q ∣ wheel q.factorial from dvd_rfl) hw f).trans (ha.trans ?_)
  linarith only [hb]

end
end Linnik2.Blue

end

/- BlueGate -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

theorem FiniteStep.core (h : FiniteStep A) (hk : Depth k) (hk' : 16384 < k+1) :
    CoreStep A k := by
  intro ι ℱ _ L₁ 𝒱 o hM hv ε he
  obtain ⟨C,hC,hf⟩ := drift_four
  obtain ⟨ν,hν,δ,R,hs⟩ := slack (by norm_num : (0:ℝ) < 24202) hC (half_pos he)
  obtain ⟨I,hI,L,hL⟩ := h _ (half_pos he)
  filter_upwards [collect hM hv hk hk' L hν,basin hM hv (Nat.lt_succ_of_lt hk.2.1) zero_lt_one]
    with j hj hb
  filter_upwards [hj,hb,hL] with q hq hb' hc
  have hd := Nat.factorial_pos q
  filter_upwards [hq,hb',(o.tends.eventually_ge_atTop q).filter_mono hv,
    (o.span hd).filter_mono hv,(o.space_tends.eventually (hf q q.factorial hd)).filter_mono hv]
    with x hx hm hn hu ht
  obtain ⟨e,he',hp⟩ := hx
  have hw : rack q ∣ x.modulus := (wheel_chain hn).trans (dvd_mul_right _ x.period)
  let : NeZero (span q.factorial x.modulus) := ⟨hu.ne'⟩
  have hr : (𝔼 b : (ZMod (rack q))ˣ, rowWeight q.factorial b^4) ≤ C := by
    have h₀ : wheelRaw q x.modulus = wheelWeight (rack q) x.modulus := raw_eq_weight q _
    have hi : Invariant (rack q) (wheelRaw q x.modulus) := raw_inv hw
    rw [h₀] at hi
    rw [rows_four (show rack q ∣ wheel q.factorial from dvd_rfl) hw hi,←h₀]
    exact ht hw
  have ha := hc.transfer hw hr hs hm he' hp
  rw [mul_div_cancel₀ _ two_ne_zero] at ha
  exact ha

lemma some_depth : ∃ k, Depth k ∧ 16384 < k+1 := by
  let a := 2*exponent (Vertex (Bool × (Bool × Unit)))
  let b := 2*exponent (Vertex (Bool × Unit))
  let c := 2*exponent (Vertex Unit)
  refine ⟨a+b+c+16385,?_⟩
  change (a < _ ∧ b < _ ∧ c < _) ∧ _
  omega

theorem FiniteStep.done (h : FiniteStep A) (ha : 0 ≤ A) (hA : A < 7/8) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    sides (Nat.log 2 N / 20) (actual N) ≤
      (15/8 : ℝ)*N*sides (Nat.log 2 N / 20) KcDev.SingularWheel.S := by
  obtain ⟨k,hk,hk'⟩ := some_depth
  exact CoreStep.done (h.core hk hk') ha hA hk' (Nat.lt_succ_of_lt hk.2.1)

end
end Linnik2.Blue

end

/- HazelTag -/
section
namespace Linnik2.Skew.Band.Hazel
open Finset Real Filter Willow Willow.Mean Sedge
open scoped Topology BigOperators Classical SchwartzMap
open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
noncomputable section
variable {X j R S T B n m p q : ℕ} {A : Finset ℕ} {u : ℝ → ℝ}
variable {F : ℤ → ℝ} {h : ℤ} {K : ℝ}

def badge (X p : ℕ) : ℝ := if 0.286*log X < log p then 0.72 else 1

def tag (X n : ℕ) := ∏ p ∈ n.primeFactors, badge X p

lemma bounds (X n : ℕ) : 0 ≤ tag X n ∧ tag X n ≤ 1 := by
  have hl (p : ℕ) (_ : p ∈ n.primeFactors) : 0 ≤ badge X p := by
    unfold badge; split <;> norm_num
  exact ⟨prod_nonneg hl,prod_le_one₀ hl fun p _ => by unfold badge; split <;> norm_num⟩

lemma tag_abs (X n : ℕ) : |tag X n| ≤ 1 := by
  rw [abs_of_nonneg (bounds X n).1]
  exact (bounds X n).2

lemma tag_mul (X : ℕ) (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    tag X (m*n) = tag X m * tag X n := by
  rw [tag,Nat.primeFactors_mul hm.ne' hn.ne',prod_union hc.disjoint_primeFactors]
  rfl

lemma fits_tag (X : ℕ) (A : Finset ℕ) : Fits X A (tag X) := by
  intro b H p _
  exact (tag_abs ..).trans (one_le_pow₀ H.one)

lemma unique_tall (hj : j ≤ 124) (ht : 0 < log X) (hn : n ∈ Sedge.pack j X)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hl : 0.286*log X < log p) (hr : 0.286*log X < log q) : p = q := by
  by_contra hne
  obtain ⟨ha,hb,hc⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hd,he,_⟩ := Nat.mem_primeFactors.mp hq
  have h := (Finch.Apricot.pack_extent hj ht ha hn hb).1
  have h₁ := (div_le_iff₀ ht).mp h
  have h₂ := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos ha.pos hd.pos) :
    (0:ℝ) < ↑(p*q:ℕ)) (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hc)
      ((Nat.coprime_primes ha hd).mpr hne |>.mul_dvd_of_dvd_of_dvd hb he)))
  rw [Nat.cast_mul,log_mul (Nat.cast_pos.mpr ha.pos).ne' (Nat.cast_pos.mpr hd.pos).ne'] at h₂
  linarith

def big (X n : ℕ) : Prop := ∃ p ∈ n.primeFactors, 0.286*log X < log p

lemma tag_eq (hj : j ≤ 124) (ht : 0 < log X) (hn : n ∈ Sedge.pack j X) :
    tag X n = if big X n then 0.72 else 1 := by
  unfold tag
  split
  · next hb =>
      obtain ⟨p,hp,hl⟩ := hb
      rw [prod_eq_single_of_mem p hp, badge, ite_eq_left hl]
      intro q hq hne
      exact ite_eq_right (fun hr => hne (unique_tall hj ht hn hq hp hr hl))
  · next hb => exact prod_eq_one fun q hq => ite_eq_right (fun hr => hb ⟨q,hq,hr⟩)

end
end Linnik2.Skew.Band.Hazel

end

/- HazelBulk -/
section
namespace Linnik2.Finch.Hazel
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (big tag tag_eq)
open Apricot

def bucket (A : Finset ℕ) (p : ℕ) := ∑ n ∈ A with p ∣ n, mu n

lemma bucket_le (H : Harmonic C) (hp : p.Prime)
    (ha : A ⊆ Icc 1 q) (hv : 0 ≤ v)
    (ht : ∀ n ∈ A, p ∣ n → log n ≤ log p + v) :
    (p:ℝ) * bucket A p ≤
    (p:ℝ) * (mu p * (v+1+2*C)) := by
  let l := exp (log p - 1)
  let r := exp (log p + v)
  have hl : 0 < l := exp_pos _
  have hr : l ≤ r := exp_monotone (by linarith)
  have ht' : {n ∈ A | p ∣ n} ⊆ multiples l r p := by
    intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    have he := mem_Icc.mp (ha hn)
    have h₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr he.1
    have hb : log p ≤ log n := log_le_log (Nat.cast_pos.mpr hp.pos)
      (by exact_mod_cast Nat.le_of_dvd he.1 hd)
    exact mem_filter.mpr ⟨(in_win hl.le).mpr ⟨(lt_log_iff_exp_lt h₀).mp (by linarith),
      (log_le_iff_le_exp h₀).mp (ht n hn hd)⟩,hd⟩
  have he := H.bulk_upper hl hr hp.pos
  rw [show log (r/l) = v+1 by unfold r l;rw [←exp_sub,log_exp];ring] at he
  have hi : (∑ n ∈ A with p ∣ n, mu n) ≤ bulk l r p :=
    sum_le_sum_of_subset_of_nonneg ht' fun _ _ _ => mu_nonneg _
  exact mul_le_mul_of_nonneg_left (hi.trans he) (Nat.cast_nonneg p)

lemma bucket_high (hj : j ≤ 124) (H : Large X) (hC : Harmonic C)
    (ht : 10000000*(C+1) ≤ log X) (hp : p.Prime)
    (hl : 0.286 ≤ a) (hr : a*log X < log p) :
    (p:ℝ) * bucket (Sedge.pack j X) p ≤ (drop a+0.000001)*log X := by
  have hT : 0 < log X := by linarith only [H.log]
  have hl' : 0 ≤ a := by linarith
  have he := bulk_cost hC.pos (T:=log X) ht
    ((mul_le_mul_of_nonneg_right hl hT.le).trans hr.le) hl' hp
  refine (bucket_le hC hp (pack_subset hj H) (mul_nonneg (drop_bounds hl').1 hT.le) ?_).trans he
  exact fun n hn hd => pack_multiple hj hT hp ((le_div_iff₀ hT).mpr hr.le) hn hd

lemma bucket_atom (ha : 0.286 ≤ a) (h : a*log X < log p)
    (hp : p.Prime) (h₁ : (p:ℝ) * bucket A p ≤ (drop a+0.000001)*log X) :
    bucket A p ≤ (drop a+0.000001)/a * Skew.Band.atom p := by
  have hn : 0 ≤ drop a := le_max_left ..
  have ha' : 0 < a := by linarith
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  unfold Skew.Band.atom
  rw [div_mul_div_comm,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₁ ha'.le,
    mul_le_mul_of_nonneg_left h.le (by linarith : 0 ≤ drop a+0.000001)]

end
end Linnik2.Finch.Hazel

end

/- HazelFlow -/
section
namespace Linnik2.Finch.Hazel
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (big tag tag_eq)
open Apricot

theorem flow_high (ha : 0 ≤ a) (hlt : a < b) :
    ∀ᶠ X : ℕ in atTop, flow (beginSet X a b) ≤ 1.0001 * (b-a) * log X := by
  obtain ⟨C,hC⟩ := distribution_exists
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop (20000*C/(b-a))] with X hX
  have hm := (div_le_iff₀ (sub_pos.mpr hlt)).mp (show _ ≤ log X from hX)
  have hh := hC.err (mul_nonneg ha (log_natCast_nonneg X))
    (mul_le_mul_of_nonneg_right hlt.le (log_natCast_nonneg X))
  unfold beginSet
  linarith only [hm,(abs_le.mp hh).2,hC.pos]

def allot (a b : ℝ) := (drop a+0.000001)/a * (1.0001*(b-a))

lemma allotment (hj : j ≤ 124) (ha : 0.286 ≤ a) (hlt : a < b) :
    ∀ᶠ X : ℕ in atTop, ∑ p ∈ beginSet X a b, bucket (Sedge.pack j X) p ≤ allot a b * log X := by
  obtain ⟨C,hC⟩ := harmonic_exists
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hh : 0 ≤ a := by linarith
  filter_upwards [Willow.Mean.large,ht.eventually_ge_atTop (10000000*(C+1)),flow_high hh hlt]
    with X H hx hf
  have hn : 0 ≤ drop a := le_max_left ..
  rw [allot,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (by positivity))
  rw [flow,mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨h,hr,_⟩ := in_primes.mp hp
  exact bucket_atom ha hr h (bucket_high hj H hC hx h ha hr)

theorem bucket_union (S : Finset ℕ) :
    ∑ n ∈ A with ∃ p ∈ S, p ∣ n, mu n ≤ ∑ p ∈ S, bucket A p := by
  simp only [bucket,sum_filter]
  rw [sum_comm (s:=S)]
  refine sum_le_sum fun n _ => ?_
  split
  · next h =>
      obtain ⟨p,hp,hd⟩ := h
      exact le_trans (ite_eq_left hd).symm.le (single_le_sum
        (f:=fun r => if r ∣ n then mu n else 0)
        (fun r _ => by split <;> [apply mu_nonneg; rfl]) hp)
  exact sum_nonneg fun r _ => by split <;> [apply mu_nonneg; rfl]

end
end Linnik2.Finch.Hazel

end

/- HazelTally -/
section
namespace Linnik2.Finch.Hazel
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (big tag tag_eq)
open Apricot

def tally (j : ℕ) : ℕ := (removed j + 10)*10001*4999 / point j + 1

lemma all_tallies : ((List.range 428).map tally).sum = 5569965963 := by decide +kernel

lemma tally_le (j : ℕ) :
    allot (Apricot.grid j) (Apricot.grid (j+1)) ≤ (tally j:ℝ)/100000000000 := by
  have ht : 0 < point j := by unfold point;omega
  have hm : (removed j+10)*10001*4999 < tally j * point j := by
    apply (Nat.div_lt_iff_lt_mul ht).mp
    exact Nat.lt_succ_self _
  have hr : ((removed j:ℝ)+10)*10001*4999 < (tally j:ℝ) * point j :=
    by exact_mod_cast hm
  rw [removed_eq] at hr
  have eq : Apricot.grid (j+1)-Apricot.grid j = 0.0004999 := by unfold Apricot.grid point;push_cast;ring
  have hp : 0 < Apricot.grid j := by linarith only [grid_start j]
  rw [allot,eq,div_mul_eq_mul_div,div_le_iff₀ hp]
  unfold Apricot.grid at hr ⊢
  linarith only [hr]

lemma sum_allot_at (n : ℕ) (h : ((List.range n).map tally).sum = 5569965963) :
    (∑ j ∈ range n, allot (Apricot.grid j) (Apricot.grid (j+1))) ≤ 0.0557 := by
  refine (sum_le_sum (s:=range n) fun j _ => tally_le j).trans ?_
  rw [←sum_div,←Nat.cast_sum,nat_table,h]
  norm_num

lemma sum_allot : (∑ j ∈ range 428, allot (Apricot.grid j) (Apricot.grid (j+1))) ≤ 0.0557 :=
  sum_allot_at 428 all_tallies

end
end Linnik2.Finch.Hazel

end

/- HazelMass -/
section
namespace Linnik2.Finch.Hazel
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (big tag tag_eq)
open Apricot

lemma sum_bands (f : ℕ → ℝ) (X n : ℕ) :
    ∑ p ∈ beginSet X (Apricot.grid 0) (Apricot.grid n), f p =
      ∑ j ∈ range n, ∑ p ∈ beginSet X (Apricot.grid j) (Apricot.grid (j+1)), f p := by
  induction n with
  | zero =>
    simp only [range_zero,sum_empty]
    exact sum_eq_zero fun p hp => False.elim
      (not_lt_of_ge (in_primes.mp hp).2.2 (in_primes.mp hp).2.1)
  | succ n ih =>
    have he : beginSet X (Apricot.grid 0) (Apricot.grid (n+1)) =
        beginSet X (Apricot.grid 0) (Apricot.grid n) ∪ beginSet X (Apricot.grid n) (Apricot.grid (n+1)) := by
      ext p
      rw [mem_union]
      have hu := mul_le_mul_of_nonneg_right (grid_incr.monotone (Nat.zero_le n)) (log_natCast_nonneg X)
      have hv := mul_le_mul_of_nonneg_right (grid_incr.monotone (Nat.le_succ n)) (log_natCast_nonneg X)
      simp only [beginSet,in_primes]
      exact ⟨fun ⟨h,hL,hR⟩ => (le_or_gt (log p) (Apricot.grid n * log X)).elim
        (fun hP => Or.inl ⟨h,hL,hP⟩) (fun hP => Or.inr ⟨h,hP,hR⟩),
        fun h => h.elim (fun ⟨h,hL,hR⟩ => ⟨h,hL,hR.trans hv⟩)
          (fun ⟨h,hL,hR⟩ => ⟨h,hu.trans_lt hL,hR⟩)⟩
    have hd : Disjoint (beginSet X (Apricot.grid 0) (Apricot.grid n)) (beginSet X (Apricot.grid n) (Apricot.grid (n+1))) :=
      disjoint_left.mpr fun _ h₁ h₂ => not_lt_of_ge (in_primes.mp h₁).2.2 (in_primes.mp h₂).2.1
    rw [he,sum_union hd,ih,sum_range_succ]

def marked (A : Finset ℕ) (X : ℕ) := ∑ n ∈ A with big X n, mu n

lemma marked_bound (hj : j ≤ 124) (ht : 0 < log X) :
    marked (Sedge.pack j X) X ≤ ∑ p ∈ beginSet X (Apricot.grid 0) (Apricot.grid 428),
      bucket (Sedge.pack j X) p := by
  refine le_trans ?_ (bucket_union _)
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => mu_nonneg _
  intro n hn
  obtain ⟨hn,p,hp,hl⟩ := mem_filter.mp hn
  obtain ⟨ha,hd,h₀⟩ := Nat.mem_primeFactors.mp hp
  have he := lev_le_of_dvd ht ha.pos (Nat.pos_of_ne_zero h₀) hd
  have h₁ := he.trans (pack_extent hj ht ha hn hd).1
  have hu := (div_le_iff₀ ht).mp h₁
  refine mem_filter.mpr ⟨hn,p,in_primes.mpr ⟨ha,?_,?_⟩,hd⟩
  · simpa only [show Apricot.grid 0 = 0.286 by norm_num [Apricot.grid,point] ] using hl
  · exact hu.trans (mul_le_mul_of_nonneg_right (by norm_num [Apricot.grid,point]) ht.le)

theorem full_bound (hj : j ≤ 124) :
    ∀ᶠ X : ℕ in atTop, marked (Sedge.pack j X) X ≤ 0.0557 * log X := by
  filter_upwards [Willow.Mean.large,(eventually_all_finset (range 428)).mpr fun i _ =>
    allotment hj (grid_start i) (grid_incr (Nat.lt_succ_self i))] with X H hx
  have ht : 0 < log X := by linarith only [H.log]
  have he := marked_bound hj ht
  rw [sum_bands] at he
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_right sum_allot ht.le))
  rw [sum_mul]
  exact sum_le_sum hx

end
end Linnik2.Finch.Hazel

end

/- HazelProduct -/
section
namespace Linnik2.Skew.Band.Hazel
open Finset Real Filter Willow Willow.Mean Sedge
open scoped Topology BigOperators Classical SchwartzMap
open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
noncomputable section
variable {X j R S T B n : ℕ} {A : Finset ℕ} {u : ℝ → ℝ}
variable {F : ℤ → ℝ} {h : ℤ} {K : ℝ}

def series (u : ℝ → ℝ) (j X : ℕ) (A : Finset ℕ) :=
  tagged (pulse (block j (log X) A) (tag X)) u (Willow.smoothLength X)

lemma as_product (X j : ℕ) (v : ℝ) (A : Finset ℕ) :
    pulse (block j v A) (tag X) =
    pulse (first j v A) (tag X) * pulse (last j v A) (tag X) := by
  funext n
  simp only [pulse,block,Pi.mul_apply]
  rw [sum_image (pair_inj j v A),pairBlock,sum_product,sum_mul_sum]
  exact sum_congr rfl fun p hp => sum_congr rfl fun q hq => by
    obtain ⟨k,_,rfl⟩ := first_gives hp
    obtain ⟨l,_,rfl⟩ := last_gives hq
    rw [combine,wave_mul (pair_free hp hq),Pi.mul_apply,
      tag_mul X (left_pos ..) (right_pos ..) (pair_free hp hq)]
    ring

theorem test_product {Γ : (ℤ → ℝ) →ₗ[ℝ] ℂ} {Y : ℤ → ℝ}
    (H : High.Test X h B T u Γ K Y)
    (r : High.Offers X h B R S) (hR : 2 ≤ R) (hS : 2 ≤ S) (hB : 2 ≤ B)
    (hp : first j (log X) A ⊆ Ico 1 R) (hm : last j (log X) A ⊆ Ico 1 S)
    (hY : Represents X (R*S*B) Y) (ht : ∀ d ∈ Icc 1 X, d ∣ T) :
    ‖Γ (tagged (pulse (block j (log X) A) (tag X)) u B)‖ ≤ K := by
  have hT (d) (hd : d ∈ Icc 1 (R*S*B)) := ht d (Icc_subset_Icc le_rfl r.size hd)
  rw [as_product]
  rcases r with r|r
  · exact H.product r hR hS hB hp hm (fits_tag _ _) (fits_tag _ _)
      (fun _ a _ b _ _ => pair_free a b) hY hT
  rw [mul_comm (pulse _ _)]
  rw [mul_comm R S] at hY hT
  exact H.product r hS hR hB hm hp (fits_tag _ _) (fits_tag _ _)
    (fun _ b _ a _ _ => (pair_free a b).symm) hY hT

end
end Linnik2.Skew.Band.Hazel

end

/- HazelDispersion -/
section
namespace Linnik2.Skew.Band.Hazel
open Finset Real Filter Willow Willow.Mean Sedge
open scoped Topology BigOperators Classical SchwartzMap
open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
noncomputable section
variable {X j R S T B n : ℕ} {A : Finset ℕ} {u : ℝ → ℝ}
variable {F : ℤ → ℝ} {h : ℤ} {K : ℝ}

theorem disperses (hu : Shape u) (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {T j : ℕ} {A : Finset ℕ} {h : ℤ},
      j < 124 → h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      ‖gap w X T h (series u j X A) (series u j X A)‖ ≤ C * (X:ℝ)^(0.999999:ℝ) := by
  obtain ⟨C,hC,hc⟩ := High.open_gap u hu.smooth hu.compact hu.top hu.abs w hw
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,Willow.Mean.large] with X e H
  intro T j A h hj hh ha ht hm
  have hp := H.pos
  by_cases hz : zone j (position j A)
  · obtain ⟨R,S,r,hR,hS,hl,hr⟩ := offers hj H hh ha hz
    have hB := Willow.smooth_low H.log
    have test : High.Test X h (Willow.smoothLength X) T u (functional hw hp T h (series u j X A))
        (C*(X:ℝ)^(0.999998:ℝ)) (series u j X A) := by
      intro R S a b i h₁ h₂ ha hb hy ht'
      exact e i h₁ h₂ hB ha hb hy ht ht'
    have hy : Represents X (R*S*Willow.smoothLength X) (series u j X A) :=
      pulse_rep (rectangle_sub hl hr)
        (hR.trans (Nat.le_mul_of_pos_right _ (by omega))) hB r.size hu.top hu.abs (fits_tag _ _)
    exact (test_product test r hR hS hB hl hr hy hm).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hp : (1:ℝ) ≤ X) (by norm_num)) hC.le)
  have hb := block_empty hj (lt_of_lt_of_le (by norm_num) H.log) hz
  simp only [series,tagged,pulse,hb,sum_empty,zero_mul,gap,Complex.ofReal_zero,
    mul_zero,tsum_zero,sum_const_zero,zero_div,sub_zero,norm_zero]
  positivity

end
end Linnik2.Skew.Band.Hazel

end

/- HazelRaw -/
section
namespace Linnik2.Skew.High
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff
noncomputable section
-- Adapted from the asymmetric Selberg pair.
private theorem discount_powers {M D K X R : ℝ}
    (hm : 0 ≤ M) (hd : 1 ≤ D) (hk : 0 < K) (hx : 1 ≤ X) (hr : 0 ≤ R)
    (hr' : R ≤ X) :
    M * (D * R^(0.00000025:ℝ))^4 * (K * X^(0.999997:ℝ)) ≤
      ((M+1)*D^4*K)*X^(0.999998:ℝ) := by
  have hxp : 0 < X := by linarith
  have hp : R^(0.00000025:ℝ) ≤ X^(0.00000025:ℝ) :=
    Real.rpow_le_rpow hr hr' (by norm_num)
  have hpow : (X^(0.00000025:ℝ))^4 * X^(0.999997:ℝ) = X^(0.999998:ℝ) := by
    rw [← Real.rpow_mul_natCast hxp.le, ← Real.rpow_add hxp]
    norm_num
  calc
    _ ≤ (M+1) * (D * X^(0.00000025:ℝ))^4 * (K * X^(0.999997:ℝ)) := by
      gcongr
      linarith
    _ = ((M+1)*D^4*K)*((X^(0.00000025:ℝ))^4 * X^(0.999997:ℝ)) := by ring
    _ = _ := by rw [hpow]

/-- Asymmetric Selberg pair. Only the short second factor needs a smooth cutoff. -/
theorem raw_discount (v : ℝ → ℝ) (hs : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hv : ∀ x : ℝ, 1 ≤ x → v x = 0)
    (hv' : ∀ x : ℝ, |v x| ≤ 1)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ u : ℝ → ℝ, (∀ x : ℝ, 1 ≤ x → u x = 0) →
      (∀ x : ℝ, |u x| ≤ 1) → ∀ {h : ℤ} {R S T : ℕ},
      Range X h (R*S) R S → 2 ≤ S →
      1 ≤ T → (∀ d ∈ Icc 1 (R*S), d ∣ T) →
      ‖(∑' n : ℤ, w ((n:ℝ)/X) * (Linnik2.Skew.UnitHeight.mixed u v R S n.natAbs:ℂ) *
        (Linnik2.Skew.UnitHeight.mixed u v R S (n+h).natAbs:ℂ)) -
       (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T,
        Linnik2.Skew.UnitHeight.mixed u v R S j * Linnik2.Skew.UnitHeight.mixed u v R S ((j:ℤ)+h).natAbs:ℝ) / T : ℝ)‖ ≤
        C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨ψ,hψ,hp,hi⟩ := pieceC v hs hc
  have hint : Integrable ψ := (integrable_norm_iff hψ.aestronglyMeasurable).mp
    (by simpa using hp 0)
  obtain ⟨D,hD,hd⟩ := costs 0.00000025 (by norm_num)
  obtain ⟨K,hK,hk⟩ := uniform_masked w hw
  have hd' := zero_lt_one.trans_le hD
  have hm : 0 ≤ ∫ t, ‖ψ t‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨((∫ t, ‖ψ t‖)+1)*D^4*K,by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with X hb hX
  intro u hu hu' h R S T r hS hT hmul
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hR := hS.trans r.short
  obtain ⟨hα,hl,hr,hf⟩ := hd u v R S hR r.short hu' hv'
  rw [← Linnik2.Skew.UnitHeight.raw_identity u v hu hv w hw hX hR hS hT hmul]
  have hc' := transfer (coef u R) hS hv hint hi (by positivity) (by positivity)
    hα hl hr hf (hb r)
  exact hc'.trans (discount_powers hm hD hK hx (by positivity) (by exact_mod_cast r.right))

end
end Linnik2.Skew.High

end

/- HazelBegin -/
section
namespace Linnik2.Skew.Band.Hazel
open Finset Real Filter Willow Willow.Mean Sedge
open scoped Topology BigOperators Classical SchwartzMap
open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
noncomputable section
variable {X j R S T B n m p q : ℕ} {A : Finset ℕ} {u : ℝ → ℝ}
variable {F : ℤ → ℝ} {h : ℤ} {K : ℝ}

def beginAt (u : ℝ → ℝ) (X : ℕ) :=
  tagged (pulse (Icc 1 (Willow.firstLength X)) (tag X)) u (Willow.smoothLength X)

def cut (X : ℕ) := UnitHeight.pack (Willow.firstLength X+1) (Icc 1 (Willow.firstLength X)) (tag X)

theorem begin_eq (u : ℝ → ℝ) (hR : 2 ≤ Willow.firstLength X+1) :
    beginAt u X = fun n : ℤ =>
      UnitHeight.mixed (cut X) u (Willow.firstLength X+1) (Willow.smoothLength X) n.natAbs := by
  have hp : Icc 1 (Willow.firstLength X) ⊆ Ico 1 (Willow.firstLength X+1) := fun _ hi =>
    mem_Ico.mpr ⟨(mem_Icc.mp hi).1,Nat.lt_succ_of_le (mem_Icc.mp hi).2⟩
  funext n
  rw [beginAt,tagged,UnitHeight.mixed,cut,UnitHeight.pack_sum hR hp]

lemma cut_abs (X : ℕ) (t : ℝ) : |cut X t| ≤ 1 := by
  unfold cut UnitHeight.pack
  split
  · exact tag_abs ..
  norm_num

theorem begin_paired (hu : Shape u) (ht : 200000 ≤ log X) :
    Paired X (normalize X (beginAt u X)) := by
  have h : Willow.firstLength X ≤ Willow.upper 0 X :=
    Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (Willow.size_mono (by decide : 435870 ≤ Willow.b 0)) (log_natCast_nonneg _)))
  refine ⟨pulse (Icc 1 (Willow.firstLength X)) (tag X),_,
    ⟨_,_,?_,fun _ _ => tag_abs ..,rfl⟩,Willow.Mean.smooth_ok hu ht,rfl⟩
  intro d hd
  rw [mem_Icc] at hd
  exact mem_Ico.mpr ⟨hd.1,(hd.2.trans h).trans_lt (Willow.Mean.upper_lt (by decide : 0 < 124) ht)⟩

theorem begin_gap {u : ℝ → ℝ} (hu : Shape u)
    (W : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, W x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {T : ℕ} {h : ℤ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      ‖gap W X T h (beginAt u X) (beginAt u X)‖ ≤ C * (X:ℝ)^(0.999999:ℝ) := by
  obtain ⟨C,hC,hc⟩ := High.raw_discount u hu.smooth hu.compact
    hu.top hu.abs W hw
  refine ⟨C,hC,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hc,eventually_ge_atTop 1,hl.eventually_ge_atTop 200000] with X he hX ht
  change 200000 ≤ log X at ht
  intro T h hh ha hT hm
  have r := Willow.initial_range hX ht hh ha
  have hs := Willow.smooth_low ht
  have e := he (cut X) (pack_zero _ _ _) (cut_abs _) r hs hT (fun d hd => hm d (Icc_subset_Icc le_rfl r.left hd))
  rw [begin_eq u (hs.trans r.short)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX : (1:ℝ) ≤ X)
      (by norm_num : (0.999998:ℝ) ≤ 0.999999)) hC.le)
  simpa only [gap,Int.natAbs_natCast] using e

end
end Linnik2.Skew.Band.Hazel

end

/- HazelAdmit -/
section
namespace Linnik2.Skew.Band.Hazel
open Finset Real Filter Willow Willow.Mean Sedge
open scoped Topology BigOperators Classical SchwartzMap
open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
noncomputable section
variable {X j R S T B n : ℕ} {A : Finset ℕ} {u : ℝ → ℝ}
variable {F : ℤ → ℝ} {h : ℤ} {K : ℝ}

def IsRect (u : ℝ → ℝ) (X : ℕ) (F : ℤ → ℝ) :=
  F = normalize X (beginAt u X) ∨ ∃ j < 124, ∃ A, F = normalize X (series u j X A)

lemma IsRect.paired (h : IsRect u X F) (H : Large X) (hu : Shape u) : Paired X F := by
  rcases h with rfl|⟨i,hi,A,rfl⟩
  · exact begin_paired hu H.log
  refine ⟨pulse (block i (log X) A) (tag X),_,
    ⟨_,_,?_,fun _ _ => tag_abs ..,rfl⟩,smooth_ok hu H.log,rfl⟩
  intro q hq
  have ht := mem_Ioc.mp (Sedge.inside hi (lt_of_lt_of_le (by norm_num) H.log) hq)
  exact mem_Ico.mpr ⟨by omega,ht.2.trans_lt (upper_lt hi H.log)⟩

theorem shifted_rect (hu : Shape u) (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {T : ℕ} {h : ℤ} {F : ℤ → ℝ},
      IsRect u X F → h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      ‖gap w X T h F F‖ ≤ C * (X:ℝ)^(0.999999:ℝ) := by
  obtain ⟨C,hC,hc⟩ := begin_gap hu w hw
  obtain ⟨D,hD,hd⟩ := disperses hu w hw
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hc,hd,Willow.Mean.large] with X e₁ e₂ H
  have h1 : 1 ≤ log X := by linarith [H.log]
  rintro T h F (rfl|⟨i,hi,A,rfl⟩) hh ha ht hm
  · exact (gap_div_bound w X T h (beginAt u X) (beginAt u X) h1 h1).trans
      ((e₁ hh ha ht hm).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hD.le) (by positivity)))
  · exact (gap_div_bound w X T h (series u i X A) (series u i X A) h1 h1).trans
      ((e₂ (A:=A) hi hh ha ht hm).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC.le) (by positivity)))

end
end Linnik2.Skew.Band.Hazel

end

/- HazelWash -/
section
section
namespace Linnik2.Skew.Band.Willow.Mean.TagRect
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

theorem ready_rect (hu : Shape u) (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2)
    (hw' : ∀ x : ℝ, |(w x).re| ≤ 1) (R : ℕ) (D : ℝ) (hr : 2 ≤ R) (hd : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {T : ℕ} {F W : ℤ → ℝ},
      Hazel.IsRect u X F → ShortPoly R D W → 1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      Function.Periodic F (T:ℤ) ∧ Function.Periodic W (T:ℤ) ∧
      Ready w X T F W (C*(X:ℝ)^(0.999999:ℝ)) := by
  obtain ⟨B,hB,hb⟩ := two_polys R D (zero_le_one.trans hd)
  obtain ⟨C,hC,hc⟩ := term_cross w hw R D B hr hd hB
  obtain ⟨Y,hY,hy⟩ := Hazel.shifted_rect hu w hw
  let E := C + Y + (B^2+B^2)
  have hc' : C ≤ E := by unfold E; linarith [sq_nonneg B]
  have hy' : Y ≤ E := by unfold E; linarith [sq_nonneg B]
  have ht' : B^2+B^2 ≤ E := by unfold E; linarith
  have h1 : B^2 ≤ E := (le_add_of_nonneg_right (sq_nonneg B)).trans ht'
  refine ⟨E,hC.trans_le hc',?_⟩
  filter_upwards [hb,hc,hy,large] with X e k y H
  intro T F W hf hw₀ hT hm
  obtain ⟨a,b⟩ := e (hf.paired H hu) hw₀
  have he (d) (hd' : d ∈ Icc 1 (length X)) := hm d (Icc_subset_Icc le_rfl H.length_le hd')
  refine ⟨Short_period a he,Short_period b he,?_⟩
  rintro h ⟨hh,ha⟩
  obtain ⟨e₁,e₂⟩ := trim_large H.pos H.level hB a b hh ha hw'
  have mul {q : ℝ} (h : q ≤ E) := mul_le_mul_of_nonneg_right h
    (show 0 ≤ (X:ℝ)^(0.999999:ℝ) by positivity)
  exact ⟨(y hf hh ha hT hm).trans (mul hy'),(k a hw₀ hh ha hT hm).trans (mul hc'),
    (k b hw₀ hh ha hT hm).trans (mul hc'),e₁.trans (mul h1),e₂.trans (mul ht')⟩

end
end Linnik2.Skew.Band.Willow.Mean.TagRect
end
section
namespace Linnik2.Skew.Band.Willow.Mean.TagRect
open Linnik2.Skew.Band.Mean (Word march span span_grows span_size diffuse repeated)
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap BigOperators
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}
open GBLin.RowWeight
variable {C E L B A : ℝ} {W : ℤ → ℝ} {T Y : ℕ} {w : 𝓢(ℝ,ℂ)} {d : ℕ} {c : ℤ}

theorem wash_rect (hu : Shape u) (hd : 0 < d) (hc : c ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℕ, ∃ D : ℝ, 2 ≤ R ∧ 1 ≤ D ∧
      ∀ᶠ X : ℕ in atTop, ∀ {F : ℤ → ℝ}, Hazel.IsRect u X F →
        ∃ W : ℤ → ℝ, ShortPoly R D W ∧ ms X (wash (jump d c X) (trim F-W)) ≤ ε := by
  obtain ⟨w,L,hw⟩ := window_exists
  obtain ⟨C,hC,hc'⟩ := spectrum
  have hm := mass_nonneg hw
  let δ := (ε/3)/(RowWeight.mass w*C^2 + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,hY,hy⟩ := diffuse hd hc hδ
  let R := Y+1
  have hr : 2 ≤ R := Nat.succ_le_succ hY
  let D := projCost R C
  have hD : 1 ≤ D := cost_one (by omega) hC
  obtain ⟨B,hB,hb⟩ := diagonal R D
  obtain ⟨E,hE,h⟩ := ready_rect hu w hw.support (fun x => by rw [abs_of_nonneg (hw.nn _)]; exact hw.le _)
    R D hr hD
  have h₀ : 0 < ε/3 := by positivity
  refine ⟨R,D,hr,hD,?_⟩
  filter_upwards [large,hy,hb,h,span_size hd c 20,
    (span_grows hd).eventually_ge_atTop 1,repeated hd hc (show 0 < 2*B by positivity) h₀,
    (fades E L B).eventually_le_const h₀] with X H h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro F hf
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨T,ht,ht'⟩ := period_exists X
  have hp := hf.paired H hu
  obtain ⟨W,hw',hg⟩ := (hc' H hp).project hC (Nat.le_succ Y)
  refine ⟨W,hw',?_⟩
  obtain ⟨e,e',r⟩ := h₃ hf hw' ht ht'
  refine (mean_estimate H.pos ht ht' hw hE (jump d c X) h₄ e e' r (h₂ hp hw') hg).trans ?_
  have hl : leakage X Y (jump d c X) ≤ δ := h₁ X
  have ha : 2*B*log X^18 * atom (jump d c X) ≤ ε/3 := h₆
  have hh : RowWeight.mass w * (C^2 * leakage X Y (jump d c X)) ≤ ε/3 := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_
    unfold δ
    exact mul_div_cancel₀ _ (by positivity)
  linarith only [ha,hh,h₇]

end
end Linnik2.Skew.Band.Willow.Mean.TagRect
end
section
namespace Linnik2.Skew.Band.Willow.Mean.TagRect
open Linnik2.Skew.Band.Mean (span span_grows span_size)
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}
variable {d K : ℕ} {c : ℤ}

theorem rect_test (hu : Shape u) (hd : 0 < d)
    (hc : c ≠ 0) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ} {F : ℤ → ℝ}
      {g : ZMod X → ℝ} {R : ℝ}, Hazel.IsRect u X F → T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, F x.val * jumpMean (jump d c X) g x| ≤ ε*R := by
  have hh : 0 < ε/2 := by positivity
  obtain ⟨K,D,_,_,h⟩ := wash_rect hu hd hc (pow_pos hh 2)
  obtain ⟨C,hC,hc'⟩ := coefficients
  have hp := zero_lt_one.trans_le hC
  refine ⟨K,?_⟩
  filter_upwards [large,h,hc',rim_small hp hh,span_size hd c 20,
    (span_grows hd).eventually_ge_atTop 1] with X H ha h' he' hs hg
  intro _ T F g R hF ht hT h₁ hR h₂
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨W,hw,hw'⟩ := ha hF
  have hf : ∀ z, |F z| ≤ capX C X := (h' F (hF.paired H hu)).eval (by positivity)
  have hj (i : Walker d X) : (jump d c X i).natAbs ≤ radius X := Nat.le_floor (hs i)
  refine (control (capX_nonneg X hp.le) hf hj hw' hh.le h₁ ht (Short_period hw hT) hR h₂).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [he']) hR

end
end Linnik2.Skew.Band.Willow.Mean.TagRect
end

end

/- HazelBlend -/
section
namespace Linnik2.Skew.Band.Hazel
open Finset Real Filter Willow Willow.Mean Sedge
open scoped Topology BigOperators Classical SchwartzMap
open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
noncomputable section
variable {X j R S T B n : ℕ} {A : Finset ℕ} {u : ℝ → ℝ}
variable {F : ℤ → ℝ} {h : ℤ} {K : ℝ}
variable {g : ZMod X → ℝ} {d : ℕ} {c : ℤ} {C ε : ℝ}

def carrier (j X : ℕ) := pulse (Sedge.pack j X) (tag X)
def blend (j X : ℕ) (u : ℝ → ℝ) := normalize X (tagged (carrier j X) u (Willow.smoothLength X))
def terms := 1 + 124*(catalog.card:ℝ)

lemma blend_eq (H : Large X) (u : ℝ → ℝ) (m : ℤ) :
    blend 124 X u m = normalize X (beginAt u X) m +
      ∑ j ∈ range 124, ∑ A ∈ catalog, normalize X (series u j X A) m := by
  have hs := Sedge.pack_sum le_rfl H (fun q => tag X q * wave q m)
  have he : 0 < log X := by linarith [H.log]
  have ht := sum_congr (s₁:=range 124) rfl
    (fun j hj => reg_split (mem_range.mp hj) he (fun q => tag X q * wave q m))
  rw [ht] at hs
  simp only [blend,Willow.Mean.normalize,tagged,carrier,pulse,hs,beginAt,series]
  rw [add_mul,add_div]
  simp only [sum_mul,sum_div]

lemma triangle [NeZero X] (H : Large X)
    (h : ∀ F, IsRect u X F → |𝔼 x : ZMod X, F x.val * g x| ≤ C) :
    |𝔼 x : ZMod X, blend 124 X u x.val * g x| ≤ terms*C := by
  have h₀ := h _ (Or.inl rfl)
  have hs : |∑ j ∈ range 124, ∑ A ∈ catalog,
      𝔼 x : ZMod X, normalize X (series u j X A) x.val * g x|
      ≤ 124 * ((catalog.card:ℝ)*C) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range 124, ∑ _A ∈ catalog, C := sum_le_sum fun i hi =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A _ => h _ (Or.inr ⟨i,mem_range.mp hi,A,rfl⟩))
      _ = _ := by rw [sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul];push_cast;rfl
  have he (z : ZMod X) := blend_eq H u z.val
  simp only [he,add_mul,sum_mul,expect_add_distrib,expect_sum_comm]
  exact (abs_add_le _ _).trans ((add_le_add h₀ hs).trans_eq (by unfold terms;ring))

theorem blend_test (hu : Shape u) (hd : 0 < d) (hc : c ≠ 0) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ}
      {g : ZMod X → ℝ} {R : ℝ}, T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, blend 124 X u x.val * jumpMean (jump d c X) g x| ≤ ε*R := by
  have ht : 0 < terms := by unfold terms;positivity
  obtain ⟨K,h⟩ := TagRect.rect_test hu hd hc (div_pos he ht)
  refine ⟨K,?_⟩
  filter_upwards [h,Willow.Mean.large] with X hX H
  intro _ T g R h₀ hc h₁ hR h₂
  exact (triangle H (fun _ hf => hX hf h₀ hc h₁ hR h₂)).trans_eq
    (by rw [←mul_assoc,mul_div_cancel₀ _ ht.ne'])

end
end Linnik2.Skew.Band.Hazel

end

/- HazelCarrier -/
section
/- SiftCarrier -/
section
namespace Linnik2.Cubes.Full.Willow.Haz
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Willow.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Willow (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

def V (X : ℕ) (x : ZMod X) := Skew.Band.Hazel.carrier 124 X x.val
def capital (X : ℕ) := worth (Skew.Band.Sedge.pack 124 X) (Skew.Band.Hazel.tag X)
def price (X : ℕ) := gram (Skew.Band.Sedge.pack 124 X) (Skew.Band.Hazel.tag X)
lemma V_on_prime (H : Large X) (x : ZMod X) :
    V X x * P X x = capital X * P X x := by
  unfold V Skew.Band.Hazel.carrier capital
  exact P_apply x (Skew.Band.Sedge.pack_small H) (Skew.Band.Hazel.tag X)

lemma small_mask (H : Large X) : Skew.Band.Sedge.pack 124 X ⊆ Icc 1 X :=
  (Skew.Band.Sedge.pack_small H).trans (Icc_subset_Icc le_rfl (H.lengths.2.1.trans H.length_le))

lemma cap_help (X : ℕ) (A : Finset ℕ) (hh : (∑ q ∈ A, mu q) ≤ 2*log X) :
    |worth A (Skew.Band.Hazel.tag X)| ≤ 10*log X ∧ gram A (Skew.Band.Hazel.tag X) ≤ 50*log X := by
  have hp q := Skew.Band.Hazel.bounds X q
  have he : 0 ≤ worth A (Skew.Band.Hazel.tag X) := sum_nonneg fun q _ => mul_nonneg (mu_nonneg q) (hp q).1
  rw [abs_of_nonneg he]
  have ha : worth A (Skew.Band.Hazel.tag X) ≤ ∑ q ∈ A, mu q :=
    sum_le_sum fun q _ => mul_le_of_le_one_right (mu_nonneg q) (hp q).2
  have hb : gram A (Skew.Band.Hazel.tag X) ≤ ∑ q ∈ A, mu q :=
    sum_le_sum fun q _ => mul_le_of_le_one_right (mu_nonneg q)
      (pow_le_one₀ (hp q).1 (hp q).2)
  constructor <;> linarith only [ha,hb,hh,log_natCast_nonneg X]

lemma cap_bounds :
    ∀ᶠ X : ℕ in atTop, |capital X| ≤ 10*log X ∧ price X ≤ 50*log X := by
  filter_upwards [large,cheap] with X H h
  rw [Skew.Band.mass,Nat.floor_natCast] at h
  have hh := (sum_le_sum_of_subset_of_nonneg (f:=mu) (small_mask H)
    (fun q _ _ => mu_nonneg q)).trans h
  exact cap_help X (Skew.Band.Sedge.pack 124 X) hh

end
end Linnik2.Cubes.Full.Willow.Haz
end

/- SiftResidual -/
section
namespace Linnik2.Cubes.Full.Willow.Haz
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Willow.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Willow (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

def charge (B X : ℕ) (x : ZMod X) := L B X x * V X x / base B X

private lemma tiny_change {u v t : ℝ} (h : |u-v| ≤ 1) (hv : v ≤ 50*t) (ht : 200000 ≤ t) :
    u ≤ v+1 ∧ u ≤ 51*t := by
  constructor <;> linarith only [(abs_le.mp h).2,hv,ht]

lemma estimate_V :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    (𝔼 x : ZMod X, V X x^2) ≤ price X + 1 ∧ (𝔼 x : ZMod X, V X x^2) ≤ 51 * log X := by
  filter_upwards [large,cap_bounds,eval_pulse 5 (by norm_num) zero_lt_one] with X H h hu
  intro _
  apply tiny_change _ h.2 H.log
  unfold price V Skew.Band.Hazel.carrier
  exact hu (f:=Skew.Band.Hazel.tag X) (Skew.Band.Sedge.pack_small H) (fun _ _ => (Skew.Band.Hazel.tag_abs ..).trans (by norm_num))

end
end Linnik2.Cubes.Full.Willow.Haz
end

end
