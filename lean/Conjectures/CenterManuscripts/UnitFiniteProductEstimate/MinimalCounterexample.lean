import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LinearSchedules
import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LatticeReduction

-- FiveBox

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Five
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}

lemma weight (h : LocalForm (s := 3) v u t B p r) (hd : Module.finrank ℚ K = 1) (i : Fin 2) :
    let H := logHeight₁ (u i)
    let a := ⌈1000*H⌉₊
    0 < a ∧ 1000*H ≤ a ∧ (a:ℝ) ≤ 1036*H := by
  have hh := height_floor _ (h.nonzero i) (h.indep.not_root i)
  rw [hd,Nat.cast_one] at hh
  have hp : 0 < 1000 * logHeight₁ (u i) := by linarith
  exact ⟨Nat.ceil_pos.mpr hp,Nat.le_ceil _,by
    linarith [Nat.ceil_lt_add_one hp.le]⟩

lemma wide (h : LocalForm (s := 3) v u t B p r)
    (hd : Module.finrank ℚ K = 1) (hp : 0 < P)
    (hb : boxCost u L 0 ≤ 3*P)
    (hP : (P:ℝ) ≤ 1100000 * ∏ i, logHeight₁ (u i)) :
    ∃ i, L i < (t i).natAbs := by
  by_contra! hn
  have hu : logHeight₁ (∏ i, u i ^ t i) ≤ boxCost u L 0 := by
    refine (logHeight₁_prod_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
    simp only [logHeight₁_zpow,Pi.zero_apply,Nat.cast_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn i)) (zero_le_logHeight₁ _)
  have h1 := h.height
  rw [hd] at h1
  norm_num [scale,window,N,UnitFiniteProductEstimate.P] at h1
  have h2 : (1:ℝ) ≤ P := by exact_mod_cast hp
  linarith only [hP,h1,h2,hb,hu]

theorem local_lower (h : LocalForm (s := 3) v u t B p r)
    (hd : Module.finrank ℚ K = 1) (hq : normQ v = 5) :
    ∃ P : ℕ, 0 < P ∧ (P:ℝ) ≤ 1100000 * ∏ i, logHeight₁ (u i) ∧
    exp (-((1 + log (2*B*(1500*P)) / 115)*(1100000000*P))) ≤ ‖form v p r u t‖ := by
  let a := fun i ↦ ⌈1000 * logHeight₁ (u i)⌉₊
  let L : Fin 2 → ℕ := ![1500*a 1,1500*a 0]
  let P := a 0 * a 1
  have hW (i) : 0 < a i ∧ 1000 * logHeight₁ (u i) ≤ a i ∧
      (a i:ℝ) ≤ 1036 * logHeight₁ (u i) := weight h hd i
  have hp : 0 < P := Nat.mul_pos (hW _).1 (hW _).1
  have hP : (P:ℝ) ≤ 1100000 * ∏ i, logHeight₁ (u i) := by
    unfold P
    rw [Nat.cast_mul,Fin.prod_univ_two]
    have hx := mul_le_mul (hW 0).2.2 (hW 1).2.2 (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans (hW 0).2.2)
    linarith only [hx,mul_nonneg (zero_le_logHeight₁ (u 0)) (zero_le_logHeight₁ (u 1))]
  have hl (i) : 1 ≤ L i := by
    have h0 := (hW 0).1
    have h1 := (hW 1).1
    fin_cases i <;> simp [L] <;> omega
  have hf (i) : L i ≤ 1500*P := by
    fin_cases i
    · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (hW 0).1)
    · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (hW 1).1)
  have hv : ∏ i, L i = 2250000*P := by
    simp [Fin.prod_univ_two,L,P]
    ring
  have hb : boxCost u L 0 ≤ 3*P := by
    simp [boxCost,Fin.sum_univ_two,L,P]
    linarith only [mul_le_mul_of_nonneg_left (hW 0).2.1 (Nat.cast_nonneg (a 1) (α := ℝ)),
      mul_le_mul_of_nonneg_left (hW 1).2.1 (Nat.cast_nonneg (a 0) (α := ℝ))]
  exact ⟨P,hp,hP,lower h hd hq hp hl hf hv hb (wide h hd hp hb hP)⟩
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Five

-- FiveBudget

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Five
open Real
variable {B L V δ : ℝ} {R : ℕ}

lemma constant : 80000000000000 ≤ C 3 1 5 := by
  have he : (42:ℝ)^8 ≤ (16 * exp 1)^8 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
  have hs : 1.5 ≤ sqrt 3 := by
    rw [le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hl : 1 ≤ log 6 := by rw [le_log_iff_exp_le (by norm_num)];linarith [exp_one_lt_d9]
  have h2 : 0.69 ≤ log 2 := by linarith [log_two_gt_d9]
  have hh : (42:ℝ)^8 * 3 * 1.5 * 1 * 0.69 * 5 ≤
      (16 * exp 1)^8 * 3 * sqrt 3 * log 6 * log 2 * 5 := by
    gcongr
  norm_num [C,A]
  rw [le_div_iff₀ (by linarith [log5.1])]
  linarith only [hh,log5.2]

lemma main_log (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hr : 0 < R) (hv : (R:ℝ) ≤ 1100000 * V) :
    76 + log R ≤ log (M 3 1 5 * P 3 1 V / δ) := by
  have hr' : (0:ℝ) < R := by positivity
  have hV : 0 < V := by linarith
  have h1 : exp 92 * (R:ℝ) / 1100000 ≤ M 3 1 5 * P 3 1 V / δ := by
    rw [le_div_iff₀ hδ]
    norm_num [M,P]
    have he := exp_pos 92
    linarith only [mul_le_mul_of_nonneg_left hδ' (mul_pos he hr').le,
      mul_le_mul_of_nonneg_left hv he.le,mul_le_mul_of_nonneg_right half_log_two
        (mul_pos he hV).le,mul_pos he hV]
  refine le_trans ?_ (log_le_log (by positivity) h1)
  rw [log_div (by positivity) (by norm_num),log_mul (by positivity) hr'.ne',log_exp]
  have hh := log_num 1100000 16 (by norm_num) (by decide)
  push_cast at hh
  linarith only [hh]

lemma budget (hB : 1 ≤ B) (hL : 1 ≤ L) (hl : L ≤ B)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hr : 0 < R) (hv : (R:ℝ) ≤ 1100000 * V) :
    (1 + log (2*L*(1500*R)) / 115)*(1100000000*R) + log B ≤ U 3 1 5 V B δ := by
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hV : 0 < V := by linarith
  have hc : 70000000 * (R:ℝ) ≤ C 3 1 5 * P 3 1 V := by
    norm_num [P]
    linarith only [hv,mul_le_mul_of_nonneg_right constant hV.le,hV]
  have hp : 0 < P 3 1 V := by norm_num [P]; exact hV
  have hlog := logB_le (s := 3) (d := 1) (q := 5) (by decide) (by decide)
    (by decide) hB hδ hp
  have hm : C 3 1 5 * P 3 1 V * (76+log R) ≤ U 3 1 5 V B δ := by
    rw [U,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      ((main_log hδ hδ' hr hv).trans (le_max_right _ _)) hp.le).trans
      (le_max_left _ _)) (C_pos (by decide) (by decide) (by decide)).le
  have hx := log_nonneg hB
  have hy := log_nonneg hr'
  have hz : log (2*L*(1500*R)) ≤ 9 + log B + log R := by
    have hh := log_num 3000 9 (by norm_num) (by decide)
    push_cast at hh
    rw [show 2*L*(1500*R) = 3000*L*R by ring,log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity)]
    linarith [log_le_log (by positivity) hl]
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1 + log B),
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 76 + log R),
    mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg R (α := ℝ)),hr',hm,hlog,hx,
    mul_le_mul_of_nonneg_right hr' hx,mul_nonneg hy (Nat.cast_nonneg R (α := ℝ))]

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Five

-- Sharp

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real Height Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r s : ℕ}
    {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {B W : ℝ}
variable {b : Fin (s-1) → ℤ} {g : ℕ} {z : K} {δ L : ℝ}

/-- Retain both terms of U when passing from a counterexample to the
primitive power. This also allows the logarithm of a height in the slope estimate. -/
def remaining (s d q : ℕ) (V B δ : ℝ) := U s d q V B δ - d * log B

lemma LocalForm.sharp (h : LocalForm (s := s) v u t L p r)
    (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1)
    (hg : 0 < g) (hgB : (g:ℝ) ≤ B) (he : ∀ i, b i = t i * (g:ℤ)) (hL : L ≤ B)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hfail : U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ <
      -log (v (1-z*∏ i, u i ^ b i))) :
    ‖form v p r u t‖ < exp (-(remaining s (Module.finrank ℚ K) (normQ v)
      (∏ i, logHeight₁ (u i)) B δ)) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hs := h.size
  have h1 := (window_ge s hd).trans h.large.le
  have hw := (prod_control h.nonzero h.indep).1
  have hh := (normalize_cost (s := s) (by omega) hd (normQ_gt v) h1 hL hδ hδ' hw).2
  rw [prod_factor u he,zpow_natCast] at hfail
  have hnear : v (1-z*(∏ i, u i ^ t i)^g) < 1 := by
    by_contra! hbad
    exact hfail.not_ge ((neg_nonpos.mpr (log_nonneg hbad)).trans
      ((mul_nonneg (Nat.cast_nonneg _) (logQ_pos v).le).trans hh))
  have hh' := reduce_to_power v (monomial_not_root h.indep h.primitive.ne)
    hz hg hgB hnear h.prime h.prime_lt h.config.le h.depth
  have hle := hfail.trans_le (hh'.resolve_left (not_le.mpr (hh.trans_lt hfail)))
  rw [← log_lt_iff_lt_exp (norm_pos_iff.mpr h.form_ne),h.form_eq]
  unfold remaining
  linarith only [hle]

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Five

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real Height Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r s : ℕ}
    {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {B W : ℝ}
variable {b : Fin (s-1) → ℤ} {z : K} {δ L : ℝ}

theorem LocalForm.five (h : LocalForm (s := s) v u t L p r) (hs : s = 3)
    (hd : Module.finrank ℚ K = 1) (hq : normQ v = 5)
    (hL : L ≤ B) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    exp (-(remaining s (Module.finrank ℚ K) (normQ v)
      (∏ i, logHeight₁ (u i)) B δ)) ≤ ‖form v p r u t‖ := by
  subst s
  obtain ⟨R,hR,hV,he⟩ := Five.local_lower h hd hq
  have h1 := (window_ge 3 Module.finrank_pos).trans h.large.le
  have hh := Five.budget (h1.trans hL) h1 hL hδ hδ' hR hV
  refine le_trans ?_ he
  rw [exp_le_exp,neg_le_neg_iff,remaining,hd,hq,Nat.cast_one,one_mul]
  exact le_sub_iff_add_le.mpr hh

theorem estimate_pair_five (v : FinitePlace K) (hs : s = 3)
    (hd : Module.finrank ℚ K = 1) (hq : normQ v = 5)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u) (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1)
    (hB : 1 ≤ B) (hb : ∀ i, |(b i:ℝ)| ≤ B) (hy : 1-z*∏ i, u i ^ b i ≠ 0)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    -log (v (1-z*∏ i, u i ^ b i)) ≤
      U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ := by
  by_contra! hfail
  obtain ⟨_,t,L,p,r,g,hg,hgB,he,hL,h⟩ :=
    exceptional_of_failure (s := s) (u := u) (b := b) (z := z) v (by omega)
      hu hi hz hB hb hy hδ hδ' hfail
  exact (h.toLocalForm.sharp hz hg hgB he hL hδ hδ' hfail).not_ge
    (h.toLocalForm.five hs hd hq hL hδ hδ')
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Violation

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}

structure Violation (v : FinitePlace K) (s : ℕ) (u : Fin (s-1) → K) (b : Fin (s-1) → ℤ)
    (z : K) (B δ : ℝ) : Prop where
  size : 2 ≤ s
  nonzero : ∀ i, u i ≠ 0
  indep : Independent u
  root : ∃ k : ℕ, 0 < k ∧ z^k = 1
  large : 1 ≤ B
  bounded : ∀ i, |(b i:ℝ)| ≤ B
  nz : 1-z*∏ i, u i ^ b i ≠ 0
  pos : 0 < δ
  small : δ ≤ 1/2
  fail : U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ <
      -log (v (1-z*∏ i, u i ^ b i))

def Counter (v : FinitePlace K) (s : ℕ) : Prop :=
  ∃ u b z B δ, Violation v s u b z B δ

theorem Violation.data (h : Violation v s u b z B δ) :
    3 ≤ s ∧ b ≠ 0 ∧ v (∏ i, u i ^ b i) = 1 := by
  obtain ⟨_,t,L,p,r,g,hg,_,he,_,hh⟩ := exceptional_of_failure (s := s) (b := b) (z := z)
    v h.size h.nonzero h.indep h.root h.large h.bounded h.nz h.pos h.small h.fail
  refine ⟨hh.size,?_,?_⟩
  · intro hb
    apply hh.primitive.ne
    ext i
    have hi := he i
    rw [hb,Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_right (by positivity)
  · rw [prod_factor _ he,map_zpow₀,hh.unit,one_zpow]

theorem Violation.other (h : Violation v s u b z B δ) (hs : s = 3)
    (hd : Module.finrank ℚ K = 1) (hq : normQ v = 5) : False :=
  h.fail.not_ge (estimate_pair_five (s := s) (b := b) (z := z) v hs hd hq h.nonzero h.indep
    h.root h.large h.bounded h.nz h.pos h.small)

theorem Violation.transfer {ν : ℕ} {w : Fin ν → K} {c : Fin ν → ℤ} {Δ : ℤ}
    {V B' δ' : ℝ} (h : Violation v s u b z B δ)
    (hn : 1 ≤ ν) (hr : Reduced u b ν V B' w c Δ) (hB' : 1 ≤ B')
    (hd : 0 < δ') (hd' : δ' ≤ 1/2)
    (he : U (ν+1) (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (w i)) B' δ' ≤
      U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ) :
    Violation v (ν+1) w c (z^Δ) B' δ' := by
  obtain ⟨_,hb,hv⟩ := h.data
  obtain ⟨hz,hz',hle⟩ := hr.transfer v h.indep hb hv h.root
  exact ⟨by omega,hr.nonzero,hr.indep,hz,hB',hr.coeff,hz',hd,hd',he.trans_lt (h.fail.trans_le hle)⟩
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- NonunitDescent

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}

theorem Violation.nonunit {u : Fin s → K} {b : Fin s → ℤ}
    (h : Violation v (s+1) u b z B δ)
    (hp : permits s (Module.finrank ℚ K)) (hn : ¬ ∀ i, v (u i) = 1) :
    ∃ w c z' B' δ', Violation v s w c z' B' δ' ∧ ∀ i, v (w i) = 1 := by
  let d := Module.finrank ℚ K
  let V := ∏ i, logHeight₁ (u i)
  let R := N (s+1) d * P (s+1) d V
  let F := inflation s d V
  have hd : 0 < d := Module.finrank_pos
  have hV : 0 < V := prod_pos (fun i _ ↦ ht_pos h.nonzero h.indep i)
  obtain ⟨hs,_,hv⟩ := h.data
  have hs' : 2 ≤ s := by omega
  have : NeZero (s-1) := ⟨by omega⟩
  obtain ⟨hR,hR',_⟩ := prod_control (s := s+1) h.nonzero h.indep
  have hf : 1 ≤ F := inflation_ge _ hd hR
  have hf' : 0 < F := by linarith
  obtain ⟨w,c,Δ,hu,hr⟩ := Short.nonunit (ν := s-1) (R := R) v
    (by rw [Fintype.card_fin];omega) h.nonzero h.indep hv hn (zero_le_one.trans h.large) h.bounded hR'
  have he : (↑(s-1).factorial:ℝ) * (B*R) * (2*R) * (36*d) = F * B := by
    unfold F inflation R
    ring
  rw [he] at hr
  have hw : (∏ i, logHeight₁ (w i)) ≤ 256*(d:ℝ)^2*V := by
    have hh : ((s:ℝ)*((s-1:ℕ):ℝ))^(s-1) ≤ 128*(d:ℝ)^2 := by
      unfold permits at hp
      exact_mod_cast hp
    refine hr.height.trans ?_
    rw [Fintype.card_fin]
    change ((s:ℝ)*((s-1:ℕ):ℝ))^(s-1) * (2 * V) ≤ _
    linarith only [mul_le_mul_of_nonneg_right hh hV.le]
  refine ⟨w,c,z^Δ,F*B,δ/F,?_,hu⟩
  have he' := dimension_budget hs' hd (normQ_gt v) h.pos h.small hV
    (prod_pos (s := univ) (f := fun i ↦ logHeight₁ (w i))
      (fun i _ ↦ ht_pos hr.nonzero hr.indep i)) hw h.large hf
    (inflation_le hs' hd (normQ_gt v) hV hp)
  have hh := h.transfer (ν := s-1) (by omega) hr (one_le_mul_of_one_le_of_one_le hf h.large)
    (div_pos h.pos hf') ((div_le_self h.pos.le hf).trans h.small)
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ s)]; exact he')
  cases s with
  | zero => omega
  | succ s => exact hh

theorem estimate_triple_nonunit {u : Fin 3 → K} {b : Fin 3 → ℤ}
    (v : FinitePlace K) (hd : Module.finrank ℚ K = 1) (hq : normQ v = 5)
    (hn : ¬ ∀ i, v (u i) = 1)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u) (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1)
    (hB : 1 ≤ B) (hb : ∀ i, |(b i:ℝ)| ≤ B) (hy : 1-z*∏ i, u i ^ b i ≠ 0)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    -log (v (1-z*∏ i, u i ^ b i)) ≤
      U 4 (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ := by
  by_contra! he
  have h : Violation v 4 u b z B δ := ⟨by decide,hu,hi,hz,hB,hb,hy,hδ,hδ',he⟩
  obtain ⟨_,_,_,_,_,hh,_⟩ := h.nonunit (three_permits Module.finrank_pos) hn
  exact hh.other rfl hd hq
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- JumpConstants

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open Real
variable {s d q : ℕ} {V W B F δ : ℝ}
variable {m k : ℕ}
noncomputable section

def growth (s d : ℕ) (V : ℝ) := (128 * (d:ℝ)^2)^s * (N s d * P s d V)^2

lemma C_mono (hm : 2 ≤ m) (hd : 0 < d) (hq : 1 < q) (k : ℕ) :
    C m d q * (1024 * (d:ℝ)^3)^k ≤ C (m+k) d q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans (coeff_step (by omega) hd hq)

lemma J_mul (m d k : ℕ) : J (m+k) d = (4 * (d:ℝ)^2)^k * J m d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,J_step,ih,pow_succ]
    ring

lemma M_mono (hm : 2 ≤ m) (hd : 0 < d) (hq : 1 < q) (k : ℕ) :
    M m d q ≤ M (m+k) d q := by
  induction k with
  | zero => simp
  | succ k ih => exact ih.trans (M_step (by omega) hd hq)

lemma large_M (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q) :
    (16 * (d:ℝ))^s * N s d ≤ M s d q := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  refine le_trans ?_ (M_lower hs hd hq)
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hq')
  have h : 1 ≤ 64 * (d:ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd')
  unfold N
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (Nat.sub_le s 1)) (by positivity)) ?_
  rw [← mul_pow,show 16*(d:ℝ)*(64*d^2) = 1024*d^3 by ring,mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) (by positivity)

lemma growth_ge (s : ℕ) (hd : 0 < d) (h : 1 ≤ N s d * P s d V) : 1 ≤ growth s d V := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd'))) (one_le_pow₀ h)

lemma growth_bound (hs : 2 ≤ s) (hk : k ≤ s) (hd : 0 < d) (hq : 1 < q)
    (hV : 0 < V) (h : 1 ≤ N s d * P s d V) :
    (128 * (d:ℝ)^3)^k * growth s d V ≤ (M s d q * P s d V)^6 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 1 ≤ 128 * (d:ℝ)^3 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd')
  have hv : 0 < P s d V := by unfold P; positivity
  have hn := N_pos s hd
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (large_M hs hd hq) hv.le) 6)
  rw [growth,← mul_assoc _ (_^s),mul_assoc _ (N s d),mul_pow _ _ 6,← pow_mul (16*(d:ℝ)),mul_comm s 6,pow_mul]
  refine mul_le_mul ?_ (pow_le_pow_right₀ h (by decide : 2 ≤ 6)) (by positivity) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hk) (by positivity)) ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_pow]
  linarith only [pow_le_pow_right₀ hd' (by decide : 5 ≤ 6),show 0 ≤ (d:ℝ)^6 by positivity]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- JumpBudget

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open Real
variable {s d q : ℕ} {V W B F δ : ℝ}
variable {m k : ℕ}
noncomputable section
lemma log_jump (k : ℕ) (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hV : 0 < P (s+k) d V) (hW : 0 < P s d W)
    (hp : P s d W ≤ (128 * (d:ℝ)^3)^k * P (s+k) d V)
    (hF : 1 ≤ F) (hF' : (128 * (d:ℝ)^3)^k * F ≤ (M (s+k) d q * P (s+k) d V)^6) :
    max 1 (log (M s d q * P s d W / (δ/F))) ≤
      7 * max 1 (log (M (s+k) d q * P (s+k) d V / δ)) := by
  have hm := M_pos s hd hq
  have hm' := M_pos (s+k) hd hq
  have hf : 0 < F := by linarith
  have he : M s d q * P s d W / (δ/F) ≤ (M (s+k) d q * P (s+k) d V / δ)^7 := by
    rw [div_div_eq_mul_div,div_pow]
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · refine (mul_le_mul_of_nonneg_right (mul_le_mul (M_mono hs hd hq k) hp hW.le hm'.le) hf.le).trans ?_
      rw [pow_succ (M (s+k) d q * P (s+k) d V),mul_comm ((M (s+k) d q * P (s+k) d V)^6)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hF' (mul_pos hm' hV).le)
      exact le_of_eq (by ring)
    · exact pow_le_of_le_one hδ.le (by linarith) (by decide : (7:ℕ) ≠ 0)
  have hh := log_le_log (by positivity) he
  rw [log_pow,Nat.cast_ofNat] at hh
  exact max_le (by linarith [le_max_left 1 (log (M (s+k) d q * P (s+k) d V / δ))])
    (hh.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)))


theorem jump_budget (hm : 2 ≤ m) (hk : 1 ≤ k) (hs : m+k = s) (hd : 0 < d) (hq : 1 < q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hV : 0 < V) (hW : 0 < W)
    (hw : W ≤ (128 * (d:ℝ)^2)^k * V) (hB : 1 ≤ B) (h : 1 ≤ N s d * P s d V) :
    U m d q W (growth s d V*B) (δ/growth s d V) ≤ U s d q V B δ := by
  subst s
  let F := growth (m+k) d V
  have hF : 1 ≤ F := growth_ge _ hd h
  have hv : 0 < P (m+k) d V := by unfold P; positivity
  have hw' : 0 < P m d W := by unfold P; positivity
  have hp : P m d W ≤ (128 * (d:ℝ)^3)^k * P (m+k) d V := by
    rw [show (128 * (d:ℝ)^3) = (128*d^2)*d by ring,mul_pow]
    unfold P
    rw [show m+k-1 = m-1+k by omega,pow_add]
    field_simp
    exact hw
  have hmain : mainTerm m d q W (δ/F) ≤ (1024 * (d:ℝ)^3)^k * mainTerm (m+k) d q V δ := by
    have hlog := log_jump k hm hd hq hδ hδ' hv hw' hp hF
      (growth_bound (by omega) (by omega) hd hq hV h)
    refine (mul_le_mul hp hlog (by positivity) (by positivity)).trans ?_
    have ha : (128 * (d:ℝ)^3)^k * 7 ≤ (1024 * (d:ℝ)^3)^k := by
      rw [show 1024 * (d:ℝ)^3 = (128*d^3)*8 by ring,mul_pow (128*(d:ℝ)^3) 8]
      exact mul_le_mul_of_nonneg_left (le_trans (by norm_num : (7:ℝ) ≤ 8)
        (le_self_pow₀ (by norm_num) (by omega))) (by positivity)
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hj : δ/F*(F*B)/J m d ≤ (1024 * (d:ℝ)^3)^k * (δ*B/J (m+k) d) := by
    rw [J_mul,← mul_assoc,div_mul_cancel₀ _ (by linarith : F ≠ 0),
      div_mul_eq_div_div_swap,← mul_div_assoc, le_div_iff₀ (by positivity)]
    have ha : 0 ≤ δ*B / J m d := div_nonneg (by positivity) (J_pos _ hd).le
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    rw [mul_comm _ ((4 * (d:ℝ)^2)^k)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by nlinarith [pow_le_pow_right₀ hd' (by decide : 2 ≤ 3)]) _) ha
  have hmax := max_le_max hmain hj
  rw [← mul_max_of_nonneg _ _ (by positivity : 0 ≤ (1024 * (d:ℝ)^3)^k)] at hmax
  refine (mul_le_mul_of_nonneg_left hmax (C_pos hm hd hq).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (C_mono hm hd hq k)
    (le_trans (hv.le.trans (mainTerm_ge _ _ _ hV.le _)) (le_max_left ..))
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- JumpExponents

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open Real
variable {s d q : ℕ} {V W B F δ : ℝ}
variable {m k : ℕ}
noncomputable section

lemma V_le_scaled (hs : 2 ≤ s) (hd : 0 < d) (hV : 0 ≤ V) :
    V ≤ N s d * P s d V := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hb : (d:ℝ)^(s-1) ≤ N s d :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) _
  rw [P,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right hb hV

theorem jump_exponents {ν : ℕ} {μ H : ℝ} (hν : 1 ≤ ν) (hs : ν < s-1)
    (hd : 0 < d) (hV : 0 < V) (hB : 0 ≤ B)
    (hμ : 0 ≤ μ) (hH : 1 ≤ (36*(d:ℝ))^ν * H)
    (hw : (((s-1:ℕ):ℝ)*ν)^ν * (μ*H) ≤ (128*(d:ℝ)^2)^(s-1-ν) * V) :
    ν.factorial * (B * (N s d * P s d V)) * μ * (36*d) ≤ growth s d V * B := by
  let E := 128 * (d:ℝ)^2
  let R := N s d * P s d V
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hR : V ≤ R := V_le_scaled (by omega) hd hV.le
  have hE : 0 ≤ E := by unfold E; positivity
  have hR' := hV.trans_le hR
  have hf : (ν.factorial:ℝ) ≤ (((s-1:ℕ):ℝ)*ν)^ν := by
    exact_mod_cast (Nat.factorial_le_pow ν).trans (Nat.pow_le_pow_left
      (Nat.le_mul_of_pos_left _ (by omega : 0 < s-1)) _)
  have hh : ν.factorial * μ * (36*(d:ℝ)) ≤ E^s * R := by
    calc
      _ ≤ (((s-1:ℕ):ℝ)*ν)^ν * μ * (36*(d:ℝ)) * ((36*d)^ν * H) := by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hH)
        gcongr
      _ = (36*(d:ℝ))^(ν+1) * ((((s-1:ℕ):ℝ)*ν)^ν * (μ * H)) := by ring
      _ ≤ E^(ν+1) * (E^(s-1-ν)*V) := by
        refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (36*(d:ℝ))^(ν+1))).trans ?_
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (show 36 * (d:ℝ) ≤ E by unfold E; nlinarith) _) (by positivity)
      _ ≤ E^s * R := by
        rw [← mul_assoc,← pow_add,show ν+1+(s-1-ν) = s by omega]
        exact mul_le_mul_of_nonneg_left hR (by positivity)
  change ν.factorial * (B * R) * μ * (36*d) ≤ E^s * R^2 * B
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hB hR'.le)]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- RankDescent

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}

variable {ν : ℕ} {l : Fin ν → Fin (s-1) → ℤ}

def allowance (s d ν : ℕ) (V : ℝ) := (128*(d:ℝ)^2)^(s-1-ν) * V

def weight (u : Fin (s-1) → K) (f : Fin ν ↪ Fin (s-1)) :=
  (((s-1:ℕ):ℝ)*ν)^ν * ∏ i, ht u (f i)

theorem Violation.smaller (h : Violation v s u b z B δ)
    (hν : 1 ≤ ν) (hn : ν < s-1)
    (hl : LinearIndependent ℤ l) (hs : b ∈ Submodule.span ℤ (Set.range l))
    (hm : ∀ f : Fin ν ↪ Fin (s-1), weight (s := s) u f * minor l f ≤
      allowance s (Module.finrank ℚ K) ν (∏ i, logHeight₁ (u i))) : Counter v (ν+1) := by
  let d := Module.finrank ℚ K
  let V := ∏ i, logHeight₁ (u i)
  let R := N s d * P s d V
  let F := growth s d V
  have hd : 0 < d := Module.finrank_pos
  have hV : 0 < V := prod_pos (fun i _ ↦ ht_pos h.nonzero h.indep i)
  have : NeZero ν := ⟨by omega⟩
  obtain ⟨hR,hR',_⟩ := prod_control (s := s) h.nonzero h.indep
  have hF : 1 ≤ F := growth_ge _ hd hR
  have hF' : 0 < F := by linarith
  obtain ⟨f,a,c,Δ,_,hr⟩ := Short.reduce h.nonzero h.indep hl hs
    (X := B * R) (fun i ↦ mul_le_mul (h.bounded i) (hR' i) (ht_pos h.nonzero h.indep i).le
      (zero_le_one.trans h.large))
  have hlow : 1 ≤ (36*(d:ℝ))^ν * ∏ i, ht u (f i) := by
    have hh (i : Fin ν) : 1 ≤ 36*(d:ℝ) * ht u (f i) := by
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity)).mp
        (height_floor _ (h.nonzero (f i)) (h.indep.not_root _))
    simpa only [prod_mul_distrib,prod_const,mul_pow,card_univ,Fintype.card_fin] using
      one_le_prod₀ (s := univ) (fun i _ ↦ hh i)
  have hw : (((s-1:ℕ):ℝ)*ν)^ν * (minor l f * ∏ i, ht u (f i)) ≤ allowance s d ν V := by
    simpa only [weight,mul_comm,mul_left_comm,mul_assoc] using hm f
  rw [Fintype.card_fin] at hr
  have hr' := hr.mono hw (jump_exponents hν hn hd hV (zero_le_one.trans h.large)
    (abs_nonneg _) hlow hw)
  have hw' : 0 < ∏ i, logHeight₁ (powers u a i) := prod_pos
    (fun i _ ↦ ht_pos hr'.nonzero hr'.indep i)
  have he := jump_budget (m := ν+1) (k := s-1-ν) (by omega) (by omega) (by omega : ν+1+(s-1-ν) = s)
    hd (normQ_gt v) h.pos h.small hV hw' hr'.height h.large hR
  exact ⟨_,_,_,_,_,h.transfer hν hr' (one_le_mul_of_one_le_of_one_le hF h.large)
    (div_pos h.pos hF') ((div_le_self h.pos.le hF).trans h.small) he⟩
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- MixedDescent

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}

variable {t : Fin (s-1) → ℤ} {L : Fin (s-1) → ℕ} {X Y : ℕ → ℕ} {D : ℕ}

def Covers (s : ℕ) (u : Fin (s-1) → K) (L : Fin (s-1) → ℕ)
    (D : ℕ) (X Y : ℕ → ℕ) : Prop :=
  ∀ ν, 2 ≤ ν → ν < s-1 → ∀ f : Fin ν ↪ Fin (s-1),
    let A := allowance s (Module.finrank ℚ K) ν (∏ i, logHeight₁ (u i))
    let H := weight (s := s) u f
    H * (ν.factorial * ∏ k, L (f k) : ℕ) ≤ A * (fullCost ν X Y : ℝ) ∧
    H * ((ν+1).factorial * (D * ∏ k, L (f k)) : ℕ) ≤ A * (fullCost (ν+1) X Y : ℝ)

lemma apply_minor {ν : ℕ} {l : Fin ν → Fin (s-1) → ℤ} {f : Fin ν ↪ Fin (s-1)}
    {A : ℝ} {j T : ℕ} (hj : 1 ≤ j)
    (h : fullCost j X Y * (Matrix.of fun i k ↦ l i (f k)).det.natAbs ≤ T)
    (hw : weight (s := s) u f * T ≤ A * (fullCost j X Y : ℝ)) :
    weight (s := s) u f * minor l f ≤ A := by
  have hp : 0 < fullCost j X Y := Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  have hh : 0 ≤ weight (s := s) u f :=
    mul_nonneg (by positivity) (prod_nonneg fun _ _ ↦ zero_le_logHeight₁ _)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr hp)
  rw [minor_eq,mul_assoc,mul_comm _ (fullCost j X Y : ℝ),← Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hh).trans hw

theorem Violation.mixed_descent (h : Violation v s u b z B δ)
    {g : ℕ} (hb : ∀ i, b i = t i * (g:ℤ))
    (hm : MixedInterior t L D X Y) (hc : Covers s u L D X Y) :
    ∃ n, n < s ∧ Counter v n := by
  have he : b = (g:ℤ) • t := funext fun i ↦ (hb i).trans (mul_comm _ _)
  rcases hm with ⟨ν,l,hν,hn,hl,hs,hm⟩ | ⟨ν,l,hν,hn,hl,hs,hm⟩
  · rw [Fintype.card_fin] at hn
    refine ⟨ν+1,by omega,h.smaller (by omega) hn hl (he ▸ ?_) ?_⟩
    · exact Submodule.smul_mem _ _ hs
    · exact fun f ↦ apply_minor (j := ν) (by omega) (hm f) (hc ν hν hn f).1
  · rw [Fintype.card_fin] at hn
    refine ⟨ν+1,by omega,h.smaller (by omega) hn hl (he ▸ ?_) ?_⟩
    · exact Submodule.smul_mem _ _ hs
    · exact fun f ↦ apply_minor (j := ν+1) (by omega) (hm f) (hc ν hν hn f).2
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- FixedCover

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}

variable {L : Fin (s-1) → ℕ} {X Y : ℕ → ℕ} {D : ℕ}

def FixedCover (s : ℕ) (u : Fin (s-1) → K) (L : Fin (s-1) → ℕ)
    (D : ℕ) (X Y : ℕ → ℕ) : Prop :=
  ∀ ν, 2 ≤ ν → ν < s-1 → ∀ f : Fin ν ↪ Fin (s-1),
    let A := allowance s (Module.finrank ℚ K) ν (∏ i, logHeight₁ (u i))
    let H := weight (s := s) u f
    H * (ν.factorial * ∏ k, L (f k) : ℕ) ≤ A * (fullCost ν X Y : ℝ) ∧
    H * ((ν+1).factorial * (D * ∏ k, L (f k)) : ℕ) ≤ A * (X ν * (Y ν+ν).choose ν : ℕ)

lemma FixedCover.pair (hs : s = 3) : FixedCover s u L D X Y := by
  intro ν hν hn
  omega

lemma FixedCover.scale (hc : FixedCover s u L D X Y) {a : ℕ} (ha : 0 < a) :
    Covers s u L (D*a) (fun j ↦ X j*a) Y := by
  intro ν hν hn f
  obtain ⟨hl,hr⟩ := hc ν hν hn f
  let A := allowance s (Module.finrank ℚ K) ν (∏ i, logHeight₁ (u i))
  have hp : 0 ≤ A := mul_nonneg (by positivity) (prod_nonneg fun i _ ↦ zero_le_logHeight₁ _)
  refine ⟨hl.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hp),?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.le_mul_of_pos_right _ ha))
  have ht := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) a)
  rw [mul_assoc,mul_assoc A,← Nat.cast_mul,← Nat.cast_mul, mul_assoc (ν+1).factorial,
    mul_right_comm D,mul_right_comm (X ν)] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Nat.mul_le_mul_right _ (Nat.le_succ _))) hp)
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- MinimalFailure

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}

structure MinimalFailure (v : FinitePlace K) (s : ℕ) (u : Fin (s-1) → K) (b : Fin (s-1) → ℤ)
    (z : K) (B δ : ℝ) : Prop extends Violation v s u b z B δ where
  minimal : ∀ n, n < s → ¬Counter v n

theorem least_failure (h : Counter v s) :
    ∃ n ≤ s, ∃ u b z B δ, MinimalFailure v n u b z B δ := by
  classical
  have he : ∃ n, Counter v n := ⟨s,h⟩
  obtain ⟨u,b,z,B,δ,hh⟩ := Nat.find_spec he
  exact ⟨Nat.find he,Nat.find_min' he h,u,b,z,B,δ,hh,fun _ hn ↦ Nat.find_min he hn⟩

variable (h : MinimalFailure v s u b z B δ)
include h

lemma MinimalFailure.units (hp : permits (s-1) (Module.finrank ℚ K)) : ∀ i, v (u i) = 1 := by
  by_contra hn
  cases s with
  | zero => have := h.size; omega
  | succ s =>
    obtain ⟨w,c,z',B',δ',hh,_⟩ := h.toViolation.nonunit hp hn
    exact h.minimal s (by omega) ⟨w,c,z',B',δ',hh⟩

lemma MinimalFailure.flat (hs : s ≤ 4) : ∀ i, v (u i) = 1 := by
  have h3 := h.toViolation.data.1
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  apply h.units
  rcases show s = 3 ∨ s = 4 by omega with rfl|rfl
  · unfold permits
    norm_num
    have := Nat.one_le_pow 2 (Module.finrank ℚ K) hd
    omega
  · exact three_permits hd

lemma MinimalFailure.no_mixed {t : Fin (s-1) → ℤ} {g : ℕ} (hb : ∀ i, b i = t i * (g:ℤ))
    {L : Fin (s-1) → ℕ} {X Y : ℕ → ℕ} {D : ℕ} (hc : Covers s u L D X Y) :
    ¬ MixedInterior t L D X Y := by
  intro hm
  obtain ⟨n,hn,h'⟩ := h.toViolation.mixed_descent hb hm hc
  exact h.minimal n hn h'
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RoundTwo

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}

variable {t : Fin (s-1) → ℤ} {L : ℝ} {p r g : ℕ}

/-- A numerical plan with a coefficient large enough to exclude the two
rank-one cases and growth bounds for all intermediate ranks. -/
def Feasible (v : FinitePlace K) (s : ℕ) (u : Fin (s-1) → K) (t : Fin (s-1) → ℤ)
    (L B δ : ℝ) (p r : ℕ) : Prop :=
  ∃ (W : ℝ) (Q : LinearPlan (s := s) v u W p r), 0 ≤ W ∧
    (∃ i, Q.L i < Q.X 0 * (t i).natAbs ∧
      2 * (Q.D * Q.L i) < Q.X 1 * (Q.Y 1 + 1) * (t i).natAbs) ∧
    FixedCover s u Q.L Q.D Q.X Q.Y ∧
    (1 + log (2*L*Q.F)/Q.stride)*W ≤
      remaining s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ

structure Critical (v : FinitePlace K) (s : ℕ) (u : Fin (s-1) → K)
    (b t : Fin (s-1) → ℤ) (z : K) (L B δ : ℝ) (p r g : ℕ) : Prop
    extends MinimalFailure v s u b z B δ where
  exceptional : Exceptional (s := s) v u t L p r
  positive : 0 < g
  factor : ∀ i, b i = t i * (g:ℤ)
  bound : L ≤ B
  sharp : ‖form v p r u t‖ < exp (-(remaining s (Module.finrank ℚ K) (normQ v)
    (∏ i, logHeight₁ (u i)) B δ))
  other : s = 3 → Module.finrank ℚ K = 1 → normQ v ≠ 5

theorem Critical.no_plan (h : Critical v s u b t z L B δ p r g) :
    ¬ Feasible v s u t L B δ p r := by
  rintro ⟨W,Q,hW,hw,hc,hb⟩
  have hh := h.exceptional.toLocalForm
  have hm := hh.linear_interior Q hW hw (h.sharp.trans_le (exp_le_exp.mpr (neg_le_neg hb)))
  have hL := (window_ge s (show 0 < Module.finrank ℚ K from Module.finrank_pos)).trans_lt hh.large
  have hp := div_pos (log_pos (show 1 < 2*L*Q.F from
    lt_of_lt_of_le (by linarith) (le_mul_of_one_le_right (by linarith) Q.degree_one))) Q.stride_pos
  exact h.no_mixed h.factor (hc.scale (Nat.ceil_pos.mpr hp)) hm

theorem Counter.critical (h : Counter v s) :
    ∃ n ≤ s, ∃ u b t z L B δ p r g, Critical v n u b t z L B δ p r g := by
  obtain ⟨n,hn,u,b,z,B,δ,h⟩ := least_failure h
  obtain ⟨_,t,L,p,r,g,hg,hgB,he,hL,hh⟩ :=
    exceptional_of_failure (s := n) (b := b) (z := z) v h.size h.nonzero h.indep h.root
      h.large h.bounded h.nz h.pos h.small h.fail
  exact ⟨n,hn,u,b,t,z,L,B,δ,p,r,g,h,hh,hg,he,hL,
    hh.toLocalForm.sharp h.root hg hgB he hL h.pos h.small h.fail,h.toViolation.other⟩

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
