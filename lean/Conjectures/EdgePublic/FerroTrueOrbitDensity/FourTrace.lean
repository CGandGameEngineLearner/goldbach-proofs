import Conjectures.EdgePublic.FerroTrueOrbitDensity.LeeSample
import Conjectures.EdgePublic.FerroTrueOrbitDensity.EvenThermal

noncomputable section
namespace FTOD.Axis
open NormedSpace Matrix Finset
open scoped Matrix.Norms.L2Operator

section Jensen
variable {n : Type} [Fintype n] [DecidableEq n]
variable {P A : FSM.Mat n}

lemma half_exp (A : FSM.Mat n) (t : ℝ) :
    exp ((t/2) • A) * exp ((t/2) • A) = exp (t • A) := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul,
    show t/2 + t/2 = t by ring]

lemma symmetric_exp (ha : A.transpose = A) (t : ℝ) :
    (exp (t • A)).PosSemidef := by
  have hh := FSM.psd_tm (exp ((t/2) • A))
  rw [← Matrix.exp_transpose,transpose_smul,ha,half_exp] at hh
  exact hh

lemma commuting_exp (A : FSM.Mat n) (t : ℝ) : Commute A (exp (t • A)) :=
  ((Commute.refl A).smul_right t).exp_right

lemma scalar_exp (r : ℝ) :
    exp (r • (1 : FSM.Mat n)) = Real.exp r • (1 : FSM.Mat n) := by
  rw [← diagonal_one,← diagonal_smul,Matrix.exp_diagonal,← diagonal_smul]
  congr 1
  funext i
  simp [Pi.coe_exp,Real.exp_eq_exp_ℝ]

lemma shifted_exp (A : FSM.Mat n) (r : ℝ) :
    exp (A + r • (1 : FSM.Mat n)) = Real.exp r • exp A := by
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    scalar_exp,Matrix.mul_smul,mul_one]

private lemma trace_deriv (A P : FSM.Mat n) (t : ℝ) :
    HasDerivAt (fun x : ℝ => trace (exp (x • A) * P))
      (trace ((exp (t • A) * A) * P)) t := by
  let L := (Matrix.traceLinearMap n ℝ ℝ).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_exp_smul_const A t).mul_const P)

lemma trace_tangent (hp : P.PosSemidef) (ha : A.transpose = A) :
    trace P + trace (A * P) ≤ trace (exp A * P) := by
  let f := fun t : ℝ => trace (exp (t • A) * P)
  let d := fun t : ℝ => trace ((exp (t • A) * A) * P)
  have hd (t : ℝ) : HasDerivAt f (d t) t := trace_deriv A P t
  have hm : Monotone d := by
    have he (t : ℝ) : HasDerivAt d (trace ((exp (t • A) * A) * (A * P))) t := by
      simpa only [d,mul_assoc] using trace_deriv A (A*P) t
    refine monotone_of_hasDerivAt_nonneg he fun t => ?_
    have hq := (symmetric_exp ha t).conjTranspose_mul_mul_same A
    rw [conjTranspose_eq_transpose_of_trivial, ha, (commuting_exp A t).eq] at hq
    rw [← mul_assoc]
    exact FSM.trace_psd_mul hq hp
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f d zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hh := (hm hx.1.le).trans_eq he
  simp only [d, f, zero_smul, exp_zero, one_mul, one_smul, sub_zero, div_one] at hh
  linarith

/-- Jensen in a positive trace functional. No commutation of the weight
and observable is required. -/
theorem trace_jensen (hp : P.PosSemidef) (hp' : 0 < trace P) (ha : A.transpose = A) :
    Real.exp (trace (A * P) / trace P) * trace P ≤ trace (exp A * P) := by
  let c := trace (A*P) / trace P
  have hs : (A + (-c) • (1 : FSM.Mat n)).transpose = A + (-c) • (1 : FSM.Mat n) := by
    rw [transpose_add, transpose_smul, transpose_one, ha]
  have he := trace_tangent hp hs
  rw [add_mul,Matrix.smul_mul,one_mul,trace_add,trace_smul,smul_eq_mul,
    shifted_exp,Matrix.smul_mul,trace_smul,smul_eq_mul,Real.exp_neg,neg_mul,
    show c * trace P = trace (A * P) from div_mul_cancel₀ _ hp'.ne', add_neg_cancel,add_zero] at he
  exact (le_inv_mul_iff₀ (Real.exp_pos c)).mp he

theorem trace_penalty (hp : P.PosSemidef) (ha : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    trace (exp ((-t) • A) * P) ≤ trace P := by
  have hs : A.transpose = A := (conjTranspose_eq_transpose_of_trivial _).symm.trans
    ha.isHermitian
  have hm : Monotone (fun x : ℝ => trace (exp (x • A) * P)) := by
    refine monotone_of_hasDerivAt_nonneg (trace_deriv A P) fun x => ?_
    have hu := ha.mul_mul_conjTranspose_same (exp ((x/2) • A))
    rw [conjTranspose_eq_transpose_of_trivial,← Matrix.exp_transpose,transpose_smul,hs,
      mul_assoc, (commuting_exp A (x/2)).eq,← mul_assoc,half_exp] at hu
    exact FSM.trace_psd_mul hu hp
  simpa only [zero_smul,exp_zero,one_mul] using hm (neg_nonpos.mpr ht)

end Jensen

variable {l : ℕ} {β : ℝ}

def tilted (l : ℕ) (β h : ℝ) :=
  exp (spinH l β + h • spinM (X l))

lemma tilted_trace (l : ℕ) (β h : ℝ) : trace (tilted l β h) = part l β h :=
  (part_trace_exp l β h).symm

lemma tilted_pos (l : ℕ) (β h : ℝ) : (tilted l β h).PosSemidef := by
  have hs : (spinH l β + h • spinM (X l)).transpose = spinH l β + h • spinM (X l) := by
    rw [transpose_add,transpose_smul,heat_symmetric,Lee.spinM_symm]
  simpa only [one_smul,tilted] using symmetric_exp hs 1

lemma tilted_zero (l : ℕ) (β : ℝ) : tilted l β 0 = exp (spinH l β) := by
  rw [tilted,zero_smul,add_zero]

lemma tilted_factor (l : ℕ) (β h : ℝ) :
    tilted l β h = exp (h • spinM (X l)) * exp (spinH l β) := by
  rw [tilted,add_comm (spinH l β),Matrix.exp_add_of_commute _ _
    ((spinH_commute l β).smul_right h).symm]

/-- The order of the factors is fixed. The quadratic observable is not
assumed to commute with the exchange Hamiltonian. -/
def raw (l : ℕ) (β t : ℝ) (D : SpinOp (X l)) (x : ℝ) :=
  trace (exp ((-t) • D) * tilted l β (t*x))

def mean (l : ℕ) (β h : ℝ) (D : SpinOp (X l)) :=
  trace (D * tilted l β h) / part l β h

lemma raw_lower (hb : 0 < β) {D : SpinOp (X l)} (hd : D.transpose = D) (t x : ℝ) :
    Real.exp (-t * mean l β (t*x) D) * part l β (t*x) ≤ raw l β t D x := by
  have hp : 0 < trace (tilted l β (t*x)) := by rw [tilted_trace]; exact part_pos l hb _
  have hj := trace_jensen (tilted_pos l β (t*x)) hp
    (show ((-t) • D).transpose = (-t) • D by rw [transpose_smul,hd])
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,tilted_trace,mul_div_assoc] at hj
  exact hj

lemma raw_pos (hb : 0 < β) {D : SpinOp (X l)} (hd : D.transpose = D) (t x : ℝ) :
    0 < raw l β t D x :=
  lt_of_lt_of_le (mul_pos (Real.exp_pos _) (part_pos _ hb _)) (raw_lower hb hd t x)

def completed (l : ℕ) (m : ℝ) (D : SpinOp (X l)) :=
  D - (2*m) • spinM (X l) + (m^2 * (V l:ℝ)) • (1 : SpinOp (X l))

lemma complete_trace {D : SpinOp (X l)} (hd : Commute D (spinM (X l)))
    (β m t x : ℝ) :
    trace (exp ((-t) • completed l m D) * tilted l β (t*(x-2*m))) =
      Real.exp ((-t)*(m^2 * (V l:ℝ))) * raw l β t D x := by
  let H := spinM (X l)
  let Y := (-t) • D
  have hw : Commute Y H := hd.smul_left _
  have he : (-t) • completed l m D =
      (Y + (t*(2*m)) • H) + ((-t)*(m^2 * (V l:ℝ))) • (1 : SpinOp (X l)) := by
    unfold completed Y H
    rw [smul_add, smul_sub,smul_smul,smul_smul,neg_mul t (2*m),neg_smul (t*(2*m)),sub_neg_eq_add]
  rw [he, shifted_exp,Matrix.smul_mul,trace_smul,smul_eq_mul,
    Matrix.exp_add_of_commute _ _ (hw.smul_right _),tilted_factor,raw,tilted_factor]
  rw [mul_assoc (exp Y),← mul_assoc (exp ((t*(2*m)) • H)),
    ← Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left _).smul_right _),
    ← add_smul, show t*(2*m)+t*(x-2*m)=t*x by ring]

lemma raw_upper {D : SpinOp (X l)} {m t : ℝ} (hd : Commute D (spinM (X l)))
    (hq : (completed l m D).PosSemidef) (ht : 0 ≤ t) (β x : ℝ) :
    raw l β t D x ≤ Real.exp (t*(m^2 * (V l:ℝ))) * part l β (t*(x-2*m)) := by
  have he := trace_penalty (tilted_pos l β (t*(x-2*m))) hq ht
  rw [complete_trace hd,tilted_trace,neg_mul,Real.exp_neg] at he
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp he


/-- Translates indexed by a single tiling, not by every vertex. -/
def slide (B : Finset (X l)) (x : X l) :=
  B.map (Equiv.addRight x).toEmbedding

structure Tiling (B G : Finset (X l)) : Prop where
  cover : G.biUnion (slide B) = univ
  separate : (G : Set (X l)).PairwiseDisjoint (slide B)

lemma spin_shift (β : ℝ) (x : X l) :
    Commute (FSM.T (Equiv.addRight x)) (spinH l β) := by
  let ρ : Equiv.Perm (X l) := Equiv.addRight x
  let e := ρ.prodCongr (Equiv.refl (Fin 3))
  have he (i : X l × Fin 3) : tau l (e i) = ρ * tau l i * ρ⁻¹ := by
    have ht : FSM.tip (e i) = ρ (FSM.tip i) := by
      funext j
      simp only [FSM.tip, e, ρ, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight,
        Equiv.refl_apply, Pi.add_apply]
      ring
    unfold tau FSM.tau
    rw [ht, show (e i).1 = ρ i.1 from rfl, Equiv.swap_apply_apply]
  unfold Commute SemiconjBy spinH
  rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  refine congrArg ((β/2) • ·) (Fintype.sum_equiv e _ _ fun i => ?_)
  change FSM.T ρ * FSM.T (tau l i) = FSM.T (tau l (e i)) * FSM.T ρ
  rw [FSM.T_mul,FSM.T_mul,he,inv_mul_cancel_right]

lemma mean_conj (β h : ℝ) (x : X l) {D E : SpinOp (X l)}
    (he : SemiconjBy (FSM.T (Equiv.addRight x)) D E) :
    mean l β h E = mean l β h D := by
  let ρ := Equiv.addRight x
  let R := FSM.T ρ
  let S := FSM.T ρ.symm
  let P := tilted l β h
  have hone : FSM.T (1 : Equiv.Perm (X l)) = 1 := by
    ext u v
    simp only [FSM.T, Matrix.one_apply,show u ∘ ⇑(1 : Equiv.Perm (X l)) = u from rfl,
      eq_comm (a:=v)]
  have h₁ : R * S = 1 := by
    change FSM.T ρ * FSM.T ρ⁻¹ = 1
    rw [FSM.T_mul,mul_inv_cancel,hone]
  have h₂ : S * R = 1 := by
    change FSM.T ρ⁻¹ * FSM.T ρ = 1
    rw [FSM.T_mul,inv_mul_cancel,hone]
  have hc : Commute R P := ((spin_shift β x).add_right
    ((spin_commute ρ).smul_right h)).exp_right
  have hu : E * P = R * (D * P) * S := by
    rw [← mul_assoc R D, show R * D = E * R from he, mul_assoc E R,
      hc.eq, ← mul_assoc E P, mul_assoc (E*P),h₁,mul_one]
  unfold mean
  change trace (E*P) / _ = trace (D*P) / _
  rw [hu,trace_mul_cycle,h₂,one_mul]

lemma mean_slide (β h : ℝ) (B : Finset (X l)) (x : X l) :
    mean l β h (spinK (slide B x)) = mean l β h (spinK B) :=
  mean_conj β h x (spinK_covariant _ _)

def quad (B G : Finset (X l)) :=
  ∑ x ∈ G, (B.card:ℝ)⁻¹ • spinK (slide B x)

lemma quad_transpose (B G : Finset (X l)) : (quad B G).transpose = quad B G := by
  simp only [quad, transpose_sum, transpose_smul, spinK_transpose]

lemma quad_commute (B G : Finset (X l)) : Commute (quad B G) (spinM (X l)) :=
  Commute.sum_left G _ _ (fun _ _ => (spinK_commute _).smul_left _)

namespace Tiling
variable {B G : Finset (X l)} (h : Tiling B G)
include h

lemma size : (G.card:ℝ) * (B.card:ℝ) = (V l:ℝ) := by
  have hh := card_biUnion h.separate
  simp only [h.cover,card_univ,volume_card,slide,card_map,sum_const,smul_eq_mul] at hh
  exact_mod_cast hh.symm

lemma block_pos : 0 < (B.card:ℝ) := by
  have he := volume_pos l
  rw [← h.size] at he
  exact pos_of_mul_pos_right he (by positivity)

lemma sumZ : ∑ x ∈ G, blockZ (slide B x) = spinM (X l) := by
  unfold blockZ
  rw [← sum_biUnion h.separate,h.cover]
  exact blockZ_univ

lemma sumX : ∑ x ∈ G, blockX (slide B x) = blockX univ := by
  unfold blockX
  rw [← sum_biUnion h.separate,h.cover]

theorem square (m : ℝ) : (completed l m (quad B G)).PosSemidef := by
  have hb := h.block_pos
  let q := fun x : X l =>
    (B.card:ℝ)⁻¹ • spinK (slide B x) - (2*m) • blockZ (slide B x) +
      (m^2 * (B.card:ℝ)) • (1 : SpinOp (X l))
  have hq (x : X l) : (q x).PosSemidef := by
    have hp := (spinK_shift_pos (slide B x) (m*(B.card:ℝ))).smul
      (by positivity : 0 ≤ (B.card:ℝ)⁻¹)
    rw [smul_add,smul_sub,smul_smul,smul_smul,
      show (B.card:ℝ)⁻¹ * (2*(m*(B.card:ℝ))) = 2*m by field_simp,
      show (B.card:ℝ)⁻¹ * (m*(B.card:ℝ))^2 = m^2*(B.card:ℝ) by field_simp] at hp
    exact hp
  have he : completed l m (quad B G) = ∑ x ∈ G, q x := by
    unfold completed quad q
    rw [sum_add_distrib, sum_sub_distrib,← Finset.smul_sum (r:=2*m),h.sumZ,
      ← Finset.sum_smul (x := (1 : SpinOp (X l))),
      sum_const,nsmul_eq_mul,← h.size]
    rw [show (G.card:ℝ)*(m^2*(B.card:ℝ)) = m^2*((G.card:ℝ)*(B.card:ℝ)) by ring]
  rw [he]
  exact posSemidef_sum G fun x _ => hq x

theorem representative (β u : ℝ) :
    mean l β u (quad B G) / (V l : ℝ) = mean l β u (casimir B) := by
  have hN := volume_pos l
  have hb := h.block_pos
  have hg : 0 < (G.card:ℝ) := pos_of_mul_pos_left (h.size.trans_gt hN) hb.le
  have hg' (x : X l) : mean l β u ((B.card:ℝ)⁻¹ • spinK (slide B x)) =
      (B.card:ℝ)⁻¹ * mean l β u (spinK B) := by
    rw [← mean_slide β u B x]
    unfold mean
    rw [Matrix.smul_mul,trace_smul,smul_eq_mul,mul_div_assoc]
  have hs : mean l β u (quad B G) = (G.card:ℝ) * ((B.card:ℝ)⁻¹ * mean l β u (spinK B)) := by
    have he : mean l β u (quad B G) =
        ∑ x ∈ G, mean l β u ((B.card:ℝ)⁻¹ • spinK (slide B x)) := by
      unfold quad mean
      rw [Finset.sum_mul,trace_sum,Finset.sum_div]
    rw [he,sum_congr rfl (fun x _ => hg' x),sum_const,nsmul_eq_mul]
  rw [hs,← h.size]
  unfold mean casimir
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul]
  field_simp

end Tiling
end FTOD.Axis
