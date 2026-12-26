import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z25Charges

section PartIssue
noncomputable section
namespace Shape
open Quarter Finset Complex
open scoped Classical

variable {K k j : ℕ} {ω : Pick K}

def allocation (k : ℕ) (ω : Pick K) (j : ℕ) (b : Bool) : ℝ → ℝ :=
  pitch (ledge K j) (16*j) (fund K j) (polarity b) (fixWave k (gate K) ω j)
def ask (k : ℕ) (ω : Pick K) (j : ℕ) (i : Can K j) :=
  pwgt i.2.val * allocation k ω j i.1 (Real.log (place i))

namespace Stage

lemma smooth (h : Stage k ω) (j : ℕ) :
    Smooth (ledge K j) (wall K j) (fund K j) (fixWave k (gate K) ω j) :=
  h.toChosen.fix_smooth h.qbig h.toScale.ghuge j

lemma prob (h : Stage k ω) (hj : 1 ≤ j) (i : Can K j) :
    0 ≤ ask k ω j i ∧ ask k ω j i ≤ Real.exp ((-0.75+fat/4)*(age K j:ℝ)) := by
  have hh := (h.smooth j).pitch_bounds (polarity_abs i.1) (16*j) (Real.log (place i))
  refine ⟨mul_nonneg (pwgt_nn _) hh.1,?_⟩
  apply (mul_le_mul (barrel_cost h.toScale hj i.2.prop)
    (hh.2.trans (h.toScale.fund_le hj)) hh.1 (Real.exp_pos _).le).trans
  rw [←Real.exp_add,Real.exp_le_exp]
  unfold fat;linarith [Nat.cast_nonneg (α:=ℝ) (age K j)]

def issue (h : Stage k ω) (hj : 1 ≤ j) : Lot (age K j) where
  key := Can K j
  num := place
  q := ask k ω j
  inj := place_inj K j
  size := h.toScale.age_huge hj
  localize := fun i => barrel_bounds h.toScale hj i.2.prop
  allowed := fun i => mount_venue (barrel_prime i.2.prop) i.1
  prob := h.prob hj

lemma ask_zero (h : Stage k ω) (hj : 1 ≤ j) {p : ℕ} {b : Bool}
    (hp : p ∈ primes (wall K j)) (hn : p ∉ barrel K j b) :
    allocation k ω j b (offset b + Real.log p) = 0 := by
  have hu : Real.log (mount b p) < (age K j:ℝ) :=
    lt_of_not_ge fun hh => hn (mem_filter.mpr ⟨hp,hh⟩)
  rw [mount_log (mem_filter.mp hp).2] at hu
  have hz : deck (ledge K j) (16*j) (offset b+Real.log p) = 0 := by
    by_contra he
    linarith [(deck_out he).1,(h.toScale.range hj).2.1]
  rw [allocation,pitch,hz,zero_mul]

lemma issue_side (h : Stage k ω) (hj : 1 ≤ j) (b : Bool) (t : ℝ) :
    (∑ p : ↥(barrel K j b),
      letter (mount b p.val) (direction (mount b p.val)*ask k ω j ⟨b,p⟩) t) =
    (polarity b:ℂ)*atPr (wall K j) (offset b) (allocation k ω j b) t := by
  let g := fun p : ℕ => ((pwgt p * allocation k ω j b (offset b + Real.log p):ℝ):ℂ) *
    atom (offset b + Real.log p) t
  have he : (∑ p ∈ barrel K j b, g p) = ∑ p ∈ primes (wall K j), g p :=
    sum_subset (filter_subset _ _) fun p hp hn => by simp [g,h.ask_zero hj hp hn]
  unfold atPr
  rw [←he,←sum_attach (barrel K j b),mul_sum]
  change _ = ∑ p : ↥(barrel K j b), (polarity b:ℂ) * g p.val
  refine sum_congr rfl fun p _ => ?_
  have hp := barrel_prime p.prop
  dsimp only [ask,place,letter,val,Pi.mul_apply,g]
  rw [mount_sign hp,mount_log hp,ofReal_mul,mul_assoc]

lemma issue_signal (h : Stage k ω) (hj : 1 ≤ j) (t : ℝ) :
    (h.issue hj).signal t = atPr (wall K j) (Real.log 2) (allocation k ω j true) t -
      atPr (wall K j) 0 (allocation k ω j false) t := by
  rw [Lot.signal,wave_sum]
  change (∑ i : Can K j, letter (place i) (direction (place i)*ask k ω j i) t) = _
  rw [Fintype.sum_sigma]
  simp only [place,h.issue_side hj]
  simp [polarity,offset,sub_eq_add_neg,add_comm]

lemma issue_error (h : Stage k ω) (hRH : RiemannHypothesis) (hj : 1 ≤ j) (t : ℝ) :
    ‖(h.issue hj).signal t - fixWave k (gate K) ω j t‖ ≤
      2 * Real.exp (-(age K j:ℝ)/5) * growth t := by
  rw [h.issue_signal hj]
  have hu := pitch_pair (h.smooth j) hRH (h.toScale.range hj).1 (wall_eq K j).le (wall_eq K j).ge t
  exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.toScale.toll_le hj)
    (by norm_num)) (growth_pos _).le)

end Stage
end Shape
end
end PartIssue

section PartCorrectionCost
noncomputable section
namespace Shape
open Quarter MeasureTheory
open scoped Classical
variable {K k j m : ℕ} {ω : Pick K} {f : Wave} {l h B : ℝ}

lemma Smooth.encl (hf : Smooth l h B f) (hl : l ≤ h) : Encl l h ((h-l)*(B*tax)) f := by
  have hi := hf.supp.density_int hf.int
  have he : Encl l h (∫ x, |density f x|) (average volume (density f) id) := by
    apply encl_average hi continuous_id
    filter_upwards with x hx
    exact Classical.byContradiction fun h0 => hx (hf.supp.density_out hf.int h0)
  rw [hf.inverse] at he
  apply he.mono le_rfl le_rfl
  have hx : (∫ x in Set.Icc l h, |density f x|) = ∫ x, |density f x| :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hf.supp.density_out hf.int hx,abs_zero]
  rw [←hx]
  apply (setIntegral_mono_on hi.abs.integrableOn (g:=fun _ => B*tax) (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    measurableSet_Icc (fun x _ => hf.density_bound x)).trans_eq
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hl),smul_eq_mul]

def packetMass (m : ℕ) := Real.exp ((0.25+fat/2)*(m:ℝ))
lemma packetMass_pos (m : ℕ) : 0 < packetMass m := Real.exp_pos _

lemma Scale.room_growth (hh : Scale K) (hj : 1 ≤ j) :
    (wall K j - ledge K j)*(fund K j * tax) ≤ packetMass (age K j) := by
  have hu : wall K j - ledge K j ≤ Real.exp (dust * ledge K j) := by
    apply le_trans _ (hh.count_slots hj)
    rw [wall_eq];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) j]
  apply (mul_le_mul hu (hh.fund_le hj) (mul_pos (hh.fund_pos j) tax_pos).le
    (Real.exp_pos _).le).trans
  rw [packetMass,←Real.exp_add,Real.exp_le_exp]
  have he := hh.ledge_hi j
  unfold top dust at he
  unfold dust fat
  linarith [Nat.cast_nonneg (α:=ℝ) (age K j)]

lemma Scale.K_cost (h : Scale K) : 4*(K:ℝ) ≤ packetMass (age K 2) := by
  refine (mul_le_mul_of_nonneg_right (show 4 ≤ quiet K by linarith [h.qhuge])
    (Nat.cast_nonneg _)).trans ?_
  rw [h.qex,h.kexp,packetMass,←Real.exp_add,Real.exp_le_exp,age,Nat.cast_mul,Nat.cast_ofNat]
  unfold dust fat
  linarith [h.huge,h.bounds.2]

lemma Stage.correct_encl (h : Stage k ω) (hj : 1 ≤ j) :
    Encl (age K j) (top (age K j)) (packetMass (age K j))
      (PowerSeries.coeff j (correctP k (gate K) ω)) := by
  have hu : Smooth (ledge K j) (wall K j) (fund K j)
      (PowerSeries.coeff j (correctP k (gate K) ω)) := by
    refine ⟨strip_correct h.hK k ω h.hr j,(h.toScale.fund_pos j).le,?_⟩
    intro t
    have hp := h.toChosen.bigBase_pos
    refine (h.toChosen.correct_decay h.qbig h.toScale.ghuge j t).trans ?_
    exact div_le_div₀ (h.toScale.fund_pos j).le
      (pow_le_pow_left₀ hp.le (by linarith : bigBase K (quiet K) (gate K) ≤
        40 * bigBase K (quiet K) (gate K)) j)
      (by positivity) (pow_le_pow_right₀ (by simp) (by decide))
  have hh := h.toScale.range hj
  exact (hu.encl (ledge_le_wall ..)).mono (by linarith [hh.2.1]) (by linarith [hh.2.2])
    (h.toScale.room_growth hj)

lemma hit_nn (ω : Pick K) (e : BlkIdx K) : 0 ≤ hit ω e := by unfold hit;split <;> simp

lemma Stage.square_encl (h : Stage k ω) :
    Encl (age K 2) (top (age K 2)) (packetMass (age K 2)) (upSquare ω) := by
  have hh := h.toScale.range (by decide : 1 ≤ 2)
  apply Encl.mono (M:=∑ e, hit ω e) (l:=↑(age K 2)) (h:=top (age K 2)) _
    le_rfl le_rfl (h.total.trans h.toScale.K_cost)
  apply Encl.sum
  intro e _
  have hu := horizon h.hK e
  have hl : (age K 2:ℝ) ≤ 2*Real.log (mBlk K e) := by
    have he := hh.2.1;rw [ledge,Nat.cast_ofNat,blockL] at he
    linarith [hu.1]
  have hx : 2*Real.log (mBlk K e) ≤ top (age K 2) := by
    have he := hh.2.2;rw [wall,Nat.cast_ofNat,blockL] at he
    linarith [hu.2]
  have he := ((encl_atom _).mono hl hx le_rfl).smul (flag K true e * hit ω e)
  rw [mul_one,abs_mul,abs_of_nonneg (hit_nn ω e)] at he
  exact he.mono le_rfl le_rfl (mul_le_of_le_one_left (hit_nn ω e) (flag_le ..))

end Shape
end
end PartCorrectionCost

section PartResidue
noncomputable section
namespace Shape
open Quarter PowerSeries
open scoped Classical

def plusSq {K : ℕ} (ω : Pick K) (j : ℕ) : Wave := if j = 2 then upSquare ω else 0

structure Residue (m : ℕ) (f : Wave) : Prop where
  size : 10^34 ≤ (m:ℝ)
  mass : Encl m (top m) (3*packetMass m) f
  spec : ∀ t, ‖f t‖ ≤ 3*Real.exp (0.13*m)*growth t

namespace Stage
variable {K k j : ℕ} {ω : Pick K}

def residual (h : Stage k ω) (hj : 1 ≤ j) :=
  (h.issue hj).signal + plusSq ω j - PowerSeries.coeff j (correctP k (gate K) ω)

lemma residual_encl (h : Stage k ω) (hj : 1 ≤ j) :
    Encl (age K j) (top (age K j)) (3*packetMass (age K j)) (h.residual hj) := by
  have hh := (h.issue hj).signal_encl.mono le_rfl le_rfl (h.issue hj).weight
  have hs : Encl (age K j) (top (age K j)) (packetMass (age K j)) (plusSq ω j) := by
    rw [plusSq];split
    · subst j;exact h.square_encl
    exact (encl_zero ..).mono le_rfl le_rfl (packetMass_pos _).le
  exact ((hh.add hs).sub (h.correct_encl hj)).mono le_rfl le_rfl (le_of_eq (by unfold packetMass;ring))

lemma residual_eq (h : Stage k ω) (hj : 1 ≤ j) :
    h.residual hj = (h.issue hj).signal - fixWave k (gate K) ω j +
      if j = 2 then upSquare ω - squareWave K k else 0 := by
  rw [residual,fixWave,plusSq]
  split <;> ring

theorem residue (h : Stage k ω) (hRH : RiemannHypothesis) (hj : 1 ≤ j) :
    Residue (age K j) (h.residual hj) := by
  refine ⟨h.toScale.age_huge hj,h.residual_encl hj,?_⟩
  intro t
  rw [h.residual_eq hj,Pi.add_apply]
  have hg := growth_pos t
  have he : ‖(if j = 2 then upSquare ω - squareWave K k else (0:Wave)) t‖ ≤
      Real.exp (0.13*(age K j:ℝ)) * growth t := by
    split
    · subst j
      exact (h.toChosen.sqDiff hRH t).trans (mul_le_mul_of_nonneg_right h.toScale.sq_le hg.le)
    · rw [Pi.zero_apply,norm_zero];positivity
  apply (norm_add_le ..).trans
  have hz : Real.exp (-(age K j:ℝ)/5) ≤ Real.exp (0.13*(age K j:ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) (age K j)])
  refine (add_le_add ((h.issue_error hRH hj t).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num)) hg.le)) he).trans_eq ?_
  ring
end Stage

def mRate := (0.25:ℝ) + 2*fat
def sRate := (0.14:ℝ)
def rent (m : ℕ) := Real.exp (-fat*m)
def disc (a : ℝ) := Real.exp (-a)

lemma disc_pos (a : ℝ) : 0 < disc a := Real.exp_pos _
lemma rent_pos (m : ℕ) : 0 < rent m := Real.exp_pos _

variable {m : ℕ} {f : Wave}
lemma residual_cost (hm : 10^34 ≤ (m:ℝ)) :
    disc mRate ^ m * (3*packetMass m) ≤ rent m := by
  unfold disc packetMass rent
  rw [←Real.exp_nat_mul,mul_left_comm]
  have he : 3 ≤ Real.exp (fat/2*m) := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold fat;linarith
  apply (mul_le_mul_of_nonneg_right he (by positivity)).trans
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp,mRate];exact le_of_eq (by ring)

lemma Residue.spec_cost (hr : Residue m f) (t : ℝ) :
    disc sRate ^ m * ‖f t‖ ≤ rent m * growth t := by
  have h := disc_pos sRate
  apply (mul_le_mul_of_nonneg_left (hr.spec t) (pow_nonneg h.le _)).trans
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (growth_pos t).le
  have he : 3 ≤ Real.exp (0.001*m) := (by linarith [hr.size] : 3 ≤ 0.001*(m:ℝ)+1).trans (Real.add_one_le_exp _)
  unfold disc sRate rent
  rw [←Real.exp_nat_mul,mul_left_comm]
  apply (mul_le_mul_of_nonneg_right he (by positivity)).trans
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp,fat]
  linarith [hr.size]
end Shape
end
end PartResidue
