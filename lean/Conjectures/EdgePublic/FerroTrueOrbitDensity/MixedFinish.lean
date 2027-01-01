import Conjectures.EdgePublic.FerroTrueOrbitDensity.ClockHolder
import Conjectures.EdgePublic.FerroTrueOrbitDensity.Tail

noncomputable section
namespace FTOD.Clock
open Matrix NormedSpace Finset Filter
open scoped Classical Topology

variable {l : ℕ} {β m : ℝ}

theorem stable_weight (l : ℕ) : Stable (tau l) (weight 0) := by
  constructor
  · exact fun x => (weight_pos 0 x).le
  intro u v e
  rw [tau,FSM.tau,swap_right_push]
  exact weight_swap_le 0 _ _ _

theorem observe_weight (l : ℕ) (β : ℝ) :
    observe (tau l) (β/2) (weight 0) = part l β 0 := by
  rw [part,total,FSM.tot_eq,observe]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem probe_eq {ι : Type} (β : ℝ) (D : SpinOp (X l))
    (y : ι → X l) (F : (ι → X l) → ℝ) :
    markedTrace β (fun σ => F (σ ∘ y)) D =
      probe (β/2) (fun σ => trace (D * FSM.T σ)) y F / part l β 0 := by
  rw [markedTrace,probe,observe,Finset.sum_div]
  refine sum_congr rfl fun σ _ => ?_
  unfold markedCoeff
  ring

theorem casimir_word_bound (B : Finset (X l)) (hB : 0 < (B.card:ℝ))
    (q : ℕ) (σ : G l) :
    |trace (casimir B ^ q * FSM.T σ)| ≤ 2^q * weight 0 σ := by
  have hh := pauli_bound B σ q 0
  rw [pauliRaw,pow_zero,one_mul,trace_mul_comm, Nat.add_zero (2*q)] at hh
  rw [casimir,smul_pow,Matrix.smul_mul,trace_smul,smul_eq_mul,
    inv_pow,← pow_mul,abs_mul, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ ((B.card:ℝ)^(2*q))⁻¹)]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  field_simp

def charge (m : ℝ) (q : ℕ) : ℝ := 2^q + |m^(2*q)|

theorem charge_pos (m : ℝ) (q : ℕ) : 0 < charge m q := by
  unfold charge
  positivity

theorem centered_word_bound (s : Scale) (m : ℝ) (q n : ℕ) (σ : G (s.l n)) :
    |trace (s.centered m q n * FSM.T σ)| ≤ charge m q * weight 0 σ := by
  have hw := weight_trace 0 σ
  rw [zero_smul,exp_zero,one_mul] at hw
  rw [Scale.centered, sub_mul, Matrix.smul_mul, one_mul, trace_sub, trace_smul,
    smul_eq_mul, ← hw, charge, add_mul]
  refine (abs_sub _ _).trans (add_le_add (casimir_word_bound _ (s.pos n) q σ) ?_)
  rw [abs_mul,abs_of_pos (weight_pos 0 σ)]

private theorem error_choice (r : ℕ) {c b : ℝ} (hc : 0 ≤ c) (hb : 0 < b)
    (hβ : 0 < β) :
    ∃ (k n : ℕ) (t δ : ℝ), 0 < δ ∧ 0 ≤ t ∧ n+1 = 2^(k+1) ∧
      ((n:ℝ)+1) * t = β/2 ∧ ((7:ℝ)^r)^n * δ +
        c * (2*jump r t + n * jump r t ^ 2) < b := by
  let a := (β/2) * (2 * ((r*42 : ℕ):ℝ))
  have hu : Tendsto (fun k : ℕ => ((2^(k+1) : ℕ):ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono ?_
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))))
    exact fun n => Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
  obtain ⟨k,hk⟩ := ((hu.const_div_atTop (c*(2*a+a^2))).eventually_lt_const (half_pos hb)).exists
  let n := 2^(k+1)-1
  have hn : n+1 = 2^(k+1) := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))
  have hv : ((2^(k+1):ℕ):ℝ) = (n:ℝ)+1 := by rw [← hn,Nat.cast_add,Nat.cast_one]
  rw [hv] at hk
  let t := (β/2) / ((n:ℝ)+1)
  let d := ((7:ℝ)^r)^n
  have hd : 0 < d := by unfold d; positivity
  refine ⟨k,n,t,(b/2)/d,by positivity,by unfold t; positivity,hn,
    mul_div_cancel₀ _ (by positivity), ?_⟩
  have hq : jump r t = a/((n:ℝ)+1) := by
    unfold jump t a
    ring
  rw [hq, mul_div_cancel₀ _ hd.ne']
  have hx : c * (2 * (a/((n:ℝ)+1)) + n * (a/((n:ℝ)+1))^2) ≤
      c * (2*a+a^2) / ((n:ℝ)+1) := by
    calc
      _ ≤ c * (2 * (a/((n:ℝ)+1)) + ((n:ℝ)+1) * (a/((n:ℝ)+1))^2) := by
        gcongr
        simp
      _ = _ := by field_simp
  linarith only [hx,hk]

theorem local_centered (s : Scale) (hb : 0 < β) (hm : 0 ≤ m)
    (hs : s.SquareFloor β m) (ht : s.Tail β m) (q : ℕ)
    (ι : Type) [Fintype ι] (b : ℝ) (h : 0 < b) :
    ∀ᶠ j : ℕ in atTop, ∀ (y : ι → X (s.l j)) (F : (ι → X (s.l j)) → ℝ),
      (∀ z, |F z| ≤ 1) →
      |markedTrace β (fun σ => F (σ ∘ y)) (s.centered m q j)| < b := by
  have hC := (charge_pos m q).le
  obtain ⟨k,n,t,δ,hd,hn,hdn,he,herr⟩ := error_choice (Fintype.card ι) hC h hb
  let c := (1 + |m^(2*q)|)^2
  have hc : 0 ≤ c := sq_nonneg _
  have hl := (s.centered_square_zero hb hm hs ht q).const_mul (c^(2^k-1))
  rw [mul_zero] at hl
  have hdt : ((2^(k+1):ℕ):ℝ) * t = β/2 := by rw [← hdn,Nat.cast_add,Nat.cast_one,he]
  filter_upwards [hl.eventually_lt_const (pow_pos hd (2^(k+1)))] with j hj y F hf
  have hr := rect_matrix hb hc hd.le hn k hdt _ (s.centered_symm m q j)
    (s.centered_bound m q j) hj.le
  rw [← hdn,Nat.add_sub_cancel] at hr
  have hp := part_zero (s.l j) hb
  have hu := probe_bound (mul_nonneg hd.le hp.le) hn hC (stable_weight _)
    (centered_word_bound s m q j) n hr y F hf
  rw [he, observe_weight] at hu
  rw [probe_eq, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  refine hu.trans_lt ?_
  rw [← mul_assoc, ← add_mul]
  exact mul_lt_mul_of_pos_right herr hp

end FTOD.Clock

end

noncomputable section
namespace FTOD.Clock
open Matrix Finset Filter MeasureTheory Equiv
open scoped Classical Topology

variable {Ω : Type} [MeasurableSpace Ω] {β : ℝ} {l : ℕ}

private theorem tight_window (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : Ω → Equiv.Perm Z) (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : Finset Z, 1 - δ < (μ {ω | ∀ ij,
      orbitTrace (fun _ : Unit => (0:Z)) k (π ω) ij ∈ B}).toReal := by
  let S := fun B : Finset Z => {ω | ∀ ij,
      orbitTrace (fun _ : Unit => (0:Z)) k (π ω) ij ∈ B}
  have hmono : Monotone S := fun _ _ hb _ hw ij => hb (hw ij)
  have hu : (⋃ B, S B) = Set.univ := by
    refine Set.iUnion_eq_univ_iff.mpr fun ω => ?_
    exact ⟨univ.image (orbitTrace (fun _ : Unit => (0:Z)) k (π ω)),
      fun ij => mem_image_of_mem _ (mem_univ ij)⟩
  have h := tendsto_measure_iUnion_atTop (μ:=μ) hmono
  rw [hu, measure_univ] at h
  have ht := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  rw [ENNReal.toReal_one] at ht
  exact (ht.eventually_const_lt (sub_lt_self 1 hd)).exists

private theorem md_finset (B : Finset Z) (x : Z) :
    ∀ᶠ l : ℕ in atTop, md l x ∈ B.image (md l) ↔ x ∈ B := by
  have he : ∀ᶠ l : ℕ in atTop, ∀ y ∈ B, md l y = md l x → y = x := by
    refine B.eventually_all.mpr fun y _ => ?_
    by_cases h : y = x
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [md_ne_eventually h] with l hl e
    exact (hl e).elim
  filter_upwards [he] with l hl
  constructor
  · intro hx
    obtain ⟨y,hy,heq⟩ := mem_image.mp hx
    exact hl _ hy heq ▸ hy
  exact mem_image_of_mem _

def stays (B : Finset Z) (k : ℕ) (σ : G l) :=
  ∀ ij, orbitTrace (fun _ : Unit => (0 : X l)) k σ ij ∈ B.image (md l)

theorem tight_torus (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : Ω → Equiv.Perm Z) (hb : 0 < β)
    (hm : ∀ x y, MeasurableSet {ω | π ω x = y}) (hc : Cyl μ π β)
    (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : Finset Z, ∀ᶠ l : ℕ in atTop,
      av l β (fun σ => if stays B k σ then 0 else 1) < δ := by
  obtain ⟨B,hB⟩ := tight_window μ π k hd
  refine ⟨B, ?_⟩
  have h := tendsto_orbit_event μ π hb hm hc (fun _ : Unit => (0:Z)) k
    (fun t => ∀ ij, t ij ∈ B) (fun l t => ∀ ij, t ij ∈ B.image (md l)) (by
      intro t
      filter_upwards [eventually_all.mpr (fun ij => md_finset B (t ij))] with l hl
      exact forall_congr' hl)
  filter_upwards [h.eventually_const_lt hB] with l hl
  have he : md l ∘ (fun _ : Unit => (0:Z)) = (fun _ : Unit => (0 : X l)) := by
    funext i j
    simp [md,FSM.md]
  rw [he] at hl
  have hv : av l β (fun σ => if stays B k σ then 0 else 1) =
      1 - av l β (fun σ => if stays B k σ then 1 else 0) := by
    rw [← av_one l hb,← av_sub]
    exact congrArg (av l β) (funext fun σ => by split <;> simp [av_one l hb])
  rw [hv]
  exact sub_lt_comm.mp hl

/-- A total readout from a fixed finite list of sites. -/
def readLive (B : Finset Z) (k : ℕ) (r : B → X l) : ℝ :=
  if ∃ σ : G l, Alive σ 0 k ∧ ∀ i : B, σ (md l i.val) = r i then 1 else 0

def live (x : X l) (k : ℕ) (σ : G l) : ℝ := if Alive σ x k then 1 else 0

private theorem readLive_exact {B : Finset Z} {k : ℕ} {σ : G l} (hs : stays B k σ) :
    readLive B k (σ ∘ (fun i : B => md l i.val)) = live 0 k σ := by
  unfold readLive live
  split
  · rename_i h
    obtain ⟨v,hv,he⟩ := h
    have hp (j : ℕ) (hj : j ≤ k) : (v ^ j) 0 = (σ ^ j) 0 := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih (by omega)]
        obtain ⟨x,hx,hxe⟩ := mem_image.mp (hs ((),⟨j,by omega⟩))
        have ee : md l x = (σ ^ j) 0 := hxe
        rw [← ee]
        exact he ⟨x,hx⟩
    rw [ite_eq_left (show Alive σ 0 k from fun j hj hk heq => hv j hj hk ((hp j hk).trans heq))]
  · rename_i h
    rw [ite_eq_right (show ¬Alive σ 0 k from fun h' => h ⟨σ,h',fun _ => rfl⟩)]

def readAt (B : Finset Z) (k : ℕ) (x : X l) (r : B → X l) : ℝ :=
  readLive B k (fun i => r i - x)

def sitesAt (B : Finset Z) (x : X l) (i : B) := md l i.val + x

theorem readAt_bound (B : Finset Z) (k : ℕ) (x : X l) (r : B → X l) :
    |readAt B k x r| ≤ 1 := by
  unfold readAt readLive
  split <;> norm_num

theorem readAt_loss (hb : 0 < β) (B : Finset Z) (k : ℕ) (x : X l) :
    av l β (fun σ => |live x k σ - readAt B k x (σ ∘ sitesAt B x)|) ≤
      av l β (fun σ => if stays B k σ then 0 else 1) := by
  rw [av_shift l β x]
  refine av_mono hb fun σ => ?_
  have hu := alive_shift σ (Equiv.addRight x) 0 k
  rw [show Equiv.addRight x (0 : X l) = x by simp] at hu
  have ht : readAt B k x ((Equiv.addRight x * σ * (Equiv.addRight x)⁻¹) ∘ sitesAt B x) =
      readLive B k (σ ∘ (fun i : B => md l i.val)) := by
    refine congrArg (readLive B k) (funext fun i => ?_)
    change (Equiv.addRight x * σ * (Equiv.addRight x)⁻¹)
      (Equiv.addRight x (md l i.val)) - x = σ (md l i.val)
    rw [Perm.mul_apply,show (Equiv.addRight x)⁻¹ (Equiv.addRight x (md l i.val)) = md l i.val
      from (Equiv.addRight x).symm_apply_apply _,Perm.mul_apply]
    exact add_sub_cancel_right _ _
  rw [ht]
  simp only [live,hu]
  by_cases h : stays B k σ
  · rw [readLive_exact h,live,sub_self,abs_zero,ite_eq_left h]
  rw [ite_eq_right h]
  unfold readLive
  split_ifs <;> norm_num

end FTOD.Clock

end

noncomputable section
namespace FTOD
open Matrix Finset Filter MeasureTheory Clock
open scoped Classical Topology

variable {Ω : Type} [MeasurableSpace Ω] {β m : ℝ} {l : ℕ}

theorem markedTrace_delta (hb : 0 < β) (D : SpinOp (X l)) {c : ℝ}
    (hd : ∀ σ : G l, |trace (D * FSM.T σ)| ≤ c * weight 0 σ)
    (f g : G l → ℝ) :
    |markedTrace β f D - markedTrace β g D| ≤ c * av l β (fun σ => |f σ - g σ|) := by
  rw [markedTrace,markedTrace,← sum_sub_distrib,av_eq,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
  have hw : 0 ≤ FSM.ww (tau l) (β/2) σ / part l β 0 :=
    div_nonneg (FSM.ww_nonneg _ (by positivity) _) (part_zero _ hb).le
  rw [← sub_mul,markedCoeff,markedCoeff, ← mul_sub,abs_mul,abs_mul,abs_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_left (hd σ) (mul_nonneg hw (abs_nonneg _))).trans_eq ?_
  unfold mass
  ring

theorem markedTrace_average (β : ℝ) (B : Finset (X l)) (k : ℕ) (D : SpinOp (X l)) :
    markedTrace β (liveMark B k) D =
      (∑ x ∈ B, markedTrace β (live x k) D) / B.card := by
  unfold markedTrace
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun σ _ => ?_
  simp only [markedCoeff,liveMark,live,← sum_mul,← mul_sum]
  ring

namespace Scale
variable (s : Scale)

theorem marked_site (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm Z)
    (hb : 0 < β) (hm : 0 ≤ m) (hmeas : ∀ x y, MeasurableSet {ω | π ω x = y})
    (hc : Cyl μ π β) (hs : s.SquareFloor β m) (ht : s.Tail β m)
    (k q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : X (s.l n),
      |markedTrace β (live x k) (s.centered m q n)| < ε := by
  have hC := charge_pos m q
  have hd := div_pos (half_pos hε) hC
  obtain ⟨B,hB⟩ := tight_torus μ π hb hmeas hc k hd
  filter_upwards [s.grows_l.eventually hB, local_centered s hb hm hs ht q B _ (half_pos hε)]
    with n hn hsmall x
  let g := fun σ : G (s.l n) => readAt B k x (σ ∘ sitesAt B x)
  have he : |markedTrace β g (s.centered m q n)| < ε/2 :=
    hsmall (sitesAt B x) (readAt B k x) (readAt_bound _ _ _)
  have herr := markedTrace_delta hb _ (centered_word_bound s m q n) (live x k) g
  have h₁ := (readAt_loss hb B k x).trans_lt hn
  have h₂ := (lt_div_iff₀' hC).mp h₁
  have h₃ : |markedTrace β (live x k) (s.centered m q n) - markedTrace β g (s.centered m q n)|
      < ε/2 := herr.trans_lt h₂
  have htri := abs_sub_le (markedTrace β (live x k) (s.centered m q n))
    (markedTrace β g (s.centered m q n)) 0
  simp only [sub_zero] at htri
  linarith only [htri,h₃,he]

theorem clock_of_floor (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm Z)
    (hb : 0 < β) (hm : 0 ≤ m) (hmeas : ∀ x y, MeasurableSet {ω | π ω x = y})
    (hc : Cyl μ π β) (hs : s.SquareFloor β m) (ht : s.Tail β m)
    (k q : ℕ) : s.ClockLimit β m k q := by
  unfold ClockLimit
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [s.marked_site μ π hb hm hmeas hc hs ht k q hε] with n hn
  have hp : 0 < ((s.block n).card:ℝ) := s.pos _
  rw [dist_zero_right,Real.norm_eq_abs,markedTrace_average,abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  have hne : (s.block n).Nonempty := card_pos.mp (by exact_mod_cast hp)
  exact (sum_lt_sum_of_nonempty hne (fun x _ => hn x)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_comm])

theorem mixed_of_floor (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm Z)
    (hb : 0 < β) (hm : 0 ≤ m) (hmeas : ∀ x y, MeasurableSet {ω | π ω x = y})
    (hc : Cyl μ π β) (hs : s.SquareFloor β m) (ht : s.Tail β m)
    (k q : ℕ) : s.MixedLimit β m (μ {ω | Alive (π ω) 0 k}).toReal k q :=
  s.mixed_of_clock hb k q ((tendsto_longProb μ π hb hmeas hc 0 k).comp s.grows_l)
    (s.clock_of_floor μ π hb hm hmeas hc hs ht k q)

theorem limits_of_floor (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm Z)
    (hb : 0 < β) (hm : 0 ≤ m) (hmeas : ∀ x y, MeasurableSet {ω | π ω x = y})
    (hc : Cyl μ π β) (hs : s.SquareFloor β m) (ht : s.Tail β m)
    (k q : ℕ) : BlockLimits β m (μ {ω | Alive (π ω) 0 k}).toReal k q :=
  s.limits (s.short hb k) ht (s.even_of_floor hb hm hs ht q)
    (s.mixed_of_floor μ π hb hm hmeas hc hs ht k q)

theorem density_of_floor (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm Z)
    (hb : 0 < β) (hg : Mag β m) (hmeas : ∀ x y, MeasurableSet {ω | π ω x = y})
    (hc : Cyl μ π β) (hs : s.SquareFloor β m) : Density μ π m :=
  density_of_blocks μ π hb hg hmeas hc (fun hm k q =>
    s.limits_of_floor μ π hb hm.le hmeas hc hs (s.tail hb hg) k q)

end Scale
end FTOD

end
