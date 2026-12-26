import Conjectures.TriangleLogSaving.Am15.Z04Envelope
import Conjectures.TriangleLogSaving.Am15.Z05TuneCost
import Conjectures.TriangleLogSaving.Am15.Z03Edges

section PartProductRule
noncomputable section
namespace Many
open Finset Osc Complex
variable {ι : Type} [Fintype ι]

lemma Sound.speed (A : Sound ι) (s : ℝ) : HasDerivAt A.val (A.first s * (-I)) s := by
  rw [Sound.first,sum_mul]
  refine HasDerivAt.fun_sum (A := fun i t => A.term t i) (fun i _ => ?_)
  have he := ((cis_der (-s*A.rate i)).scomp s
    ((hasDerivAt_id' s).neg.mul_const (A.rate i))).const_mul (A.amp i)
  convert he using 1
  · rfl
  simp only [Sound.term,Complex.real_smul]
  push_cast;ring

lemma product_rule {f : ι → ℝ → ℂ} {f' : ι → ℂ} {a : ℂ} {s B : ℝ}
    (h : HasDerivAt (fun t => ∏ i, f i t) a s)
    (hf : ∀ i, HasDerivAt (f i) (f' i) s)
    (hb : ∀ i, ‖f' i‖ ≤ B*‖f i s‖) :
    ‖a‖ ≤ (Fintype.card ι:ℝ)*B*‖∏ i, f i s‖ := by
  classical
  rw [h.unique (HasDerivAt.fun_finsetProd (f := f) (f' := f') (fun i _ => hf i))]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc,← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  simp only [smul_eq_mul,norm_mul]
  rw [← prod_erase_mul univ (fun j => f j s) hi,norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)

lemma choir_rule (Q K : ℕ) (d : Tune) (s B : ℝ)
    (hb : ∀ p : Pr Q, ‖(note p K d).first (s*Real.log p)‖ * |Real.log p.val| ≤
      B*‖(note p K d).val (s*Real.log p)‖) :
    ‖(choir Q K d).first s‖ ≤ (Fintype.card (Pr Q):ℝ)*B*‖(choir Q K d).val s‖ := by
  have he := (choir Q K d).speed s
  rw [show (choir Q K d).val = _ from funext (choir_prod Q K d)] at he
  have hg (p : Pr Q) := ((note p K d).speed (s*Real.log p.val)).scomp s
    ((hasDerivAt_id' s).mul_const (Real.log p.val))
  have hu := product_rule (f := fun p : Pr Q => fun t => (note p K d).val (t*Real.log p.val))
    (B := B) he hg (fun p => by
      simp only [one_mul,norm_smul,norm_mul,norm_neg,norm_I,mul_one,Real.norm_eq_abs]
      simpa only [mul_comm |Real.log p.val|] using hb p)
  simpa only [norm_mul,norm_neg,norm_I,mul_one,choir_prod] using hu
end Many
end
end PartProductRule

section PartSmoothRate
noncomputable section
namespace Many
open Finset
variable {Q K : ℕ} {d : Tune} {r s : ℝ}

def speedCost (Q : ℕ) : ℝ := Fintype.card (Pr Q)*(10^12*(Q:ℝ))

lemma Safe.speed (h : Safe K d r s) (Q : ℕ) :
    ‖(choir Q K d).first s‖ ≤ speedCost Q/r * ‖(choir Q K d).val s‖ := by
  rw [speedCost,mul_div_assoc]
  refine choir_rule _ _ _ _ _ (fun p => ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ h.pos]
  have hp : (1:ℝ) ≤ p.val := by exact_mod_cast (Many.prime p).one_lt.le
  have hq : (p.val:ℝ) ≤ Q := by exact_mod_cast upto p
  have hl : |Real.log p.val| ≤ (Q:ℝ) := by
    rw [abs_of_nonneg (Real.log_nonneg hp)]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<p.val by linarith)]
  have he := (le_add_of_nonneg_left (pow_nonneg h.pos.le _)).trans (h.prime _ (Many.prime p))
  have hn := mul_le_mul he hl (abs_nonneg _) (by positivity)
  linarith only [hn]
end Many
end
end PartSmoothRate

section PartPoor
noncomputable section
namespace Many
open Finset Osc
open scoped Classical
variable {H c t r : ℝ} {s : Finset ℤ} {K : ℕ} {d : Tune}

lemma poor_count (hh : 0 < H) (hr : 0 < r) (hu : r ≤ 1)
    (hw : 1 ≤ r*H) (hs : ∀ i ∈ s, |(i:ℝ)| ≤ 20*H)
    (hp : ∀ i ∈ s, ¬ Safe K d r (clock H c t i)) :
    (s.card:ℝ) ≤ 10^18 * (r*H) := by
  let a := s.filter (fun i => rare K d r (clock H c t i*Real.log 2))
  let b := s.filter (fun i => scarce K d r (clock H c t i*Real.log 3))
  have h₁ : (a.card:ℝ) ≤ 10^16*(2*(4*r*H+1)) :=
    box_count (P := rare K d r) (c := c) (t := t) hh hr log2_lo (by linarith [log2_hi])
      (fun _ _ _ hx hy hz => rare_triple hx hy hz hr)
      (fun _ hi => hs _ (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)
  have hl : 1/2 ≤ Real.log 3 := log2_lo.trans (Real.log_le_log (by norm_num) (by norm_num))
  have ht : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have h₂ : (b.card:ℝ) ≤ 10^16*(2*(4*r*H+1)) := by
    refine box_count (P := scarce K d r) (c := c) (t := t) hh hr hl ht ?_
      (fun _ hi => hs _ (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)
    intro x y z hx hy hz hxy hyz hzx
    left
    have ha := scarce_single hy hx hr (by rw [abs_of_nonneg (by linarith)];linarith)
    exact (le_abs_self _).trans ha
  have hsub : s ⊆ a ∪ b := by
    intro i hi
    by_cases he : rare K d r (clock H c t i*Real.log 2)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,Classical.byContradiction (fun h => hp _ hi ⟨hr,hu,he,h⟩)⟩)
  have hl := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hsub).trans (card_union_le _ _))
  rw [Nat.cast_add] at hl
  linarith only [h₁,h₂,hl,hw]
end Many
end
end PartPoor

section PartPhase
noncomputable section
namespace Many
open Osc Finset
open PrimeRows (X coord free rough)
variable {K Q n r : ℕ}

def biasAngle (Q : ℕ) (d : Tune) (n : ℕ) :=
  ∑ p : Pr Q, d p (n.factorization p)
def spinAngle (Q : ℕ) (x : X K) (n : ℕ) :=
  2*Real.pi*(if rough Q n = 1 then 0 else coord x (rough Q n))
def phase (Q : ℕ) (d : Tune) (x : X K) := spinAngle Q x + biasAngle Q d
def rnd (G : ℂ → ℂ) (K Q : ℕ) (d : Tune) (x : X K) :=
  field G K (phase Q d x)

lemma rough_odd (hq : 2 ≤ Q) (hr : free Q r) : Odd r := by
  have he : ¬ 2 ∣ r := fun h => (hr 2 Nat.prime_two h).not_ge hq
  rw [Nat.odd_iff];omega
lemma axes_base (hq : 2 ≤ Q) : axes Q K ⊆ Osc.axes K :=
  fun _ hi => Osc.axes_mem.mpr ⟨(axes_mem.mp hi).1,(axes_mem.mp hi).2.1,
    rough_odd hq (axes_mem.mp hi).2.2⟩
lemma axes_odd (hq : 2 ≤ Q) : axes Q K ⊆ odds K := (axes_base hq).trans Osc.axes_sub
lemma rough_odd_all (hq : 2 ≤ Q) : roughs Q K ⊆ odds K :=
  fun _ hi => odds_mem.mpr ⟨(roughs_mem.mp hi).1,(roughs_mem.mp hi).2.1,
    rough_odd hq (roughs_mem.mp hi).2.2⟩

lemma bias_part (d : Tune) (hr : free Q r) (hp : 0 < r) (a : Digit Q K) :
    biasAngle Q d (r*part a) = pitch d a :=
  sum_congr rfl fun _ _ => by rw [fact_part hr hp]

lemma phase_part (d : Tune) (x : X K) (hr : free Q r) (hp : 0 < r) (a : Digit Q K) :
    phase Q d x (r*part a) = 2*Real.pi*(if r=1 then 0 else coord x r)+pitch d a := by
  rw [phase,Pi.add_apply,spinAngle,rough_part hr hp,bias_part d hr hp]

lemma spin_cont (Q n : ℕ) : Continuous (fun x : X K => spinAngle Q x n) := by
  unfold spinAngle coord;split_ifs <;> fun_prop

lemma rnd_cont (G : ℂ → ℂ) (K Q : ℕ) (d : Tune) (z : ℂ) :
    Continuous (fun x => rnd G K Q d x z) := by
  unfold rnd field
  refine continuous_const.add (continuous_finsetSum _ (fun n hn => ?_))
  have ha := spin_cont (K := K) Q n
  simp only [term,phase,Pi.add_apply]
  fun_prop
end Many
end
end PartPhase

section PartUpper
noncomputable section
namespace Many
open scoped Classical
open Finset PrimeRows Osc
variable {K Q n : ℕ}

def upper (Q K : ℕ) := univ.filter fun i : Fin (K+1) => K < 2*i.val ∧ free Q i.val

lemma upper_mem {i : Fin (K+1)} : i ∈ upper Q K ↔ K < 2*i.val ∧ free Q i.val := by
  simp [upper]

lemma upper_card (hK : 8*step Q ≤ K) : K ≤ 8*step Q*(upper Q K).card := by
  let N := K/(4*step Q)
  have hd := step_pos Q
  have he : 2 ≤ N := (Nat.le_div_iff_mul_le (by omega : 0 < 4*step Q)).mpr (by linarith)
  have hn : N*(4*step Q) ≤ K := Nat.div_mul_le_self _ _
  have hm : K < (N+1)*(4*step Q) := lt_of_not_ge fun h =>
    (Nat.lt_succ_self N).not_ge ((Nat.le_div_iff_mul_le (by omega : 0 < 4*step Q)).mpr h)
  have hc (n : Fin N) : point Q (2*N+2+n.val) ≤ K := by
    have ht := Nat.mul_le_mul_left (step Q) (show 2*N+2+n.val+1 ≤ 4*N by omega)
    unfold point
    nlinarith
  let j (n : Fin N) : Fin (K+1) := ⟨point Q (2*N+2+n.val),Nat.lt_succ_of_le (hc _)⟩
  have hj : Function.Injective j := by
    intro i k h
    have hv := (point_strict Q).injective (show point Q (2*N+2+i.val) =
      point Q (2*N+2+k.val) from congrArg Fin.val h)
    ext;omega
  have hs : univ.image j ⊆ upper Q K := by
    intro i hi
    obtain ⟨n,_,rfl⟩ := mem_image.mp hi
    refine upper_mem.mpr ⟨?_,(free_iff _ _ _).mpr (free_one _)⟩
    simp only [j,point]
    nlinarith [Nat.zero_le (step Q*n.val)]
  have hh := card_le_card hs
  rw [card_image_of_injective _ hj,card_univ,Fintype.card_fin] at hh
  exact le_trans (by nlinarith) (Nat.mul_le_mul_left (8*step Q) hh)

lemma upper_large (hK : 8*step Q ≤ K) {i : Fin (K+1)} (hi : i ∈ upper Q K) :
    2 < i.val ∧ i.val ≤ K := by
  have ha := upper_mem.mp hi
  have := step_pos Q
  omega

lemma rough_upper (hn : n ∈ PrimeRows.I K) {i : Fin (K+1)} (hi : i ∈ upper Q K)
    (hh : rough Q n = i.val) : n = i.val := by
  obtain ⟨hp,hk⟩ := memI.mp hn
  have hd := r_dvd Q hp
  rw [hh] at hd
  obtain ⟨m,rfl⟩ := hd
  rcases m with _|_|m
  · simp at hp
  · simp
  have hw := upper_mem.mp hi
  have hge := Nat.mul_le_mul_left i.val (show 2 ≤ m+2 by omega)
  change i.val*(m+2) ≤ K at hk
  rw [mul_comm i.val 2] at hge
  omega

lemma lone {i : Fin (K+1)} (hK : 8*step Q ≤ K) (hi : i ∈ upper Q K)
    (x : X K) (t : ℝ) :
    spinAngle Q (Function.update x i t) i.val = 2*Real.pi*t := by
  have hh := (upper_large hK hi).1
  simp [spinAngle,r_fixed (upper_mem.mp hi).2,show i.val ≠ 1 by omega,coord]

lemma elsewhere {i : Fin (K+1)} (hi : i ∈ upper Q K)
    (hn : n ∈ PrimeRows.I K) (hne : n ≠ i.val) (x : X K) (t : ℝ) :
    spinAngle Q (Function.update x i t) n = spinAngle Q x n := by
  have hr : Fin.ofNat (K+1) (rough Q n) ≠ i := by
    intro h
    apply hne
    apply rough_upper hn hi
    rw [← num_eq ((r_le Q n).trans (memI.mp hn).2)]
    exact congrArg Fin.val h
  simp only [spinAngle,coord,Function.update_of_ne hr]
end Many
end
end PartUpper

section PartWing
noncomputable section
namespace Many
open Osc Complex Finset
open PrimeRows (X free coord)
open scoped ComplexConjugate
variable {Q r K : ℕ}

def partWave (G : ℂ → ℂ) (h : ℝ) (d : Tune) (z : ℂ) (r : ℕ)
    (a : Digit Q K) (s : ℂ) (k : Bool) :=
  shortWave G h (fun _ => pitch d a) 0 z (r*part a) s k
def wing (G : ℂ → ℂ) (K Q : ℕ) (h : ℝ) (d : Tune) (z : ℂ) (r : ℕ) (s : ℂ) (k : Bool) :=
  ∑ a ∈ powers Q K r, partWave G h d z r a s k
def row (G : ℂ → ℂ) (K Q : ℕ) (h : ℝ) (d : Tune) (z : ℂ) (k : Bool) (r : ℕ) :=
  oscillate (wing G K Q h d z r I k) (wing G K Q h d z r (-I) k)

lemma arg_part (G : ℂ → ℂ) (d : Tune) (z : ℂ) (hr : free Q r) (hp : 0 < r)
    (x : X K) (a : Digit Q K) :
    Rsv.th G z + (phase Q d x (r*part a):ℂ) - z*(Real.log (r*part a:ℕ):ℂ) =
    waveArg G (fun _ => pitch d a) 0 z (r*part a) + ((2*Real.pi*(if r=1 then 0 else coord x r):ℝ):ℂ) := by
  rw [waveArg,phase_part d x hr hp]
  push_cast;ring

lemma probe_part (G : ℂ → ℂ) (h : ℝ) (d : Tune) (z : ℂ) (hr : free Q r)
    (hp : 0 < r) (x : X K) (a : Digit Q K) (k : Bool) :
    probe G h (phase Q d x) z (r*part a) k =
      oscillate (partWave G h d z r a I k) (partWave G h d z r a (-I) k)
        (if r=1 then 0 else coord x r) := by
  have he := split_wave (waveArg G (fun _ => pitch d a) 0 z (r*part a))
    (if r=1 then 0 else coord x r)
  cases k <;>
    simp only [probe,slopeTerm,term, Bool.false_eq_true, ↓reduceIte, arg_part G d z hr hp x,
      Complex.cos, Complex.sin, he.1,he.2,oscillate,partWave,shortWave,factor] <;> ring
end Many
end
end PartWing

section PartReadout
noncomputable section
namespace Many
open Osc
open Filter Topology Finset Complex
open PrimeRows (X angle coord)
open scoped ComplexConjugate

def readout (G : ℂ → ℂ) (K Q : ℕ) (h : ℝ) (d : Tune) (z : ℂ)
    (k : Bool) (x : X K) :=
  if k then deriv (rnd G K Q d x) z * (1/h) else rnd G K Q d x z
variable {G : ℂ → ℂ} {K Q : ℕ} {z : ℂ} {s : Finset ℕ}

lemma split_odds {Q : ℕ} (G : ℂ → ℂ) (h : ℝ) (d : Tune) (z : ℂ) (k : Bool) (x : X K) :
    (∑ n ∈ Icc 1 K, probe G h (phase Q d x) z n k) =
    ∑ r ∈ roughs Q K, row G K Q h d z k r (if r=1 then 0 else coord x r) := by
  rw [decompose Q K (fun n => probe G h (phase Q d x) z n k)]
  refine sum_congr rfl fun r hr => ?_
  have ho := (roughs_mem.mp hr).2.2
  simp only [probe_part G h d z ho (roughs_mem.mp hr).1 x,row,wing,oscillate,Finset.sum_mul,
    Finset.sum_add_distrib]

lemma odd_total (f : ℕ → ℝ → ℂ) (x : X K) (hm : 1 ∈ roughs Q K) :
    (∑ r ∈ roughs Q K, f r (if r=1 then 0 else coord x r)) =
      f 1 0 + total (axes Q K) f x := by
  rw [← add_sum_erase _ _ hm,ite_eq_left rfl]
  refine congrArg (f 1 0 + ·) ?_
  unfold total axes
  exact sum_congr rfl fun r hr => by rw [ite_eq_right (mem_erase.mp hr).1]

lemma split_readout (hg : Rsv.IsLogGamma G) (hz : Zone K z) (h : ℝ) (d : Tune)
    (k : Bool) (x : X K) :
    readout G K Q h d z k x = small K h z k + row G K Q h d z k 1 0 +
      total (axes Q K) (row G K Q h d z k) x := by
  have he : readout G K Q h d z k x = small K h z k +
      ∑ n ∈ Icc 1 K, probe G h (phase Q d x) z n k := by
    cases k
    · rfl
    simp only [readout,rnd,small,probe,↓reduceIte,slope_eq hg hz,add_mul,sum_mul]
  have hm : 1 ∈ roughs Q K := roughs_mem.mpr ⟨le_rfl,by have := hz.large;omega,free_one _⟩
  rw [he,split_odds,odd_total _ _ hm,← add_assoc]
end Many
end
end PartReadout

section PartFlat
noncomputable section
namespace Many
open Osc  
open Complex Finset
open scoped ComplexConjugate

def flatArg (G : ℂ → ℂ) (K Q : ℕ) (c : ℝ) (d : Tune) (z : ℂ) (r : ℕ) (a : Digit Q K) :=
  (basePhase G c r + (pitch d a - c*Real.log (part a)):ℝ) + z*(freq (Real.log K) (r*part a):ℂ)
def flatWave (G : ℂ → ℂ) (K Q : ℕ) (c : ℝ) (d : Tune) (z : ℂ) (r : ℕ) (a : Digit Q K) (s : ℂ) (k : Bool) :=
  Complex.exp (flatArg G K Q c d z r a * s) * flatFac (freq (Real.log K) (r*part a)) s k /
    (Real.sqrt (r*part a:ℕ):ℂ)
def flatWing (G : ℂ → ℂ) (K Q : ℕ) (c : ℝ) (d : Tune) (z : ℂ) (r : ℕ) (s : ℂ) (k : Bool) :=
  ∑ a ∈ powers Q K r, flatWave G K Q c d z r a s k

variable {K Q r : ℕ} {c : ℝ} {d : Tune} {z s : ℂ} {G : ℂ → ℂ}

lemma arg_id (hp : Site K c z) (hg : Rsv.IsLogGamma G) (d : Tune)
    (hr : 0 < r) (a : Digit Q K) :
    let w := chart (Real.log K) c z
    waveArg G (fun _ => pitch d a) 0 w (r*part a) - flatArg G K Q c d z r a =
      Rsv.th G w - Rsv.th G c - (Real.log K:ℂ)*(w-(c:ℂ)) := by
  have hh : 0 < Real.log K := by linarith [hp.touch.log]
  have ha := part_pos' a
  simp only [waveArg,flatArg,basePhase,freq,loc,chart,mul_zero,zero_add,Nat.cast_mul,
    Real.log_mul (by positivity : (r:ℝ)≠0) ha.ne']
  simp only [ofReal_add,ofReal_sub,ofReal_mul,ofReal_div,ofReal_natCast,ofReal_one,ofReal_ofNat]
  rw [center_real hg]
  have hn' : (Real.log K:ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  field_simp
  ring

lemma arg_bound (hp : Site K c z) (hg : Rsv.IsLogGamma G) (d : Tune)
    (hr : 0 < r) (a : Digit Q K) :
    ‖waveArg G (fun _ => pitch d a) 0 (chart (Real.log K) c z) (r*part a) - flatArg G K Q c d z r a‖ ≤
      270/K := by
  have hh : 0 < Real.log K := by linarith [hp.touch.log]
  have he : ‖chart (Real.log K) c z - c‖ ≤ 30 := by
    rw [chart,add_sub_cancel_left,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hh,div_le_iff₀ hh]
    exact hp.width
  rw [arg_id hp hg d hr a]
  exact (linear hg hp.touch.zone hp.mid).trans ((mul_le_mul_of_nonneg_left he
    (show (0:ℝ) ≤ 9/K by positivity)).trans_eq (by ring))
end Many
end
end PartFlat

section PartMass
noncomputable section
namespace Many
open Osc Finset
variable {Q K r : ℕ}

lemma mass_norm (d : Tune) (c : ℝ) (a : Digit Q K) :
    ‖(choir Q K d).term c a‖ = (Real.sqrt (part a))⁻¹ := by
  rw [Sound.term_norm,choir_norm]

lemma mass_fee (a : Digit Q K) :
    (Real.sqrt (part a))⁻¹ * (1+Real.log (part a))^3 ≤ 4913*ticket a :=
  ticket_weight (part_real _) (part_log _) (by linarith [part_log a])

lemma mass_ticket (a : Digit Q K) : (Real.sqrt (part a))⁻¹ ≤ ticket a := by
  rw [ticket,← eighth_four]
  exact (inv_le_inv₀ (pow_pos (eighth_pos (part_pos' _)) _) (eighth_pos (part_pos' _))).mpr
    (le_self_pow₀ (eighth_one (part_real _)) (by decide))

lemma mass_total (s : Finset (Digit Q K)) :
    ∑ a ∈ s, (Real.sqrt (part a))⁻¹ ≤ pot Q :=
  (sum_le_sum (fun a _ => mass_ticket a)).trans (tickets _)

lemma mass_cost (s : Finset (Digit Q K)) (n : ℕ) (hn : n ≤ 3) :
    ∑ a ∈ s, (Real.sqrt (part a))⁻¹*Real.log (part a)^n ≤ 4913*pot Q := by
  let d : Tune := 0
  refine le_trans ?_ (choir_cost d Q K)
  have h (a : Digit Q K) : 0 ≤ (choir Q K d).fee a :=
    (by have := (choir Q K d).nn a;unfold Sound.fee;positivity)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun a _ _ => h a))
  refine sum_le_sum fun a _ => ?_
  have ht := (choir Q K d).fee_le a n hn
  rw [choir_norm] at ht
  exact ht

lemma mass_split {A : ℝ} (ha : 0 ≤ A) :
    (∑ a ∈ powers Q K r, A / Real.sqrt (r*part a:ℕ)) ≤ A*pot Q/Real.sqrt r := by
  simp only [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),div_eq_mul_inv,mul_inv,← mul_assoc,← mul_sum]
  rw [mul_right_comm A (pot Q)]
  exact mul_le_mul_of_nonneg_left (mass_total _) (by positivity)
end Many
end
end PartMass
