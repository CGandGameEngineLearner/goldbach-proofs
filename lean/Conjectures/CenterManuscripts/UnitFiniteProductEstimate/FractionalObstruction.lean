import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.RelativeNormBounds

-- RadicalScale

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Kummer
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open Finset Real Feldman Matveev.LcmHasse
noncomputable section
variable {ι E : Type} [Field E] {f : ι → ℤ[X]} {T H D G : ℕ}
    {R : ℕ → ℕ} {w : ℕ → ℕ → ι → ℤ}

def dilate (T : ℕ) (f : ι → ℤ[X]) (i : ι) :=
  (f i).comp (Polynomial.C (T:ℤ) * X)

lemma dilate_deriv (T e : ℕ) (f : ι → ℤ[X]) (i : ι) :
    hasseDeriv e (dilate T f i) =
      (T:ℤ)^e • (hasseDeriv e (f i)).comp (Polynomial.C (T:ℤ) * X) := by
  ext n
  simp only [dilate,hasseDeriv_coeff,comp_C_mul_X_coeff,smul_eq_C_mul,coeff_C_mul,pow_add]
  ring

lemma dilate_special (T n e : ℕ) (f : ι → ℤ[X]) (i : ι) :
    special (dilate T f) n e i = (T:ℤ)^e * special f (T*n) e i := by
  simp [special,dilate_deriv,eval_comp]

lemma dilate_poly (T e : ℕ) (f : ι → ℤ[X]) (i : ι) (z : E) :
    poly (dilate T f) z e i = (T:E)^e * poly f ((T:E)*z) e i := by
  simp [poly,dilate_deriv,aeval_comp]

lemma dilate_cleared (T : ℕ) (hf : Cleared f G R w) :
    Cleared (dilate T f) G R (fun n e i ↦ (T:ℤ)^e * w (T*n) e i) := by
  refine ⟨hf.global_pos,hf.row_pos,fun n e i ↦ ?_⟩
  rw [dilate_special,mul_left_comm,hf.spec,mul_left_comm]

lemma dilate_degree (hT : 0 < T) (f : ι → ℤ[X]) (i : ι) :
    (dilate T f i).natDegree = (f i).natDegree := by
  rw [dilate,natDegree_comp,natDegree_C_mul (by exact_mod_cast hT.ne'),natDegree_X,mul_one]

lemma dilate_ne (hT : 0 < T) {i : ι} (hf : f i ≠ 0) : dilate T f i ≠ 0 := by
  intro he
  have hh := congrArg (fun g : ℤ[X] ↦ g.coeff (f i).natDegree) he
  rw [dilate,comp_C_mul_X_coeff,coeff_zero] at hh
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf) (pow_ne_zero _ (by exact_mod_cast hT.ne')) hh

variable {J : ℕ}
def packet (H : ℕ) (c : Fin J × Fin (D+1) → ℤ) :=
  collapse (twist c (family H D))

lemma packet_degree (H : ℕ) (c : Fin J × Fin (D+1) → ℤ) (i : Fin J) :
    (packet H c i).natDegree ≤ D :=
  natDegree_sum_le_of_forall_le _ _ fun l _ ↦ (natDegree_smul_le _ _).trans
    ((block_degree H (Nat.le_of_lt_succ l.isLt)).le.trans (Nat.le_of_lt_succ l.isLt))

lemma dilate_packet (T H : ℕ) (c : Fin J × Fin (D+1) → ℤ) :
    collapse (twist c (dilate T (family H D))) = dilate T (packet H c) := by
  funext i
  simp only [packet,collapse,twist,dilate,Polynomial.sum_comp,smul_comp]

def packetRow (hH : 1 ≤ H) (c : Fin J × Fin (D+1) → ℤ) (n e : ℕ) (i : Fin J) :=
  ∑ l, c (i,l) * rows hH D n e (i,l)

lemma packet_cleared (hH : 1 ≤ H) (c : Fin J × Fin (D+1) → ℤ) :
    Cleared (packet H c) D.factorial (fun e ↦ intervalLCM H ^ e) (packetRow hH c) := by
  refine ⟨Nat.factorial_pos _,fun e ↦ pow_pos (intervalLCM_pos H) _,fun n e i ↦ ?_⟩
  simp only [packetRow,special,packet,collapse,map_sum,eval_finsetSum,mul_sum]
  exact sum_congr rfl fun l _ ↦ ((family_cleared hH D).twist c).spec n e (i,l)

lemma packet_bound (hH : 1 ≤ H) {c : Fin J × Fin (D+1) → ℤ} {C N m n e : ℕ}
    (hc : ∀ z, |(c z:ℝ)| ≤ C) (hn : n < N) (he : e ≤ m) (i : Fin J) :
    |(packetRow hH c n e i:ℝ)| ≤ ((D+1:ℕ):ℝ) * (↑(C * limit H D N m:ℕ):ℝ) := by
  rw [packetRow,Int.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_card_nsmul _ _ (↑(C * limit H D N m:ℕ):ℝ) ?_).trans_eq (by simp [nsmul_eq_mul])
  intro l _
  rw [Int.cast_mul,abs_mul,Nat.cast_mul]
  exact mul_le_mul (hc _) (rows_bound hH hn he _) (abs_nonneg _) (by positivity)
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Kummer

-- RadicalInit

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)

def startCount (s : ℕ) (u : Fin (s-1) → K) (L : Fin (s-1) → ℕ)
    (B F : ℝ) (p r J H D C N k S : ℕ) : Prop :=
  let A := costAt (p^r) u L 0 (J*(D+1)) (C*((radix p^S)^k * limit H D (radix p^S*N) k):ℕ) B F k N
  2 * (log 5 + 2*A) * (N * (k+(s-1)).choose (s-1) : ℕ) <
    log (C+1:ℝ) * (J*(D+1):ℕ)

lemma diff_bound (hL : ∀ i, (L i:ℝ) ≤ F) (b : Fin J) (i : Fin (s-1)) :
    |(diff Q.a Q.o b i:ℝ)| ≤ F := by
  have h1 := (Nat.cast_le (α := ℝ) |>.mpr (Q.box b i)).trans (hL i)
  have h2 := (Nat.cast_le (α := ℝ) |>.mpr (Q.origin i)).trans (hL i)
  simp only [diff,Int.cast_sub,Int.cast_natCast,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (Q.a b i) (α := ℝ),Nat.cast_nonneg (Q.o i) (α := ℝ)]

def aux (p S H : ℕ) (c : Fin J × Fin (D+1) → ℤ) :=
  dilate (radix p^S) (packet H c)

lemma aux_degree (p S H : ℕ) (c : Fin J × Fin (D+1) → ℤ) (i : Fin J) :
    (aux p S H c i).natDegree ≤ D := by
  rw [aux,dilate_degree (pow_pos (prime p).pos S)]
  exact packet_degree H c i

theorem seed {S : ℕ} (h : UnitInput v s u t B δ p r) (hJ : 0 < J)
    (hF : 1 ≤ F) (hL : ∀ i, (L i:ℝ) ≤ F) (hH : 1 ≤ H) (hC : 1 ≤ C)
    (hc : startCount s u L B F p r J H D C N k S) (j : Fin (s-1)) :
    ∃ (c : Fin J × Fin (D+1) → ℤ) (b : Fin J),
      (∀ i, |(c i:ℝ)| ≤ C) ∧ aux p S H c b ≠ 0 ∧
      Q.At b (aux p S H c) t j 0 N (k+1) := by
  have hs := h.size
  have : Nonempty (Fin J) := ⟨⟨0,hJ⟩⟩
  have : Nonempty (Fin (s-1)) := ⟨⟨0,by omega⟩⟩
  let I := Fin J × Fin (D+1)
  let a := fun z : I ↦ diff Q.a Q.o z.1
  have hb (z : I) (i) : -(Q.o i:ℤ) ≤ a z i ∧ a z i ≤ ((L-Q.o) i:ℤ) := by
    have := Q.box z.1 i
    have := Q.origin i
    simp only [a,diff,Pi.sub_apply]
    omega
  have hT := pow_pos (prime p).pos S
  have hF' (z : I) := Q.diff_bound hL z.1
  have he : boxCost u (L-Q.o) Q.o = boxCost u L 0 := by
    refine sum_congr rfl fun i _ ↦ ?_
    simp [Nat.cast_sub (Q.origin i)]
  obtain ⟨c,hne,hc',hinit⟩ := mixed_initial (N := N) (k := k) (p^r) h.nonzero
    (L-Q.o) Q.o hb hF hF' h.large h.coeff j (dilate_cleared (radix p^S) (family_cleared (κ := Fin J) hH D))
    hC (Nat.mul_pos (pow_pos hT k) (limit_pos H D (radix p^S*N) k))
    (fun n hn e hi z ↦ by
      rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,abs_mul,abs_of_nonneg (by positivity :
        (0:ℝ) ≤ (↑(radix p^S:ℕ):ℝ)^e),Nat.cast_mul,Nat.cast_pow (radix p^S) k]
      exact mul_le_mul (pow_le_pow_right₀ (show (1:ℝ) ≤ (↑(radix p^S:ℕ):ℝ) from Nat.one_le_cast.mpr hT) hi)
        (rows_bound hH (Nat.mul_lt_mul_of_pos_left hn hT) hi z) (abs_nonneg _) (by positivity)) (by
      simp only [I,costAt,Fintype.card_prod,Fintype.card_fin,he]
      exact hc)
  obtain ⟨b,hb'⟩ := family_ne H hne
  refine ⟨c,b,hc',dilate_ne hT hb',fun n hn ↦ ?_⟩
  have hz := Q.initial (hinit n hn)
  rw [dilate_packet] at hz
  rw [Q.start,index,ite_eq_left rfl]
  exact hz
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalClear

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)

open Matveev.LcmHasse
variable {A : Finset (Fin J)} {c : Fin J × Fin (D+1) → ℤ}
    {S l a n e : ℕ}

def row (hH : 1 ≤ H) (c : Fin J × Fin (D+1) → ℤ) (t : Fin (s-1) → ℤ) (j : Fin (s-1))
    (S a n e : ℕ) (w : Fin k → Fin (s-1)) :=
  weights (packetRow hH c (radix p^(S-a)*n) e) (diff Q.a Q.o) t j w

lemma scale_pt {E : Type} [Field E] [CharZero E] (p n : ℕ) (ha : a ≤ S) :
    (↑(radix p^S:ℕ):E) * pt E (radix p) a n = ↑(radix p^(S-a)*n:ℕ) := by
  have hp := (prime p).pos
  rw [pt,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,← mul_div_assoc,
    div_eq_iff (pow_ne_zero a (by exact_mod_cast hp.ne')),mul_right_comm _ (n:E),← pow_add,
    Nat.sub_add_cancel ha]

lemma clear_eq (hH : 1 ≤ H) (ha : a ≤ S) (w : Fin k → Fin (s-1)) :
    (D.factorial:Kv v) * (↑(radix p^S:ℕ):Kv v)^e *
        Q.radSum A (Q.row hH c t j S a n e w) a n =
      (↑(intervalLCM H ^ e:ℕ):Kv v) *
        Q.moment A (aux p S H c) t j a n e w := by
  let := completion_charZero v
  rw [moment,raw,radSum,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have he := congrArg (fun z : ℤ ↦ (z:Kv v))
    ((packet_cleared hH c).spec (radix p^(S-a)*n) e i)
  simp only [Int.cast_mul,Int.cast_natCast] at he
  simp only [row,weights,Int.cast_mul,Int.cast_prod,poly_diff,zero_add,Nat.choose_zero_right,
    Nat.cast_one,one_mul,aux,dilate_poly,scale_pt p n ha,poly_nat]
  linear_combination (↑(radix p^S:ℕ):Kv v)^e *
    (∏ x, (direction t j (diff Q.a Q.o i) (w x):Kv v)) * Q.R.X a i ^ n * he

theorem clear_small (h : UnitInput v s u t B δ p r) (hH : 1 ≤ H) (ha : a ≤ S)
    (w : Fin k → Fin (s-1)) {W : ℝ}
    (hne : Q.moment A (aux p S H c) t j a n e w ≠ 0)
    (hs : ‖Q.moment A (aux p S H c) t j a n e w‖ < exp (-(W + D * loss v p))) :
    let Z := Q.radSum A (Q.row hH c t j S a n e w) a n
    Z ≠ 0 ∧ ‖Z‖ < exp (-W) := by
  let := completion_charZero v
  have he := Q.clear_eq (A := A) (c := c) (t := t) (j := j) (n := n) (e := e) hH ha w
  have hr := intervalLCM_pos H
  intro Z
  constructor
  · intro hz
    change _ * Z = _ at he
    rw [hz,mul_zero] at he
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (pow_pos hr e).ne') hne he.symm
  have hf := h.config.factorial_loss D
  have hp : 0 < ‖(D.factorial:Kv v)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr D.factorial_ne_zero)
  replace he := congrArg norm he
  rw [norm_mul,norm_mul,norm_pow,Nat.cast_pow,radix_norm h.config,one_pow,mul_one,norm_mul] at he
  have hl : ‖(D.factorial:Kv v)‖ * ‖Z‖ < exp (-(W + D * loss v p)) :=
    he.trans_lt ((mul_le_of_le_one_left (norm_nonneg _) (Interpolation.nat_norm _)).trans_lt hs)
  calc
    ‖Z‖ = ‖(D.factorial:Kv v)‖⁻¹ * (‖(D.factorial:Kv v)‖ * ‖Z‖) :=
      (inv_mul_cancel_left₀ hp.ne' _).symm
    _ < exp (D * loss v p) * exp (-(W + D * loss v p)) :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hf hl (by positivity) (exp_pos _)
    _ = _ := by rw [← exp_add]; congr 1; ring

end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalStep

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)

variable {A : Finset (Fin J)} {c : Fin J × Fin (D+1) → ℤ}
    {S l a n e T : ℕ}

def rowCost (B F : ℝ) (J H D C N m : ℕ) :=
  log (J*(D+1):ℕ) + (log (C * limit H D N m : ℕ) + m * log (2*B*F))

lemma row_bound (h : UnitInput v s u t B δ p r) (hF : 1 ≤ F) (hL : ∀ i, (L i:ℝ) ≤ F)
    (hH : 1 ≤ H) (hc : ∀ z, |(c z:ℝ)| ≤ C)
    (hn : radix p^(S-a)*n < N) (hm : e+k ≤ m) (w : Fin k → Fin (s-1)) :
    ∑ i ∈ A, |(Q.row hH c t j S a n e w i:ℝ)| ≤
      (J*(D+1):ℕ) * ((C * limit H D N m:ℕ) * (2*B*F)^m) := by
  have hp : 1 ≤ 2*B*F :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h.large) hF
  have ha : A.card ≤ J := (card_le_univ _).trans (Fintype.card_fin _).le
  let M : ℝ := ((D+1:ℕ):ℝ) * (↑(C * limit H D N m:ℕ):ℝ) * (2*B*F)^m
  refine (sum_le_card_nsmul _ _ M (fun i _ ↦ ?_)).trans ?_
  · refine (weights_abs_le h.coeff (packet_bound hH hc hn (by omega : e ≤ m) i)
      (Q.diff_bound hL i) j w).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (by omega)) (by positivity)
  rw [nsmul_eq_mul,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha)
    (show 0 ≤ M by have := h.large; unfold M; positivity)).trans_eq ?_
  unfold M
  ring

theorem step (h : UnitInput v s u t B δ p r) (hJ : 0 < J)
    (hF : 1 ≤ F) (hL : ∀ i, (L i:ℝ) ≤ F) (hH : 1 ≤ H) (hC : 1 ≤ C)
    (hc : ∀ z, |(c z:ℝ)| ≤ C)
    (b : Fin J) (ha : a ≤ S) (hl : a = l ∨ a = l+1)
    (hn : radix p^(S-a)*n < N) (hm : e+k ≤ m) (w : Fin k → Fin (s-1))
    {W : ℝ} (hcost : cost s u L p r l a n (rowCost B F J H D C N m) ≤ W)
    (hs : ‖Q.moment (Q.R.keep Q.field l b) (aux p S H c) t j a n e w‖ <
      exp (-(W + D * loss v p))) :
    Q.moment (Q.R.keep Q.field l b) (aux p S H c) t j a n e w = 0 := by
  by_contra he
  obtain ⟨hz,hz'⟩ := Q.clear_small h hH ha w he hs
  have hp : 1 ≤ 2*B*F :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h.large) hF
  have hi : 1 ≤ C * limit H D N m := Nat.mul_pos hC (limit_pos ..)
  have hu := Q.lower h b a n hl
    (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.mul_pos hJ (Nat.succ_pos _)))
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hi) (one_le_pow₀ hp)))
    (Q.row_bound h hF hL hH hc hn hm w) hz
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow] at hu
  have hf := hu.trans hcost
  rw [← log_lt_iff_lt_exp (norm_pos_iff.mpr hz)] at hz'
  exact (not_lt_of_ge hf) (by linarith only [hz'])

end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalWalk

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)

variable {S R : ℕ} {ρ : ℝ} {x y : Stage}

structure Move (v : FinitePlace K) (s : ℕ) (u : Fin (s-1) → K)
    (L : Fin (s-1) → ℕ) (B δ F ρ : ℝ) (p r J H D C k S : ℕ) (x y : Stage) : Prop where
  next : Next x y
  level : y.level ≤ S
  mult : y.mult ≤ k+1
  payment : ∃ (m N : ℕ) (W : ℝ), m + y.mult ≤ x.mult ∧
    W + D * loss v p + D * ρ < (x.nodes*m:ℕ) * ρ ∧
    W + D * loss v p + errorCost v p x.nodes m ≤ budget s v u B δ ∧
    ∀ i < y.nodes, let n := index p y.level i
      radix p^(S-y.level)*n < N ∧
      cost s u L p r x.level y.level n (rowCost B F J H D C N k) ≤ W

structure Schedule (v : FinitePlace K) (s : ℕ) (u : Fin (s-1) → K)
    (L : Fin (s-1) → ℕ) (B δ F ρ : ℝ) (p r J H D C k S R : ℕ) (A : ℕ → Stage) : Prop where
  size : 0 < J
  width : 1 ≤ F
  box : ∀ i, (L i:ℝ) ≤ F
  block : 1 ≤ H
  coeff : 1 ≤ C
  radius : 0 < ρ
  start : (A 0).level = 0
  mult : (A 0).mult = k+1
  count : startCount s u L B F p r J H D C (A 0).nodes k S
  move : ∀ i < R, Move v s u L B δ F ρ p r J H D C k S (A i) (A (i+1))

variable (h : UnitInput v s u t B δ p r) (hb : ∀ i, ‖Q.freq i‖ ≤ exp (-(loss v p + ρ)))
include h hb

theorem walk {A : ℕ → Stage} (hs : Schedule v s u L B δ F ρ p r J H D C k S R A) :
    ∃ (j : Fin (s-1)) (b : Fin J) (f : Fin J → ℤ[X]), t j ≠ 0 ∧
      f b ≠ 0 ∧ (∀ i, (f i).natDegree ≤ D) ∧
      Q.At b f t j (A R).level (A R).nodes (A R).mult := by
  obtain ⟨j,z,hj,hl,_,herr,hz⟩ := h.project
  obtain ⟨c,b,hc,hne,h0⟩ := Q.seed h hs.size hs.width hs.box hs.block hs.coeff hs.count j
  have hf := aux_degree p S H c
  refine ⟨j,b,_,fun he ↦ by simp [he] at hj,hne,hf,?_⟩
  obtain ⟨hJ,hF,hL,hH,hC,hρ,hst,hmu,_,hm⟩ := hs
  induction R with
  | zero =>
    rw [hst,hmu]
    exact h0
  | succ R ih =>
    have hx := ih (fun i hi ↦ hm i (by omega))
    have hy := hm R (by omega)
    by_contra hn
    obtain ⟨i,hi,e,l,w,hel,hfail⟩ := Q.fail hy.next hn
    obtain ⟨m,N,W,h1,h2,h3,h4⟩ := hy.payment
    obtain ⟨h5,h6⟩ := h4 i hi
    have hsmall := Q.bound (x := A R) (y := A (R+1)) h hj hl herr hz hρ hb hf hx h1 h2 h3 hel w i
    exact hfail (Q.step h hJ hF hL hH hC hc b hy.level
      hy.next h5 (by have := hy.mult; omega : e+l ≤ k) w h6 hsmall)

theorem impossible {A : ℕ → Stage} (hs : Schedule v s u L B δ F ρ p r J H D C k S R A)
    (he : (A R).level = Q.last+1) (hd : D < (A R).nodes*(A R).mult) : False := by
  obtain ⟨j,b,f,_,hf,hD,hv⟩ := Q.walk h hb hs
  rw [he] at hv
  exact Q.finish hf ((hD b).trans_lt hd) hv

end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalCoordinates

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)

lemma factor_character {ι E : Type} [Fintype ι] [DecidableEq ι] [Field E]
    (x : (ι → ℤ) → E) (h0 : x 0 = 1) (ha : ∀ a b, x (a+b) = x a * x b)
    (a : ι → ℤ) : x a = ∏ i, x (Pi.single i 1) ^ a i := by
  have hs (S : Finset ι) : x (∑ i ∈ S, a i • (Pi.single i 1 : ι → ℤ)) =
      ∏ i ∈ S, x (Pi.single i 1) ^ a i := by
    induction S using Finset.induction_on with
    | empty => simp [h0]
    | @insert i S hi ih => rw [sum_insert hi,prod_insert hi,ha,xsmul x h0 ha,ih]
  rw [← hs]
  congr 1
  ext j
  simp [Pi.single_apply]

theorem coordinates (h : UnitInput v s u t B δ p r) (l : ℕ) :
    ∃ (E : IntermediateField K (Kv v)) (_ : FiniteDimensional K E) (w : Fin (s-1) → E),
      (∀ i, w i ≠ 0) ∧ Independent w ∧
      ∀ i, Q.R.X l i = E.val (∏ k, w k ^ diff Q.a Q.o i k) := by
  let y := rescale (normQ v - 1) (logs (s := s) v p r u)
  let z := fun a ↦ frequency a y / (radix p:Kv v)^l
  let f := fun a ↦ expKv (z a)
  have hz (a) : ‖z a‖ ≤ rad v p :=
    (divided_norm h.config _ _).trans_le (frequency_le (exp_pos _).le h.rad _)
  have h0 : f 0 = 1 := by
    have he := h.config.exp_nat (hz 0) 0
    simp only [Nat.cast_zero,zero_mul,pow_zero] at he
    simp [f,z,frequency,he]
  have hadd (a b) : f (a+b) = f a * f b := by
    have he : z (a+b) = z a + z b := by simp [z,frequency,add_mul,sum_add_distrib,add_div]
    rw [show f (a+b) = _ from congrArg expKv he,h.config.exp_add (hz a) (hz b)]
  let x (i : Fin (s-1)) := f (Pi.single i 1)
  let T := (normQ v-1)*radix p^l
  have ht : 0 < T := Nat.mul_pos (Nat.sub_pos_of_lt (normQ_gt v)) (pow_pos (prime p).pos _)
  have hp : 0 < liftExp v p r :=
    Nat.mul_pos (Nat.sub_pos_of_lt (normQ_gt v)) (pow_pos h.config.prime.pos _)
  have hx (i) : x i ^ T = algebraMap K (Kv v) ((u i) ^ liftExp v p r) := by
    have he : frequency (Pi.single i 1) y = y i := by
      simp [frequency,Pi.single_apply]
    have hT : (T:Kv v) ≠ 0 := by let := completion_charZero v; exact Nat.cast_ne_zero.mpr ht.ne'
    have hm : (T:Kv v) * z (Pi.single i 1) = localLog v p r (u i) := by
      rw [show z _ = _ from congrArg (· / (radix p:Kv v)^l) he]
      unfold y rescale logs
      rw [localUnit_eq v (h.unit i),div_div,← Nat.cast_pow,← Nat.cast_mul]
      exact mul_div_cancel₀ _ hT
    unfold x f
    rw [← h.config.exp_nat (hz _) T,hm,
      h.config.exp_log h.margin (h.unit i)]
    rfl
  let A : IntermediateField K (Kv v) := ⊥
  have : FiniteDimensional K A := inferInstanceAs (FiniteDimensional K (⊥ : IntermediateField K (Kv v)))
  obtain ⟨E,_,hE,_,he⟩ := adjoin_list A ht x univ (fun i ↦ by rw [hx]; exact A.algebraMap_mem _)
  let w (i) : E := ⟨x i,he i (mem_univ _)⟩
  have hw (a : Fin (s-1) → ℤ) : E.val (∏ k, w k ^ a k) = f a := by
    rw [factor_character f h0 hadd a,map_prod]
    simp only [map_zpow₀]
    rfl
  refine ⟨E,hE,w,fun i hi ↦ ?_,fun a ha ↦ ?_,fun i ↦ (Q.formula l i).trans (hw (diff Q.a Q.o i)).symm⟩
  · have hu : x i ^ T ≠ 0 := by
      rw [hx]; exact (map_ne_zero _).mpr (pow_ne_zero _ (h.nonzero i))
    apply hu
    change E.val (w i) ^ T = 0
    rw [hi,map_zero,zero_pow ht.ne']
  have hu : (∏ i, u i ^ a i)^liftExp v p r = 1 := by
    apply (algebraMap K (Kv v)).injective
    have h1 := congrArg (fun g : E ↦ E.val g ^ T) ha
    simp only [map_prod,map_zpow₀,map_one,one_pow,← Finset.prod_pow] at h1
    simp only [map_prod,map_zpow₀,map_pow,map_one,← Finset.prod_pow]
    refine Eq.trans (prod_congr rfl fun i _ ↦ ?_) h1
    change _ = (x i ^ a i)^T
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,
      ← zpow_natCast (x i ^ a i),← zpow_mul,mul_comm (a i),zpow_mul,zpow_natCast,hx,map_pow]
  by_contra hne
  exact monomial_not_root h.indep hne _ hp hu

end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalObstruction

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)

variable {S : ℕ} {A : Finset (Fin J)} {f : Fin J → ℤ[X]}
    {X Y : ℕ → ℕ}

lemma restore_integer {E : IntermediateField K (Kv v)}
    {w : Fin (s-1) → E} (hw : ∀ i, Q.R.X S i = E.val (∏ k, w k ^ diff Q.a Q.o i k))
    (hv : Vanish Q.R A (dilate (radix p^S) f) (diff Q.a Q.o) t j S n m) :
    Mixed w A f (diff Q.a Q.o) t j 1 n m := by
  let := completion_charZero v
  intro e he k hk d
  have ht := hv e he k hk d
  have hp : (↑(radix p^S:ℕ):Kv v) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_pos (prime p).pos _).ne'
  have hs : (↑(radix p^S:ℕ):Kv v) * pt (Kv v) (radix p) S n = (n:Kv v) := by
    simpa using scale_pt (E := Kv v) p n (le_refl S)
  apply E.val.injective
  apply mul_left_cancel₀ (pow_ne_zero e hp)
  simp only [map_sum,map_mul,map_zero,mul_zero,mul_sum]
  refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) ht
  simp only [dilate_poly,hs,poly_nat,atNode,node,one_mul,hw,map_mul,
    map_pow,map_prod,map_zpow₀,map_intCast]
  ring! 

theorem lattice (h : UnitInput v s u t B δ p r) (hj : t j ≠ 0) {b : Fin J}
    (hf : f b ≠ 0) (hD : ∀ i, (f i).natDegree ≤ D)
    (hs : MixedSchedule L D X Y N m)
    (hv : ∀ n < N, Vanish Q.R (Q.R.keep Q.field S b) (dilate (radix p^S) f)
      (diff Q.a Q.o) t j S n m) : MixedBound t L D X Y := by
  obtain ⟨E,hE,w,hw,hi,he⟩ := Q.coordinates h S
  let : NumberField E := NumberField.of_module_finite K E
  let A := Q.R.keep Q.field S b
  let g (z : ↥A × Unit) := f z.1
  let a (i : ↥A) := Q.a i
  have ha : Function.Injective a := Q.inj.comp Subtype.val_injective
  have hne : ∃ i, collapse g i ≠ 0 :=
    ⟨⟨b,Q.R.anchor Q.field S b⟩,by simpa [collapse,g]⟩
  refine mixed_obstruction hw hi (by decide : 0 < 1) hj ha
    (fun i ↦ Q.box i) (fun z ↦ hD _) hne hs (fun i ↦ Q.o i) ?_
  intro n hn e hi k hk d
  have h1 := Q.restore_integer he (hv n hn) e hi k hk d
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  rw [← sum_attach] at h1
  exact h1

end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalFinal

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)

variable {S R : ℕ} {ρ : ℝ} {x y : Stage}

variable (h : UnitInput v s u t B δ p r) (hb : ∀ i, ‖Q.freq i‖ ≤ exp (-(loss v p + ρ)))
include h hb

theorem reach {A : ℕ → Stage} (hs : Schedule v s u L B δ F ρ p r J H D C k S R A) :
    ∃ (j : Fin (s-1)) (z : Fin (s-1) → Kv v) (b : Fin J) (c : Fin J × Fin (D+1) → ℤ), ‖(t j:Kv v)‖ = 1 ∧ (∑ i, (t i:Kv v) * z i = 0) ∧
      (∀ i, ‖logs (s := s) v p r u i - z i‖ ≤ ‖form v p r u t‖) ∧
      (∀ i, ‖z i‖ ≤ rad v p) ∧
      (∀ z, |(c z:ℝ)| ≤ C) ∧ aux p S H c b ≠ 0 ∧
      Q.At b (aux p S H c) t j (A R).level (A R).nodes (A R).mult := by
  obtain ⟨j,z,hj,hl,_,herr,hz⟩ := h.project
  obtain ⟨c,b,hc,hne,h0⟩ := Q.seed h hs.size hs.width hs.box hs.block hs.coeff hs.count j
  have hf := aux_degree p S H c
  refine ⟨j,z,b,c,hj,hl,herr,hz,hc,hne,?_⟩
  obtain ⟨hJ,hF,hL,hH,hC,hρ,hst,hmu,_,hm⟩ := hs
  induction R with
  | zero =>
    rw [hst,hmu]
    exact h0
  | succ R ih =>
    have hx := ih (fun i hi ↦ hm i (by omega))
    have hy := hm R (by omega)
    by_contra hn
    obtain ⟨i,hi,e,l,w,hel,hfail⟩ := Q.fail hy.next hn
    obtain ⟨m,N,W,h1,h2,h3,h4⟩ := hy.payment
    obtain ⟨h5,h6⟩ := h4 i hi
    have hsmall := Q.bound (x := A R) (y := A (R+1)) h hj hl herr hz hρ hb hf hx h1 h2 h3 hel w i
    exact hfail (Q.step h hJ hF hL hH hC hc b hy.level
      hy.next h5 (by have := hy.mult; omega : e+l ≤ k) w h6 hsmall)

theorem obstruction {A : ℕ → Stage} (hs : Schedule v s u L B δ F ρ p r J H D C k S R A)
    (he : (A R).level = S)
    (hlast : Move v s u L B δ F ρ p r J H D C k S (A R) ⟨S,N,m⟩)
    {X Y : ℕ → ℕ} (hsched : MixedSchedule L D X Y N m) :
    MixedBound t L D X Y := by
  obtain ⟨j,z,b,c,hj,hl,herr,hz,hc,hne,hx⟩ := Q.reach h hb hs
  have hn : packet H c b ≠ 0 := by
    intro h0
    apply hne
    simp [aux,dilate,h0]
  refine Q.lattice (S := S) (j := j) h (fun e ↦ by simp [e] at hj) hn (packet_degree H c) hsched ?_
  obtain ⟨m',N',W,h1,h2,h3,h4⟩ := hlast.payment
  change m' + m ≤ (A R).mult at h1
  intro i hi e hei l hel w
  obtain ⟨h5,h6⟩ := h4 i hi
  have hle : i ≤ index p S i := by
    unfold index
    split
    · exact le_rfl
    exact (Nat.le_mul_of_pos_left _ (prime p).pos).trans (by omega)
  have h7 : radix p^(S-S)*i < N' := (Nat.mul_le_mul_left _ hle).trans_lt h5
  have h8 : cost s u L p r (A R).level S i (rowCost B F J H D C N' k) ≤ W := by
    refine le_trans ?_ h6
    unfold cost
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hle)) (boxCost_nonneg ..)) (by positivity))) (by positivity)
  have hf := aux_degree p S H c
  have ha := Q.upper h hj hl herr hz hs.radius (fun i _ ↦ hb i) (diff_degree (e := e) hf w)
    (fun a ha ↦ Q.descend ((hx a ha).diff e w) (by omega)) h2 h3 S i
  have hm : m ≤ k+1 := hlast.mult
  have hv := Q.step h hs.size hs.width hs.box hs.block hs.coeff hc b le_rfl
    (Or.inl he.symm) h7 (by omega : e+l ≤ k) w h8 ha
  rw [he] at hv
  refine Eq.trans (sum_congr rfl fun a _ ↦ ?_) hv
  simp only [poly_diff,zero_add,Nat.choose_zero_right,Nat.cast_one,one_mul,aux]
  ring
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalDescent

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}

variable {ν : ℕ} {l : Fin ν → Fin (s-1) → ℤ}

lemma scale_U (s d q : ℕ) (V B δ : ℝ) {F : ℝ} (hF : 0 < F) :
    U s d q V B (δ/F) = U s d q (F*V) B δ / F := by
  rw [U,U,eq_div_iff hF.ne',mul_assoc,mul_comm _ F,mul_max_of_nonneg _ _ hF.le]
  have he : P s d (F*V) = F * P s d V := by unfold P; ring
  rw [mainTerm,mainTerm,he,div_div_eq_mul_div,← mul_assoc F,
    show M s d q * P s d V * F = M s d q * (F * P s d V) by ring,
    show F * (δ / F * B / J s d) = δ * B / J s d by field_simp]


theorem UnitFailure.smaller (h : UnitFailure v s u b z B δ)
    (hν : 1 ≤ ν) (hn : ν < s-1)
    (hl : LinearIndependent ℤ l) (hs : b ∈ Submodule.span ℤ (Set.range l))
    (hm : ∀ f : Fin ν ↪ Fin (s-1), unitFactor s (Module.finrank ℚ K) * (weight (s := s) u f * minor l f) ≤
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
  let G := unitFactor s d
  have hG : 1 ≤ G := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (show 1 ≤ 2*(d:ℝ) by have : (1:ℝ) ≤ d := (by exact_mod_cast hd); linarith))
  have hG' : 0 < G := zero_lt_one.trans_le hG
  have hw0 : (((s-1:ℕ):ℝ)*ν)^ν * (minor l f * ∏ i, ht u (f i)) ≤ allowance s d ν V / G := by
    rw [le_div_iff₀ hG']
    simpa only [weight,mul_comm,mul_left_comm,mul_assoc] using hm f
  have hw := hw0.trans (div_le_self (show 0 ≤ allowance s d ν V by unfold allowance; positivity) hG)
  rw [Fintype.card_fin] at hr
  have hr' := hr.mono hw (jump_exponents hν hn hd hV (zero_le_one.trans h.large)
    (abs_nonneg _) hlow hw)
  have hw' : 0 < ∏ i, logHeight₁ (powers u a i) := prod_pos
    (fun i _ ↦ ht_pos hr'.nonzero hr'.indep i)
  let W := ∏ i, logHeight₁ (powers u a i)
  have hw2 : G * W ≤ allowance s d ν V := by
    rw [mul_comm]
    exact (le_div_iff₀ hG').mp (hr.height.trans hw0)
  have he := jump_budget (m := ν+1) (k := s-1-ν) (by omega) (by omega) (by omega : ν+1+(s-1-ν) = s)
    hd (normQ_gt v) h.pos h.small hV (mul_pos hG' hw') hw2 h.large hR
  have hv : v (∏ i, u i ^ b i) = 1 := by simp [map_prod,map_zpow₀,h.unit]
  obtain ⟨hz,hne,hlt⟩ := hr'.transfer v h.indep h.active hv h.root
  have hp := div_pos h.pos hF'
  refine ⟨_,_,_,_,_,by omega,hr'.nonzero,hr'.indep,hz,
    one_le_mul_of_one_le_of_one_le hF h.large,hr'.coeff,hne,div_pos hp hG',
    ((div_le_self hp.le hG).trans (div_le_self h.pos.le hF)).trans h.small,?_⟩
  rw [scale_U _ _ _ _ _ _ hG']
  exact (div_le_div_of_nonneg_right he hG'.le).trans_lt (h.fail.trans_le hlt)
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalCritical

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}

lemma UnitFailure.with_factor (h : UnitFailure v s u b z B δ) :
    ∃ t p r g, UnitInput v s u t B δ p r ∧ ∀ i, b i = t i * (g:ℤ) := by
  have hs := h.size
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨g,t,hg,hgB,ht,htB,he⟩ := primitive_factor h.bounded h.active
  obtain ⟨p,hp,hvp,f,hf,hqf⟩ := residue_prime v
  obtain ⟨r,hr2,hr'⟩ := choose_depth (show 0 < 2 * Module.finrank ℚ K by omega) hp
  have hr : Module.finrank ℚ K < p^r * (p-1) := by omega
  have hpq : p ≤ normQ v := by rw [hqf]; exact Nat.le_self_pow hf.ne' _
  have D : Depth v p r := ⟨hp,hvp,hpq,hr⟩
  refine ⟨t,p,r,g,⟨hs,h.unit,h.nonzero,h.indep,ht,h.large,htB,h.pos,h.small,D,
    ⟨f,hf,hqf⟩,hr2,by omega,?_⟩,he⟩
  let x := ∏ i, u i ^ t i
  have hx := monomial_not_root h.indep ht.ne
  have hunit : v x = 1 := by simp [x,map_prod,map_zpow₀,h.unit]
  have hq := normQ_gt v
  have hh := (unit_margin (by omega : 2 ≤ s) hd hq h.large h.pos h.small
    (prod_control (s := s) h.nonzero h.indep).1).2
  have hfail := h.fail
  rw [prod_factor u he,zpow_natCast] at hfail
  have hnear : v (1-z*x^g) < 1 := by
    by_contra! hbad
    exact hfail.not_ge ((neg_nonpos.mpr (log_nonneg hbad)).trans
      ((mul_nonneg (Nat.cast_nonneg _) (logQ_pos v).le).trans hh))
  have hle := hfail.trans_le ((reduce_to_power v hx h.root hg hgB hnear hp hvp hpq hr).resolve_left
    (not_le.mpr (hh.trans_lt hfail)))
  have hm : 0 < (normQ v-1) * p^r := Nat.mul_pos (Nat.sub_pos_of_lt hq) (pow_pos hp.pos _)
  rw [form_norm v D h.nonzero hunit,liftExp,← log_lt_iff_lt_exp
    (((FinitePlace.pos_iff (w := v)).mpr (sub_ne_zero.mpr (hx _ hm).symm)))]
  unfold unitMargin
  linarith only [hle]

structure Core (v : FinitePlace K) (s : ℕ) (u : Fin (s-1) → K)
    (t : Fin (s-1) → ℤ) (B δ : ℝ) (p r : ℕ) : Prop extends UnitInput v s u t B δ p r where
  wide : ∀ ν, 1 ≤ ν → ν ≤ s-1 → ∀ l : Fin ν → Fin (s-1) → ℤ,
    LinearIndependent ℤ l → t ∈ Submodule.span ℤ (Set.range l) →
    ∃ f : Fin ν ↪ Fin (s-1), (∏ i, logHeight₁ (u i)) ≤
      unitFactor s (Module.finrank ℚ K) * (weight (s := s) u f * minor l f)

theorem Counter.core (h : Counter v s) :
    ∃ n ≤ s, ∃ w t B δ p r, Core v n w t B δ p r := by
  obtain ⟨m,hm,w,c,ξ,L,δ',hh⟩ := least_failure h
  obtain ⟨n,hn,u,b,z,B,δ,hf⟩ := Counter.to_units (v := v) (s := m)
    ⟨w,c,ξ,L,δ',hh.toViolation⟩
  obtain ⟨t,p,r,g,hi,hg⟩ := hf.with_factor
  refine ⟨n,hn.trans hm,u,t,B,δ,p,r,hi,?_⟩
  intro ν hν hsize l hl ht
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hd' : (1:ℝ) ≤ Module.finrank ℚ K := Nat.one_le_cast.mpr hd
  have hV : 0 < ∏ i, logHeight₁ (u i) := prod_pos fun i _ ↦ ht_pos hi.nonzero hi.indep _
  rcases hsize.eq_or_lt with hsize | hsize
  · subst ν
    obtain ⟨f,hdet⟩ := Matveev.Zero.exists_minor l hl
    have hb := (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective,rfl⟩
    have he : ∏ k, Short.ht u (f k) = ∏ i, logHeight₁ (u i) :=
      (Equiv.ofBijective f hb).prod_comp (Short.ht u)
    refine ⟨f,?_⟩
    rw [weight,he,minor_eq]
    have hmr : (1:ℝ) ≤ ((n-1:ℕ):ℝ) := Nat.one_le_cast.mpr hν
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (show 1 ≤ unitFactor n (Module.finrank ℚ K) from
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith))))
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hdet)))
    exact le_mul_of_one_le_left hV.le (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hmr hmr))
  by_contra! hbad
  apply hh.minimal (ν+1) (by omega)
  apply hf.smaller hν hsize hl
  · have he : b = (g:ℤ) • t := funext fun i ↦ (hg i).trans (mul_comm _ _)
    rw [he]
    exact Submodule.smul_mem _ _ ht
  intro f
  exact (hbad f).le.trans (le_mul_of_one_le_left hV.le (one_le_pow₀
    (by nlinarith : 1 ≤ 128*(Module.finrank ℚ K:ℝ)^2)))
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalWidth

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)

def vol (s : ℕ) (u : Fin (s-1) → K) := ∏ i, logHeight₁ (u i)

def mass (s d : ℕ) := unitFactor s d * ((s:ℝ)*s)^s

structure Width (s : ℕ) (u : Fin (s-1) → K) (L : Fin (s-1) → ℕ)
    (D X Y : ℕ) (G Z E : ℝ) : Prop where
  size : 4 ≤ s
  side : 1 ≤ G
  block : 1 ≤ Z
  large : 1 ≤ E
  pos : 0 < vol s u
  mult : 0 < Y
  length : ∀ i, (L i:ℝ) ≤ G*Y
  weighted : ∀ i, logHeight₁ (u i) * (L i:ℝ) ≤ G*Y
  degree : (D:ℝ) ≤ G*Y*Z
  bound : (Y:ℝ) ≤ E * vol s u
  nodes : ((s:ℝ)^s)^2 * mass s (Module.finrank ℚ K) * G^s * Z * E < X

lemma choose_power (y i : ℕ) : y^i ≤ i.factorial * (y+i).choose i := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose,Nat.ascFactorial_eq_prod_range]
  simpa using prod_le_prod₀ (s := range i) (f := fun _ ↦ y) (g := fun z ↦ y+1+z)
    (fun _ _ ↦ Nat.zero_le _) (fun _ _ ↦ by omega)

namespace Width
variable {X Y i : ℕ} {G E Z : ℝ} (h : Width s u L D X Y G Z E)
include h
lemma s_ge : (1:ℝ) ≤ s := Nat.one_le_cast.mpr (by have := h.size; omega)

lemma factorial (hi : i ≤ s) : (i.factorial:ℝ) ≤ (s:ℝ)^s := by
  exact (Nat.cast_le.mpr (Nat.factorial_le_pow i)).trans (by
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hi) _).trans
      (pow_le_pow_right₀ h.s_ge hi))

lemma mass_ge : 1 ≤ mass s (Module.finrank ℚ K) := by
  have hd : (1:ℝ) ≤ Module.finrank ℚ K := Nat.one_le_cast.mpr Module.finrank_pos
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith)))
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h.s_ge h.s_ge))

lemma big (hi : i ≤ s) :
    (s:ℝ)^s * mass s (Module.finrank ℚ K) * G^s * Z * E * Y^i <
      ((X+1)*(Y+i).choose i:ℕ) := by
  have hs := h.s_ge
  have hg := h.side
  have hz := h.block
  have he := h.large
  have hm := h.mass_ge
  have hy := h.mult
  have h1 : (Y:ℝ)^i ≤ (s:ℝ)^s * (Y+i).choose i := by
    have h2 := Nat.cast_le (α := ℝ) |>.mpr (choose_power Y i)
    rw [Nat.cast_pow,Nat.cast_mul] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (h.factorial hi) (by positivity))
  have hc : 0 < (↑((Y+i).choose i):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_lt ?_
  have h2 := mul_lt_mul_of_pos_right (h.nodes.trans_le
    (Nat.cast_le.mpr (Nat.le_succ _))) hc
  linarith only [h2]

lemma side_prod {ι : Type} (A : Finset ι) (f : ι → ℝ) (hi : A.card ≤ s)
    (hf : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ G*Y) :
    ∏ i ∈ A, f i ≤ G^s * Y^A.card := by
  refine (prod_le_prod₀ (fun i _ ↦ hf i) (fun i _ ↦ hu i)).trans ?_
  rw [prod_const,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.side hi) (by positivity)
end Width

end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalTransverse

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Width
variable {X Y i : ℕ} {G E Z : ℝ} (h : Width s u L D X Y G Z E)
include h

lemma huge (hi : i ≤ s) :
    (s:ℝ)^s * (G^s * Y^i * Z) <
      ((X+1)*(Y+i).choose i:ℕ) := by
  refine lt_of_le_of_lt ?_ (h.big hi)
  have hg := h.side
  have hz := h.block
  have hu := one_le_mul_of_one_le_of_one_le h.mass_ge h.large
  exact (le_mul_of_one_le_right (by positivity) hu).trans_eq (by ring)

lemma proper (A : Finset (Option (Fin (s-1)))) (hi : A.card ≤ s) :
    A.card.factorial * ∏ i ∈ A, extDeg L D i <
      (X+1)*(Y+A.card).choose A.card := by
  have hg := h.side
  have hz := h.block
  have hu (i) : (extDeg L D i:ℝ) ≤ G*Y*(if i = none then Z else 1) := by
    cases i with
    | none => simpa [extDeg] using h.degree
    | some a => simpa [extDeg] using h.length a
  have hp := prod_le_prod₀ (s := A) (fun i _ ↦ Nat.cast_nonneg (extDeg L D i)) (fun i _ ↦ hu i)
  rw [prod_mul_distrib,prod_const,mul_pow,prod_ite_eq' A none] at hp
  have he : (if none ∈ A then Z else 1) ≤ Z := by split <;> first | exact le_rfl | assumption
  have hb := hp.trans (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg hi)
    (by positivity)) he (by split <;> positivity) (by positivity))
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_prod]
  exact (mul_le_mul (h.factorial hi) hb (by positivity) (by positivity)).trans_lt (h.huge hi)

lemma full :
    s.factorial * (D * ∏ i, L i) < (X+1)*(Y+(s-1)).choose (s-1) := by
  have hg := h.side
  have hz := h.block
  have hv := h.pos
  have hs := h.size
  have hp := prod_le_prod₀ (s := univ)
    (fun i _ ↦ mul_nonneg (zero_le_logHeight₁ (u i)) (Nat.cast_nonneg (L i)))
    (fun i _ ↦ h.weighted i)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_pow] at hp
  have hh := mul_le_mul h.degree hp (mul_nonneg hv.le (by positivity)) (by positivity)
  have hg' : G^(s-1)*G = G^s := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hq : (D:ℝ) * ∏ i, (L i:ℝ) ≤ G^s * Y^(s-1) * Z * E := by
    apply le_of_mul_le_mul_right _ hv
    calc
      _ ≤ G * Y * Z * (G^(s-1) * (Y:ℝ)^(s-1)) := by unfold vol; linarith only [hh]
      _ = G^s * (Y:ℝ)^(s-1) * Z * Y := by rw [← hg']; ring
      _ ≤ _ := by rw [mul_assoc _ E]; exact mul_le_mul_of_nonneg_left h.bound (by positivity)
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_prod]
  refine (mul_le_mul (h.factorial le_rfl) hq (by positivity) (by positivity)).trans_lt ?_
  refine lt_of_le_of_lt ?_ (h.big (Nat.sub_le s 1))
  have := h.large
  exact (le_mul_of_one_le_right (by positivity) h.mass_ge).trans_eq (by ring)

lemma schedule (hx : s*X < N) (hy : s*Y < m) :
    MixedSchedule L D (fun _ ↦ X) (fun _ ↦ Y) N m := by
  have hs := h.size
  refine ⟨fun _ _ ↦ le_rfl,fun _ _ ↦ le_rfl,?_,?_,?_⟩
  · simpa [Nat.sub_add_cancel (show 1 ≤ s by omega)] using hx
  · simpa [Nat.sub_add_cancel (show 1 ≤ s by omega)] using hy
  intro i hi A ha
  rw [Fintype.card_fin] at hi ⊢
  split
  next he =>
    subst i
    have hu : A = univ := eq_univ_of_card A (by simp [ha])
    subst A
    rw [Fintype.prod_option]
    simp only [extDeg,Nat.add_sub_cancel,Nat.sub_add_cancel (by omega : 1 ≤ s)]
    exact h.full
  next =>
    simp only [Nat.sub_zero,add_assoc]
    have ht := h.proper A (by omega)
    rw [ha] at ht
    exact ht
end Width

end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalMinor

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Width
variable {X Y i : ℕ} {G E Z : ℝ} (h : Width s u L D X Y G Z E)
include h

open Matveev
lemma minor_size {ν : ℕ} (hν : 1 ≤ ν) (hn : ν ≤ s-1) (e : Prop)
    [Decidable e] (f : Fin ν ↪ Fin (s-1)) :
    let j := Zero.codim ν e
    unitFactor s (Module.finrank ℚ K) * weight (s := s) u f *
      (↑(j.factorial * ((if e then D else 1) * ∏ i, L (f i)):ℕ):ℝ) <
      vol s u * (↑((X+1)*(Y+(j-1)).choose (j-1):ℕ):ℝ) := by
  dsimp only
  let j := Zero.codim ν e
  have hj : j = ν + if e then 1 else 0 := by by_cases he : e <;> simp [j,Zero.codim,he]
  have hj' : j ≤ s := by split at hj <;> omega
  have hjp : 0 < j := by omega
  have hs := h.s_ge
  have hg := h.side
  have hz := h.block
  have hv := h.pos
  have hd := unitFactor_pos s (show 0 < Module.finrank ℚ K from Module.finrank_pos)
  have hp := prod_le_prod₀ (s := univ)
    (fun i _ ↦ mul_nonneg (zero_le_logHeight₁ (u (f i))) (Nat.cast_nonneg (L (f i))))
    (fun i _ ↦ h.weighted (f i))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_pow] at hp
  have hh : (↑(if e then D else 1:ℕ):ℝ) * G^ν * (Y:ℝ)^ν ≤ G^j * (Y:ℝ)^j * Z := by
    rw [hj]
    split
    · simp only [pow_succ]
      linarith only [mul_le_mul_of_nonneg_right h.degree
        (by positivity : 0 ≤ G^ν * (Y:ℝ)^ν)]
    · simp only [Nat.cast_one,add_zero,one_mul]
      exact le_mul_of_one_le_right (by positivity) hz
  have hh' : (↑(if e then D else 1:ℕ):ℝ) * ((∏ i, logHeight₁ (u (f i))) *
      ∏ i, (L (f i):ℝ)) ≤ G^s * (Y:ℝ)^(j-1) * Z * (E * vol s u) := by
    refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
    rw [← mul_assoc]
    refine hh.trans ?_
    rw [show (Y:ℝ)^j = (Y:ℝ)^(j-1)*Y by rw [← pow_succ,Nat.sub_add_cancel hjp]]
    rw [← mul_assoc,mul_right_comm _ (Y:ℝ)]
    exact mul_le_mul (by gcongr) h.bound (by positivity) (by positivity)
  have ha : (((s-1:ℕ):ℝ)*ν)^ν ≤ ((s:ℝ)*s)^s := by
    refine le_trans ?_ (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hs hs)
      (show ν ≤ s by omega))
    gcongr <;> omega
  have ht := mul_le_mul (mul_le_mul_of_nonneg_left ha hd.le)
    (mul_le_mul (h.factorial hj') hh'
      (by have := prod_nonneg (s := univ) (fun i _ ↦ zero_le_logHeight₁ (u (f i))); positivity)
      (by positivity)) (by have := prod_nonneg (s := univ) (fun i _ ↦ zero_le_logHeight₁ (u (f i))); positivity) (by positivity)
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (h.big (i := j-1) (by omega)) hv)
  simp only [weight,Short.ht,Nat.cast_mul,Nat.cast_prod,mass]
  unfold j at *
  linarith only [ht]

theorem exclude (hc : Core v s u t B δ p r) :
    ¬ MixedBound t L D (fun _ ↦ X) (fun _ ↦ Y) := by
  classical
  rintro ⟨ν,e,l,hν,hn,hl,ht,hm⟩
  rw [Fintype.card_fin] at hn
  obtain ⟨f,hf⟩ := hc.wide ν hν hn l hl ht
  let j := Zero.codim ν e
  let A := (X+1)*(Y+(j-1)).choose (j-1)
  have hm' := Nat.cast_le (α := ℝ) |>.mpr (hm f)
  rw [Nat.cast_mul,← minor_eq] at hm'
  have hw : 0 ≤ weight (s := s) u f :=
    mul_nonneg (by positivity) (prod_nonneg fun _ _ ↦ zero_le_logHeight₁ _)
  have hu := unitFactor_pos s (show 0 < Module.finrank ℚ K from Module.finrank_pos)
  have hh := mul_le_mul_of_nonneg_left hm' (mul_nonneg hu.le hw)
  apply (h.minor_size hν hn e f).not_ge
  refine (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg A)).trans ?_
  exact le_trans (le_of_eq (by ring)) hh
end Width

end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
