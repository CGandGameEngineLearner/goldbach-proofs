import Conjectures.TriangleLogSaving.Is5.Z02Dyadic
import Conjectures.TriangleLogSaving.Is6
import Conjectures.TriangleLogSaving.Fb10.GrhPrimes

section PartMangoldt
noncomputable section
namespace Swing
open Shape Finset IntegerGenerator
open scoped Classical ArithmeticFunction.vonMangoldt
variable {R : ℕ → Bool} {p N n : ℕ}

def primes (p : ℕ) : Bool := decide p.Prime
lemma prime_sum (n : ℕ) : (∑ m ∈ Icc 1 n, L primes m) = ∑ m ∈ Icc 1 n, Λ m := by
  apply sub_eq_zero.mp
  rw [discrepancies]
  simp [bases,indicator,primes]
lemma prime_eq (hn : 1 ≤ n) : L primes n = Λ n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have h := prime_sum (m+1)
  rw [sum_Icc_succ_top hn,sum_Icc_succ_top hn,prime_sum] at h
  exact add_left_cancel h

lemma L_break (R : ℕ → Bool) (hn : 1 ≤ n) :
    L (generators R) n = Λ n - L R n + 2*L (added R) n := by
  rw [←prime_eq hn,L,L,L,L,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime <;> cases h : R p <;>
    simp [primes,generators,h,hp,added] <;> split <;> ring

lemma L_nn (R : ℕ → Bool) (n : ℕ) : 0 ≤ L R n :=
  sum_nonneg fun p _ => by split;exact Real.log_natCast_nonneg _;exact le_rfl
lemma L_add_le (R : ℕ → Bool) (n : ℕ) : L (added R) n ≤ L R n := by
  refine sum_le_sum fun p _ => ?_
  by_cases hp : p.Prime
  · simp only [added,hp,not_true_eq_false,and_false,decide_false,Bool.false_eq_true,false_and,
      ↓reduceIte]
    split;exact Real.log_natCast_nonneg _;exact le_rfl
  simp [added,hp]

def mass (R : ℕ → Bool) (N : ℕ) := ∑ n ∈ Icc 1 N, L R n
lemma mass_eq (R : ℕ → Bool) (N : ℕ) :
    mass R N = ∑ p ∈ sectionAt R N, (Nat.log p N:ℝ) * Real.log p := by
  rw [mass,Lsum,sectionAt,sum_filter]
  exact sum_congr rfl fun p _ => by cases h : R p <;> simp [indicator,h]
lemma mass_upper (R : ℕ → Bool) (N : ℕ) :
    mass R N ≤ (sectionAt R N).card * Real.log N := by
  rw [mass_eq,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun p hp => ?_
  have ⟨h1,h2,_⟩ := mem_section.mp hp
  have he := log_mono_nat (Nat.pow_log_le_self p (show N ≠ 0 by omega))
  rwa [Nat.cast_pow,Real.log_pow] at he
lemma mass_lower (R : ℕ → Bool) (N : ℕ) :
    (sectionAt R N).card * Real.log 2 ≤ mass R N := by
  rw [mass_eq,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun p hp => ?_
  have ⟨h1,h2,_⟩ := mem_section.mp hp
  have hx : 1 ≤ Nat.log p N := Nat.le_log_of_pow_le h1 (by simpa using h2)
  have ht : Real.log 2 ≤ Real.log p := by simpa using log_mono_nat h1
  simpa only [one_mul] using mul_le_mul (show (1:ℝ) ≤ Nat.log p N by exact_mod_cast hx) ht
    (by positivity) (Nat.cast_nonneg _)
end Swing
end
end PartMangoldt

section PartExpand
noncomputable section
namespace Swing
open Shape Finset IntegerGenerator
open scoped Classical ArithmeticFunction.vonMangoldt

def bil (f g : ℕ → ℝ) (N : ℕ) :=
  ∑ a ∈ Icc 1 N, f a * ∑ b ∈ Icc 1 (N-a), g b
def center (n : ℕ) := Λ n - 1
def move (R : ℕ → Bool) (n : ℕ) := 2 * L (added R) n - L R n
def change (R : ℕ → Bool) (N : ℕ) :=
  triangle (L (generators R)) (L (generators R)) N - triangle Λ Λ N

lemma bil_symm (f g : ℕ → ℝ) (N : ℕ) : bil f g N = bil g f N := by
  simpa only [triangle,add_sub_cancel_right,bil] using
    symmetry (fun n => f n + 1) (fun n => g n + 1) N
lemma move_abs (R : ℕ → Bool) (n : ℕ) : |move R n| ≤ L R n := by
  rw [move,abs_le]
  constructor <;> linarith [L_add_le R n,L_nn (added R) n]
lemma center_eq (R : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    L (generators R) n-1 = center n + move R n := by
  rw [L_break R hn,center,move];ring

lemma change_eq (R : ℕ → Bool) (N : ℕ) :
    change R N = bil (move R) (move R) N + 2*bil (move R) center N := by
  have he : 2*bil (move R) center N = bil (move R) center N + bil center (move R) N := by
    rw [two_mul,bil_symm center]
  rw [he]
  simp only [change,triangle,bil,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [center_eq R (mem_Icc.mp ha).1]
  have hh : (∑ b ∈ Icc 1 (N-a), (L (generators R) b-1)) =
      (∑ b ∈ Icc 1 (N-a), center b) + ∑ b ∈ Icc 1 (N-a), move R b := by
    rw [←sum_add_distrib];exact sum_congr rfl fun _ hb => center_eq R (mem_Icc.mp hb).1
  rw [hh]
  unfold center
  ring
lemma move_eq (R : ℕ → Bool) (N : ℕ) :
    bil (move R) (move R) N = bil (L R) (L R) N -
      4 * bil (L R) (L (added R)) N + 4 * bil (L (added R)) (L (added R)) N := by
  have he : 4 * bil (L R) (L (added R)) N =
      2 * bil (L R) (L (added R)) N + 2 * bil (L (added R)) (L R) N := by
    rw [bil_symm (L (added R))];ring
  rw [he]
  simp only [bil,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  refine sum_congr rfl fun b _ => ?_
  unfold move
  ring
end Swing
end
end PartExpand

section PartTriangle
noncomputable section
namespace Swing
open Shape Finset IntegerGenerator
open scoped Classical ArithmeticFunction.vonMangoldt
variable {m N : ℕ} {R : ℕ → Bool} {B : ℝ}

lemma mass_nn (R : ℕ → Bool) (N : ℕ) : 0 ≤ mass R N :=
  sum_nonneg fun n _ => L_nn R n
lemma mass_mono (R : ℕ → Bool) {M N : ℕ} (h : M ≤ N) : mass R M ≤ mass R N :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h) fun n _ _ => L_nn R n
lemma bil_nn (P Q : ℕ → Bool) (N : ℕ) : 0 ≤ bil (L P) (L Q) N :=
  sum_nonneg fun n _ => mul_nonneg (L_nn P n) (mass_nn Q _)
lemma bil_upper (P Q : ℕ → Bool) (N : ℕ) :
    bil (L P) (L Q) N ≤ mass P N * mass Q N := by
  rw [mass,sum_mul]
  exact sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (mass_mono Q (Nat.sub_le N a)) (L_nn P a)
lemma bil_lower (R : ℕ → Bool) (h : m+m ≤ N) :
    (mass R m)^2 ≤ bil (L R) (L R) N := by
  rw [sq,mass,sum_mul]
  apply le_trans (b:=∑ a ∈ Icc 1 m, L R a * ∑ b ∈ Icc 1 (N-a), L R b)
  · exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
      (mass_mono R (by have := (mem_Icc.mp ha).2;omega)) (L_nn R a)
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega))
    fun a _ _ => mul_nonneg (L_nn R a) (mass_nn R _)
lemma bil_cross (R : ℕ → Bool) (hb : ∀ t ≤ N, |∑ n ∈ Icc 1 t, center n| ≤ B) :
    |bil (move R) center N| ≤ mass R N * B := by
  rw [mass,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (move_abs R a) (hb _ (Nat.sub_le _ _)) (abs_nonneg _) (L_nn _ _)

lemma lower (R : ℕ → Bool) (h : m+m ≤ N) (hb : ∀ t ≤ N, |∑ n ∈ Icc 1 t, center n| ≤ B) :
    (mass R m)^2 - mass R N * (4*mass (added R) N + 2*B) ≤ change R N := by
  rw [change_eq,move_eq]
  linarith only [bil_lower R h,bil_upper R (added R) N,bil_nn (added R) (added R) N,
    (abs_le.mp (bil_cross R hb)).1]
end Swing
end
end PartTriangle

section PartOrdinary
noncomputable section
namespace Swing
open Shape Finset IntegerGenerator
open scoped Classical ArithmeticFunction.vonMangoldt

lemma log_big {N : ℕ} (h : 4 ≤ N) : 1 ≤ Real.log N := by
  have he : Real.log 4 ≤ Real.log N := by simpa using log_mono_nat h
  rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at he
  linarith [Real.log_two_gt_d9]

lemma sum_center (n : ℕ) :
    (∑ i ∈ Icc 1 n, center i) = (∑ i ∈ range (n+1), Λ i) - (n:ℝ) := by
  have he : range (n+1) = insert 0 (Icc 1 n) := by
    ext i;simp only [mem_range,mem_insert,mem_Icc];omega
  simp [center,he,sum_sub_distrib]

theorem ordinary : ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 4 ≤ N →
    ∀ t ≤ N, |∑ n ∈ Icc 1 t, center n| ≤ C * Real.sqrt N * (Real.log N)^2 := by
  obtain ⟨B,hb,hh⟩ := Fb10.grh_ap_error
  refine ⟨4*B+1,by linarith,?_⟩
  intro N hN t ht
  have hs : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N))
  have hl := log_big hN
  rcases lt_or_ge t 2 with hu|hu
  · have h0 : |∑ n ∈ Icc 1 t, center n| ≤ 1 := by
      interval_cases t <;> simp [center]
    refine h0.trans ?_
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hs)
      (one_le_pow₀ hl)
  rw [sum_center]
  apply (Fb10.grh_psi_error hh hu).trans
  have hp : 2 ≤ (t:ℝ) := by exact_mod_cast hu
  have hn : Real.log (2*t) ≤ 2*Real.log N := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [log_mono_nat ht,Real.log_two_lt_d9]
  have hx := Real.sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr ht)
  calc
    _ ≤ B * Real.sqrt N * (2*Real.log N)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx hb.le)
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hn 2) (sq_nonneg _) (by positivity)
    _ ≤ _ := by linarith only [mul_nonneg (Real.sqrt_nonneg (N:ℝ)) (sq_nonneg (Real.log N))]
end Swing
end
end PartOrdinary

section PartMargin
noncomputable section
namespace Swing
open Shape Finset

def charge (C j : ℝ) := 4 * (16*reserve + 8*C + j + 1)
lemma charge_big {C j : ℝ} (hc : 1 ≤ C) (hj : 0 ≤ j) : 1 ≤ charge C j := by
  unfold charge
  linarith [reserve_pos]
lemma margin {C j S L K D E U : ℝ} (hc : 1 ≤ C) (hj : 0 ≤ j)
    (hs : 0 < S) (hl : 1 ≤ L) (hk : charge C j * S * L^3 < K)
    (hd : D ≤ 4*K*L) (he : E ≤ S*reserve*L) (he0 : 0 ≤ E) (hu : K/2 ≤ U) :
    j*S^2*L^2 < U^2 - D * (4*E + 2*(C*S*L^2)) := by
  have hr := reserve_pos
  have hp : 0 < C := by linarith
  have h0 : 0 < L := by linarith
  have h1 : S*L^3 < K := by
    apply lt_of_le_of_lt _ hk
    nth_rw 1 [←one_mul S]
    gcongr
    exact charge_big hc hj
  have hK : 0 < K := lt_trans (by positivity) h1
  have ha : D * (4*E + 2*(C*S*L^2)) ≤ K*(16*reserve + 8*C)*S*L^3 := by
    have hh : E ≤ S*reserve*L^2 :=
      he.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    apply (mul_le_mul hd (add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4))
      (le_refl (2*(C*S*L^2)))) (by positivity) (by positivity)).trans_eq
    ring
  have ht : j*S^2*L^2 ≤ j*K*S*L^3 := by
    have hx : S*L^2 ≤ K := (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hl (by decide : 2 ≤ 3)) hs.le).trans h1.le
    have hy := mul_le_mul_of_nonneg_left hx (mul_nonneg hj hs.le)
    have hz := le_mul_of_one_le_right (show 0 ≤ j*K*S by positivity) (one_le_pow₀ (n:=3) hl)
    linarith only [hy,hz]
  have hm := mul_lt_mul_of_pos_left hk hK
  unfold charge at hm
  linarith only [pow_le_pow_left₀ (by positivity) hu 2,hm,ha,ht,
    show 0 ≤ K*S*L^3 by positivity]
end Swing
end
end PartMargin

section PartGrowth
noncomputable section
namespace Swing
open Shape Filter
open scoped Classical Topology

lemma real_late {A : ℝ} (ha : 0 < A) :
    ∀ᶠ x : ℝ in atTop, A * Real.sqrt x * (Real.log x)^3 * rate < x^q := by
  have hr := rate_pos
  have ht := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ)
    (sub_pos.mpr q_lower)).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop (0:ℝ),
    ht.eventually (gt_mem_nhds (show 0 < 1/(A*rate) by positivity))] with x hx h
  change (Real.log x)^((3:ℕ):ℝ) / x^(q-1/2) < 1/(A*rate) at h
  rw [Real.rpow_natCast,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,
    Real.rpow_sub hx,←Real.sqrt_eq_rpow,lt_div_iff₀ (by positivity)] at h
  linarith only [h]

lemma late {A : ℝ} (ha : 0 < A) : ∀ᶠ m : ℕ in atTop,
    A * Real.sqrt (↑(2^(m+1):ℕ)) * (Real.log (↑(2^(m+1):ℕ)))^3 < rate^m := by
  have he : Tendsto (fun m : ℕ => (↑(2^(m+1):ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt
      (by decide : 1 < (2:ℕ))).comp (tendsto_add_atTop_nat 1))
  filter_upwards [he.eventually (real_late ha)] with m hm
  have hh : (↑(2^(m+1):ℕ):ℝ)^q = rate^m * rate := by
    rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast_mul (by norm_num),
      mul_comm ((m+1:ℕ):ℝ),Real.rpow_mul_natCast (by norm_num),pow_succ]
    rfl
  exact lt_of_mul_lt_mul_right (hm.trans_eq hh) rate_pos.le
end Swing
end
end PartGrowth
