import Mathlib

/- A finite averaging argument for small aperiodic correlations.
   All estimates hold for every word length and every centered alphabet. -/
namespace ShortNoise
open Finset
noncomputable section
variable {m : ℕ} {G : Type} [Fintype G] [AddCommGroup G]
abbrev Word (m : ℕ) (G : Type) := Fin m → G

def sample (f : G → ℝ) (w : Word m G) (i : ℕ) :=
  if h : i < m then f (w ⟨i,h⟩) else 0

def shift (i : Fin m) (a : G) : Equiv.Perm (Word m G) :=
  Equiv.addRight (Pi.single i a)

omit [Fintype G] in
lemma unchanged (f : G → ℝ) (w : Word m G) (i : Fin m) (a : G) (k : ℕ)
    (hk : i.val ≠ k) : sample f (shift i a w) k = sample f w k := by
  unfold sample
  split
  next h =>
    have ne : (⟨k,h⟩ : Fin m) ≠ i := fun e => hk (congrArg Fin.val e.symm)
    simp [shift,Pi.single_eq_of_ne ne]
  rfl

lemma centered {f : G → ℝ} (hf : ∑ a, f a = 0)
    (i : Fin m) (g : Word m G → ℝ)
    (inv : ∀ w a, g (shift i a w) = g w) :
    ∑ w, sample f w i * g w = 0 := by
  have step (a : G) : ∑ w, sample f w i * g w = ∑ w, f (w i + a) * g w := by
    rw [← Equiv.sum_comp (shift i a) (fun w => sample f w i * g w)]
    apply sum_congr rfl
    intro w _
    rw [inv]
    simp [shift,sample]
  have e := sum_congr (s₁ := (univ : Finset G)) rfl (fun a _ => step a)
  conv_rhs at e => rw [sum_comm]
  have z (w : Word m G) : ∑ a, f (w i+a)*g w = 0 := by
    rw [← sum_mul,show ∑ a, f (w i+a) = 0 from (Equiv.sum_comp (Equiv.addLeft (w i)) f).trans hf,zero_mul]
  simp only [z,sum_const_zero,sum_const,nsmul_eq_mul,card_univ] at e
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

def corr (m : ℕ) (a : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range (m-k), a i * a (i+k)


lemma orthogonal {f : G → ℝ} (hf : ∑ a, f a = 0) {k : ℕ} (hk : 0 < k)
    {i j : ℕ} (hi : i < m) (lt : i < j) :
    ∑ w : Word m G, (sample f w i * sample f w (i+k)) *
      (sample f w j * sample f w (j+k)) = 0 := by
  simp only [mul_assoc]
  apply centered hf (⟨i,hi⟩ : Fin m)
    (fun w => sample f w (i+k) * (sample f w j * sample f w (j+k)))
  intro w a
  rw [unchanged _ _ _ _ _ (show i ≠ i+k by omega),unchanged _ _ _ _ _ lt.ne,
    unchanged _ _ _ _ _ (show i ≠ j+k by omega)]

omit [Fintype G] [AddCommGroup G] in
lemma size {f : G → ℝ} (b : ∀ a, |f a| ≤ 2) (w : Word m G) (i : ℕ) :
    |sample f w i| ≤ 2 := by
  unfold sample
  split
  · apply b
  norm_num

lemma variance {f : G → ℝ} (hf : ∑ a, f a = 0) (b : ∀ a, |f a| ≤ 2)
    {k : ℕ} (hk : 0 < k) :
    ∑ w : Word m G, corr m (sample f w) k ^ 2 ≤
      Fintype.card (Word m G) * (16 * (m:ℝ)) := by
  let U := fun i (w : Word m G) => sample f w i * sample f w (i+k)
  let M := (Fintype.card (Word m G):ℝ)
  have off {i j} (hi : i < m) (hj : j < m) (ne : j ≠ i) :
      ∑ w, U i w * U j w = 0 := by
    rcases lt_or_gt_of_ne ne with l|l
    · simp_rw [mul_comm (U i _) (U j _)]
      exact orthogonal hf hk hj l
    exact orthogonal hf hk hi l
  have row (i) (hi : i ∈ range (m-k)) :
      ∑ j ∈ range (m-k), ∑ w, U i w * U j w ≤ M * 16 := by
    have aux : i < m := (mem_range.mp hi).trans_le (Nat.sub_le ..)
    rw [sum_eq_single_of_mem i hi (fun j hj ne => off aux
      ((mem_range.mp hj).trans_le (Nat.sub_le ..)) ne)]
    calc
      _ ≤ ∑ _w : Word m G, (16:ℝ) := by
        apply sum_le_sum
        intro w _
        have ht : |U i w| ≤ 2*2 := by
          unfold U
          rw [abs_mul]
          exact mul_le_mul (size b w _) (size b w _) (abs_nonneg _) (by norm_num)
        nlinarith [sq_abs (U i w), abs_nonneg (U i w)]
      _ = _ := by simp [M]
  change ∑ w : Word m G, (∑ i ∈ range (m-k), U i w)^2 ≤ _
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Word m G))) (t := range (m-k))]
  rw [sum_comm]
  refine (sum_le_sum row).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  have cmp : ((m-k:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m k
  change _ ≤ M * (16*m)
  nlinarith [mul_le_mul_of_nonneg_right cmp (show 0 ≤ M by unfold M;positivity)]


def Q (m : ℕ) (a : ℕ → ℝ) := ∑ k ∈ range m, |corr m a k|

theorem small {f : G → ℝ} (hf : ∑ a, f a = 0) (b : ∀ a, |f a| ≤ 2) (m : ℕ) :
    ∃ w : Word m G, Q m (sample f w) ≤ 6 * m * Real.sqrt m := by
  let M := (Fintype.card (Word m G):ℝ)
  let E (w : Word m G) (k : ℕ) := corr m (sample f w) k ^ 2
  have diag (w : Word m G) : E w 0 ≤ 16*(m:ℝ)^2 := by
    have h : corr m (sample f w) 0 ≤ m * (4:ℝ) := by
      simp only [corr,Nat.sub_zero,add_zero,← sq]
      have a (i : ℕ) (_ : i ∈ range m) : sample f w i ^ 2 ≤ 4 := by
        nlinarith [size b w i,sq_abs (sample f w i),abs_nonneg (sample f w i)]
      simpa using sum_le_sum a
    have l : 0 ≤ corr m (sample f w) 0 := by
      simp only [corr,add_zero,← sq]
      positivity
    unfold E
    nlinarith
  have total : ∑ w, ∑ k ∈ range (m+1), E w k ≤ ∑ _w : Word m G, 32*(m:ℝ)^2 := by
    rw [sum_comm,sum_range_succ']
    have h (i : ℕ) (_ : i ∈ range m) : ∑ w, E w (i+1) ≤ M * (16*m) :=
      variance hf b (by omega)
    refine (add_le_add (sum_le_sum h) (sum_le_sum (fun w _ => diag w))).trans ?_
    simp only [sum_const,nsmul_eq_mul,card_range,card_univ,M]
    exact le_of_eq (by ring)
  obtain ⟨w,_,hw⟩ := exists_le_of_sum_le univ_nonempty total
  refine ⟨w,?_⟩
  have hu : ∑ k ∈ range m, E w k ≤ 32*(m:ℝ)^2 := by
    rw [sum_range_succ] at hw
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hw
  have h := sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1:ℝ))
    (fun i => |corr m (sample f w) i|)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,sq_abs] at h
  have le : (Q m (sample f w))^2 ≤ m * (32*(m:ℝ)^2) :=
    h.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow _ (Real.sqrt _),Real.sq_sqrt (by positivity)]
  exact le.trans (by nlinarith [show (0:ℝ) ≤ (m:ℝ)^3 by positivity])

end
end ShortNoise

namespace Reflected
open ShortNoise Finset
noncomputable section

lemma groups (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range (4*m), f i = ∑ j ∈ range m, ∑ i ∈ range 4, f (4*j+i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ _ m]

lemma extend {a : ℕ → ℝ} {m : ℕ} (zero : ∀ i ≥ m, a i = 0) (k : ℕ) :
    corr m a k = ∑ i ∈ range m, a i * a (i+k) := by
  apply sum_subset (range_mono (Nat.sub_le m k))
  intro i _ h
  rw [mem_range] at h
  rw [zero (i+k) (by omega),mul_zero]

def pack (p a : ℕ → ℝ) (i : ℕ) := a (i/4) * p (i % 4)

lemma cell (p a : ℕ → ℝ) (j i : ℕ) :
    pack p a (4*j+i) = a (j+i/4) * p (i % 4) := by
  unfold pack
  rw [Nat.mul_add_div (by decide : 0 < 4),Nat.mul_add_mod]

def skew : ℕ → ℝ
  | 0 => 1 | 1 => 3 | 2 => 0 | _ => -4

def sym : ℕ → ℝ
  | 0 => 2 | 1 => 3 | 2 => -3 | _ => -2

def lead : ℕ → ℝ
  | 0 => 26 | 1 => 3 | 2 => -12 | _ => -4

def tail : ℕ → ℝ
  | 0 => 0 | 1 => -4 | 2 => -12 | _ => 3

def Frame (p : ℕ → ℝ) :=
  ∀ s < 4, ∀ b : ℕ → ℝ,
    ∑ i ∈ range 4, p i * (b ((i+s)/4) * p ((i+s) % 4)) = lead s * b 0 + tail s * b 1

/- These blocks are the coefficients of (1-X)(1+2X)^2 and
   (1-X)(1+2X)(2+X). Reversing one factor preserves the correlations. -/
lemma both : Frame skew ∧ Frame sym := by
  constructor <;> intro s hs b <;> interval_cases s <;>
    norm_num [sum_range_succ,skew,sym,lead,tail] <;> ring

theorem transform {a p : ℕ → ℝ} {m : ℕ} (frame : Frame p)
    (zero : ∀ i ≥ m, a i = 0) (t s : ℕ) (hs : s < 4) :
    corr (4*m) (pack p a) (4*t+s) =
    lead s * corr m a t + tail s * corr m a (t+1) := by
  have z (i) (hi : 4*m ≤ i) : pack p a i = 0 := by
    rw [pack,zero _ (by omega),zero_mul]
  rw [extend z,groups,extend zero,extend zero,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have l (i) (hi : i ∈ range 4) :
      pack p a (4*j+i) * pack p a (4*j+i+(4*t+s)) =
      a j * (p i * (a (j+t+(i+s)/4) * p ((i+s) % 4))) := by
    have lt := mem_range.mp hi
    rw [cell,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,add_zero,
        show 4*j+i+(4*t+s) = 4*(j+t)+(i+s) by omega,cell,mul_assoc]
  rw [sum_congr rfl l,← mul_sum,frame s hs (fun k => a (j+t+k)),add_zero]
  rw [← add_assoc j t 1]
  ring


lemma same {a : ℕ → ℝ} {m : ℕ} (zero : ∀ i ≥ m, a i = 0) (r : ℕ) :
    corr (4*m) (pack skew a) r = corr (4*m) (pack sym a) r := by
  have lt := Nat.mod_lt r (by decide : 0 < 4)
  exact (Nat.div_add_mod r 4) ▸ (transform both.1 zero (r/4) (r % 4) lt).trans
    (transform both.2 zero (r/4) (r % 4) lt).symm

lemma energy {a : ℕ → ℝ} {m : ℕ} (zero : ∀ i ≥ m, a i = 0) :
    Q (4*m) (pack skew a) ≤ 64 * Q m a := by
  have step (j) (_ : j ∈ range m) :
      (∑ s ∈ range 4, |corr (4*m) (pack skew a) (4*j+s)|) ≤
      45 * |corr m a j| + 19 * |corr m a (j+1)| := by
    calc
      _ ≤ ∑ s ∈ range 4, (|lead s * corr m a j| + |tail s * corr m a (j+1)|) := by
        apply sum_le_sum
        intro s hs
        rw [transform both.1 zero _ _ (mem_range.mp hs)]
        exact abs_add_le _ _
      _ = _ := by norm_num [sum_range_succ,lead,tail,abs_mul];ring
  have total :
      ∑ j ∈ range m, |corr m a (j+1)| ≤ Q m a := by
    have aux := sum_range_succ' (fun j => |corr m a j|) m
    rw [sum_range_succ,show corr m a m = 0 by simp [corr],abs_zero,add_zero] at aux
    unfold Q
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans_eq aux.symm
  unfold Q
  rw [groups]
  refine (sum_le_sum step).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  unfold Q at total
  linarith


def flip {m : ℕ} (i : Fin (4*m)) : Fin (4*m) := ⟨4*(i.val/4)+(3-i.val % 4),by omega⟩

def reverse (m : ℕ) : Equiv.Perm (Fin (4*m)) where
  toFun := flip
  invFun := flip
  left_inv := by intro i; ext; simp only [flip]; omega
  right_inv := by intro i; ext; simp only [flip]; omega

lemma close {m : ℕ} (i : Fin (4*m)) : Nat.dist i.val (reverse m i).val ≤ 3 := by
  unfold Nat.dist
  change i.val - (flip i).val + ((flip i).val-i.val) ≤ 3
  unfold flip
  dsimp
  omega

lemma balanced {m : ℕ} (a : ℕ → ℝ) :
    ∑ i : Fin (4*m), |pack sym a i + pack sym a (reverse m i)| = 0 := by
  apply sum_eq_zero
  intro i _
  change |pack sym a i + pack sym a (4*(i.val/4)+(3-i.val % 4))| = 0
  rw [cell,show (3-i.val % 4)/4 = 0 by omega,add_zero,Nat.mod_eq_of_lt (by omega : 3-i.val % 4 < 4),
    pack,← mul_add]
  have l := Nat.mod_lt i.val (by decide : 0 < 4)
  interval_cases i.val % 4 <;> norm_num [sym]

def amplitude (i : Fin 3) : ℝ := if i = 0 then 2 else -1

lemma average : ∑ i, amplitude i = 0 := by
  norm_num [Fin.sum_univ_three,amplitude]

lemma bounded (i) : |amplitude i| ≤ 2 := by
  unfold amplitude
  split <;> norm_num

lemma separated (r s : Fin 3) (j : ℕ) (hj : j < 4) :
    1 ≤ |amplitude r + amplitude s * skew j| := by
  fin_cases r <;> fin_cases s <;> interval_cases j <;> norm_num [amplitude,skew]

lemma costly {m : ℕ} (w : Word m (Fin 3)) (σ : Equiv.Perm (Fin (4*m))) :
    (m:ℝ) ≤ ∑ i : Fin (4*m),
      |pack skew (sample amplitude w) i + pack skew (sample amplitude w) (σ i)| := by
  let f (i : Fin m) : Fin (4*m) := ⟨4*i,by omega⟩
  have inj : Function.Injective f := by
    intro i j e
    have := congrArg Fin.val e
    simp [f] at this
    exact Fin.ext this
  let g (i : Fin (4*m)) := |pack skew (sample amplitude w) i + pack skew (sample amplitude w) (σ i)|
  change _ ≤ ∑ i, g i
  calc
    _ = ∑ _i : Fin m, (1:ℝ) := by simp
    _ ≤ ∑ i : Fin m, g (f i) := by
      apply sum_le_sum
      intro i _
      have hi : (f i).val/4 = i := by simp [f]
      have hj : (σ (f i)).val/4 < m := by omega
      have hm : (f i).val % 4 = 0 := by simp [f]
      unfold g pack
      rw [hi,hm,show skew 0 = 1 by rfl,mul_one]
      simp only [sample,dite_eq_left i.isLt,dite_eq_left hj]
      exact separated _ _ _ (by omega)
    _ = ∑ i ∈ univ.image f, g i := (sum_image inj.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _


lemma limits {m : ℕ} (w : Word m (Fin 3)) (i : ℕ) :
    |pack skew (sample amplitude w) i| ≤ 8 ∧ |pack sym (sample amplitude w) i| ≤ 8 := by
  have l := Nat.mod_lt i (by decide : 0 < 4)
  have h : |skew (i % 4)| ≤ 4 ∧ |sym (i % 4)| ≤ 4 := by
    interval_cases i % 4 <;> norm_num [skew,sym]
  have aux (a : ℝ) (ha : |a| ≤ 4) : |sample amplitude w (i/4) * a| ≤ 8 := by
    rw [abs_mul]
    exact (mul_le_mul (size bounded w _) ha (abs_nonneg _) (by norm_num)).trans (by norm_num)
  exact ⟨aux _ h.1,aux _ h.2⟩

lemma cancel (a : ℕ → ℝ) (j : ℕ) :
    (∑ i ∈ range 4, pack skew a (4*j+i)) = 0 ∧
    (∑ i ∈ range 4, pack sym a (4*j+i)) = 0 := by
  simp only [sum_range_succ,cell]
  constructor <;> norm_num [skew,sym]
  ring

end
end Reflected

open Reflected ShortNoise

theorem Conjectures.TriangleLogSaving.Ne01 : (open scoped Classical in
let cost := fun (n : ℕ) (u : ℕ → ℝ) (σ : Equiv.Perm (Fin n)) =>
  ∑ i : Fin n, |u i + u (σ i)|
let corr := fun (n : ℕ) (u : ℕ → ℝ) (r : ℕ) =>
  ∑ i ∈ Finset.range (n-r), u i * u (i+r)
let Q := fun (n : ℕ) (u : ℕ → ℝ) => ∑ r ∈ Finset.range n, |corr n u r|
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ b : ℕ, ∃ m ≥ max 1 b,
  let n := 4*m
  ∃ u v : ℕ → ℝ,
    (∀ i < n, |u i| ≤ 8 ∧ |v i| ≤ 8) ∧
    (∀ j < m, (∑ i ∈ Finset.range 4, u (4*j+i)) = 0 ∧
              (∑ i ∈ Finset.range 4, v (4*j+i)) = 0) ∧
    (∀ r < n, corr n u r = corr n v r) ∧ Q n u ≤ C*n*Real.sqrt n ∧
    (∃ σ : Equiv.Perm (Fin n), (∀ i, Nat.dist i.val (σ i).val ≤ 3) ∧ cost n v σ = 0) ∧
    (∀ σ : Equiv.Perm (Fin n), c*n ≤ cost n u σ)) := by
  classical
  intro cost corr Q
  refine ⟨1/4,96,by norm_num,by norm_num,?_⟩
  intro b
  let m := max 1 b
  obtain ⟨w,hw⟩ := small average bounded m
  let a := sample amplitude w
  have z : ∀ i ≥ m, a i = 0 := by
    intro i hi
    simp [a,sample,not_lt.mpr hi]
  refine ⟨m,le_rfl,pack skew a,pack Reflected.sym a,fun i _ => limits w i,
    fun j _ => cancel a j,fun r _ => same z r,?_,⟨reverse m,close,balanced a⟩,?_⟩
  · refine (energy z).trans ((mul_le_mul_of_nonneg_left hw (by norm_num)).trans ?_)
    push_cast
    have hs : Real.sqrt m ≤ Real.sqrt (4*m) := Real.sqrt_le_sqrt (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ (m:ℝ) by positivity)]
  intro σ
  refine le_trans ?_ (costly w σ)
  push_cast
  exact le_of_eq (by ring)
