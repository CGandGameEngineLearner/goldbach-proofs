import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup052

-- RowControl
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

def base (m : ℕ) := 1/(m:ℝ)

def loss (w p q m : ℕ) := penalty w (apart p q) m / m

lemma base_nn (m : ℕ) : 0 ≤ base m := by unfold base;positivity

lemma loss_nn (w p q m : ℕ) : 0 ≤ loss w p q m :=
  div_nonneg (penalty_nn _ _ _) (Nat.cast_nonneg _)

structure Data (R w : ℕ) (C : ℝ) (l : ℤ) (P S T : Finset ℕ) (W V : ℕ → ℝ) : Prop where
  left : Coefs R C S W
  right : Coefs R C T V
  cut : 0 < w
  rough : ∀ b ∈ T, Rough w b
  shift : ∀ b ∈ T, l.natAbs.Coprime b
  disj : ∀ a ∈ S, ∀ d ∈ S, ∀ b ∈ T, ∀ e ∈ T, (a.lcm d).Coprime (b.lcm e)
  sep : ∀ p ∈ P, (∀ a ∈ S, p.Coprime a) ∧ ∀ b ∈ T, p.Coprime b

def block (W U : ℕ → ℝ) (a d : ℕ) := |W a| * |W d| * U (a.lcm d)

lemma Data.entry (h : Data R w C l P S T W V) (hp : p ∈ P) (hq : q ∈ P)
    {i j : ℕ × ℕ} (hi : i ∈ S ×ˢ T) (hj : j ∈ S ×ˢ T) (N : ℕ) :
    |tensor W V i * tensor W V j *
      ∑ t ∈ Icc 1 N, (t:ℝ) * kernel l p t i.1 i.2 * kernel l q t j.1 j.2| ≤
    4*N*(|tensor W V i| * |tensor W V j|) + (N:ℝ)^2 *
      (block W base i.1 j.1 * block V (loss w p q) i.2 j.2) := by
  obtain ⟨ha,hb⟩ := mem_product.mp hi
  obtain ⟨hd,he⟩ := mem_product.mp hj
  have hu := kernel_bound (h.left.pos ha) (h.right.pos hb) (h.left.pos hd) (h.right.pos he)
    (h.disj _ ha _ hd _ hb _ he) h.cut (h.rough _ hb) (h.shift _ hb)
    ((h.sep _ hp).1 _ ha) ((h.sep _ hp).2 _ hb) ((h.sep _ hq).1 _ hd) ((h.sep _ hq).2 _ he) N
  rw [abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left hu (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq ?_
  simp only [base,loss,block,tensor,abs_mul]
  ring

lemma Data.row (h : Data R w C l P S T W V) (hp : p ∈ P) (hq : q ∈ P) (N : ℕ) :
    |∑ t ∈ Icc 1 N, (t:ℝ) * rows S T W V l p t * rows S T W V l q t| ≤
      4*N*(C^4*(R:ℝ)^8) + (N:ℝ)^2 * (dual S W base * dual T V (loss w p q)) := by
  rw [row_expand]
  refine le_trans (abs_sum_le_sum_abs ..) (le_trans (sum_le_sum fun _ hi =>
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ hj => h.entry hp hq hi hj N)) ?_)
  simp_rw [sum_add_distrib,← mul_sum]
  rw [tensor_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
  simpa only [← mul_sum] using tensor_bound h.left h.right

lemma Coefs.base_dual (h : Coefs R C S W) (he : R ≤ H) :
    dual S W base ≤ C^2 * fourth (H^2) := by
  refine (lcm_sum (h.large he) base_nn h.bound).trans_eq ?_
  simp only [fourth,Sound.pop,base,mul_one_div]

def deficit (H w p q : ℕ) : ℝ := if p = q then 2 else (1+32*Real.log H)/w

lemma deficit_nn (hH : 0 < H) (w p q : ℕ) : 0 ≤ deficit H w p q := by
  have h1 := Real.log_nonneg (show 1 ≤ (H:ℝ) by exact_mod_cast hH)
  unfold deficit
  split <;> positivity

lemma Coefs.loss_dual (h : Coefs R C T V) (he : R ≤ H) (hw : 0 < w) (hp : p ≤ H) (hq : q ≤ H) :
    dual T V (loss w p q) ≤ C^2 * (deficit H w p q * fourth (H^2)) := by
  refine (lcm_sum (h.large he) (loss_nn _ _ _) h.bound).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C))
  rw [deficit]
  split
  · exact penalty_loose hw _ _
  next h =>
    have ha : 0 < apart p q := by unfold apart;omega
    have hb : apart p q ≤ H := by unfold apart;omega
    exact penalty_sum hw ha hb _

end Center

end DM
end

-- CrossTerms
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

open Sound (invs)

def reserve (H : ℕ) (P : Finset ℕ) := 2 + (1+32*Real.log H)*(invs P)^2

lemma sum_deficit (hw : 0 < w) (hH : 0 < H) (hs : P ⊆ Ioc w H) :
    ∑ p ∈ P, ∑ q ∈ P, 1/(p:ℝ) * (1/q) * deficit H w p q ≤ reserve H P / w := by
  have hh : 0 ≤ (1+32*Real.log H)/w := by
    have := Real.log_nonneg (show (1:ℝ) ≤ H by exact_mod_cast hH)
    positivity
  let D := (1+32*Real.log H)/w
  have he (p q : ℕ) : 1/(p:ℝ) * (1/q) * deficit H w p q ≤
      (if p = q then 2*(1/(p:ℝ)^2) else 0) + 1/(p:ℝ)*(1/q)*D := by
    rw [deficit]
    split
    next h =>
      subst q
      have hd : 0 ≤ D := hh
      exact le_add_of_le_of_nonneg (by exact le_of_eq (by ring)) (by positivity)
    rw [zero_add]
  refine (sum_le_sum fun p _ => sum_le_sum fun q _ => he p q).trans ?_
  simp_rw [sum_add_distrib,← sum_mul]
  have ht : ∑ p ∈ P, 1/(p:ℝ)^2 ≤ 1/(w:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (tail_squares hw _)
  have hi : ∑ p ∈ P, ∑ q ∈ P, (if p = q then 2 * (1/(p:ℝ)^2) else 0) =
      2 * ∑ p ∈ P, 1/(p:ℝ)^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun p hp => by simp [hp]
  rw [hi]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)) _).trans_eq ?_
  simp_rw [← mul_sum,← sum_mul]
  unfold D reserve invs
  ring

def duration (Y p q : ℕ) := min (Y/p) (Y/q)

lemma duration_bd (hy : Y ≤ H) (hp : 0 < p) (hq : 0 < q) :
    (duration Y p q:ℝ)^2 ≤ (H:ℝ)^2 * (1/p * (1/q)) := by
  have hu (a : ℕ) (ha : 0 < a) : ((Y/a:ℕ):ℝ) ≤ H/a :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast (Nat.div_mul_le_self Y a).trans hy)
  have h1 := (Nat.cast_le.mpr (min_le_left (Y/p) (Y/q))).trans (hu p hp)
  have h2 := (Nat.cast_le.mpr (min_le_right (Y/p) (Y/q))).trans (hu q hq)
  rw [pow_two]
  exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)

def edgeErr (H R : ℕ) (C : ℝ) := 4*H*(C^4*(R:ℝ)^8)

def gain (H : ℕ) (C : ℝ) := (H:ℝ)^2 * (C^4*fourth (H^2)^2)

lemma Data.one (h : Data R w C l P S T W V) (hp : p ∈ P) (hq : q ∈ P)
    (hr : R ≤ H) (hH : 0 < H) (hs : P ⊆ Ioc w H) (hy : Y ≤ H) :
    |∑ t ∈ Icc 1 (duration Y p q), (t:ℝ) * rows S T W V l p t * rows S T W V l q t| ≤
      edgeErr H R C + gain H C * (1/(p:ℝ)*(1/q)*deficit H w p q) := by
  obtain ⟨hp0,hp'⟩ := mem_Ioc.mp (hs hp)
  obtain ⟨hq0,hq'⟩ := mem_Ioc.mp (hs hq)
  have ht : duration Y p q ≤ H := (min_le_left _ _).trans ((Nat.div_le_self _ _).trans hy)
  have hd := duration_bd hy (h.cut.trans hp0) (h.cut.trans hq0)
  have hf := fourth_nn (H^2)
  refine (h.row hp hq _).trans (add_le_add ?_ ?_)
  · unfold edgeErr;gcongr
  · have h1 := mul_le_mul (h.left.base_dual hr) (h.right.loss_dual hr h.cut hp' hq')
      (dual_nn _ _ (loss_nn _ _ _)) (mul_nonneg (sq_nonneg _) hf)
    refine (mul_le_mul hd h1 (mul_nonneg (dual_nn _ _ base_nn)
      (dual_nn _ _ (loss_nn _ _ _))) (by positivity)).trans_eq ?_
    unfold gain
    ring

end Center

end DM
end
