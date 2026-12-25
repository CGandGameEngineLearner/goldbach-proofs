import Conjectures.Collatz.BasinAnchor.Coupling
import Conjectures.Collatz.BasinAnchor.Wash

open Finset
noncomputable section
namespace AnchorFusion

def shapes (m l x : ℕ) := (range l).image (fun i => label m (x+i))

def risk (n : ℕ) (p : Lab) (s : Finset Lab) := ∑ q ∈ s, tail n (encode p q)

def mass (m l n : ℕ) :=
  ∑ x ∈ range (2^m), risk n (label m x) (shapes m l x)

lemma shapes_step (m l x : ℕ) :
    shapes (m+1) l x = (shapes m l x).image advance := by
  simp only [shapes,image_image,Function.comp_def,label_step]

lemma shapes_high (m l x : ℕ) :
    shapes m l (x + 2^m) = (shapes m l x).image high := by
  unfold shapes
  rw [image_image]
  congr 1
  funext i
  rw [Nat.add_right_comm x, label_high]
  rfl

lemma risk_lift (p : Lab) (n : ℕ) (s : Finset Lab) :
    risk n (advance p) (s.image advance) +
      risk n (advance (high p)) ((s.image high).image advance) ≤ 2 * risk (n+1) p s := by
  rw [image_image]
  unfold risk
  refine le_trans (add_le_add (sum_image_le_of_nonneg (fun _ _ => (tail_bounds _ _).1))
    (sum_image_le_of_nonneg (fun _ _ => (tail_bounds _ _).1))) ?_
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun q _ => (two_lifts (tail n) p q).le

lemma mass_step (m l n : ℕ) : mass (m+1) l n ≤ 2 * mass m l (n+1) := by
  unfold mass
  rw [pow_succ,mul_two,sum_range_add,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [Nat.add_comm (2^m) x, shapes_step,shapes_step, shapes_high,
    label_step,label_step,label_high]
  exact risk_lift _ _ _

lemma mass_bound (m n l : ℕ) : mass (m+n) l 0 ≤ 2^n * mass m l n := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [show m+(n+1) = m+1+n by omega,pow_succ,mul_assoc]
    exact (ih _).trans (mul_le_mul_of_nonneg_left (mass_step m l n) (by positivity))

def count (n : ℕ) (p : ℕ → Prop) :=
  (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (range n)).card

def agrees (h l x : ℕ) :=
  (∀ i : ℕ, i < l → U h (x+i) = U h x) ∧ (∀ i : ℕ, i < l → Q h (x+i) = Q h x)

def badBlock (h l : ℕ) := count (2^h) (fun x => ¬ agrees h l x)

lemma risk_final (m l x : ℕ) (hx : ¬ agrees m l x) :
    1 ≤ risk 0 (label m x) (shapes m l x) := by
  have h : ∃ i < l, label m (x+i) ≠ label m x := by
    by_contra! h
    exact hx ⟨fun i hi => congrArg Prod.snd (h i hi), fun i hi => congrArg Prod.fst (h i hi)⟩
  obtain ⟨i,hi,ne⟩ := h
  have hm : label m (x+i) ∈ shapes m l x :=
    mem_image_of_mem (fun j => label m (x+j)) (mem_range.mpr hi)
  unfold risk
  have ht : tail 0 (encode (label m x) (label m (x+i))) = 1 := code_live _ _ ne
  exact ht.ge.trans (single_le_sum (f := fun q => tail 0 (encode (label m x) q))
    (fun _ _ => (tail_bounds _ _).1) hm)

lemma bad_mass (m n l : ℕ) : (badBlock (m+n) l : ℝ) ≤ 2^n * mass m l n := by
  classical
  apply le_trans _ (mass_bound m n l)
  unfold badBlock count mass
  rw [card_filter,Nat.cast_sum]
  refine sum_le_sum fun x _ => ?_
  split
  · rw [Nat.cast_one]
    exact risk_final _ _ _ (by assumption)
  · rw [Nat.cast_zero]
    exact sum_nonneg fun _ _ => (tail_bounds _ _).1

lemma pack_bound {j x y : ℕ} {b : ℝ} (hx : (x:ℝ) ≤ b) (hy : (y:ℝ) ≤ b) :
    mag (pack j (dev j x y)) ≤ b := by
  have e (c : ℤ) : |(pack j c).c| = |c| := by unfold pack; split <;> simp
  rw [mag,e]
  change ((|dev j x y| : ℤ):ℝ) / 3^j ≤ b
  rw [div_le_iff₀ (by positivity),dev,Int.cast_abs,abs_le]
  push_cast
  have hp : (1:ℝ) ≤ 3^j := one_le_pow₀ (by norm_num)
  have ha := mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 3^j)
  have hb := mul_le_mul_of_nonneg_left hp (le_trans (Nat.cast_nonneg _) hx)
  have hc : 0 ≤ (3:ℝ)^j * x := by positivity
  constructor <;> linarith only [ha,hb,hy,hc,Nat.cast_nonneg (α := ℝ) y]

lemma prefix_params {m l x : ℕ} (hm : 0 < m) (hl : l ≤ 2^m) (hx : x < 2^m)
    (q : Lab) (hq : q ∈ shapes m l x) :
    height (encode (label m x) q) ≤ m ∧ size (encode (label m x) q) ≤ (8:ℝ)^m := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  have hi' := mem_range.mp hi
  have he (y : ℕ) (hy : y ≤ 2*2^m) : (U m y : ℝ) ≤ ((8:ℝ)^m)^2 := by
    suffices e : U m y ≤ ((8:ℕ)^m)^2 by exact_mod_cast e
    calc
      _ ≤ 2^m * (2*2^m) := (U_le _ _).trans (Nat.mul_le_mul_left _ hy)
      _ = 2 * (4:ℕ)^m := by rw [show 4 = 2*2 from rfl,mul_pow]; ring
      _ ≤ 2^m * (4:ℕ)^m := by
        gcongr
        exact Nat.le_self_pow hm.ne' 2
      _ = 8^m := by rw [← mul_pow]; rfl
      _ ≤ _ := le_self_pow₀ (one_le_pow₀ (by decide)) (by decide)
  have ex := he x (by omega)
  have ey := he (x+i) (by omega)
  constructor
  · have u := Q_le m x
    have v := Q_le m (x+i)
    unfold height encode label pack
    split <;> simp only <;> exact_mod_cast (by omega)
  · rw [size,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    unfold encode
    split
    · exact pack_bound ex ey
    · exact pack_bound ey ex

theorem charge_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ m l n : ℕ, 0 < m → l ≤ 2^m →
      (badBlock (m+n) l : ℝ) * Real.sqrt (↑(m+n:ℕ)) ≤
        2^n * ((∑ x ∈ range (2^m), ((shapes m l x).card : ℝ)) * (C*((m:ℝ)+1))) := by
  obtain ⟨C,hC,h⟩ := prefix_bound
  refine ⟨C,hC,fun m l n hm hl => ?_⟩
  apply (mul_le_mul_of_nonneg_right (bad_mass m n l) (by positivity :
    0 ≤ Real.sqrt (↑(m+n:ℕ)))).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold mass
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun x hx => ?_
  unfold risk
  rw [sum_mul]
  have hu (q : Lab) (hq : q ∈ shapes m l x) :
      tail n (encode (label m x) q) * Real.sqrt (↑(m+n:ℕ)) ≤ C * ((m:ℝ)+1) := by
    obtain ⟨e,v⟩ := prefix_params hm hl (mem_range.mp hx) q hq
    exact h m n _ e v
  exact (sum_le_sum hu).trans (by rw [sum_const,nsmul_eq_mul])

end AnchorFusion
end
