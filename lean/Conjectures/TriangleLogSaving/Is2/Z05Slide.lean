import Conjectures.TriangleLogSaving.Is2.Z04PivRows
import Conjectures.TriangleLogSaving.Is2.Z03Zone

section PartSlide
noncomputable section
namespace Extend
open Shape Quarter Finset MeasureTheory Complex
open scoped Classical
variable {l h M T D : ℝ} {f : Wave}

def weighed (s : Finset ℕ) (c : ℕ → ℂ) (T : ℝ) : Wave :=
  fun t => ∑ p ∈ s, c p * ((↑(tau⁻¹):ℂ) * pulseWave T t * atom (-Real.log p) t)

lemma weighed_int (s : Finset ℕ) (c : ℕ → ℂ) (T : ℝ) : Integrable (weighed s c T) := by
  refine integrable_finsetSum _ fun i _ => Integrable.const_mul ?_ _
  have hh := (encl_atom (-Real.log i)).integrable (((pulse_smooth T).int).const_mul (tau⁻¹:ℝ))
  simp only [Pi.mul_def,mul_comm (atom _ _)] at hh
  exact hh

lemma weighed_act (s : Finset ℕ) (c : ℕ → ℂ) (T : ℝ) (hf : Supp l h f) :
    act f (weighed s c T) = ∑ p ∈ s, c p * (density (f*pulseWave T) (Real.log p):ℂ) := by
  have hp := (pulse_smooth T).int
  have hs := hf.mul (pulse_encl T).supp
  obtain ⟨M,hf⟩ := hf
  simp only [act,weighed,mul_sum]
  have hi (p : ℕ) : Integrable (fun t =>
      f t * (c p * ((↑(tau⁻¹):ℂ) * pulseWave T t * atom (-Real.log p) t))) := by
    apply hf.integrable
    have hh := (encl_atom (-Real.log p)).integrable (hp.const_mul (tau⁻¹:ℝ))
    simp only [Pi.mul_def,mul_comm (atom _ _)] at hh
    exact hh.const_mul _
  rw [integral_finsetSum _ fun i _ => hi i]
  refine sum_congr rfl fun p _ => ?_
  rw [hs.density_formula,act,←integral_const_mul,←integral_const_mul]
  congr 1;ext;rw [Pi.mul_apply];ring

lemma slide (hf : Encl l h M f) (s : Finset ℕ) (c : ℕ → ℂ) (T : ℝ) (hd : 0 ≤ D)
    (hc : ∀ y : ℝ, ‖∑ p ∈ s, c p * (win (Real.log p-y):ℂ)‖ ≤ D) :
    ‖∑ p ∈ s, c p * (density (f*pulseWave T) (Real.log p):ℂ)‖ ≤ M*D := by
  rw [←weighed_act s c T hf.supp]
  refine hf.test _ (weighed_int ..) _ hd fun u _ _ => ?_
  rw [weighed_act s c T (encl_atom u).supp]
  simp_rw [density_shift,pulse_density,sub_sub]
  exact hc (u+T)

def anchor (K j : ℕ) :=
  Shape.val (1/(j:ℝ)) * (seed K ^ (j-1) * Shape.val (sizeW K))
lemma layer_anchor (K : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    layer K j = anchor K j * pulseWave (blockL K) := by
  rw [anchor,mul_assoc,mul_assoc,←seed,
    ←pow_succ,Nat.sub_add_cancel hj,layer]

lemma anchor_encl {K j : ℕ} (h : Strong K) (hj : 1 ≤ j) :
    Encl (ledge K (j-1)) (ceilL K (j-1)) (amp K j) (anchor K j) := by
  have hu := ((seed_pow K (j-1)).mul (encl_val (sizeW K))).smul (1/(j:ℝ))
  rw [add_zero,add_zero,abs_of_pos (sizeW_pos _),abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/j)] at hu
  apply hu.mono le_rfl le_rfl
  have hs := sizeW_pos K
  apply (mul_le_of_le_one_left (by positivity) (inv_bound hj)).trans
  apply le_trans _ (h.mass_seed hj)
  rw [show (sizeW K*2)^j = (sizeW K*2)^(j-1)*(sizeW K*2) by rw [←pow_succ,Nat.sub_add_cancel hj]]
  nlinarith only [mul_nonneg (pow_nonneg (by positivity : 0 ≤ sizeW K*2) (j-1)) hs.le]
end Extend
end
end PartSlide

section PartPrimeOsc
noncomputable section
namespace Extend
open Shape Endpoint Finset Complex
open scoped Classical
variable {K j : ℕ} {B Z X : ℝ} {s : Finset ℕ}
def tern (K j p : ℕ) : ℝ := if p.Prime then baseQ K j p else 0
def price (K j : ℕ) := Real.exp (limitQ*ledge K j)
lemma price_pos (K j : ℕ) : 0 < price K j := Real.exp_pos _
lemma price_add (K j k : ℕ) : price K (j+k) = price K j * price K k := by
  rw [price,price,price,ledge_add,mul_add,Real.exp_add]
lemma tern_max (h : Strong K) (hj : 1 ≤ j) (p : ℕ) (hp : p ∈ zone K j) :
    |tern K j p| ≤ price K j := by
  unfold tern;split
  · rw [abs_of_nonneg (baseQ_nn K hj p)];exact h.baseQ_max hj hp
  rw [abs_zero];exact (price_pos ..).le
lemma price_amp (h : Strong K) (j : ℕ) :
    (1/Real.exp (ledge K j)) * amp K j ≤ price K j := by
  rw [amp,price,one_div,←Real.exp_neg,←Real.exp_add,Real.exp_le_exp,limitQ]
  linarith [mul_nonneg chip_pos.le (h.large j)]

def Modes (C : ℝ) := ∀ {B X : ℝ} {s : Finset ℕ}, Window B s → Piv.Frequency B X →
    ∀ L : ℝ, ‖∑ i ∈ s, (Endpoint.pweight L i:ℂ) * phase X i‖ ≤ C * B^4901

lemma anchored_mode {C : ℝ} (hc : 0 < C) (hm : Modes C)
    (h : Strong K) (hj : 1 ≤ j) (w : Window B s) (f : Piv.Frequency B X) :
    ‖∑ i ∈ s, (pm i:ℂ) * phase X i * (density (layer K j) (Real.log i):ℂ)‖ ≤
       amp K j * (C * B^4901) := by
  simp_rw [layer_anchor _ hj]
  have hb := w.pos
  apply slide (anchor_encl h hj) _ _ _ (by positivity)
  intro y
  refine le_trans (le_of_eq ?_) (hm w f y)
  apply congrArg (fun t : ℂ => ‖t‖)
  refine sum_congr rfl fun i _ => ?_
  rw [Endpoint.pweight,ofReal_mul];ring

lemma graded_mode {C : ℝ} (hc : 0 < C) (hm : Modes C)
    (h : Strong K) (hj : 1 ≤ j) (w : Window B (zone K j)) (f : Piv.Frequency B X) :
    ‖∑ i ∈ zone K j, (tern K j i:ℂ) * phase X i‖ ≤
       price K j * (C * B^4901) := by
  have hb := w.pos
  have hi := amp_pos K j
  have hh := abelC (C:=amp K j*(C*B^4901)) (by positivity)
    (fun _ w => anchored_mode hc hm h hj w f) _ w (fun i => 1/i)
    (1/Real.exp (ledge K j)) (by positivity)
    (fun i hi => ⟨by positivity,one_div_le_one_div_of_le (Real.exp_pos _) (in_zone.mp hi).1⟩)
    (by
      intro a ha b hb i hi _ hli
      exact (min_le_right ..).trans (one_div_le_one_div_of_le (by exact_mod_cast zone_pos hi)
        (by exact_mod_cast hli)))
  refine le_trans (le_of_eq ?_) (hh.trans ?_)
  · apply congrArg (fun t : ℂ => ‖t‖)
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i.Prime
    · simp only [tern,hi,↓reduceIte,baseQ,pwgt,pm,ofReal_mul,ofReal_div,ofReal_natCast,ofReal_one]
      ring
    simp [pm,tern,hi]
  rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (price_amp h j) (by positivity)

theorem graded_saw : ∃ C : ℝ, 0 < C ∧ ∀ {K j : ℕ} {B Z : ℝ}, Strong K → 1 ≤ j →
    Window B (zone K j) → Piv.Diagram B Z →
    |∑ i ∈ zone K j, tern K j i * tooth (Z/i)| ≤ price K j * (C * B^4985) := by
  obtain ⟨D,hD,hm⟩ := Piv.pweight_mode
  obtain ⟨C,hC,h⟩ := Piv.saw_scale D hD
  exact ⟨C,hC,fun hk hj w hz => h w hz _ (price_pos ..)
    (tern_max hk hj) (fun _ f => graded_mode hD hm hk hj w f)⟩
end Extend
end
end PartPrimeOsc

section PartRow
noncomputable section
namespace Extend
open Shape Finset
open scoped Classical

abbrev SeqR := ArithmeticFunction ℝ
def ink (K j : ℕ) : SeqR := ⟨fun p => if p ∈ yard K j then baseQ K j p else 0,by
  simp [yard,Nat.not_prime_zero]⟩
def line (K : ℕ) (w : List ℕ) : SeqR := (w.map (ink K)).prod
def valid (w : List ℕ) := ∀ j ∈ w, 1 ≤ j
def located (K j : ℕ) (a : SeqR) := ∀ p, a p ≠ 0 → p ∈ zone K j

variable {K k j i p m n : ℕ} {u v w : List ℕ} {a b : SeqR}

lemma line_cons (K d : ℕ) (w : List ℕ) : line K (d::w) = ink K d * line K w := by simp [line]
lemma line_nil (K : ℕ) : line K [] = 1 := by simp [line]
lemma line_append (K : ℕ) (u v : List ℕ) : line K (u++v) = line K u * line K v := by simp [line]
lemma line_perm (K : ℕ) (hw : w.Perm v) : line K w = line K v := (hw.map (ink K)).prod_eq
lemma ink_eq (hp : p ∈ zone K j) : ink K j p = tern K j p := by
  simp [ink,yard,hp,tern]
lemma ink_yard (hp : ink K j p ≠ 0) : p ∈ yard K j := by
  by_contra hn;exact hp (ite_eq_right hn)
lemma ink_located (K j : ℕ) : located K j (ink K j) :=
  fun _ hp => (in_yard.mp (ink_yard hp)).1
lemma zone_product (hi : i ∈ zone K j) (hp : p ∈ zone K k) : i*p ∈ zone K (j+k) := by
  rw [in_zone,Nat.cast_mul,ledge_add,ceil_add,Real.exp_add,Real.exp_add]
  exact ⟨mul_le_mul (in_zone.mp hi).1 (in_zone.mp hp).1 (by positivity) (by positivity),
    mul_le_mul (in_zone.mp hi).2 (in_zone.mp hp).2 (by positivity) (by positivity)⟩
lemma located.mul (ha : located K j a) (hb : located K k b) :
    located K (j+k) (a*b) := by
  intro p hp
  rw [ArithmeticFunction.mul_apply] at hp
  obtain ⟨⟨i,m⟩,hi,hm⟩ := exists_ne_zero_of_sum_ne_zero hp
  obtain ⟨rfl,_⟩ := Nat.mem_divisorsAntidiagonal.mp hi
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hm
  exact zone_product (ha _ h1) (hb _ h2)
lemma line_located (K : ℕ) (w : List ℕ) : located K w.sum (line K w) := by
  induction w with
  | nil =>
    intro p hp
    rw [line_nil,ArithmeticFunction.one_apply] at hp
    by_cases he : p = 1
    · simp [he,in_zone,ledge,ceilL]
    exact (hp (ite_eq_right he)).elim
  | cons i w ih =>
    rw [line_cons,List.sum_cons];exact (ink_located K i).mul ih

def liftSeq (a : SeqR) : ArithmeticFunction ℂ := ⟨fun i => (a i:ℂ),by simp⟩
lemma liftSeq_mul (a b : SeqR) : liftSeq (a*b) = liftSeq a * liftSeq b := by
  ext x
  rw [ArithmeticFunction.mul_apply]
  change ((a*b) x:ℂ) = _
  rw [ArithmeticFunction.mul_apply,Complex.ofReal_sum]
  exact sum_congr rfl fun p _ => Complex.ofReal_mul _ _

lemma line_bil (K N : ℕ) (u v : List ℕ) (s : Finset ℕ) (hs : s ⊆ Icc 1 N) (z : ℕ → ℂ) :
    (∑ n ∈ s, (line K (u++v) n:ℂ) * z n) =
      Endpoint.bil N s (fun n => (line K u n:ℂ)) (fun n => (line K v n:ℂ)) z := by
  rw [line_append]
  change (∑ n ∈ s, liftSeq _ n * z n) = _
  rw [liftSeq_mul,Endpoint.conv_bil hs];rfl
end Extend
end
end PartRow

section PartCoin
noncomputable section
namespace Extend
open Shape Finset
open scoped Classical
variable {K j i p m n : ℕ} {w : List ℕ}

def coins (K j m : ℕ) := m.divisors.filter (· ∈ yard K j)
lemma coins_size (h : Strong K) (hj : 1 ≤ j) (hm : m ∈ zone K i) (hi : i ≤ n) :
    ((coins K j m).card:ℝ) ≤ 2*n := by
  have hs : coins K j m ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hd,hp⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(in_yard.mp hp).2,(Nat.mem_divisors.mp hd).1,(zone_pos hm).ne'⟩
  have he : ∏ p ∈ coins K j m, p ≤ m :=
    Nat.le_of_dvd (zone_pos hm) ((prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd _))
  have hh : (Real.exp (blockL K))^(coins K j m).card ≤ (m:ℝ) := by
    rw [←prod_const]
    apply le_trans _ (Nat.cast_le.mpr he)
    rw [Nat.cast_prod]
    have hv : blockL K ≤ ledge K j :=
      le_mul_of_one_le_left h.toScale.Lpos.le (by exact_mod_cast hj)
    exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun p hp =>
      (Real.exp_le_exp.mpr hv).trans (in_zone.mp (in_yard.mp (mem_filter.mp hp).2).1).1
  rw [←Real.exp_nat_mul] at hh
  apply (mul_le_mul_iff_left₀ h.toScale.Lpos).mp
  apply (Real.exp_le_exp.mp (hh.trans (in_zone.mp hm).2)).trans
  have hh' := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hi) h.toScale.Lpos.le
  unfold ceilL
  linarith [h.ledge_ge i,show (i:ℝ) ≤ i*blockL K from h.ledge_ge i]

def cash (K n : ℕ) (w : List ℕ) := price K w.sum * (2*(n:ℝ))^w.length
lemma cash_pos (K : ℕ) (hn : 1 ≤ n) (w : List ℕ) : 0 < cash K n w :=
  mul_pos (price_pos ..) (by positivity)
lemma cash_append (K n : ℕ) (u v : List ℕ) :
    cash K n (u++v) = cash K n u * cash K n v := by
  rw [cash,cash,cash,List.sum_append,List.length_append,price_add,pow_add];ring
lemma cash_perm (K n : ℕ) {u v : List ℕ} (h : u.Perm v) : cash K n u = cash K n v := by
  rw [cash,cash,h.sum_eq,h.length_eq]
lemma valid_cons : valid (j::w) ↔ 1 ≤ j ∧ valid w := by simp [valid]
lemma line_apply (K j m : ℕ) (w : List ℕ) : line K (j::w) m =
    ∑ p ∈ coins K j m, baseQ K j p * line K w (m/p) := by
  rw [line_cons,ArithmeticFunction.mul_apply,←Nat.map_div_right_divisors,sum_map,coins,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  change (if p ∈ yard K j then baseQ K j p else 0) * line K w (m/p) = _
  rw [ite_mul,zero_mul]

lemma line_bound (h : Strong K) (hw : valid w) (hn : w.sum ≤ n) (m : ℕ) :
    |line K w m| ≤ cash K n w := by
  induction w generalizing m with
  | nil =>
    simp only [line_nil,ArithmeticFunction.one_apply,cash,price,List.sum_nil,List.length_nil,
      ledge,Nat.cast_zero,zero_mul,mul_zero,Real.exp_zero,pow_zero,mul_one]
    split <;> norm_num
  | cons j w ih =>
    obtain ⟨hj,hw⟩ := valid_cons.mp hw
    by_cases hm : line K (j::w) m = 0
    · rw [hm,abs_zero];exact mul_nonneg (price_pos ..).le (by positivity)
    have hc := coins_size h hj (line_located K _ _ hm) hn
    rw [List.sum_cons] at hn
    have hu := (price_pos K j).le
    have hv : 0 ≤ cash K n w := mul_nonneg (price_pos ..).le (by positivity)
    rw [line_apply]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _p ∈ coins K j m, price K j * cash K n w := by
        refine sum_le_sum fun p hp => ?_
        rw [abs_mul,abs_of_nonneg (baseQ_nn _ hj _)]
        exact mul_le_mul (h.baseQ_max hj (in_yard.mp (mem_filter.mp hp).2).1)
          (ih hw (by omega) _) (abs_nonneg _) hu
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        apply (mul_le_mul_of_nonneg_right hc (mul_nonneg hu hv)).trans_eq
        rw [cash,cash,List.sum_cons,List.length_cons,price_add,pow_succ];ring
end Extend
end
end PartCoin

section PartBook
noncomputable section
namespace Extend
open Finset
open scoped Classical

def book : ℕ → ℕ → Finset (List ℕ)
  | 0, n => if n=0 then {[]} else ∅
  | k+1, n => (range n).biUnion fun i =>
      (book k (n-1-i)).image (List.cons (i+1))

variable {k n : ℕ} {w : List ℕ}
lemma entry (hw : w ∈ book k n) : valid w ∧ w.sum = n ∧ w.length = k := by
  induction k generalizing n w with
  | zero =>
    rw [book] at hw
    split at hw
    · subst n
      rw [mem_singleton] at hw;subst w;simp [valid]
    simp at hw
  | succ k ih =>
    rw [book] at hw
    obtain ⟨i,hi,ha⟩ := mem_biUnion.mp hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    have hs := ih hv
    rw [valid_cons,List.sum_cons,List.length_cons,hs.2.2,hs.2.1]
    have := mem_range.mp hi
    exact ⟨⟨by omega,hs.1⟩,by omega,rfl⟩
lemma book_sum {A : Type} [AddCommMonoid A] (k n : ℕ) (f : List ℕ → A) :
    (∑ w ∈ book (k+1) n, f w) =
    ∑ i ∈ range n, ∑ v ∈ book k (n-1-i), f ((i+1)::v) := by
  rw [book, sum_biUnion]
  · exact sum_congr rfl fun i _ => sum_image (by
      intro v _ v' _ he;exact (List.cons.inj he).2)
  intro i _ j _ hne
  rw [Function.onFun,disjoint_left]
  intro w hw hw'
  obtain ⟨v,_,rfl⟩ := mem_image.mp hw
  obtain ⟨v',_,he⟩ := mem_image.mp hw'
  exact hne (Nat.succ.inj (List.cons.inj he).1.symm)

lemma book_count (k n : ℕ) : ((book k n).card:ℝ) ≤ 2^n := by
  induction k generalizing n with
  | zero =>
    rw [book];split
    · subst n;simp
    simp
  | succ k ih =>
    have he := book_sum k n (fun _ => (1:ℝ))
    simp only [sum_const,nsmul_eq_mul,mul_one] at he
    rw [he]
    apply (sum_le_sum fun i _ => ih (n-1-i)).trans
    rw [sum_range_reflect (fun i => (2:ℝ)^i) n]
    have ht := geom_sum_mul (2:ℝ) n
    linarith
end Extend
end
end PartBook
