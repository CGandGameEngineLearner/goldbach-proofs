import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup059

-- FaultLift
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

open OGP.Shift (indices)

lemma witness_p (H : ℕ) : primes (witness H) := fun _ h => (mem_belt.mp h).2

lemma cast_abs (x : ℝ) : ‖(x:ℂ)‖ = |x| := by rw [Complex.norm_real,Real.norm_eq_abs]

lemma project_ok (hp : P ⊆ zone highMark H) (hq : Q ⊆ zone highMark H)
    (hn : 0 < n) (ht : ¬fault l u H n) (W V : ℕ → ℝ) :
    truncation (Scale.bottom u H) P Q W V n = main (Scale.bottom u H) P Q W V n := by
  have hs : short highMark u H n := not_not.mp (fun he => ht (Or.inl he))
  have h1 (P : Finset ℕ) (h : P ⊆ zone highMark H) :
      primes P ∧ part P n ≤ Scale.bottom u H := by
    have hp' : primes P := fun p hp => zone_p _ _ _ (h hp)
    exact ⟨hp',(Nat.le_of_dvd (part_pos (zone_p highMark H) n)
      (part_sub hp' (zone_p _ _) h hn (dvd_refl _))).trans hs⟩
  exact project (h1 P hp).1 (h1 Q hq).1 hn (h1 P hp).2 (h1 Q hq).2 _ _

def term (H : ℕ) (l : ℤ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if clearOf (witness H) (move l n) then 0 else f (move l n)

lemma term_le (hf : ∀ n, ‖f n‖ ≤ 1) (H : ℕ) (l : ℤ) (n : ℕ) :
    ‖term H l f n‖ ≤ 1 := by
  unfold term
  split
  · simp
  exact hf _

lemma term_eq (ht : ¬fault l u H n) (hf : ∀ a b, Nat.Coprime a b → f (a*b) = f a * f b) :
    term H l f n = pick (witness H) f (move l n) := by
  have hs : Sift.clean (Scale.bottom (3/4) H) (move l n) :=
    not_not.mp (fun he => ht (Or.inr he))
  exact (pick_eq (witness_p H)
    (fun p hp => hs p (mem_belt.mp hp).2 (mem_belt.mp hp).1.1) hf).symm

def flaw (H R : ℕ) (l : ℤ) (P Q : Finset ℕ) (W V : ℕ → ℝ) (f : ℕ → ℂ) (n : ℕ) :=
  (main R P Q W V n:ℂ) * term H l f n -
    (truncation R P Q W V n:ℂ) * pick (witness H) f (move l n)

lemma flaw_bound (hp : primes P) (hq : primes Q) (hr : R ≤ H)
    (hw : ∀ n, 0 < n → |W n| ≤ Scale.pw D H) (hv : ∀ n, 0 < n → |V n| ≤ Scale.pw D H)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hn : 0 < n) (hm : 0 < move l n) (he : move l n ≤ H) :
    ‖flaw H R l P Q W V f n‖ ≤ faultFee D H * tau n ^ 4 := by
  have hh := main_le hp hq hr hw hv n
  have h1 := linear_le (coef_data hw R P) (coef_data hv R Q) hr hn
  have h2 := pick_le (witness_p H) hf hm he
  have hx := mul_nonneg (ceiling_nn H (Scale.pw D H)) (pow_nonneg (tau_nn n) 4)
  have hu := hh.trans (le_mul_of_one_le_right (ceiling_nn _ _) (one_le_pow₀ (tau_lb hn) (n:=4)))
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul,cast_abs,cast_abs]
  refine (add_le_add (mul_le_mul hu (term_le hf H l n) (norm_nonneg _) hx)
    (mul_le_mul h1 h2 (norm_nonneg _) hx)).trans_eq ?_
  unfold faultFee
  ring

lemma flaw_small (hu : highMark < u) (hu' : u < 1) (D x : ℝ) (l : ℤ) :
    ∀ᶠ H in atTop, ∀ X, ShiftBox H X l →
    ∀ P Q : Finset ℕ, P ⊆ zone highMark H → Q ⊆ zone highMark H →
    ∀ W V, (∀ n, 0 < n → |W n| ≤ Scale.pw D H) → (∀ n, 0 < n → |V n| ≤ Scale.pw D H) →
    ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ a b, Nat.Coprime a b → f (a*b) = f a * f b) →
    ‖∑ n ∈ indices l X, flaw H (Scale.bottom u H) l P Q W V f n‖ ≤ H * Scale.pw x H := by
  filter_upwards [fault_cost hu D x l,bot_le hu'.le] with H hh hr X hx P Q hp hq W V hw hv f hf hg
  let S := (indices l X).filter (fault l u H)
  have hs : S ⊆ indices l X := filter_subset _ _
  have he := (scope_of hx).sub hs
  have h1 := hh S he (fun _ hn => (mem_filter.mp hn).2)
  have ht : ∀ n ∈ indices l X, n ∉ S → flaw H (Scale.bottom u H) l P Q W V f n = 0 := by
    intro n hn ht
    have hz : ¬fault l u H n := fun h => ht (mem_filter.mpr ⟨hn,h⟩)
    rw [flaw,term_eq hz hg,project_ok hp hq (hx.first hn).1 hz,sub_self]
  rw [← sum_subset hs ht]
  exact (norm_sum_le_of_le _ (fun n hn => flaw_bound
    (fun _ h => zone_p _ _ _ (hp h)) (fun _ h => zone_p _ _ _ (hq h))
      hr hw hv hf (he.left hn) (he.right hn) (he.2.2 n hn))).trans h1

lemma flaw_eq (H R X : ℕ) (l : ℤ) (P Q : Finset ℕ) (W V : ℕ → ℝ) (f : ℕ → ℂ) :
    ∑ n ∈ indices l X, flaw H R l P Q W V f n =
      dotSum (direct (witness H) l X) l f (fun n => (main R P Q W V n:ℂ)) -
      dotSum (indices l X) l (pick (witness H) f) (fun n => (truncation R P Q W V n:ℂ)) := by
  unfold flaw
  rw [sum_sub_distrib,dotSum,direct,sum_filter]
  refine congrArg (fun z => z - _) (sum_congr rfl fun n _ => ?_)
  simp [term,ite_not]

end Center

end DM
end

-- Zones
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

def middleP (H w : ℕ) := small (root H) \ small w
def outerP (H w : ℕ) := middleP H w ∪ marks H

lemma middle_primes (H w : ℕ) : primes (middleP H w) :=
  fun _ hp => small_primes _ _ (mem_sdiff.mp hp).1

lemma outer_primes (H w : ℕ) : primes (outerP H w) := by
  intro p hp
  exact (mem_union.mp hp).elim (middle_primes H w p) (marks_prime H p)

lemma roots_sub (hh : 0 ≤ ll H) : small (root H) ⊆ zone highMark H :=
  small_sub (bot_mono hh (order5.trans order3))

lemma outer_sub (hh : 0 ≤ ll H) (w : ℕ) : outerP H w ⊆ zone highMark H := by
  intro p hp
  exact (mem_union.mp hp).elim (fun h => roots_sub hh (mem_sdiff.mp h).1)
    (fun h => belt_zone lowMark highMark H h)

lemma outer_free (hh : 0 ≤ ll H) (hw : w ≤ root H) : Disjoint (small w) (outerP H w) := by
  refine disjoint_left.mpr fun p hp he => ?_
  rcases mem_union.mp he with h|h
  · exact (mem_sdiff.mp h).2 hp
  exact (marks_size hh h).not_ge ((mem_small.mp hp).2.trans hw)

lemma witness_free (hh : 0 ≤ ll H) (hp : p ∈ witness H) :
    p ∉ small (root H) ∧ p ∉ marks H := by
  have ht := mem_belt.mp hp
  exact ⟨fun h => ht.1.1.not_ge ((mem_small.mp h).2.trans (bot_mono hh
    (by norm_num [zeroCut] : zeroCut ≤ 3/4))),fun h => (mem_belt.mp h).1.1.not_ge
      (ht.1.2.trans (bot_mono hh (by norm_num [lowMark] : 7/8 ≤ lowMark)))⟩

lemma free_cop (hp : p.Prime) (he : p ∉ P) (ha : a ∈ sm R P) : p.Coprime a :=
  hp.coprime_iff_not_dvd.mpr (fun hd =>
    he ((mem_filter.mp ha).2 (hp.mem_primeFactors hd (sm_pos ha).ne')))

lemma zones_data (hh : 0 ≤ ll H) (hw : w ≤ root H) (hl : l ≠ 0) (he : l.natAbs ≤ w)
    (R : ℕ) (hW : ∀ n, 0 < n → |W n| ≤ C) (hV : ∀ n, 0 < n → |V n| ≤ C) :
    Data R w C l (witness H) (sm R (small w)) (sm R (outerP H w)) (coeff W) (coeff V) := by
  have h0 := Int.natAbs_pos.mpr hl
  have h1 := outer_free hh hw
  have hf (b : ℕ) (hb : b ∈ sm R (outerP H w)) : clearOf (small w) b :=
    Mark.clear_sm h1 (small_primes _) (sm_pos hb) (mem_filter.mp hb).2
  have hr (b : ℕ) (hb : b ∈ sm R (outerP H w)) : Rough w b :=
    (small_rough _ (sm_pos hb)).mp (hf b hb)
  refine ⟨coef_data hW _ _,coef_data hV _ _,h0.trans_le he,hr,
    fun _ hb => ((hr _ hb).cop (sm_pos hb) h0 he).symm,?_,?_⟩
  · have hc (a : ℕ) (ha : a ∈ sm R (small w)) (b : ℕ) (hb : b ∈ sm R (outerP H w)) :
        a.Coprime b := (clear_cop (sm_pos ha) (hf b hb) (mem_filter.mp ha).2).symm
    intro a ha d hd b hb e he
    have h2 := ((hc a ha b hb).mul_right (hc a ha e he)).mul_left
      ((hc d hd b hb).mul_right (hc d hd e he))
    exact Nat.Coprime.of_dvd (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) h2
  · intro p hp
    obtain ⟨h3,h4⟩ := witness_free hh hp
    have ht := witness_p H _ hp
    exact ⟨fun a ha => free_cop ht (fun h => h3 (small_sub hw h)) ha,
      fun b hb => free_cop ht (fun h => (mem_union.mp h).elim
        (fun h => h3 (mem_sdiff.mp h).1) h4) hb⟩
end Center

end DM
end

-- BoundedI
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

open OGP.Shift (indices)
open ASingle.TI (bil)

def projected (u : ℝ) (H w : ℕ) (W V : ℕ → ℝ) (n : ℕ) : ℂ :=
  main (Scale.bottom u H) (small w) (outerP H w) W V n

lemma wit_size (hh : 0 ≤ ll H) (hp : p ∈ witness H) : root H < p :=
  (bot_mono hh (by norm_num [zeroCut] : zeroCut ≤ 3/4)).trans_lt (mem_belt.mp hp).1.1

lemma wit_shift (hh : 0 ≤ ll H) (hw : w ≤ root H) (hl : l.natAbs ≤ w) :
    ∀ p ∈ witness H, l.natAbs < p := fun _ hp => (hl.trans hw).trans_lt (wit_size hh hp)

lemma project_bd (hr : Scale.bottom u H ≤ H) (w : ℕ) (hW : ∀ n, 0 < n → |W n| ≤ C)
    (hV : ∀ n, 0 < n → |V n| ≤ C) (n : ℕ) :
    ‖projected u H w W V n‖ ≤ ceiling H C := by
  rw [projected,cast_abs]
  exact main_le (small_primes w) (outer_primes H w) hr hW hV n

lemma shift_small (hx : ShiftBox H X l) (hh : 0 ≤ ll H) (hp : 0 < Real.log H)
    (hk : 1 ≤ K) (hw : Scale.pw K H ≤ w) : l.natAbs ≤ w := by
  have he := (hx.2.2.2.trans_eq (pw_one hp).symm).trans ((pw_mono hh hk).trans hw)
  exact Nat.cast_le.mp he

theorem bounded_i (hu : highMark < u) (hu' : u < 1) (D x : ℝ) (l : ℤ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ H : ℕ in atTop, ∀ X, ShiftBox H X l →
      ∀ w : ℕ, Scale.pw K H ≤ w → w ≤ root H →
      ∀ W V, (∀ n, 0 < n → |W n| ≤ Scale.pw D H) → (∀ n, 0 < n → |V n| ≤ Scale.pw D H) →
      ∀ f, Dom (fun _ => 1) f →
        ‖dotSum (direct (witness H) l X) l f (projected u H w W V)‖ ≤ 2*(H * Scale.pw x H) := by
  obtain ⟨K,hk,hr⟩ := rows_small hu.le hu' D x
  refine ⟨K,hk,?_⟩
  filter_upwards [hr,flaw_small hu hu' D x l,grow_ll.nn,tlog.eventually_gt_atTop 0]
    with H hh he hl hp X hx w hw hw' W V hW hV f hf
  have ha := shift_small hx hl hp hk hw
  have hd := zones_data hl hw' hx.1 ha (Scale.bottom u H) hW hV
  have hy : move l X ≤ H := by have := hx.2.1;unfold move;omega
  have h1 := he X hx _ _ ((small_sub hw').trans (roots_sub hl)) (outer_sub hl w)
    W V hW hV f hf.bd hf.mul
  rw [flaw_eq] at h1
  have h2 := hh w hw hw' (move l X) hy _ _ _ _ _ hd f (divide (witness H) f)
    hf.bd (divide_le _ hf.bd)
  rw [← bil_eq (wit_shift hl hw' ha)] at h2
  rw [two_mul]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h1 h2)
end Center

end DM
end

-- WideI
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

lemma transfer_i (ha : applicable U D B H) (hs : S ⊆ Icc 1 H)
    (hD : 1 ≤ Scale.pw D H) (hg : ∀ n, ‖g n‖ ≤ Scale.pw D H)
    (he : ∀ f, Dom (fun _ => 1) f → ‖∑ m ∈ S, f m * g m‖ ≤ 2*((H:ℝ)/(Real.log H)^B))
    (hf : Dom U f) : ‖∑ n ∈ S, f n * g n‖ ≤ (H:ℝ)/Real.log H := by
  have hp := pw_pos D H
  have hn : (Scale.pw D H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  refine ha S hs g (fun n => g n / Scale.pw D H) ?_ ?_ _ hp.le le_rfl ?_ f hf
  · intro n _
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact (div_le_one hp).mpr (hg n)
  · intro r hr ht hm
    simp only [← mul_div_assoc,← sum_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact (div_le_self (norm_nonneg _) hD).trans (by rw [mul_div_assoc]; exact he r ⟨hr,ht,hm⟩)
  · exact fun _ _ => (div_mul_cancel₀ _ hn).symm

lemma direct_transpose (P : Finset ℕ) (l : ℤ) (X : ℕ) (f g : ℕ → ℂ) :
    dotSum (direct P l X) l f g =
      ∑ m ∈ reverse P l X, f m * g (move (-l) m) :=
  by
    unfold direct reverse
    convert transpose l X f g (fun m => ¬clearOf P m) using 2 <;> congr 1

theorem wide_i (hr : Robust U) (hu : highMark < u) (hu' : u < 1) (D : ℝ) (l : ℤ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ H : ℕ in atTop, ∀ X, ShiftBox H X l →
      ∀ w : ℕ, Scale.pw K H ≤ w → w ≤ root H →
      ∀ W V, (∀ n, 0 < n → |W n| ≤ Scale.pw D H) → (∀ n, 0 < n → |V n| ≤ Scale.pw D H) →
      ∀ f, Dom U f →
        ‖dotSum (direct (witness H) l X) l f (projected u H w W V)‖ ≤ (H:ℝ)/Real.log H := by
  obtain ⟨E,he⟩ := ceiling_size D
  let A := max (E+1) 1
  have hA : E < A := lt_of_lt_of_le (by linarith : E < E+1) (le_max_left _ _)
  obtain ⟨B,_,hb⟩ := hr.apply A
  obtain ⟨K,hk,hz⟩ := bounded_i hu hu' D (-(B:ℝ)) l
  refine ⟨K,hk,?_⟩
  filter_upwards [hb,hz,bot_le hu'.le,he.le hA,grow_ll.nn,tlog.eventually_gt_atTop 0]
    with H ha hi hrh hd hh hp X hx w hw hw' W V hW hV f hf
  have hz' : 1 ≤ Scale.pw A H := (pw_zero H).symm.le.trans
    (pw_mono hh (zero_le_one.trans (le_max_right _ _)))
  rw [direct_transpose]
  refine transfer_i ha (reverse_sub hx _) hz' (g := fun m => projected u H w W V (move (-l) m))
    (fun m => (project_bd ?_ w hW hV _).trans hd) ?_ hf
  · exact hrh
  · intro r h
    have ht := hi X hx w hw hw' W V hW hV r h
    rw [direct_transpose,pw_neg,pw_eq hp,Real.rpow_natCast,← mul_div_assoc,mul_one] at ht
    exact ht
end Center

end DM
end

-- Clamps
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

def trim (D : ℝ) (H : ℕ) (W : ℕ → ℝ) (n : ℕ) : ℝ := min (W n) (Scale.pw D H)

def further (W : ℕ → ℝ) (H w n : ℕ) := W (part (middleP H w) n) * tag W H n

lemma trim_nn (D : ℝ) (H : ℕ) (hw : ∀ n, 0 ≤ W n) (n : ℕ) :
    0 ≤ trim D H W n := le_min (hw n) (pw_pos _ _).le

lemma trim_bd (D : ℝ) (H : ℕ) (hw : ∀ n, 0 ≤ W n) (n : ℕ) (_hn : 0 < n) :
    |trim D H W n| ≤ Scale.pw D H := by
  rw [abs_of_nonneg (trim_nn D H hw n)]
  exact min_le_right _ _

lemma further_nn (hw : PosMul W) (H w n : ℕ) : 0 ≤ further W H w n :=
  mul_nonneg (hw.nn _) (sum_nonneg fun _ _ => hw.nn _)

lemma further_part (hn : 0 < n) (W : ℕ → ℝ) (H w : ℕ) :
    further W H w (part (outerP H w) n) = further W H w n := by
  unfold further tag
  rw [part_nest (middle_primes H w) (outer_primes H w) subset_union_left,
    hits_nest (marks_prime H) (outer_primes H w) subset_union_right hn]

lemma shell_fact (hw : PosMul W) (hr : w ≤ root H) (n : ℕ) :
    shell W H n = front W w n * further W H w n := by
  have he : part (small (root H)) n = part (small w) n * part (middleP H w) n := by
    unfold part powers middleP
    rw [← prod_sdiff (small_sub hr),mul_comm]
  have hd : Disjoint (small w) (middleP H w) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  have hp := small_primes w
  have hq := middle_primes H w
  have hc := clear_cop (part_pos hp n)
    (Mark.clear_sm hd hp (part_pos hq n) (part_smooth hq n)) (part_smooth hp n)
  unfold shell front further
  rw [he,hw.mul _ _ (part_pos hp n) (part_pos hq n) hc.symm,mul_assoc]

def height (x : ℝ) := 3*x + 2

lemma trim_on (hn : 0 < n) (he : SoundPair J l x y u H n) (hw : Tame J κ Z W)
    (hz : Z ≤ Scale.pw x H) (hh : 0 ≤ ll H) (w : ℕ) :
    trim (height x) H W (part (small w) n) = front W w n := by
  exact min_eq_left ((he.limit hw hz hn (part_dvd (small_primes w) n)).trans
    (pw_mono hh (by unfold height; linarith)))

lemma trim_further_on (hn : 0 < n) (he : SoundPair J l x y u H n) (hw : Tame J κ Z W)
    (hz : Z ≤ Scale.pw x H) (hh : 0 ≤ ll H) (ht : 4 ≤ Scale.pw 1 H)
    (hm : ∀ p ∈ marks H, W p ≤ 4) (w : ℕ) :
    trim (height x) H (further W H w) (part (outerP H w) n) = further W H w n := by
  have h1 := he.limit hw hz hn (part_dvd (middle_primes H w) n)
  have h2 := tag_bound hw.toPosMul hm n
  have h3 := (hits_omega (marks_prime H) hn).trans he.left.count
  have h4 := h2.2.trans (mul_le_mul h3 ht (by norm_num) (pw_pos _ _).le)
  unfold trim
  rw [further_part hn]
  refine min_eq_left ((mul_le_mul h1 h4 h2.1 (pw_pos _ _).le).trans ?_)
  rw [← pw_add,← pw_add]
  exact pw_mono hh (by unfold grain height; linarith)
end Center

end DM
end

-- RestoreI
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

open OGP.Shift (indices)
variable {i : ℕ} {c z : ℝ} {β : ℕ → ℂ}

lemma pay_nn (H : ℕ) : 0 ≤ pay H := mul_nonneg (Nat.cast_nonneg _) (pw_pos _ _).le

lemma direct_split (P : Finset ℕ) (l : ℤ) (X : ℕ) (f g : ℕ → ℂ) :
    dotSum (indices l X) l f g =
      dotSum ((indices l X).filter (fun n => clearOf P (move l n))) l f g +
      dotSum (direct P l X) l f g := by
  unfold dotSum direct
  rw [sum_filter_add_sum_filter_not]

lemma restore (ha : Account W V J j κ Z c l x y u H i) (hx : ShiftBox H X l) (hf : Dom V f)
    (hg : routine J κ H g) (hb : ∀ n, 0 < n → ‖β n‖ ≤ ‖g n‖)
    (he : ∀ n, 0 < n → SoundPair J l x y u H n → g n = β n)
    (hm : ∀ S, SetOK J l x y u H S → (∀ n ∈ S, clearOf (witness H) (move l n)) →
      ‖dotSum S l f g‖ ≤ pay H) :
    ‖dotSum (indices l X) l f g - dotSum (direct (witness H) l X) l f β‖ ≤ 4*pay H := by
  have hs := scope_of hx
  let E := SoundPair J l x y u H
  have h1 : ∀ S, scope H l S → (∀ n ∈ S, clearOf (witness H) (move l n)) →
      ‖dotSum S l f g‖ ≤ pay H + pay H := by
    intro S ht hd
    refine (dot_piece S l f g E).trans (add_le_add ?_
      (ha.bad hf (ht.sub (filter_subset _ _)) (fun _ hn => (mem_filter.mp hn).2) hg))
    exact hm _ ⟨ht.sub (filter_subset _ _),fun _ hn => (mem_filter.mp hn).2⟩
      (fun n hn => hd n (mem_filter.mp hn).1)
  have h2 : ∀ S, scope H l S → ‖dotSum S l f g - dotSum S l f β‖ ≤ pay H + pay H := by
    intro S ht
    rw [← dot_sub]
    refine (dot_piece _ _ _ _ E).trans (add_le_of_nonpos_of_le ?_ ?_)
    · have hz : dotSum (S.filter E) l f (fun n => g n - β n) = 0 := by
        refine sum_eq_zero (fun n hn => ?_)
        obtain ⟨hn',hn''⟩ := mem_filter.mp hn
        simp only [he n (ht.left hn') hn'',sub_self,zero_mul]
      rw [hz,norm_zero]
    · rw [dot_sub]
      have hb' : routine J κ H β := fun n hn => (hb n hn).trans (hg n hn)
      refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
      · exact ha.bad hf (ht.sub (filter_subset _ _)) (fun _ hn => (mem_filter.mp hn).2) hg
      · exact ha.bad hf (ht.sub (filter_subset _ _)) (fun _ hn => (mem_filter.mp hn).2) hb'
  rw [direct_split (witness H) l X f g,add_sub_assoc]
  exact (norm_add_le ..).trans ((add_le_add
    (h1 _ (hs.sub (filter_subset _ _)) (fun _ hn => (mem_filter.mp hn).2))
    (h2 _ (hs.sub (filter_subset _ _)))).trans_eq (by ring))
end Center

end DM
end

-- Shades
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

open OGP.Shift (indices)
variable {i : ℕ} {c z : ℝ} {β : ℕ → ℂ}

def low (W : ℕ → ℝ) (x : ℝ) (H w n : ℕ) := trim (height x) H W (part (small w) n)
def high (W : ℕ → ℝ) (x : ℝ) (H w : ℕ) := trim (height x) H (further W H w)
def shortShell (W : ℕ → ℝ) (x : ℝ) (H w n : ℕ) :=
  low W x H w n * high W x H w (part (outerP H w) n)
def shade (W : ℕ → ℝ) (j : ℕ) (c x : ℝ) (H w n : ℕ) :=
  alpha (onRough W j) c H * shortShell W x H w n
def factor (W : ℕ → ℝ) (j : ℕ) (c x u : ℝ) (H w : ℕ) :=
  alpha (onRough W j) c H * avg (sm (Scale.bottom u H) (outerP H w)) (coeff (high W x H w))

lemma low_le (hw : PosMul W) (x : ℝ) (H w n : ℕ) :
    0 ≤ low W x H w n ∧ low W x H w n ≤ front W w n :=
  ⟨trim_nn _ _ hw.nn _,min_le_left _ _⟩

lemma shortShell_le (hw : PosMul W) (hr : w ≤ root H) (hn : 0 < n) (x : ℝ) :
    0 ≤ shortShell W x H w n ∧ shortShell W x H w n ≤ shell W H n := by
  have hl := low_le hw x H w n
  have h1 : 0 ≤ high W x H w (part (outerP H w) n) := trim_nn _ _ (further_nn hw H w) _
  have h2 : high W x H w (part (outerP H w) n) ≤ further W H w n :=
    (min_le_left _ _).trans_eq (further_part hn _ _ _)
  rw [shell_fact hw hr]
  exact ⟨mul_nonneg hl.1 h1,mul_le_mul hl.2 h2 h1 (hl.1.trans hl.2)⟩

lemma restore_low (ha : Account W V J j κ Z c l x y u H i) (hx : ShiftBox H X l)
    (hf : Dom V f) (hj : J ≤ w) (hr : w ≤ root H) :
    ‖dotSum (indices l X) l f (fun n => (front W w n:ℂ)) -
      dotSum (direct (witness H) l X) l f (fun n => (low W x H w n:ℂ))‖ ≤ 4*pay H := by
  have ho : Allowed W J H (front W w) := Or.inr ⟨w,hj,hr,rfl⟩
  refine restore ha hx hf (routine.allowed ha.first ha.hz ho) ?_ ?_ ?_
  · intro n _
    simp only [Complex.norm_real,Real.norm_eq_abs]
    have h := low_le ha.first.toPosMul x H w n
    rw [abs_of_nonneg h.1,abs_of_nonneg (h.1.trans h.2)]
    exact h.2
  · exact fun _ hn he => congrArg Complex.ofReal (trim_on hn he ha.first ha.hz' ha.ll w).symm
  · exact fun S hs he => (dot_abs ..).trans (exact_bill ha.ll hf
      (front_mul ha.first.toPosMul w) (ha.ledger.miss S hs he _ ho))

lemma restore_shade (ha : Account W V J j κ Z c l x y u H i) (hx : ShiftBox H X l)
    (hf : Dom V f) (hr : w ≤ root H) :
    ‖dotSum (indices l X) l f (fun n => (shadow W j c H n:ℂ)) -
      dotSum (direct (witness H) l X) l f (fun n => (shade W j c x H w n:ℂ))‖ ≤ 4*pay H := by
  refine restore ha hx hf (routine.shadow ha.first ha.mark ha.mild ha.head) ?_ ?_ ?_
  · intro n hn
    have h := shortShell_le ha.first.toPosMul hr hn x
    simp only [Complex.norm_real,Real.norm_eq_abs,shade,Twin.shadow,abs_mul]
    rw [abs_of_nonneg h.1,abs_of_nonneg (h.1.trans h.2)]
    exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)
  · intro n hn he
    have h4 := ha.four.trans (pw_mono ha.ll (by norm_num [grain] : grain ≤ 1))
    unfold shade Twin.shadow shortShell low high
    rw [trim_on hn he ha.first ha.hz' ha.ll w,
      trim_further_on hn he ha.first ha.hz' ha.ll h4 ha.mark w,
      shell_fact ha.first.toPosMul hr]
  · exact fun S hs he => (dot_abs ..).trans (shadow_bill ha.first.toPosMul ha.mark
      ha.ll ha.four ha.mild hf hs (ha.ledger.miss S hs he _ ha.root_ok))
end Center

end DM
end
