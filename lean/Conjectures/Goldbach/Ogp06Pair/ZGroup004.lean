import Conjectures.Goldbach.Ogp06Pair.ZGroup003

-- OuterMatch
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma basic_law (hv : 0 < v) (he : v ≤ grain) :
    ∀ᶠ H : ℕ in atTop, ∀ w, w ≤ Scale.bottom v H → ∀ Q,
      law H Q (onRough (fun _ => 1) w) (uni (small w)) (Scale.sigma v H) (ticket H Q) := by
  filter_upwards [grow_ll.nn,extra_exp hv he zero_le_one (by norm_num : (0:ℝ) ≤ 3)
    (by norm_num)] with H hn ht w hw Q
  have hp := small_primes w
  have hh (p : ℕ) (h : p ∈ small w) :=
    sig_test ((mem_small.mp h).2.trans hw) (hp p h).pos
  refine (law_flat hp (sig_nn hv.le hn) (sig_le v H) hh H Q).mono ?_
  have hu := ht _ (small_sub hw)
  rw [one_mul] at hu
  exact mul_le_mul_of_nonneg_left hu (by positivity)

def sync (V : ℕ → ℝ) (v : ℝ) (H w : ℕ) (z : ℝ) :=
    0 ≤ z ∧ z ≤ Scale.pw 1 H ∧ ∀ Q,
    law H Q (onRough V w) (z*uni (small w)) (Scale.sigma v H) (ticket H Q) ∧
    law H Q (onRough (fun _ => 1) w) (uni (small w)) (Scale.sigma v H) (ticket H Q)

lemma sync_ok (hb : Base J (onRough V J) c) (hv : 0 < v) (he : v ≤ grain) :
    ∀ᶠ H : ℕ in atTop, ∀ w, J ≤ w → w ≤ Scale.bottom v H → ∃ z, sync V v H w z := by
  filter_upwards [outer_law hb hv he,basic_law hv he,
    extra_exp hv he hb.pos.le (by norm_num : (0:ℝ) ≤ 2) (by norm_num)]
    with H hf hg hh w hJ hw
  obtain ⟨z,hz,he',hl⟩ := hf _ hJ hw
  have h := uni_lower (small_primes w)
  have hp := pos_of_mul_pos_left (zero_lt_one.trans_le h) (Real.exp_pos _).le
  refine ⟨z / uni (small w),div_nonneg hz hp.le,?_,fun Q =>
    ⟨by rw [div_mul_cancel₀ _ hp.ne'];exact hl _,hg _ hw Q⟩⟩
  have ha := mul_le_mul_of_nonneg_left h hb.pos.le
  rw [mul_one,mul_comm (uni _),← mul_assoc] at ha
  exact (div_le_iff₀ hp).mpr ((he'.trans ha).trans
    (mul_le_mul_of_nonneg_right (hh _ (small_sub hw)) hp.le))

def residue (V : ℕ → ℝ) (w : ℕ) (z : ℝ) (n : ℕ) : ℝ :=
  onRough V w n - z * onRough (fun _ => 1) w n

lemma residue_off (ha : 0 < a) (hs : smoothOn (small w) a)
    (hh : ¬ n.Coprime a) (V : ℕ → ℝ) (z : ℝ) :
    residue V w z n = 0 := by
  have he : ¬ clearOf (small w) n := fun h => hh (clear_cop ha h hs)
  simp [residue,onRough,Sift.strip,he]
end Duo

end DM
end

-- Twisted
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def twisted (U : ℕ → ℝ) (χ : DirichletCharacter ℂ q) (X : ℕ) :=
    ∑ n ∈ Icc 1 X, (U n:ℂ) * χ (n:ZMod q)

lemma twisted_basic (V : ℕ → ℝ) (hq : 0 < q) (hs : smoothOn (small w) q)
    (χ : DirichletCharacter ℂ q) (X : ℕ) :
    twisted (onRough V w) χ X = pre (onRough V w) (bare ⟨q,hq,χ,0⟩) X := by
  rw [pre,Nat.floor_natCast,twisted]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : clearOf (small w) n
  · have hc : IsUnit (n:ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr (clear_cop hq h hs)
    by_cases he : χ = 1
    · simp only [he,MulChar.one_apply hc,bare,ite_true]
    simp only [bare,ite_eq_right he]
  simp [onRough,Sift.strip,h]

lemma twisted_discrepancy (V : ℕ → ℝ) (hq : 0 < q) (hs : smoothOn (small w) q)
    (χ : DirichletCharacter ℂ q) (z : ℝ) (X : ℕ) :
    twisted (residue V w z) χ X =
    Sift.discrepancy (onRough V w) (bare ⟨q,hq,χ,0⟩)
      (Sift.center ⟨q,hq,χ,0⟩ (z*uni (small w))) X -
    z * Sift.discrepancy (onRough (fun _ => 1) w) (bare ⟨q,hq,χ,0⟩)
      (Sift.center ⟨q,hq,χ,0⟩ (uni (small w))) X := by
  rw [Sift.discrepancy,Sift.discrepancy,← twisted_basic V hq hs,
    ← twisted_basic _ hq hs,mul_comm z,center_mul]
  have he : twisted (residue V w z) χ X = twisted (onRough V w) χ X -
      z * twisted (onRough (fun _ => 1) w) χ X := by
    simp only [twisted,residue,Complex.ofReal_sub,Complex.ofReal_mul,sub_mul,
      sum_sub_distrib,mul_assoc,mul_sum]
  rw [he,Complex.ofReal_mul]
  ring

def twistBound (H Q : ℕ) (v : ℝ) :=
  (1+Scale.pw 1 H) * (ticket H Q * (H:ℝ)^(Scale.sigma v H))

lemma twist_nn (H Q : ℕ) (v : ℝ) : 0 ≤ twistBound H Q v :=
  mul_nonneg (add_nonneg zero_le_one (pw_pos _ _).le)
    (mul_nonneg (ticket_nn H Q) (by positivity))
end Duo

end DM
end

-- TwistRate
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma sync.twist (ht : sync V v H w z) (hv : 0 < v) (he : 0 ≤ ll H)
    (hq : 0 < q) (hs : smoothOn (small w) q) (ha : q ≤ R)
    (χ : DirichletCharacter ℂ q) (hX : X ≤ H) :
    ‖twisted (residue V w z) χ X‖ ≤ twistBound H R v := by
  let t : Sound := ⟨q,hq,χ,0⟩
  have hl := ht.2.2 R
  have hf := hl.1 t ha X (Nat.cast_nonneg _) (Nat.cast_le.mpr hX)
  have hg := hl.2 t ha X (Nat.cast_nonneg _) (Nat.cast_le.mpr hX)
  have hm := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg X) (Nat.cast_le.mpr hX) (sig_nn hv.le he))
    (ticket_nn H R)
  rw [twisted_discrepancy V hq hs χ z X]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,twistBound]
  rw [add_mul,one_mul]
  exact add_le_add (hf.trans hm)
    (mul_le_mul ht.2.1 (hg.trans hm) (norm_nonneg _) (pw_pos _ _).le)

def colored (U : ℕ → ℝ) (r : ZMod q) (X : ℕ) :=
  ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => r = (n:ZMod q)), U n

lemma colored_identity [NeZero q] (U : ℕ → ℝ) {r : ZMod q} (hr : IsUnit r) (X : ℕ) :
    (q.totient:ℂ) * colored U r X =
      ∑ χ : DirichletCharacter ℂ q, χ r⁻¹ * twisted U χ X := by
  unfold colored twisted
  rw [Complex.ofReal_sum,sum_filter,mul_sum]
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simp_rw [mul_left_comm (b:=(U n:ℂ)),← mul_sum]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hr]
  split <;> ring
end Duo

end DM
end

-- ClassBound
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma sync.color (ht : sync V v H w z) (hv : 0 < v) (he : 0 ≤ ll H)
    (hq : 0 < q) (hs : smoothOn (small w) q) (ha : q ≤ R)
    (r : ZMod q) (hX : X ≤ H) :
    |colored (residue V w z) r X| ≤ twistBound H R v := by
  let : NeZero q := ⟨hq.ne'⟩
  by_cases hu : IsUnit r
  · have hp : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
    apply le_of_mul_le_mul_left _ hp
    rw [← Real.norm_eq_abs,← Complex.norm_real,← Complex.norm_natCast,
      ← norm_mul,colored_identity _ hu]
    refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => twistBound H R v)
      (fun χ _ => ?_)).trans ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
        (ht.twist hv he hq hs ha χ hX)
    rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,Complex.norm_natCast]
  have hz : colored (residue V w z) r X = 0 := by
    refine sum_eq_zero fun n hn => residue_off hq hs ?_ _ _
    intro h
    exact hu ((mem_filter.mp hn).2.symm ▸ (ZMod.isUnit_iff_coprime n q).mpr h)
  rw [hz,abs_zero]
  exact twist_nn .. 

lemma fibers [NeZero q] (P : ZMod q → Prop) (U : ℕ → ℝ) (X : ℕ) :
    ∑ n ∈ Icc 1 X, (if P (n:ZMod q) then U n else 0) =
      ∑ r ∈ (univ : Finset (ZMod q)).filter P, colored U r X := by
  have he : ∀ r : ZMod q, colored U r X =
      ∑ n ∈ Icc 1 X, (if r = (n:ZMod q) then U n else 0) := by
    intro r
    rw [colored,sum_filter]
  simp_rw [he]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simp

lemma sync.classes (ht : sync V v H w z) (hv : 0 < v) (he : 0 ≤ ll H)
    (hq : 0 < q) (hs : smoothOn (small w) q) (ha : q ≤ R)
    (P : ZMod q → Prop) (hX : X ≤ H) :
    |∑ n ∈ Icc 1 X, (if P (n:ZMod q) then residue V w z n else 0)| ≤
      R * twistBound H R v := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [fibers]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun r _ =>
    ht.color hv he hq hs ha r hX)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (twist_nn ..)
  apply Nat.cast_le.mpr
  exact (card_filter_le _ _).trans (by rw [card_univ,ZMod.card];exact ha)
end Duo

end DM
end

-- ShiftedClass
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def slice (U : ℕ → ℝ) (l : ℤ) (a b X : ℕ) :=
    ∑ n ∈ (indices l X).filter (fun n => b ∣ move l n),
      if a ∣ n then U (move l n/b) else 0

def testClass (l : ℤ) (b : ℕ) (t : ZMod a) : Prop := (l:ZMod a) = b * t

lemma class_on (hh : 0 < (n:ℤ)+l) (hd : b ∣ move l n) :
    testClass (a:=a) l b (↑(move l n/b)) ↔ a ∣ n := by
  have ht : ((b*(move l n/b):ℕ):ℤ) = n+l := by
    rw [Nat.mul_div_cancel' hd,move,Int.toNat_of_nonneg hh.le]
  rw [testClass,← Nat.cast_mul,← Int.cast_natCast,ht,
    ZMod.intCast_eq_intCast_iff_dvd_sub,add_sub_cancel_right,Int.natCast_dvd_natCast]

lemma slice_eq (U : ℕ → ℝ) (l : ℤ) (a : ℕ) (hb : 0 < b) (X : ℕ) :
    slice U l a b X = ∑ t ∈ Ioc (l.toNat/b) (move l X/b),
      if testClass (a:=a) l b (t:ZMod a) then U t else 0 := by
  have he {n} (hn : n ∈ indices l X) : l.toNat < move l n ∧ move l n ≤ move l X := by
    simp only [indices,mem_filter,mem_Icc,move] at *
    omega
  refine sum_bij (fun n _ => move l n/b) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    rw [mem_Ioc,Nat.div_lt_iff_lt_mul hb,mul_comm,Nat.mul_div_cancel' hd]
    exact ⟨(he hn).1,Nat.div_le_div_right (he hn).2⟩
  · intro n hn m hm hh
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨hm,hb'⟩ := mem_filter.mp hm
    have ht : move l n = move l m := by
      rw [← Nat.mul_div_cancel' hd,hh,Nat.mul_div_cancel' hb']
    rw [← undo (mem_filter.mp hn).2,ht,undo (mem_filter.mp hm).2]
  · intro t ht
    rw [mem_Ioc,Nat.div_lt_iff_lt_mul hb,Nat.le_div_iff_mul_le hb,mul_comm] at ht
    have hm : move l (move (-l) (b*t)) = b*t := by unfold move at *;omega
    refine ⟨move (-l) (b*t),mem_filter.mpr ⟨?_,by rw [hm];exact dvd_mul_right _ _⟩,?_⟩
    · simp only [indices,mem_filter,mem_Icc,move] at *
      omega
    rw [hm,Nat.mul_div_cancel_left _ hb]
  · intro n hn
    rw [class_on (mem_filter.mp (mem_filter.mp hn).1).2 (mem_filter.mp hn).2]
    split_ifs <;> rfl
end Duo

end DM
end

-- SliceBound
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma interval_split (h : m ≤ n) (W : ℕ → ℝ) :
    ∑ i ∈ Ioc m n, W i =
    (∑ i ∈ Icc 1 n, W i) - ∑ i ∈ Icc 1 m, W i := by
  have hi : Icc 1 m ⊆ Icc 1 n := Icc_subset_Icc le_rfl h
  rw [← sum_sdiff_eq_sub hi,show (Icc 1 n : Finset ℕ) \ Icc 1 m = Ioc m n by
    ext;rw [Finset.mem_sdiff,mem_Icc,mem_Icc,mem_Ioc];omega]

lemma sync.slice_cost (ht : sync V v H w z) (hv : 0 < v) (he : 0 ≤ ll H)
    (ha : a ∈ sm R (small w)) (hb : 0 < b) (hx : ShiftBox H X l) :
    |slice (residue V w z) l a b X| ≤ 2 * (R * twistBound H R v) := by
  have hu : l.toNat ≤ move l X := by unfold move;omega
  have hm : move l X/b ≤ H := (Nat.div_le_self _ _).trans (by
    have := hx.2.1; unfold move;omega)
  have hh : l.toNat/b ≤ move l X/b := Nat.div_le_div_right hu
  have hs {Y : ℕ} := ht.classes (X:=Y) hv he (sm_pos ha) (mem_filter.mp ha).2 (sm_le ha) (testClass l b)
  rw [slice_eq _ _ _ hb,interval_split hh,two_mul]
  exact (abs_sub ..).trans (add_le_add (hs hm) (hs (hh.trans hm)))

def cross (S : Finset ℕ) (W V U : ℕ → ℝ) (l : ℤ) (X : ℕ) :=
    pairing (sumAt S (coeff W)) (Mark.con S V U) l X

lemma cross_eq (S : Finset ℕ) (W V U : ℕ → ℝ) (l : ℤ) (X : ℕ) :
    cross S W V U l X =
      ∑ a ∈ S, ∑ b ∈ S, coeff W a * V b * slice U l a b X := by
  simp only [cross,pairing,sumAt,Mark.con,Mark.hits,sum_filter,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [slice,sum_filter,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> ring
end Duo

end DM
end

-- ExpansionCost
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma cross_bound (ht : sync V v H w z) (hv : 0 < v) (he : 0 ≤ ll H)
    (hx : ShiftBox H X l) (hg : PosMul V) (W : ℕ → ℝ) (R : ℕ) :
    |cross (sm R (small w)) W V (residue V w z) l X| ≤
      ((∑ a ∈ sm R (small w), |coeff W a|) * ∑ b ∈ sm R (small w), V b) *
        (2 * (R * twistBound H R v)) := by
  rw [cross_eq,sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a ha => ?_)
  rw [mul_sum,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun b hb => ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (hg.nn b)]
  exact mul_le_mul_of_nonneg_left (ht.slice_cost hv he ha (sm_pos hb) hx)
    (mul_nonneg (abs_nonneg _) (hg.nn _))

lemma sm_cost (hg : Tame J κ Z V) (hv : 0 < v) (he : v ≤ grain) (u : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ w, w ≤ Scale.bottom v H →
      (∑ b ∈ sm (Scale.bottom u H) (small w), V b) ≤ Scale.top u H * Scale.pw 1 H := by
  filter_upwards [envelope hg hv he] with H hh w hw
  have hp := small_primes w
  have ha := rankin hg.toPosMul hp (sm_sub_box hp (Scale.bottom u H)) zero_lt_one
    (fun n hn => Nat.one_le_cast.mpr (sm_pos hn)) (sig_le v H)
  rw [Real.one_rpow,div_one] at ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha.trans (hh _ (small_sub hw) _))
    (top_pos _ _).le)
  rw [Sound.pop,mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr (sm_pos hn)),mul_comm]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (sm_le hn)).trans
    (Nat.floor_le (top_pos _ _).le)) (hg.nn _)
end Duo

end DM
end

-- AbsorbCross
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def totalCost (H : ℕ) (u v : ℝ) :=
    ((Scale.top u H * Scale.pw 2 H) * (Scale.top u H * Scale.pw 1 H)) *
      (2 * ((Scale.bottom u H:ℝ) * twistBound H (Scale.bottom u H) v))

lemma total_le (H : ℕ) (u v : ℝ) :
    totalCost H u v ≤ (Scale.top u H)^4 * (H:ℝ)^(Scale.sigma v H) *
      (4*(Scale.pw 2 H * Scale.pw 1 H)*((1+Scale.pw 1 H)*Scale.pw 1 H)) := by
  have ht := top_pos u H
  have hf : (Scale.bottom u H:ℝ) ≤ Scale.top u H := Nat.floor_le ht.le
  have hg : (Scale.bottom u H:ℝ) + 1 ≤ 2 * Scale.top u H := by linarith [top_one u H]
  have h1 := pw_pos 1 H
  have h2 := pw_pos 2 H
  unfold totalCost
  have hc : twistBound H (Scale.bottom u H) v ≤
      (1+Scale.pw 1 H) * ((2 * Scale.top u H * Scale.pw 1 H) * (H:ℝ)^(Scale.sigma v H)) := by
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hg h1.le) (by positivity)) (by positivity)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul hf hc (twist_nn ..) ht.le) (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ (Scale.top u H * Scale.pw 2 H) * (Scale.top u H * Scale.pw 1 H))).trans_eq ?_
  ring

lemma total_drop (hv : v < 1) (hu : u < 1 + -v) (x : ℝ) :
    ∀ᶠ H : ℕ in atTop, totalCost H u v ≤ bill H x := by
  have hf := ((pw_grow 2).mul (pw_grow 1)).left (by norm_num : (0:ℝ) ≤ 4)
  have hg := ((grow_const zero_le_one).add (pw_grow 1)).mul (pw_grow 1)
  have ht := (top_ratio hu (by linarith) 4).mul (hf.mul hg)
  filter_upwards [(ht (x-1)).le (by linarith : x-1 < x),tlog.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with H hh hp hn
  have he : (H:ℝ)^(Scale.pw (-v) H) = Scale.top (1 + -v) H := by
    rw [← top_raise,top_eq hp]
  refine (total_le H u v).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hh
    (Nat.cast_nonneg H)))
  rw [Scale.sigma,Real.rpow_sub (Nat.cast_pos.mpr hn),Real.rpow_one,he]
  exact le_of_eq (by ring)

lemma cross_small (hw : Tame J κ Z W) (hg : Tame J κ Z V) (h1 : Tame J κ Z (fun _ => 1))
    (hv : 0 < v) (he : v ≤ grain) (hu : u < 1 + -v) (x : ℝ) (l : ℤ) :
    ∀ᶠ H : ℕ in atTop, ∀ w, w ≤ Scale.bottom v H → ∀ z, sync V v H w z →
    ∀ X : ℕ, ShiftBox H X l →
      |cross (sm (Scale.bottom u H) (small w)) W V (residue V w z) l X| ≤ bill H x := by
  filter_upwards [grow_ll.nn,sm_cost hg hv he u,budgets_ok hw h1 hv he u,
    total_drop (by unfold grain at he;linarith) hu x] with H hh hV hW hd w hz z ht X hx
  refine (cross_bound ht hv hh hx hg.toPosMul W _).trans (le_trans ?_ hd)
  exact mul_le_mul_of_nonneg_right (mul_le_mul (short_cost (hW _ (small_sub hz)))
    (hV w hz) (sum_nonneg (fun _ _ => hg.nn _)) (mul_nonneg (top_pos _ _).le (pw_pos _ _).le))
    (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (twist_nn ..)))
end Duo

end DM
end

-- Clipped
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def clip (U : ℕ → ℝ) (w R n : ℕ) :=
    if part (small w) n ≤ R then U n else 0

lemma minor.clip (hw : minor J κ Z W) (w R : ℕ) :
    minor J κ Z (clip W w R) := by
  intro n hn
  unfold Duo.clip
  split
  · exact hw _ hn
  rw [abs_zero]
  exact (abs_nonneg _).trans (hw _ hn)

lemma clipped_residue (hg : PosMul V) (hn : 0 < n) (R w : ℕ) (z : ℝ) :
    Mark.con (sm R (small w)) V (residue V w z) n =
      clip V w R n - z * clip (front V w) w R n := by
  have he :
      Mark.con (sm R (small w)) V (residue V w z) n =
        Mark.con (sm R (small w)) V (onRough V w) n -
        z * Mark.con (sm R (small w)) V (onRough (fun _ => 1) w) n := by
    simp only [Mark.con,residue,mul_sub,sum_sub_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun a _ => mul_left_comm .. 
  have hp := small_primes w
  rw [he,onRough,onRough,Mark.con_part hp hn,Mark.con_part hp hn,
    ← Mark.split_weight hp hg hn]
  simp only [clip,front,mul_one]

lemma cross_clip (W : ℕ → ℝ) (hg : PosMul V) (R w X : ℕ) (l : ℤ) (z : ℝ) :
    cross (sm R (small w)) W V (residue V w z) l X =
      pairing (cut W R (small w)) (clip V w R) l X -
      z * pairing (cut W R (small w)) (clip (front V w) w R) l X := by
  rw [cross,pairing,pairing,pairing,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hm : 0 < move l n := by
    have he : 0 < (n:ℤ)+l := (mem_filter.mp hn).2
    unfold move;omega
  rw [clipped_residue hg hm,cut]
  ring
end Duo

end DM
end

-- CompareModel
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma clip_est (hw : Tame J κ Z W) (hv : minor J κ Z V)
    (hs : safe J κ Z l x y u H) (hx : ShiftBox H X l) (hz : w ≤ Scale.bottom y H) :
    |pairing (front W w) V l X -
      pairing (cut W (Scale.bottom u H) (small w)) (clip V w (Scale.bottom u H)) l X| ≤
        bill H (-4) := by
  apply replace hs hx (minor.front hw _) hv (minor.cut hw _ _) (hv.clip _ _)
  intro n hn hm h
  rw [cut_front hn h.left hz,clip,ite_eq_left (small_short hm h.right hz)]

lemma bill_mono (hh : 0 ≤ ll H) (h : x ≤ y) : bill H x ≤ bill H y :=
  mul_le_mul_of_nonneg_left (pw_mono hh h) (Nat.cast_nonneg _)

lemma bill_mul (H : ℕ) (x y : ℝ) : Scale.pw x H * bill H y = bill H (x+y) := by
  rw [bill,bill,pw_add,mul_left_comm]

lemma link {a b d e : ℝ} (hh : 0 ≤ ll H) (hc : 0 ≤ z) (hz : z ≤ Scale.pw 1 H)
    (ha : |a - d| ≤ bill H (-4)) (hb : |b - e| ≤ bill H (-4))
    (hk : |d - z*e| ≤ bill H (-3))
    (hu : bill H (-3) + (bill H (-3) + bill H (-3)) ≤ bill H (-2)) :
    |a - z*b| ≤ bill H (-2) := by
  have he : |z*e-z*b| ≤ bill H (-3) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hc,abs_sub_comm]
    refine (mul_le_mul hz hb (abs_nonneg _) (pw_pos _ _).le).trans_eq ?_
    rw [bill_mul,show (1:ℝ) + -4 = -3 by norm_num]
  exact (abs_sub_le a d _).trans ((add_le_add
    (ha.trans (bill_mono hh (by norm_num : (-4:ℝ) ≤ -3)))
    ((abs_sub_le d (z*e) _).trans (add_le_add hk he))).trans hu)

lemma compare_model (hw : Tame J κ Z W) (hg : Tame J κ Z V)
    (h1 : Tame J κ Z (fun _ => 1)) (hc : Control J κ l x y u)
    (hv : 0 < v) (he : v ≤ grain) (hy : v ≤ y) (hu : u < 1 + -v) :
    ∀ᶠ H : ℕ in atTop, ∀ w, w ≤ Scale.bottom v H → ∀ z, sync V v H w z →
    ∀ X : ℕ, ShiftBox H X l →
    |pairing (front W w) V l X - z * pairing (front W w) (front V w) l X| ≤
      bill H (-2) := by
  filter_upwards [grow_ll.nn,safe_ok hc Z,cross_small hw hg h1 hv he hu (-3) l,
    three (by norm_num : (-3:ℝ) < -2)] with H hh ha hs h3 w hz z ht X hx
  have hy' := hz.trans (bot_mono hh hy)
  have ht' := hs _ hz _ ht _ hx
  rw [cross_clip W hg.toPosMul] at ht'
  exact link hh ht.1 ht.2.1 (clip_est hw (minor.full hg) ha hx hy')
    (clip_est hw (minor.front hg _) ha hx hy') ht' h3
end Duo

end DM
end
