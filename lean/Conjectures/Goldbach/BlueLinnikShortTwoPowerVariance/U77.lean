import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U76
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger077 for the common LinnikFiveUnconditional environment.

/- MerantiMap -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
namespace Law
variable {f : α → β} (h : Law f) (P Q : Vec α) (M : Mat α)
include h

lemma raw_eq : f (rawForm P Q M) = rawForm (vec f P) (vec f Q) (mat f M) := by
  simp only [rawForm,scale,h.add,h.mul,h.num,h.ip_eq,h.mv_eq,h.swap_eq,h.vol_eq,
    h.quad_eq,h.third_eq]

lemma soft_eq : f (softForm P Q M) = softForm (vec f P) (vec f Q) (mat f M) := by
  simp only [softForm,scale,h.add,h.mul,h.num,h.ip_eq,h.mv_eq,h.swap_eq,h.vol_eq,
    h.quad_eq,h.third_eq]

lemma build_eq (Y Z : Vec α) (n : ℕ) :
    mat f (build P Q Y Z n) = build (vec f P) (vec f Q) (vec f Y) (vec f Z) n := by
  simp only [build,mat,vec,h.mul,h.num,h.add,h.sub]

lemma times_eq (n : ℕ) : vec f (times n P) = times n (vec f P) := by
  simp only [times,vec,h.mul,h.num]

lemma combine_eq (Y Z U V : Vec α) (n : ℕ) :
    f (combine n P Q Y Z U V) =
      combine n (vec f P) (vec f Q) (vec f Y) (vec f Z) (vec f U) (vec f V) := by
  simp only [combine,form,scale,h.mul,h.num,h.add,h.raw_eq,h.soft_eq,h.build_eq,h.times_eq]

end Law

end
end Linnik2.Meranti

end

/- MerantiCorr -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
namespace Law
variable {f : α → β} (h : Law f) (P Q : Vec α) (M : Mat α)
include h

lemma sample_eq (S : ℕ → α) (m a : ℕ) :
    vec f (sample m S a) = sample m (f ∘ S) a := by
  simp only [sample,vec,both,h.sub,h.add,Function.comp_apply]

lemma whisk_eq (X Y Z U V : Vec α) :
    vec f (whisk P Q X Y Z U V) =
    whisk (vec f P) (vec f Q) (vec f X) (vec f Y) (vec f Z) (vec f U) (vec f V) := by
  simp only [whisk,stir,scale,vec,h.add,h.mul,h.num]

lemma common_eq (S : ℕ → α) (m n a b : ℕ) :
    f (common m n S a b) = common m n (f ∘ S) a b := by
  simp only [common,blend,h.combine_eq,h.whisk_eq,h.sample_eq]

end Law

def atPort (t : ZMod m) (v : Port w m) := v.tone t
lemma to_born : Law (Port.born (m:=m) (w:=w)) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

lemma to_tone (t : ZMod m) : Law (atPort (w:=w) t) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

lemma holds_corr (h a b : ℕ) :
    Holds (w:=w) (corr m h a b) (exactCorr m h a b) := by
  have hb : (common m h (packet (w:=w) (m:=m) h) a b).born = corr (w:=w) m h a b :=
    to_born.common_eq _ _ _ _ _
  have ht : (common m h (packet (w:=w) (m:=m) h) a b).tone = exactCorr m h a b := by
    funext t
    exact (to_tone t).common_eq _ _ _ _ _
  rw [←hb,←ht]
  exact Port.ok _

end
end Linnik2.Meranti

end

/- MerantiTriple -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]

def subtotal (w r h : ℕ) : Bar w (3*r) := valueAt (corr (3*r) h) r

def target (r h : ℕ) [NeZero r] (t : ZMod (3*r)) :=
  valueAt (fun a b => exactCorr (3*r) h a b t) r

lemma holds_subtotal [NeZero r] (h : ℕ) :
    Holds (subtotal w r h) (target r h) :=
  (((holds_corr h _ _).sub (holds_corr h _ _)).add ((holds_corr h _ _).sub (holds_corr h _ _))).add
    ((holds_corr h _ _).sub (holds_corr h _ _))

theorem subtotal_eq [NeZero r] (h : ℕ) (hv : (subtotal w r h).valid) :
    (𝔼 t, target r h t) = ((subtotal w r h).value:ℂ) :=
  (holds_subtotal h).mean hv

end
end Linnik2.Meranti

end

/- MerantiWick -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
def cv (l : ℂ) (p : Vec ℝ) : Vec ℂ := (l*p.1,l*p.2*Complex.I)
def cm (l : ℂ) (g : Mat ℝ) : Mat ℂ :=
  (cv l g.1,(l*g.2.1*Complex.I,-(l*g.2.2)))

lemma ip_cv (l t : ℂ) (p q : Vec ℝ) :
    ip (cv l p) (cv t q) = l*t*Complex.ofReal (pair p q) := by
  simp only [ip,cv,pair,Complex.ofReal_add,Complex.ofReal_mul]
  linear_combination -(l*t*p.2*q.2)*Complex.I_sq

lemma mv_cm (l t : ℂ) (g : Mat ℝ) (p : Vec ℝ) :
    mv (cm l g) (cv t p) = cv (l*t) (act g p) := by
  refine Prod.ext (ip_cv l t g.1 p) ?_
  simp only [mv,cm,cv,act,ip,pair,Complex.ofReal_add,Complex.ofReal_mul]
  ring

lemma swap_cm (l : ℂ) (g : Mat ℝ) : swap (cm l g) = cm l (trans g) := rfl

lemma volume_cm (l : ℂ) (g : Mat ℝ) :
    volume (cm l g) = l*l*Complex.ofReal (mass g) := by
  rw [volume]
  change ip (cv l g.1) (cv l g.1) - _ = _
  rw [ip_cv]
  simp only [cm,mass,ip,pair,Complex.ofReal_add,Complex.ofReal_mul]
  linear_combination -(l*l*g.2.1*g.2.1)*Complex.I_sq

end
end Linnik2.Meranti

end

/- MerantiScaled -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
def binForm (p q : Vec α) (g : Mat α) :=
  quad (ip p (mv g q)) (ip p p) (ip q q) (volume g) (mv (swap g) p) (mv g q)

def triForm (p q : Vec α) (g : Mat α) :=
  third (ip p (mv g q)) (volume g) g (mv (swap g) p) (mv g q)

lemma bin_cv (l t : ℂ) (p q : Vec ℝ) (g : Mat ℝ) :
    binForm (cv l p) (cv l q) (cm t g) = l^4*t^2*Complex.ofReal (bin p q g) := by
  simp only [binForm,quad,scale,swap_cm,mv_cm,ip_cv,volume_cm,bin,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_ofNat,Nat.cast_ofNat]
  ring

lemma tri_cv (l t : ℂ) (p q : Vec ℝ) (g : Mat ℝ) :
    triForm (cv l p) (cv l q) (cm t g) = l^2*t^3*Complex.ofReal (tri p q g) := by
  simp only [triForm,third,scale,swap_cm,mv_cm,ip_cv,volume_cm,tri,middle,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_ofNat,Nat.cast_ofNat]
  ring

end
end Linnik2.Meranti

end

/- MerantiPad -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable {v : ℕ} {R : Finset I} {i : I → ℕ}
def pad (v w : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x =>
    bif Nat.beq x 0 then 0 else
      let b := Nat.shiftLeft v k
      let c := Nat.shiftLeft w k
      Nat.add (pad v w k (Nat.land x (ceiling b)))
        (Nat.shiftLeft (pad v w k (Nat.shiftRight x b)) c)

lemma pad_step (v w k x : ℕ) :
    pad v w (k+1) x = pad v w k (x % (radix v)^(2^k)) +
      pad v w k (x/(radix v)^(2^k)) * (radix w)^(2^k) := by
  have zero (n : ℕ) : pad v w n 0 = 0 := by cases n <;> rfl
  by_cases hx : x = 0
  · simp [hx,zero]
  rw [pad,show Nat.beq x 0 = false by cases x <;> first | rfl | contradiction]
  change pad v w k (x &&& ceiling (v <<< k)) + ((pad v w k (x >>> (v <<< k))) <<< (w <<< k)) = _
  rw [ceiling_eq,Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq,radix_eq,pow_mul]

def series (v : ℕ) (R : Finset I) (i : I → ℕ) := ∑ j ∈ R, radix v ^ i j

omit [Fintype I] in
lemma short_series (hc : R.card < radix v) (hi : ∀ t ∈ R, i t < k) :
    series v R i < radix v ^ k := by
  by_cases hk : k = 0
  · have he : R = ∅ := eq_empty_iff_forall_notMem.mpr (fun t ht => (hi t ht).not_ge (by omega))
    simp [series,he,radix_pos]
  have hp := radix_pos v
  calc
    _ ≤ ∑ _ ∈ R, radix v ^ (k-1) := sum_le_sum fun j hj =>
      Nat.pow_le_pow_right hp (Nat.le_sub_one_of_lt (hi j hj))
    _ = R.card * radix v ^ (k-1) := by rw [sum_const,smul_eq_mul]
    _ < radix v * radix v ^ (k-1) := Nat.mul_lt_mul_of_pos_right hc (pow_pos hp _)
    _ = _ := by rw [←pow_succ',Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]

end
end Linnik2.Meranti

end

/- MerantiWiden -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable {v : ℕ} {R : Finset I} {i : I → ℕ}
omit [Fintype I] in
lemma series_split (R : Finset I) (i : I → ℕ) (k v : ℕ) :
    series v R i = series v (R.filter (fun j => i j < k)) i +
      series v (R.filter (fun j => ¬i j < k)) (fun j => i j-k) * radix v ^ k := by
  unfold series
  rw [←sum_filter_add_sum_filter_not R (fun j => i j < k),sum_mul]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [←pow_add,Nat.sub_add_cancel (Nat.le_of_not_gt (mem_filter.mp hj).2)]

omit [Fintype I] in
lemma widen (hc : R.card < radix v) (hi : ∀ t ∈ R, i t < 2^k) (w : ℕ) :
    pad v w k (series v R i) = series w R i := by
  induction k generalizing R i with
  | zero =>
    have h (j : I) (hj : j ∈ R) : i j = 0 := by
      simpa using hi j hj
    rw [pad]
    exact sum_congr rfl fun j hj => by rw [h j hj,pow_zero,pow_zero]
  | succ k ih =>
    have hl (j : I) (hj : j ∈ R.filter (fun j => i j < 2^k)) := (mem_filter.mp hj).2
    have hu (j : I) (hj : j ∈ R.filter (fun j => ¬i j < 2^k)) : i j-2^k < 2^k := by
      have := hi j (mem_filter.mp hj).1
      rw [pow_succ] at this
      omega
    have lo := lt_of_le_of_lt (card_filter_le R (fun j => i j < 2^k)) hc
    have up := lt_of_le_of_lt (card_filter_le R (fun j => ¬i j < 2^k)) hc
    have ht := short_series lo hl
    rw [pad_step,series_split R i (2^k) v,series_split R i (2^k) w,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ht,Nat.add_mul_div_right _ _
        (pow_pos (radix_pos v) _),Nat.div_eq_of_lt ht,zero_add,ih lo hl,ih up hu]

end
end Linnik2.Meranti

end

/- MerantiSparse -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable {v : ℕ} {R : Finset I} {i : I → ℕ}
variable [NeZero w] [NeZero m]

def turn (a : ZMod m) (i : ℕ) := (2^(i+1)*a).val

omit [NeZero m] in
lemma trail_eq (v a n : ℕ) : trail v m n a = series v (range n) (turn (m:=m) a) := by
  induction n generalizing a with
  | zero => simp [trail,series]
  | succ n ih =>
    rw [trail]
    change bead v (dub m a) + _ = _
    rw [ih,bead_eq,series,series,sum_range_succ',add_comm _ (radix v ^ _)]
    unfold turn
    have hd : (2*(a:ZMod m)).val = dub m a := by
      rw [two_mul,←Nat.cast_add,ZMod.val_natCast]
      rfl
    simp only [zero_add,pow_one,hd,dub_eq,←mul_assoc,←pow_succ]

def digits (n : ℕ) := Nat.add (Nat.log2 n) 1
lemma less_digits (n : ℕ) : n < 2^digits n := Nat.lt_log2_self

def wide (w m n a : ℕ) := pad (digits n) w (digits m) (trail (digits n) m n a)

omit [NeZero w] in
lemma wide_eq (a n : ℕ) :
    wide w m n a = series w (range n) (turn (m:=m) a) := by
  rw [wide,trail_eq]
  exact widen (by rw [card_range,radix_eq]; exact less_digits n)
    (fun _ _ => ZMod.val_lt _ |>.trans (less_digits m)) _

end
end Linnik2.Meranti

end

/- MerantiQuick -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable {v : ℕ} {R : Finset I} {i : I → ℕ}
variable [NeZero w] [NeZero m]
def leanRun (n a : ℕ) : Bar w m :=
  ⟨Nat.mod (wide w m n a) (shelf w m), n⟩

lemma holds_leanRun (n a : ℕ) :
    Holds (w:=w) (leanRun n a) (walk (m:=m) a n) := by
  have ht : 0 < shelf w m := by
    have hp : 1 < 2^(w*m) := Nat.one_lt_two_pow (Nat.mul_ne_zero (NeZero.ne w) (NeZero.ne m))
    rw [←ceiling_add] at hp
    exact Nat.lt_of_succ_lt_succ hp
  refine ⟨(Nat.mod_lt _ ht).le, Fin n,inferInstance,
    fun i => 2^(i.val+1)*(a:ZMod m),fun _ => 1,?_,?_,?_⟩
  · simp [weight,leanRun]
  · change ((wide w m n a % shelf w m:ℕ) : ZMod (shelf w m)) = _
    rw [ZMod.natCast_mod,wide_eq,series,←Fin.sum_univ_eq_sum_range]
    simp only [turn,pack,digit,Nat.cast_sum,Nat.cast_pow,Int.cast_one,one_mul]
  · funext t
    rw [walk,←Fin.sum_univ_eq_sum_range]
    simp only [tune,Int.cast_one,one_mul]

def fresh (h a : ℕ) : Port w m := ⟨leanRun h a,walk a h,holds_leanRun h a⟩

def fastCorr (m h a b : ℕ) : Bar w m :=
  common m h (leanRun h) a b

lemma fast_corr (h a b : ℕ) :
    Holds (w:=w) (fastCorr m h a b) (exactCorr m h a b) := by
  have hb : (common m h (fresh (w:=w) (m:=m) h) a b).born = fastCorr (w:=w) m h a b :=
    to_born.common_eq _ _ _ _ _
  have ht : (common m h (fresh (w:=w) (m:=m) h) a b).tone = exactCorr m h a b := by
    funext t
    exact (to_tone t).common_eq _ _ _ _ _
  rw [←hb,←ht]
  exact Port.ok _

def quick (w r h : ℕ) : Bar w (3*r) := valueAt (fastCorr (3*r) h) r

lemma holds_quick [NeZero r] (h : ℕ) :
    Holds (quick w r h) (target r h) :=
  (((fast_corr h _ _).sub (fast_corr h _ _)).add ((fast_corr h _ _).sub (fast_corr h _ _))).add
    ((fast_corr h _ _).sub (fast_corr h _ _))

theorem quick_eq [NeZero r] (h : ℕ) (hv : (quick w r h).valid) :
    (𝔼 t, target r h t) = ((quick w r h).value:ℂ) :=
  (holds_quick h).mean hv

end
end Linnik2.Meranti

end

/- MerantiHom -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
def main (p q : Vec ℝ) (g : Mat ℝ) :=
  31680 * ((pair p p*pair p p)*(pair q q*pair q q)) +
  195840 * (pair p p*pair q q*pair p (act g q)) + 12960 * bin p q g + 2400 * tri p q g

def filterCost (p q : Vec ℝ) (g : Mat ℝ) :=
  28080 * bin p q g + 5760 * tri p q g

lemma raw_cv (l : ℂ) (p q : Vec ℝ) (g : Mat ℝ) :
    rawForm (cv l p) (cv l q) (cm (l^2) g) = l^8*Complex.ofReal (main p q g) := by
  let Y := cv l p
  let Z := cv l q
  let N := cm (l^2) g
  change scale 31680 ((ip Y Y*ip Y Y)*(ip Z Z*ip Z Z)) +
    scale 195840 (ip Y Y*ip Z Z*ip Y (mv N Z)) + scale 12960 (binForm Y Z N) +
    scale 2400 (triForm Y Z N) = _
  simp only [Y,Z,N,bin_cv,tri_cv,mv_cm,ip_cv,main,scale,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_ofNat,Nat.cast_ofNat]
  ring

lemma soft_cv (l : ℂ) (p q : Vec ℝ) (g : Mat ℝ) :
    softForm (cv l p) (cv l q) (cm (1600*l^2) g) =
      4096000000*l^8*Complex.ofReal (filterCost p q g) := by
  change scale 44928000 (binForm (cv l p) (cv l q) (cm (1600*l^2) g)) +
    scale 5760 (triForm (cv l p) (cv l q) (cm (1600*l^2) g)) = _
  simp only [bin_cv,tri_cv,filterCost,scale,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Nat.cast_ofNat]
  ring

end
end Linnik2.Meranti

end

/- MerantiAnalytic -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
def mainMix (e f : I → ℂ) (z w : ℂ) :=
  352*(size z^2*size w^2) +
  2176*(𝔼 i, Linden.single z (e i-z)*Linden.single w (f i-w)) +
  1296*(𝔼 i, 𝔼 j, double z (e i-z) (e j-z)*double w (f i-w) (f j-w)) +
  80*(𝔼 i, 𝔼 j, 𝔼 k, Linden.third z (e i-z) (e j-z) (e k-z) *
    Linden.third w (f i-w) (f j-w) (f k-w))
def filterMix (e f : I → ℂ) (z w : ℂ) :=
  2808*(𝔼 i, 𝔼 j, double z (e i-z) (e j-z)*double w (f i-w) (f j-w)) +
  192*(𝔼 i, 𝔼 j, 𝔼 k, Linden.third z (e i-z) (e j-z) (e k-z) *
    Linden.third w (f i-w) (f j-w) (f k-w))

lemma calculated (h : Beam (field e z₁) (field f z₂) M) :
    main (twice z₁) (twice z₂) M = 23040 * mainMix e f z₁ z₂ ∧
    filterCost (twice z₁) (twice z₂) M = 23040 * filterMix e f z₁ z₂ := by
  have h₁ := h.first (twice z₁) (twice z₂)
  have h₂ := h.second (twice z₁) (twice z₂)
  have h₃ := h.third (twice z₁) (twice z₂)
  have same (a b c : ℝ) : a*b*(a*c) = a^2*(b*c) := by ring
  simp only [field,point_one,point_two,same,←mul_expect] at h₁ h₂
  simp only [point_three,same,←mul_expect] at h₃
  unfold main filterCost mainMix filterMix
  rw [←h₁,←h₂,twice_size,twice_size]
  constructor <;> linarith only [h₃]

end
end Linnik2.Meranti

end

/- MerantiCov -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
def joint (z w x y : ℂ) : Mat ℝ :=
  ((2*(x.re+y.re)-4*z.re*w.re,2*(x.im-y.im)-4*z.re*w.im),
    (2*(x.im+y.im)-4*z.im*w.re,2*(y.re-x.re)-4*z.im*w.im))

lemma build_cv (n : ℕ) (t z w x y : ℂ) :
    build (cv (n*t) (twice z)) (cv (n*t) (twice w))
      (cv (n*t^2) (twice x)) (cv (n*t^2) (twice y)) n =
      cm ((n*t)^2) (joint z w x y) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [build,cv,cm,joint,twice,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  · ring
  · ring
  · ring
  · linear_combination -4*(n:ℂ)^2*t^2*z.im*w.im*Complex.I_sq

lemma times_cv (n : ℕ) (l : ℂ) (p : Vec ℝ) :
    times n (cv l p) = cv (n*l) p := by
  simp [times,cv,mul_assoc]

lemma sampled (x : ℂ) :
    both x (conj x) = cv 1 (twice x) := by
  refine Prod.ext ?_ ?_
  · simp only [both,cv,twice,Complex.ofReal_mul,Complex.ofReal_ofNat,
        Complex.re_eq_add_conj]
    ring
  · simp only [both,cv,twice,Complex.ofReal_mul,Complex.ofReal_ofNat,
        Complex.im_eq_sub_conj]
    field_simp

end
end Linnik2.Meranti

end

/- MerantiBeam -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
lemma joint_beam [Nonempty I] {z w r b : ℂ} (he : (𝔼 i, e i) = z) (hf : (𝔼 i, f i) = w)
    (h : (𝔼 i, e i*f i) = r) (h' : (𝔼 i, e i * conj (f i)) = b) :
    Beam (field e z) (field f w) (joint z w r b) := by
  have hp := Butternut.center_mean he hf
  have hm := Butternut.center_mean he (f:=fun i => conj (f i)) (w:=conj w) (by
    rw [←hf]
    apply Complex.ext <;> simp only [Linden.re_avg,Linden.im_avg,Complex.conj_re,
      Complex.conj_im,expect_neg_distrib])
  rw [h] at hp
  rw [h'] at hm
  have a := congrArg Complex.re hp
  have c := congrArg Complex.im hp
  have d := congrArg Complex.re hm
  have g := congrArg Complex.im hm
  simp only [Linden.re_avg,Linden.im_avg,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.conj_re,Complex.conj_im,
    show ∀ a b : ℝ, -a - -b = -(a-b) from fun a b => by ring,
    mul_neg,expect_add_distrib,expect_sub_distrib,expect_neg_distrib] at a c d g
  apply Butternut.gram_of <;>
    simp only [field,twice,joint,mul_mul_mul_comm (2:ℝ) _ 2,←mul_expect,
      Complex.sub_re,Complex.sub_im] <;>
    linarith only [a,c,d,g]

end
end Linnik2.Meranti

end

/- MerantiCombine -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}

lemma rank (n : ℕ) (z w x y : ℂ) :
    build (cv n (twice z)) (cv n (twice w)) (cv n (twice x)) (cv n (twice y)) n =
    cm ((n:ℂ)^2) (joint z w x y) := by
  simpa only [one_pow,mul_one] using build_cv n 1 z w x y

lemma rank_soft (n : ℕ) (z w x y : ℂ) :
    build (times 40 (cv n (twice z))) (times 40 (cv n (twice w)))
      (cv (1600*n) (twice x)) (cv (1600*n) (twice y)) n =
      cm (1600*(n:ℂ)^2) (joint z w x y) := by
  rw [times_cv,times_cv]
  have h := build_cv n 40 z w x y
  rw [show (n:ℂ)*40 = ↑(40:ℕ)*(n:ℂ) by push_cast; ring,
    show (n:ℂ)*40^2 = 1600*(n:ℂ) by ring,
    show (↑(40:ℕ)*(n:ℂ))^2 = 1600*(n:ℂ)^2 by push_cast; ring] at h
  exact h

lemma combine_cv (n : ℕ) (z w x y u v : ℂ) {a b : I → ℂ}
    (h : Beam (field e z) (field f w) (joint z w x y))
    (h' : Beam (field a z) (field b w) (joint z w u v)) :
    combine n (cv n (twice z)) (cv n (twice w)) (cv n (twice x)) (cv n (twice y))
      (cv (1600*n) (twice u)) (cv (1600*n) (twice v)) =
    (normal n:ℂ) * Complex.ofReal (mainMix e f z w + filterMix a b z w) := by
  rw [combine,rank,rank_soft,form,scale,raw_cv,soft_cv,(calculated h).1,(calculated h').2]
  unfold normal
  push_cast
  ring

end
end Linnik2.Meranti

end

/- MerantiSmooth -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
omit [Fintype I] in
def next (f : I → ℂ) := fun i => f (σ i)

omit [Fintype I] in
def wash (f : I → ℂ) := fun i =>
  (27*f i + 9*next σ.symm f i + 3*next σ.symm (next σ.symm f) i +
    next σ.symm (next σ.symm (next σ.symm f)) i)/40

def cp (f g : I → ℂ) := 𝔼 i, f i*g i

lemma cp_swap (f g : I → ℂ) : cp f g = cp g f := by
  exact expect_congr rfl fun i _ => mul_comm _ _

lemma cp_move (f g : I → ℂ) : cp (next σ f) (next σ g) = cp f g :=
  Fintype.expect_equiv σ _ _ fun _ => rfl

lemma cp_right (f g : I → ℂ) : cp f (next σ.symm g) = cp (next σ f) g := by
  rw [←cp_move σ f (next σ.symm g)]
  simp [cp,next]

lemma cp_left (f g : I → ℂ) : cp (next σ.symm f) g = cp f (next σ g) := by
  rw [cp_swap,cp_right,cp_swap]

lemma cp_wash (f g : I → ℂ) :
    cp (wash σ f) g = (27*cp f g + 9*cp (next σ.symm f) g +
      3*cp (next σ.symm (next σ.symm f)) g +
      cp (next σ.symm (next σ.symm (next σ.symm f))) g)/40 := by
  simp only [cp,wash,div_mul_eq_mul_div,←expect_div,add_mul,mul_assoc,
    expect_add_distrib,←mul_expect]

end
end Linnik2.Meranti

end

/- MerantiLag -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
lemma cp_sub (f g : I → ℂ) :
    cp f (wash σ g) = (27*cp f g + 9*cp f (next σ.symm g) +
      3*cp f (next σ.symm (next σ.symm g)) +
      cp f (next σ.symm (next σ.symm (next σ.symm g))))/40 := by
  rw [cp_swap,cp_wash]
  simp only [cp_swap f]

lemma mixed (f g : I → ℂ) :
    1600 * cp (wash σ f) (wash σ g) = stir
      (cp f g)
      (cp f (next σ g))
      (cp (next σ f) g)
      (cp f (next σ (next σ g)))
      (cp (next σ (next σ f)) g)
      (cp f (next σ (next σ (next σ g))))
      (cp (next σ (next σ (next σ f))) g) := by
  simp only [cp_wash,cp_sub,cp_move]
  simp only [cp_left σ,cp_right σ,stir,scale,Nat.cast_ofNat]
  ring

lemma avg_wash (f : I → ℂ) : (𝔼 i, wash σ f i) = 𝔼 i, f i := by
  have he (x : I → ℂ) : (𝔼 i, next σ.symm x i) = 𝔼 i, x i :=
    Fintype.expect_equiv σ.symm _ _ fun _ => rfl
  simp only [wash,←expect_div,expect_add_distrib,←mul_expect,he]
  ring

omit [Fintype I] in
lemma wash_conj (f : I → ℂ) :
    (fun i => conj (wash σ f i)) = wash σ (fun i => conj (f i)) := by
  funext i
  simp [wash,next,map_ofNat]

end
end Linnik2.Meranti

end

/- MerantiWave -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
def wave (n : ℕ) (a t : ZMod m) (i : Fin n) :=
  char (2^(i.val+1)*a) t

omit [NeZero n] in
lemma wave_sum (a t : ZMod m) :
    (∑ i, wave n a t i) = walk a n t := by
  rw [walk,←Fin.sum_univ_eq_sum_range]
  rfl

omit [NeZero n] in
lemma next_wave (hc : (2:ZMod m)^n = 1) (a t : ZMod m) :
    next (finRotate n) (wave n a t) = wave n (2*a) t := by
  funext i
  have he : (2:ZMod m)^((i.val+1) % n) = 2^(i.val+1) := by
    conv_rhs => rw [←Nat.mod_add_div (i.val+1) n,pow_add,pow_mul,hc,one_pow,mul_one]
  rw [next,wave,wave,finRotate_apply,Fin.val_add,Fin.val_one',Nat.add_mod_mod,pow_succ,he,mul_assoc]

omit [NeZero n] in
lemma walk_period (hc : (2:ZMod m)^h = 1) (a t : ZMod m) (k : ℕ) :
    walk a (h*k) t = k*walk a h t := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    have he (i : ℕ) : (2:ZMod m)^(h*k+i+1) = 2^(i+1) := by
      rw [add_assoc,pow_add,pow_mul,hc,one_pow,one_mul]
    rw [Nat.mul_succ,walk,sum_range_add]
    simp only [he]
    change walk a (h*k) t + walk a h t = _
    rw [ih,Nat.cast_succ,add_mul,one_mul]

lemma mean_wave (hc : (2:ZMod m)^h = 1) (hd : h ∣ n) (a t : ZMod m) :
    walk a h t = h * (𝔼 i, wave n a t i) := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,wave_sum]
  obtain ⟨k,rfl⟩ := hd
  rw [walk_period hc a t k,←mul_div_assoc,eq_div_iff hn,Nat.cast_mul]
  ring

end
end Linnik2.Meranti

end

/- MerantiSample -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
def meanAt (n : ℕ) (a t : ZMod m) := 𝔼 i, wave n a t i

lemma refl_cast (m b : ℕ) [NeZero m] : (reflAt m b : ZMod m) = -(b:ZMod m) := by
  change ((m-b % m:ℕ) : ZMod m) = _
  rw [Nat.cast_sub (Nat.mod_lt _ (NeZero.pos m)).le,ZMod.natCast_self,ZMod.natCast_mod,zero_sub]

omit [NeZero n] in
lemma wave_neg (a t : ZMod m) :
    wave n (-a) t = fun i => conj (wave n a t i) := by
  funext i
  rw [wave,wave,char,char,mul_neg,neg_mul,AddChar.map_neg_eq_conj]

omit [NeZero n] in
lemma wave_cp (a b t : ZMod m) :
    cp (wave n a t) (wave n b t) = meanAt n (a+b) t := by
  exact expect_congr rfl fun i _ => by rw [wave,wave,wave,mul_add,char_add]

omit [NeZero n] in
lemma walk_neg (a t : ZMod m) (h : ℕ) :
    walk (-a) h t = conj (walk a h t) := by
  simp only [walk,char,mul_neg,neg_mul,AddChar.map_neg_eq_conj,map_sum]

lemma sample_cv (hc : (2:ZMod m)^h = 1) (hd : h ∣ n) (t : ZMod m) (a : ℕ) :
    sample m (fun v => walk v h t) a =
      cv h (twice (meanAt n a t)) := by
  change both (walk (((a % m:ℕ):ZMod m)) h t) (walk (reflAt m a) h t) = _
  rw [ZMod.natCast_mod,refl_cast,walk_neg,mean_wave hc hd]
  change both ((h:ℂ)*meanAt n a t) (conj ((h:ℂ)*meanAt n a t)) = _
  rw [map_mul,map_natCast]
  have he := sampled (meanAt n a t)
  have hr := congrArg Prod.fst he
  have hi := congrArg Prod.snd he
  simp only [both,cv,one_mul] at hr hi
  apply Prod.ext <;> simp only [both,cv]
  · rw [←mul_add,hr]
  · rw [←mul_sub,hi,mul_assoc]

end
end Linnik2.Meranti

end

/- MerantiWhisk -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
lemma whisk_cv (l x y z a b c d : ℂ) :
    whisk (cv l (twice x)) (cv l (twice y)) (cv l (twice z))
      (cv l (twice a)) (cv l (twice b)) (cv l (twice c)) (cv l (twice d)) =
    cv l (twice (stir x y z a b c d)) := by
  apply Prod.ext <;>
    simp only [whisk,stir,scale,cv,twice,Nat.cast_ofNat,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,←Complex.ofReal_ofNat,Complex.ofReal_zero]
  · push_cast; ring
  · push_cast; ring

lemma cv_scale (l x : ℂ) :
    cv l (twice (1600*x)) = cv (1600*l) (twice x) := by
  apply Prod.ext <;>
    simp only [twice,cv,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,←Complex.ofReal_ofNat,Complex.ofReal_zero]
  · push_cast; ring
  · push_cast; ring

def high (n : ℕ) (a b t : ZMod m) :=
  cp (wash (finRotate n) (wave n a t)) (wash (finRotate n) (wave n b t))

lemma blend_cv (hc : (2:ZMod m)^h = 1) (hd : h ∣ n) (t : ZMod m) (a b : ℕ) :
    blend (sample m (fun v => walk v h t)) a b =
    cv (1600*h) (twice (high n a b t)) := by
  have hn : (2:ZMod m)^n = 1 := by
    obtain ⟨k,rfl⟩ := hd
    rw [pow_mul,hc,one_pow]
  rw [←cv_scale,high,mixed]
  simp only [blend,sample_cv hc hd,whisk_cv,next_wave hn,wave_cp,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,←mul_assoc,show (2:ZMod m)*2 = 4 by norm_num,show (2:ZMod m)*4 = 8 by norm_num]

end
end Linnik2.Meranti

end

/- MerantiBridge -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
def metric (n : ℕ) (a b t : ZMod m) :=
  mainMix (wave n a t) (wave n b t) (meanAt n a t) (meanAt n b t) +
  filterMix (wash (finRotate n) (wave n a t)) (wash (finRotate n) (wave n b t))
    (meanAt n a t) (meanAt n b t)

lemma exact_pair (hc : (2:ZMod m)^h = 1) (hd : h ∣ n) (t : ZMod m) (a b : ℕ) :
    exactCorr m h a b t = (normal h:ℂ)*Complex.ofReal (metric n a b t) := by
  simp only [exactCorr,common,blend_cv hc hd, sample_cv hc hd,Nat.cast_add,refl_cast]
  unfold metric
  apply combine_cv
  · apply joint_beam rfl rfl
    · exact wave_cp _ _ _
    · rw [←wave_cp,wave_neg]
      rfl
  · apply joint_beam (avg_wash _ _) (avg_wash _ _)
    · rfl
    · rw [high,wave_neg,←wash_conj]
      rfl

def toll (n : ℕ) (e f : Fin n → ℂ) :=
  mainMix e f (𝔼 i, e i) (𝔼 i, f i) +
    filterMix (wash (finRotate n) e) (wash (finRotate n) f) (𝔼 i, e i) (𝔼 i, f i)

omit [NeZero n] in
lemma toll_swap (e f : Fin n → ℂ) :
    toll n e f = toll n f e := by
  unfold toll mainMix filterMix
  simp only [mul_comm]

end
end Linnik2.Meranti

end

/- MerantiDuo -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
def Δ (n : ℕ) (e f g : Fin n → ℂ) :=
  (toll n e e - toll n e f) + (toll n f f - toll n f g) + (toll n g g - toll n g e)

omit [NeZero n] in
lemma Δ_swap (e f g : Fin n → ℂ) : Δ n e f g = Δ n e g f := by
  unfold Δ
  rw [toll_swap e f,toll_swap f g,toll_swap g e]
  ring

omit [NeZero n] in
lemma Δ_same (e : Fin n → ℂ) : Δ n e e e = 0 := by simp [Δ]

lemma exact_target [NeZero r] (hc : (2:ZMod (3*r))^h = 1) (hd : h ∣ n) (t : ZMod (3*r)) :
    target r h t = (normal h:ℂ)*Complex.ofReal (Δ n (wave n 3 t)
      (wave n (3+(r:ZMod (3*r))) t) (wave n (3+2*(r:ZMod (3*r))) t)) := by
  simp only [target,valueAt,exact_pair hc hd,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  unfold Δ
  simp only [Complex.ofReal_add,Complex.ofReal_sub]
  change _ = (normal h:ℂ) * (((metric n 3 3 t:ℝ):ℂ) - (metric n 3 (3+(r:ZMod (3*r))) t:ℂ) +
    ((metric n (3+(r:ZMod (3*r))) (3+(r:ZMod (3*r))) t:ℂ)-(metric n (3+(r:ZMod (3*r))) (3+2*(r:ZMod (3*r))) t:ℂ)) +
    ((metric n (3+2*(r:ZMod (3*r))) (3+2*(r:ZMod (3*r))) t:ℂ)-(metric n (3+2*(r:ZMod (3*r))) 3 t:ℂ)))
  ring

end
end Linnik2.Meranti

end

/- MerantiFlask -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
omit [NeZero n] in
lemma line_wash (e : Fin n → ℂ) (i : Fin n) :
    line e (Locust.wash (finRotate n) i) =
      Meranti.wash (finRotate n) e i - 𝔼 j, e j := by
  have hs (p : Row n) (r : ℝ) : line e (r • p) = (r:ℂ)*line e p := by
    simp only [line,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc,mul_expect]
  have ha (p q : Row n) : line e (p+q) = line e p + line e q := by
    simp only [line,Pi.add_apply,Complex.ofReal_add,add_mul,expect_add_distrib]
  simp only [Locust.wash,hs,ha,line_atom,Meranti.wash,Meranti.next,
    Complex.ofReal_ofNat,Complex.ofReal_inv]
  ring

end
end Linnik2.Meranti

end

/- MerantiPriced -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
def rate (n Q : ℕ) [NeZero Q] (r a : ℕ) :=
  Δ n (letter n (3*Q) r a) (letter n (3*Q) (3*r) (Butternut.lift r a 1))
    (letter n (3*Q) (3*r) (Butternut.lift r a 2))

omit [NeZero n] in
lemma scaled_rate (hr : r ∣ Q) (a : ℕ) :
    scaled (finRotate n) (fun A => ‖band Q (flagged A) r a‖^2) = rate n Q r a := by
  have he := Nat.mul_dvd_mul_left 3 hr
  have hq := hr.trans (right 3 Q)
  have ee (p q f g : Row n) (s : ℕ) := at_sym p q f g he s
  have ez (p q f g : Row n) := at_sym p q f g hq a
  simp only [scaled,probe0,probe1,probe2,probe3,soft2,soft3,flag_band hr,ez,ee,one_line,
    line_atom,line_wash,polar_zero]
  simp only [polar_one]
  simp only [polar_two]
  simp only [polar_three,phase_delta]
  unfold rate Δ toll mainMix filterMix Butternut.delta
  simp only [pow_two,expect_add_distrib,expect_sub_distrib]
  ring

end
end Linnik2.Meranti

end

/- MerantiLift -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
def duo (n Q : ℕ) [NeZero Q] (r a s : ℕ) :=
  fun i => letter n (3*Q) r a i * letter n (3*Q) 3 s i

omit [NeZero n] in
lemma spell (hr : r ∣ Q) (a s : ℕ) :
    letter n (3*Q) (3*r) (Butternut.lift r a s) = duo n Q r a s := by
  ext i : 1
  exact Butternut.split (Nat.mul_dvd_mul_left 3 hr) _ _ _

omit [NeZero n] in
lemma tap [NeZero r] (hr : r ∣ Q) (t : ZMod (3*r)) (s : ℕ) :
    wave n (3+(s:ZMod (3*r))*(r:ZMod (3*r))) t = duo n Q r t.val (s*t.val) := by
  rw [←spell hr]
  ext i : 1
  rw [wave,char,letter,Butternut.lift,Butternut.reduce (Nat.mul_dvd_mul_left 3 hr),
    slotChar_std (Nat.mul_dvd_mul_left 3 hr),Arcade.spark,map_pow,map_ofNat]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val]
  congr 1
  ring

omit [NeZero n] in
theorem priced (hr : r ∣ Q) :
    piece (finRotate n) Q r =
      (∑ a ∈ openNumerators r, rate n Q r a) / (r.totient:ℝ)^2 := by
  simp only [piece,Arcade.energy,div_eq_inv_mul,scale_mul,scale_sum,scaled_rate hr]

end
end Linnik2.Meranti

end

/- MerantiNumerator -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
omit [NeZero n] in
lemma duo_zero (a : ℕ) : duo n Q r a 0 = letter n (3*Q) r a := by
  ext i : 1
  simp only [duo,letter,slotChar_std (left 3 Q),Nat.cast_zero,zero_mul,
    AddChar.map_zero_eq_one,mul_one]

omit [NeZero n] in
lemma duo_mod (hr : r ∣ Q) (a s : ℕ) :
    duo n Q r (a % r) (s % 3) = duo n Q r a s := by
  ext i : 1
  simp only [duo,letter,Butternut.reduce (left 3 Q),Butternut.reduce (hr.trans (right 3 Q))]

lemma down_num [NeZero r] (hr : r ∣ Q) (t : ZMod Q) :
    (down hr t).val = t.val % r := by
  conv_lhs => rw [←ZMod.natCast_zmod_val t,map_natCast,ZMod.val_natCast]

omit [NeZero n] in
lemma tap_rule [NeZero r] (hr : r ∣ Q) (t : ZMod (3*r)) (s : ℕ) :
    wave n (3+(s:ZMod (3*r))*(r:ZMod (3*r))) t =
    duo n Q r (down (right 3 r) t).val ((s*(down (left 3 r) t).val) % 3) := by
  rw [tap hr,down_num,down_num,Nat.mul_mod_mod,duo_mod hr]

end
end Linnik2.Meranti

end

/- MerantiRotate -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
def collect (n r : ℕ) [NeZero r] (t : ZMod (3*r)) :=
  Δ n (wave n 3 t) (wave n (3+(r:ZMod (3*r))) t) (wave n (3+2*(r:ZMod (3*r))) t)

omit [NeZero n] in
lemma rotate_rule [NeZero r] (hr : r ∣ Q) (t : ZMod (3*r)) :
    collect n r t =
    if (down (left 3 r) t).val = 0 then 0 else rate n Q r (down (right 3 r) t).val := by
  have t0 := tap_rule (n:=n) hr t 0
  have t1 := tap_rule (n:=n) hr t 1
  have t2 := tap_rule (n:=n) hr t 2
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_one,one_mul,Nat.cast_ofNat] at t0 t1 t2
  rw [collect,t0,t1,t2,rate,spell hr,spell hr]
  have hg := ZMod.val_lt (down (left 3 r) t)
  generalize (down (left 3 r) t).val = j at *
  interval_cases j
  · exact Δ_same _
  · simp only [show 1 % 3 = 1 by rfl,show 2*1 % 3 = 2 by rfl,show 0 % 3 = 0 by rfl,duo_zero,
      ite_eq_right (by decide : ¬1=0)]
  · simp only [show 2 % 3 = 2 by rfl,show 2*2 % 3 = 1 by rfl,show 0 % 3 = 0 by rfl,duo_zero,
      ite_eq_right (by decide : ¬2=0)]
    exact Δ_swap _ _ _

end
end Linnik2.Meranti

end

/- MerantiShare -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
lemma zavg [NeZero r] (F : ℕ → ℝ) :
    (𝔼 i : ZMod r, F i.val) = (∑ a ∈ range r, F a) / r := by
  rw [expect_eq_sum_div_card,card_univ,ZMod.card]
  congr 1
  exact sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr (ZMod.val_lt x))
    (fun _ _ _ _ e => ZMod.val_injective r e)
    (fun i hi => ⟨i,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hi)⟩) (fun _ _ => rfl)

def gross (n Q : ℕ) [NeZero Q] (r : ℕ) := ∑ a ∈ range r, rate n Q r a

omit [NeZero n] in
lemma share [NeZero r] (hr : r ∣ Q) (hp : Nat.Coprime 3 r) :
    (𝔼 t, collect n r t) = 2*gross n Q r/(3*r) := by
  simp only [rotate_rule hr]
  rw [on_product (left 3 r) (right 3 r) hp
    (fun v u => if v.val=0 then 0 else rate n Q r u.val)]
  rw [zavg (fun j => 𝔼 u : ZMod r, if j = 0 then 0 else rate n Q r u.val)]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.succ_ne_zero,
    ↓reduceIte, expect_const univ_nonempty, Nat.cast_ofNat]
  rw [zavg (rate n Q r)]
  unfold gross
  ring

end
end Linnik2.Meranti

end

/- MerantiGross -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
theorem gross_eq [NeZero r] (hr : r ∣ Q) (hp : Nat.Coprime 3 r)
    (hc : (2:ZMod (3*r))^h = 1) (hd : h ∣ n)
    (v : ℤ) (hv : (𝔼 t, target r h t) = (v:ℂ)) :
    gross n Q r = (3*r)*(v:ℝ)/(2*normal h) := by
  have e : (normal h:ℝ) * (𝔼 t, collect n r t) = (v:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_intCast,←hv]
    rw [show ((𝔼 t, collect n r t : ℝ):ℂ) =
      𝔼 t, (collect n r t:ℂ) from RCLike.ofReal_expect (K:=ℂ) _ _]
    rw [mul_expect]
    exact expect_congr rfl fun t _ => (exact_target hc hd t).symm
  rw [share hr hp] at e
  have hh := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have hz : (normal h:ℝ) ≠ 0 := by unfold normal; positivity
  have hx : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  rw [←e]
  field_simp

end
end Linnik2.Meranti

end

/- MerantiFibers -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
omit [NeZero n] in
lemma rate_reduce (hr : k*r ∣ Q) (a : ℕ) :
    rate n Q (k*r) (k*a) = rate n Q r a := by
  have hk := Nat.pos_of_dvd_of_pos ((left k r).trans hr) (NeZero.pos Q)
  have hj := (right k r).trans hr
  have ed : letter n (3*Q) (k*r) (k*a) = letter n (3*Q) r a := by
    ext i : 1
    simp only [letter,slotChar,Nat.cast_mul]
    rw [mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hk.ne')]
  simp only [rate,spell hr,spell hj,ed]
  unfold duo
  rw [ed]

def prim (n Q : ℕ) [NeZero Q] (r : ℕ) := ∑ a ∈ openNumerators r, rate n Q r a

omit [NeZero n] in
lemma via_gcd (hr : r ∣ Q) (hk : k ∈ r.divisors) :
    prim n Q (r/k) = ∑ a ∈ range r with r.gcd a = k, rate n Q r a := by
  obtain ⟨hd,hp⟩ := Nat.mem_divisors.mp hk
  have hf := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hp)
  obtain ⟨s,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left s hf]
  refine sum_bij (fun a _ => k*a) ?_ ?_ ?_ (fun a _ => (rate_reduce hr a).symm)
  · simp only [openNumerators,mem_filter,mem_range,and_imp]
    intro a ha hc
    exact ⟨by gcongr,by rw [Nat.gcd_mul_left,hc.symm.gcd_eq_one,mul_one]⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hf he
  · simp only [mem_filter,mem_range,and_imp]
    intro a ha he
    have hd : k ∣ a := by rw [←he]; exact Nat.gcd_dvd_right _ _
    obtain ⟨b,rfl⟩ := hd
    rw [Nat.gcd_mul_left,Nat.mul_eq_left hf.ne'] at he
    refine ⟨b,?_,rfl⟩
    exact mem_filter.mpr ⟨mem_range.mpr ((mul_lt_mul_iff_right₀ hf).mp ha),
      (show s.Coprime b from he).symm⟩

omit [NeZero n] in
theorem via_divisors (hr : r ∣ Q) :
    gross n Q r = ∑ k ∈ r.divisors, prim n Q k := by
  have hm (a : ℕ) (_ : a ∈ range r) : r.gcd a ∈ r.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,ne_zero_of_dvd_ne_zero (NeZero.ne Q) hr⟩
  rw [gross,←sum_fiberwise_of_maps_to hm,←Nat.sum_div_divisors r (prim n Q)]
  exact sum_congr rfl fun k hk => (via_gcd hr hk).symm

end
end Linnik2.Meranti

end

/- MerantiThread -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]

theorem snap_eq {U : Type} (a : ℕ) (f : ℕ → U) : snap a f = f a := by cases a <;> rfl

def narrowRun (h a : ℕ) : Bar w m := snap a (leanRun h)

omit [NeZero w] in
lemma exactRun_eq (h a : ℕ) :
    exactRun (w:=w) (m:=m) h a = leanRun h a := by
  unfold exactRun leanRun
  rw [trail_eq,wide_eq]

def spool (w r h : ℕ) := valueAt (common (3*r) h (narrowRun (w:=w) (m:=3*r) h)) r
def bare (w r h : ℕ) := valueAt (common (3*r) h (exactRun (w:=w) (m:=3*r) h)) r

omit [NeZero w] in
lemma version [NeZero r] (h : ℕ) :
    thread w r h = quick w r h ∧ spool w r h = quick w r h ∧ bare w r h = quick w r h := by
  have e : orderRun (w:=w) (m:=3*r) h = leanRun h := by
    funext a
    rw [orderRun,snap_eq,exactRun_eq]
  have t : narrowRun (w:=w) (m:=3*r) h = leanRun h := by
    funext a
    exact snap_eq _ _
  have s : exactRun (w:=w) (m:=3*r) h = leanRun h := funext (exactRun_eq h)
  rw [thread,spool,bare,e,t,s]
  exact ⟨rfl,rfl,rfl⟩

end
end Linnik2.Meranti

end

/- MyrtleData -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
noncomputable section

lemma part0_nn : release part0 := fun z _ => positive z _ _ check0

lemma part1_nn : release part1 := fun z _ => positive z _ _ check1

lemma part2_nn : release part2 := fun z _ => positive z _ _ check2

lemma part3_nn : release part3 := fun z _ => positive z _ _ check3

lemma part4_nn : release part4 := fun z _ => positive z _ _ check4

lemma part5_nn : release part5 := fun z _ => positive z _ _ check5

lemma part6_nn : release part6 := fun z _ => positive z _ _ check6

lemma part7_nn : release part7 := fun z _ => positive z _ _ check7

lemma spread_nn : release spread := by
  exact ((part0_nn.add part1_nn).add (part2_nn.add part3_nn)).add
    (((part4_nn.add part5_nn).add (part6_nn.add part7_nn)).bound)

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleAmount -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}

open Linnik2.Butternut.Word
lemma lift_one (v : Place) (p : Duo Word) : val v (taxOne p) = taxOne (vec v p) := by
  simp only [taxOne,Word.plus,Word.mul,Word.scale,vpair]

lemma lift_cost (z : Place) (a b c d : Word) :
    val z (cost a b c d) = cost (val z a) (val z b) (val z c) (val z d) := by
  simp only [cost,budget,wedge,face,Word.plus,Word.minus,Word.scale,Word.neg,lift_one,vpoly,vcov,unit]
  simp only [vec,Word.scale,Word.minus,Word.neg]
lemma goal_val (z : Place) : val z goal = cost z.x z.y z.u z.v := by
  rw [goal,lift_cost,Word.xx,Word.yy,Word.uu,Word.vv]

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleBill -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
theorem paid (x y u v : ℝ) (h : 0 ≤ 3*(1-x^2-y^2)-u^2-v^2) :
    0 ≤ cost x y u v := by
  let z := Place.mk x y u v
  have hp : 0 ≤ Word.val z goal := by
    rw [Word.val,←confirm z _ _ checked]
    exact spread_nn z ((bill_rad z).symm ▸ h)
  exact hp.trans_eq (goal_val z)

lemma due [Nonempty I] (he : Linden.Frame e z) (hf : Linden.Frame f w) (hk : Linden.Frame k t)
    (ef : angled e f) (fk : angled f k) (ke : angled k e) (h : z+w+t=0) :
    0 ≤ budget (twice z) (twice w) (twice t) := by
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  simp only [Complex.add_re,Complex.add_im,Complex.zero_re,Complex.zero_im] at h₁ h₂
  have hp := paid _ _ _ _ (disk he hf hk ef fk ke)
  have q : ((w.re-t.re)-z.re,(w.im-t.im)-z.im) = twice w :=
    Prod.ext (by simp only [twice]; linarith only [h₁]) (by simp only [twice]; linarith only [h₂])
  have r : (-z.re-(w.re-t.re),-z.im-(w.im-t.im)) = twice t :=
    Prod.ext (by simp only [twice]; linarith only [h₁]) (by simp only [twice]; linarith only [h₂])
  rw [cost,q,r] at hp
  norm_num [scaled] at hp
  exact hp

def dueOne (z : ℂ) := 44*size z+1820*size z^2
lemma real_one (z : ℂ) : taxOne (twice z) = 23040 * dueOne z := by
  norm_num [taxOne,dueOne,twice_size,scaled]
  ring

lemma bound [Nonempty I] (h : Three e f k z w t) :
    flow e f k z w t ≤ dueOne z + (dueOne w + dueOne t) := by
  have hp := due h.left h.mid h.right h.ef h.fk h.ke h.total
  rw [budget,wedge_amount h.left h.mid h.ef h.ef',wedge_amount h.mid h.right h.fk h.fk',
    wedge_amount h.right h.left h.ke h.ke',real_one,real_one,real_one] at hp
  rw [←signed_eq]
  unfold signed
  linarith only [hp]

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleCap -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
def billOne (q : ℕ) :=
  (∑ j ∈ openNumerators q, dueOne (oddOrbitLimit q j)) / (q.totient:ℝ)^2

lemma separate (q : ℕ) : billOne q = 44*tailMoment q 1 + 1820*tailMoment q 2 := by
  simp only [billOne,dueOne,Linden.size,sum_add_distrib,←mul_sum,tailMoment,prim,pow_mul,pow_one]
  ring

lemma covered (w : Wide Q n) (hr : 3*r ∣ Q) (hc : Nat.Coprime 3 r) :
    block n Q r ≤ billOne r + 4*billOne (3*r) := by
  have h := sum_le_sum (s:=openNumerators r) fun i _ => bound (at_lift w hr i)
  rw [sum_add_distrib] at h
  refine (div_le_div_of_nonneg_right h (sq_nonneg (r.totient:ℝ))).trans ?_
  rw [billOne,billOne,split_sum hc,Nat.totient_mul hc,show Nat.totient 3 = 2 by decide]
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow,add_div]
  apply le_of_eq
  ring

def ceiling (r : ℕ) := 44*tailMoment r 1 + 1820*tailMoment r 2 +
  4*(44*tailMoment (3*r) 1 + 1820*tailMoment (3*r) 2)

lemma cap (w : Wide (3*Q) n) (hr : r ∣ Q) (hc : Nat.Coprime 3 r) :
    Locust.piece (finRotate n) Q r ≤ ceiling r := by
  refine (Locust.piece_le _ w hr).trans ((covered w (Nat.mul_dvd_mul_left 3 hr) hc).trans ?_)
  rw [separate,separate,ceiling]

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleGroup -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
def both (r j : ℕ) := prim r j + prim (3*r) j

lemma wide_divs (hr : r ≠ 0) :
    (3*r).divisors = r.divisors ∪ more r.divisors := by
  ext d
  have hn : 3*r ≠ 0 := Nat.mul_ne_zero (by decide) hr
  simp only [Nat.mem_divisors,hn,hr,ne_eq,not_false_eq_true,and_true,
    mem_union,more,mem_image]
  constructor
  · intro hd
    rcases Nat.coprime_or_dvd_of_prime Nat.prime_three d with he|he
    · exact Or.inl (he.symm.dvd_of_dvd_mul_left hd)
    obtain ⟨k,rfl⟩ := he
    exact Or.inr ⟨k,(Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) hd),rfl⟩
  rintro (hd|⟨k,hk,rfl⟩)
  · exact hd.trans (dvd_mul_left _ _)
  exact Nat.mul_dvd_mul_left _ hk

lemma group (ho : Odd r) (hc : Nat.Coprime 3 r) (j : ℕ) :
    raw (3*r) j = ∑ d ∈ r.divisors, both d j := by
  have hp (d : ℕ) (hd : d ∈ r.divisors) : Nat.Coprime 3 d :=
    hc.of_dvd_right (Nat.dvd_of_mem_divisors hd)
  rw [raw_eq_sum ((by decide : Odd 3).mul ho),wide_divs ho.pos.ne',
    sum_union (Butternut.disjoint hp),more,sum_image]
  · exact sum_add_distrib.symm
  exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (by decide : 0<3) he

lemma ceiling_eq (hc : Nat.Coprime 3 r) :
    ceiling r = (44*both r 1+1820*both r 2)/(r.totient:ℝ)^2 := by
  simp only [ceiling,both,tailMoment,Nat.totient_mul hc,show Nat.totient 3 = 2 by decide,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleCycle -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}

lemma ord_group (hg : GBLin.AliasPack.good r = true) (hc : Nat.Coprime 3 r) :
    orderOf (2:ZMod (3*r)) = stride r := by
  have he : orderOf (ZMod.chineseRemainder hc 2) = orderOf (2 : ZMod (3*r)) :=
    (ZMod.chineseRemainder hc).toMulEquiv.orderOf_eq _
  rw [map_ofNat,Prod.orderOf] at he
  have ho : orderOf (2:ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  rw [←he,stride,←ord_eq hg,←ho]
  rfl

lemma stride_pos (hg : GBLin.AliasPack.good r = true) : 0 < stride r :=
  Nat.lcm_pos (by decide) (ord_positive hg)

lemma stride_dvd (hg : GBLin.AliasPack.good r = true) (hd : d ∣ r) : stride d ∣ stride r :=
  Nat.lcm_dvd (Nat.dvd_lcm_left _ _) ((good_dvd hg hd).2.trans (Nat.dvd_lcm_right _ _))

lemma first_total (hg : GBLin.AliasPack.good r = true) (hc : Nat.Coprime 3 r) :
    (∑ d ∈ r.divisors, both d 1) * (stride r : ℝ) = ↑(3*r) := by
  have ho := ((good_iff r).mp hg).2.1
  have he : (stride r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (stride_pos hg).ne'
  rw [←group ho hc,raw_one ((by decide : Odd 3).mul ho) (ord_group hg hc),
    div_mul_cancel₀ _ he]

end
end Linnik2.Butternut.Myrtle

end

/- MyrtlePoint -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
lemma spin (w : Wide Q n) (hq : q ∣ Q) (a i : ℕ) :
    oddOrbitLimit q (a*2^i % q) = oddOrbitLimit q a := by
  have ho := w.odd.of_dvd_nat hq
  let : NeZero q := ⟨ho.pos.ne'⟩
  have hd : oddOrbitLimit q (a*2^i % q) = oddOrbitLimit q (a*2^i) := by
    rw [odd_eq_period ho rfl,odd_eq_period ho rfl,ZMod.natCast_mod]
  rw [hd]
  clear hd
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,←mul_assoc,mul_two,Linden.repeat_limit w hq,ih]

lemma point (w : Wide Q n) (hq : q ∣ Q) (hh : orderOf (2:ZMod q) = h)
    (ha : a ∈ openNumerators q) :
    (h:ℝ) * ‖oddOrbitLimit q a‖^2 ≤ prim q 1 := by
  have ho := w.odd.of_dvd_nat hq
  let : NeZero q := ⟨ho.pos.ne'⟩
  let G (i : ℕ) := a*2^i % q
  have he (i : ℕ) : (G i:ZMod q) = a*2^i := by
    simp only [G,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hu := (ZMod.isUnit_iff_coprime a q).mpr (mem_filter.mp ha).2
  have ht := (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr ho)
  rw [Nat.cast_ofNat] at ht
  have hinj : Set.InjOn G (range h : Finset ℕ) := by
    intro i hi j hj h1
    have e := congrArg (fun t : ℕ => (t:ZMod q)) h1
    simp only [he] at e
    exact pow_injOn_Iio_orderOf
      (show i < orderOf (2 : ZMod q) from (mem_range.mp hi).trans_eq hh.symm)
      (show j < orderOf (2 : ZMod q) from (mem_range.mp hj).trans_eq hh.symm)
      (hu.mul_left_cancel e)
  have hs : (range h).image G ⊆ openNumerators q := by
    intro t ht'
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht'
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ ho.pos),?_⟩
    rw [←ZMod.isUnit_iff_coprime,he]
    exact hu.mul (ht.pow _)
  unfold prim
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  rw [sum_image hinj]
  simp only [G,spin w hq,mul_one,sum_const,card_range,nsmul_eq_mul,le_refl]

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleSquare -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
lemma strong_prim (w : Wide Q n) (hq : q ∣ Q) (hh : orderOf (2:ZMod q) = h) :
    prim q 2 * h ≤ prim q 1 ^ 2 := by
  rw [pow_two]
  conv_lhs => unfold prim
  conv_rhs => rhs; unfold prim
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun a ha => ?_
  simp only [mul_one,pow_mul]
  have hm := mul_le_mul_of_nonneg_right (point w hq hh ha) (sq_nonneg ‖oddOrbitLimit q a‖)
  refine le_trans ?_ hm
  exact le_of_eq (by ring)

def legit (r : ℕ) := GBLin.AliasPack.good r = true ∧ Nat.Coprime 3 r
lemma inherited (h : legit r) (hd : d ∣ r) : legit d :=
  ⟨(good_dvd h.1 hd).1,h.2.of_dvd_right hd⟩

def first (q : ℕ) (B : Bool) := if B then both q 1 else prim q 1
def modulus (q : ℕ) (B : Bool) := if B then 3*q else q

lemma total (hr : legit r) (B : Bool) :
    (∑ d ∈ r.divisors, first d B) * (base r B : ℝ) = ↑(modulus r B) := by
  cases B with
  | true => exact first_total hr.1 hr.2
  | false =>
    have ho := ((good_iff r).mp hr.1).2.1
    have hn := Nat.cast_ne_zero (R:=ℝ) |>.mpr (ord_positive hr.1).ne'
    change (∑ d ∈ r.divisors, prim d 1) * (ord r:ℝ) = r
    rw [←raw_eq_sum ho,raw_one ho (ord_eq hr.1),div_mul_cancel₀ _ hn]

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleRestore -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
variable {P : ℕ → Prop} {M K : ℕ → ℕ} {F : ℕ → ℝ}
theorem restore (down : ∀ r, P r → ∀ d, d ∣ r → P d)
    (pos : ∀ r, P r → 0 < r)
    (mass_positive : ∀ r, P r → 0 < M r)
    (step : ∀ r, P r → ∀ d, d ∣ r → M d ∣ M r)
    (idn : ∀ r, P r → (∑ d ∈ r.divisors, F d) * M r =
      ↑(∑ d ∈ r.divisors, M r / M d * K d))
    (hr : P r) : F r * (M r : ℝ) = K r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have hm : r ∈ r.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,(pos r hr).ne'⟩
    have hh (d) (hd : d ∈ r.divisors.erase r) :
        F d * M r = (↑(M r / M d * K d):ℝ) := by
      obtain ⟨hne,hdv⟩ := mem_erase.mp hd
      have hq := Nat.dvd_of_mem_divisors hdv
      have he := ih d (lt_of_le_of_ne (Nat.le_of_dvd (pos r hr) hq) hne) (down _ hr d hq)
      rw [Nat.cast_mul,←he,mul_comm (↑(M r / M d):ℝ),mul_assoc,←Nat.cast_mul,
        Nat.mul_div_cancel' (step _ hr _ hq)]
    have he := idn r hr
    rw [sum_mul,Nat.cast_sum,←add_sum_erase _ _ hm,←add_sum_erase _ (fun d =>
      (↑(M r / M d * K d):ℝ)) hm,sum_congr rfl hh] at he
    have hM : 0 < M r := by exact mass_positive r hr
    rw [Nat.div_self hM,one_mul] at he
    exact add_right_cancel he

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleFirst -/
section
namespace Linnik2.Butternut.Myrtle
open GBLin.AliasPack
noncomputable section

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleSeal -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}

theorem sealed_first : Sumac.test audit = 0 := by
  rw [Sumac.pair]
  simp only [sum_range_succ, sum_range_zero,seal0,seal1,seal2,seal3,seal4,seal5,seal6,seal7,
    zero_add]

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleSound -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
lemma verify (P : ℕ → ℕ) (h : Sumac.test P = 0) (hr : legit r) : P r = 0 := by
  rw [Sumac.test_eq,head_eq] at h
  have hm : r ∈ (range 16384).filter (fun t => GBLin.AliasPack.good t) :=
    mem_filter.mpr ⟨mem_range.mpr ((good_iff _).mp hr.1).1,hr.1⟩
  exact Nat.eq_zero_of_le_zero ((single_le_sum (f:=P) (fun _ _ => Nat.zero_le _) hm).trans_eq h)

lemma tally_eq (hr : legit r) (M K : ℕ → ℕ) :
    tally M K r = ∑ d ∈ r.divisors, M r / M d * K d := by
  rw [tally,←List.sum_toFinset _ (divs_nodup hr.1),divs_eq hr.1]

lemma audited (hr : legit r) (B : Bool) :
    tally (fun q => base q B) (seed B) r = modulus r B := by
  have h := verify _ sealed_first hr
  have hn : r % 3 ≠ 0 := fun z => (Nat.prime_three.coprime_iff_not_dvd.mp hr.2)
    (Nat.dvd_of_mod_eq_zero z)
  rw [audit,ite_eq_right hn] at h
  split at h
  · rename_i he
    cases B
    · exact he.1
    exact he.2
  contradiction

lemma base_pos (hr : legit r) (B : Bool) : 0 < base r B := by
  cases B
  · exact ord_positive hr.1
  exact stride_pos hr.1
lemma base_step (hr : legit r) (B : Bool) (hd : d ∣ r) : base d B ∣ base r B := by
  cases B
  · exact (good_dvd hr.1 hd).2
  exact stride_dvd hr.1 hd

lemma scaled_first (hr : legit r) (B : Bool) :
    first r B * (base r B:ℝ) = seed B r := by
  refine restore (P:=legit) (M:=fun r => base r B) (K:=seed B) (F:=fun r => first r B)
    (fun _ h _ hd => inherited h hd) (fun _ h => ((good_iff _).mp h.1).2.1.pos)
    (fun _ h => base_pos h B) (fun _ h _ hd => base_step h B hd) ?_ hr
  intro s hs
  rw [total hs,←tally_eq hs (fun q => base q B) (seed B),audited hs]

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleFour -/
section
namespace Linnik2.Butternut.Myrtle
open GBLin.AliasPack
noncomputable section

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleMeter -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun)

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleQuartic -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)
lemma run_ok [NeZero q] (h a : ℕ) :
    Holds (orderRun (w:=38) (m:=q) h a) (walk a h) := by
  rw [orderRun,Meranti.snap_eq,Meranti.exactRun_eq]
  exact Meranti.holds_leanRun _ _

lemma four_ok [NeZero q] (h : ℕ) :
    Holds (orbit4 q h) (fun t =>
      ((‖walk (1:ZMod q) h t‖^4:ℝ):ℂ)) := by
  have hp := (run_ok (q:=q) h 1).mul (run_ok (q:=q) h (q-1))
  refine (congrArg (Holds (orbit4 q h)) ?_).mp (hp.mul hp)
  funext t
  have hu : (↑(q-1) : ZMod q) = -1 := by
    rw [Nat.cast_sub (NeZero.pos q),ZMod.natCast_self,Nat.cast_one,zero_sub]
  simp only [Pi.mul_apply,Nat.cast_one,hu,Meranti.walk_neg,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,show 4=2+2 by rfl,pow_add,Complex.ofReal_mul]

lemma four_valid (hk : h ≤ border) (q : ℕ) : (orbit4 q h).valid := by
  simp only [orbit4,orderRun,Meranti.snap_eq]
  change Nat.ble (Nat.add (Nat.mul 2 ((h*h)*(h*h))) 2) (Meranti.radix 38) = true
  rw [Nat.ble_eq]
  change 2*(h*h*(h*h))+2 ≤ _
  exact le_trans (b:=2*(border*border*(border*border))+2) (by gcongr) (by decide)

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleCut -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)
open Avenue

lemma cut_sum (F : ℕ → ℕ) (n : ℕ) :
    ∑ a ∈ range n, smallSlice F a =
      ∑ i ∈ range (2*n), ∑ j ∈ range 128, Sumac.mark F (128*i+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add,smallSlice]
    simp only [run_sum]
    refine congrArg (_ + ·) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    congr 1
    ring

lemma diagonal (F : ℕ → ℕ) : Sumac.test F = ∑ a ∈ range 64, smallSlice F a := by
  rw [cut_sum,Sumac.test]
  simp only [run_sum]

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleTabs -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleMean -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)
lemma four_integral [NeZero q] (ho : Odd q) (hh : orderOf (2:ZMod q) = h)
    (hp : 0 < h) (a : ℕ) :
    ‖walk (1:ZMod q) h (a:ZMod q)‖^4 = ‖oddOrbitLimit q a‖^(2*2) * (h:ℝ)^4 := by
  have hp' : (h:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [odd_eq_period ho hh,norm_div,Complex.norm_natCast,show 2*2=(4:ℕ) by rfl,div_pow,
    div_mul_cancel₀ _ (pow_ne_zero _ hp')]
  unfold Meranti.walk Meranti.char
  simp only [mul_one,mul_comm _ (a:ZMod q)]

theorem four_total [NeZero q] (ho : Odd q) (hh : orderOf (2:ZMod q) = h)
    (hp : 0 < h) (hk : h ≤ border) :
    raw q 2 * (h:ℝ)^4 = (q:ℝ)*(orbit4 q h).value := by
  have hm := (four_ok (q:=q) h).mean (four_valid hk _)
  let U (i : ZMod q) := ‖walk (1:ZMod q) h i‖^4
  have he : (𝔼 i, U i) = ((orbit4 q h).value:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast]
    refine Eq.trans (RCLike.ofReal_expect (K:=ℂ) _ _) hm
  have hn : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ho.pos.ne'
  let f (a : ℕ) := U a
  have hg := Meranti.zavg (r:=q) f
  simp only [f,ZMod.natCast_zmod_val,he] at hg
  rw [eq_div_iff hn] at hg
  rw [mul_comm (q:ℝ),hg,raw,sum_mul]
  exact sum_congr rfl fun a _ => (four_integral ho hh hp a).symm

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleRestore4 -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)
def short (r : ℕ) := legit r ∧ stride r ≤ border

lemma short_dvd (hr : short r) (hd : d ∣ r) : short d :=
  ⟨inherited hr.1 hd,(Nat.le_of_dvd (stride_pos hr.1.1) (stride_dvd hr.1.1 hd)).trans hr.2⟩

lemma total4 (hz : Sumac.test test4 = 0) (hr : short r) :
    (∑ d ∈ r.divisors, both d 2) * (step4 r:ℝ) = (tally step4 fee4 r:ℝ) := by
  have h := verify _ hz hr.1
  have hn : r % 3 ≠ 0 := fun z => (Nat.prime_three.coprime_iff_not_dvd.mp hr.1.2)
    (Nat.dvd_of_mod_eq_zero z)
  rw [test4,ite_eq_left ⟨hn,hr.2⟩] at h
  have he : ((3*r:ℕ):ℤ) * (orbit4 (3*r) (stride r)).value = (tally step4 fee4 r:ℤ) := by
    split at h
    · assumption
    exact False.elim (Nat.one_ne_zero h)
  have ho := ((good_iff _).mp hr.1.1).2.1
  let : NeZero r := ⟨ho.pos.ne'⟩
  rw [←group ho hr.1.2,step4,Nat.cast_pow,four_total ((by decide : Odd 3).mul ho)
    (ord_group hr.1.1 hr.1.2) (stride_pos hr.1.1) hr.2]
  exact_mod_cast he

lemma scaled_second (hz : Sumac.test test4 = 0) (hr : short r) :
    both r 2 * (step4 r:ℝ) = fee4 r := by
  refine restore (P:=short) (M:=step4) (K:=fee4) (F:=fun r => both r 2)
    (fun _ h _ hd => short_dvd h hd) (fun _ h => ((good_iff _).mp h.1.1).2.1.pos)
    (fun _ h => pow_pos (stride_pos h.1.1) _)
    (fun _ h _ hd => pow_dvd_pow_of_dvd (stride_dvd h.1.1 hd) _) ?_ hr
  intro s hs
  rw [total4 hz hs,tally_eq hs.1]

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleLong -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)

lemma join_len (r : ℕ) : ord r * ratio r = stride r :=
  Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)

lemma scaledA (hr : legit r) : prim r 1 * (stride r:ℝ) = partA r := by
  have he : prim r 1 * (ord r:ℝ) = seed false r := scaled_first hr false
  rw [←join_len,partA,Nat.cast_mul,Nat.cast_mul,←mul_assoc,he]

lemma seed_true (hr : legit r) : both r 1 * (stride r:ℝ) = seed true r :=
  scaled_first hr true

lemma scaledB (hr : legit r) : prim (3*r) 1 * (stride r:ℝ) = partB r := by
  have he := seed_true hr
  rw [both,add_mul,scaledA hr] at he
  have hn := mul_nonneg (prim_nonneg (3*r) 1) (Nat.cast_nonneg (α:=ℝ) (stride r))
  have hp : partA r ≤ seed true r := by
    exact_mod_cast (le_add_of_nonneg_right (a:=(partA r:ℝ)) hn).trans_eq he
  rw [partB,Nat.cast_sub hp,←he,add_sub_cancel_left]

lemma upgrade {x y : ℝ} {a b k : ℕ}
    (h : x * a ≤ y^2) (hh : a*k=b) :
    x * b^4 ≤ (y*b)^2*k*b := by
  subst b
  push_cast
  have hu := mul_le_mul_of_nonneg_right h (show 0 ≤ (a:ℝ)^3*k^4 by positivity)
  linarith only [hu]

theorem top_bound (w : Wide Q n) (hq : 3*r ∣ Q) (hr : legit r) :
    both r 2 * (step4 r:ℝ) ≤ top4 r := by
  have he := upgrade (strong_prim w ((dvd_mul_left r 3).trans hq) (ord_eq hr.1)) (join_len r)
  have hf := upgrade (strong_prim w hq (ord_group hr.1 hr.2)) (mul_one (stride r))
  rw [scaledA hr] at he
  rw [scaledB hr,Nat.cast_one,mul_one] at hf
  rw [both,step4,Nat.cast_pow,add_mul,top4]
  push_cast
  rw [add_mul]
  exact add_le_add he hf

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleSolid -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)
theorem sealed_second : Sumac.test test4 = 0 := by
  rw [diagonal]
  simp only [sum_range_succ,sum_range_zero,pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,pass10,pass11,pass12,pass13,pass14,pass15,pass16,pass17,pass18,pass19,pass20,pass21,pass22,pass23,pass24,pass25,pass26,pass27,pass28,pass29,pass30,pass31,pass32,pass33,pass34,pass35,pass36,pass37,pass38,pass39,pass40,pass41,pass42,pass43,pass44,pass45,pass46,pass47,pass48,pass49,pass50,pass51,pass52,pass53,pass54,pass55,pass56,pass57,pass58,pass59,pass60,pass61,pass62,pass63,zero_add]

lemma second_bound (w : Wide Q n) (hq : 3*r ∣ Q) (hr : legit r) :
    both r 2 * (step4 r:ℝ) ≤ adj4 r := by
  unfold adj4
  split
  · rename_i hk
    exact (scaled_second sealed_second ⟨hr,hk⟩).le
  exact top_bound w hq hr

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleBillable -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)

lemma denom_pos (hr : legit r) : 0 < denom r := by
  rw [denom,step4,←tot_eq hr.1]
  exact Nat.mul_pos (pow_pos (stride_pos hr.1) _)
    (pow_pos (Nat.totient_pos.mpr ((good_iff _).mp hr.1).2.1.pos) _)

lemma bound_invoice (w : Wide (3*Q) n) (hq : r ∣ Q) (hr : legit r) :
    Locust.piece (finRotate n) Q r * denom r ≤ invoice r := by
  have hx := second_bound w (Nat.mul_dvd_mul_left 3 hq) hr
  have ht : 0 < (r.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr ((good_iff _).mp hr.1).2.1.pos
  refine le_trans (mul_le_mul_of_nonneg_right (cap w hq hr.2) (Nat.cast_nonneg _)) ?_
  rw [ceiling_eq hr.2,denom,←tot_eq hr.1,Nat.cast_mul,Nat.cast_pow,
    mul_comm (step4 r:ℝ),←mul_assoc,div_mul_cancel₀ _ (by positivity),add_mul,invoice]
  push_cast
  apply add_le_add
  · rw [←seed_true hr,step4,Nat.cast_pow]
    exact le_of_eq (by ring)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (by norm_num)

theorem dueAt_bound (w : Wide (3*Q) n) (hq : r ∣ Q) (hr : legit r) :
    Locust.piece (finRotate n) Q r ≤ (dueAt r:ℝ)/1000000000000 := by
  have h₀ : 0 < (denom r:ℝ) := Nat.cast_pos.mpr (denom_pos hr)
  have he : (invoice r:ℝ)*1000000000000 ≤ (denom r:ℝ)*dueAt r := by
    exact_mod_cast (Nat.lt_mul_div_succ (invoice r * 1000000000000) (denom_pos hr)).le
  refine ((le_div_iff₀ h₀).mpr (bound_invoice w hq hr)).trans ?_
  rw [div_le_div_iff₀ h₀ (by norm_num),mul_comm (dueAt r:ℝ)]
  exact he

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleTicket -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)

lemma full_mean [NeZero r] (hv : (full r).valid) :
    (𝔼 t, Meranti.target r (stride r) t) = ((full r).value:ℂ) := by
  let : NeZero (width r) := ⟨by unfold width; omega⟩
  have e : full r = Meranti.quick (width r) r (stride r) := (Meranti.version _).1
  rw [e] at hv ⊢
  exact Meranti.quick_eq _ hv

lemma pos_scale (hr : legit r) : 0 < scale r := by
  have := stride_pos hr.1
  unfold scale Meranti.normal
  positivity

lemma step_scale (hr : legit r) (hd : d ∣ r) : scale d ∣ scale r := by
  exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_right
    (Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (stride_dvd hr.1 hd) _)) _)

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleTicketSum -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)
lemma proof_sum (w : Wide (3*Q) n) (hq : r ∣ Q) (hr : legit r) (hv : (full r).valid) :
    (∑ d ∈ r.divisors, Meranti.prim n Q d) * (scale r:ℝ) =
      ((3*r:ℕ):ℝ) * ((full r).value:ℝ) := by
  have ho := ((good_iff _).mp hr.1).2.1
  let : NeZero r := ⟨ho.pos.ne'⟩
  have hc : (2:ZMod (3*r))^(stride r) = 1 := by
    rw [←ord_group hr.1 hr.2,pow_orderOf_eq_one]
  have he : stride r ∣ n := by
    rw [←ord_group hr.1 hr.2]
    apply orderOf_dvd_of_pow_eq_one
    have h := w.cycle.of_dvd (Nat.mul_dvd_mul_left 3 hq)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [←Meranti.via_divisors hq,Meranti.gross_eq hq hr.2 hc he _ (full_mean hv)]
  rw [scale,Nat.cast_mul,Nat.cast_ofNat]
  have hs : 2*(Meranti.normal (stride r):ℝ) ≠ 0 := by
    have := stride_pos hr.1
    unfold Meranti.normal
    positivity
  rw [div_mul_cancel₀ _ hs,Nat.cast_mul,Nat.cast_ofNat]

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleCondition -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)
variable {L : ℕ → ℕ}

lemma glue {s t u : ℕ} (a : Certified L s t) (b : Certified L t u) : Certified L s u :=
  fun r hr hr' => (lt_or_ge r t).elim (a r hr) (fun h => b r h hr')

def chosen (L : ℕ → ℕ) (r : ℕ) := legit r ∧ L r ≠ 0

lemma matched_of (h : Certified L 0 16384) (hr : chosen L r) : matched L r = true := by
  have hn : r % 3 ≠ 0 := fun z => (Nat.prime_three.coprime_iff_not_dvd.mp hr.1.2)
    (Nat.dvd_of_mod_eq_zero z)
  have he := h r (Nat.zero_le r) ((good_iff _).mp hr.1.1).1
  rw [flag,ite_eq_left (by
    simp only [bne_iff_ne,Bool.and_eq_true]
    exact ⟨⟨hr.1.1,hn⟩,hr.2⟩)] at he
  split at he
  · assumption
  exact False.elim (Nat.one_ne_zero he)

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleKnown -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)
variable {L : ℕ → ℕ}
lemma all_valid (h : Certified L 0 16384) (hr : chosen L r) :
    ((full r).valid = true ∧ ((3*r:ℕ):ℤ) * (full r).value = (tally scale L r:ℤ)) ∧
      ∀ d ∈ r.divisors, L d ≠ 0 := by
  have he := matched_of h hr
  simp only [matched,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,bne_iff_ne] at he
  refine ⟨he.1,fun d hd => he.2 d ?_⟩
  rwa [←List.mem_toFinset,divs_eq hr.1.1]

lemma known (h : Certified L 0 16384) (w : Wide (3*Q) n) (hq : r ∣ Q) (hr : chosen L r) :
    Meranti.prim n Q r * (scale r:ℝ) = L r := by
  let P (t : ℕ) := chosen L t ∧ t ∣ Q
  refine restore (P:=P) (M:=scale) (K:=L) (F:=Meranti.prim n Q)
    ?_ (fun _ g => ((good_iff _).mp g.1.1.1).2.1.pos) (fun _ g => pos_scale g.1.1)
    (fun _ g _ hd => step_scale g.1.1 hd) ?_ ⟨hr,hq⟩
  · intro s hs d hd
    have hn := ((good_iff _).mp hs.1.1.1).2.1.pos.ne'
    exact ⟨⟨inherited hs.1.1 hd,(all_valid h hs.1).2 d (Nat.mem_divisors.mpr ⟨hd,hn⟩)⟩,hd.trans hs.2⟩
  intro s hs
  obtain ⟨hv,he⟩ := (all_valid h hs.1).1
  rw [proof_sum w hs.2 hs.1.1 hv,←tally_eq hs.1.1 scale L]
  exact_mod_cast he

lemma exact_piece (h : Certified L 0 16384) (w : Wide (3*Q) n) (hq : r ∣ Q) (hr : chosen L r) :
    Locust.piece (finRotate n) Q r * (scale r * tot r ^ 2:ℕ) = L r := by
  have ho := ((good_iff _).mp hr.1.1).2.1.pos
  have ht : 0 < (r.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr ho)
  rw [Meranti.priced hq,←tot_eq hr.1.1,Nat.cast_mul,Nat.cast_pow,
    mul_comm (scale r:ℝ),←mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact known h w hq hr

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleBook -/
section
namespace Linnik2.Butternut.Myrtle
noncomputable section

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleBookLines -/
section
namespace Linnik2.Butternut.Myrtle
noncomputable section

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleBookTotal -/
section
namespace Linnik2.Butternut.Myrtle
noncomputable section
theorem bookBook : Certified rateBook 0 16384 := (glue (glue (glue (glue (glue (glue coupon0 (glue coupon1 coupon2)) (glue (glue coupon3 coupon4) (glue coupon5 coupon6))) (glue (glue coupon7 (glue coupon8 coupon9)) (glue (glue coupon10 coupon11) (glue coupon12 coupon13)))) (glue (glue (glue coupon14 (glue coupon15 coupon16)) (glue (glue coupon17 coupon18) (glue coupon19 coupon20))) (glue (glue (glue coupon21 coupon22) (glue coupon23 coupon24)) (glue (glue coupon25 coupon26) (glue coupon27 coupon28))))) (glue (glue (glue (glue coupon29 (glue coupon30 coupon31)) (glue (glue coupon32 coupon33) (glue coupon34 coupon35))) (glue (glue (glue coupon36 coupon37) (glue coupon38 coupon39)) (glue (glue coupon40 coupon41) (glue coupon42 coupon43)))) (glue (glue (glue coupon44 (glue coupon45 coupon46)) (glue (glue coupon47 coupon48) (glue coupon49 coupon50))) (glue (glue (glue coupon51 coupon52) (glue coupon53 coupon54)) (glue (glue coupon55 coupon56) (glue coupon57 coupon58)))))) (glue (glue (glue (glue (glue coupon59 (glue coupon60 coupon61)) (glue (glue coupon62 coupon63) (glue coupon64 coupon65))) (glue (glue (glue coupon66 coupon67) (glue coupon68 coupon69)) (glue (glue coupon70 coupon71) (glue coupon72 coupon73)))) (glue (glue (glue coupon74 (glue coupon75 coupon76)) (glue (glue coupon77 coupon78) (glue coupon79 coupon80))) (glue (glue (glue coupon81 coupon82) (glue coupon83 coupon84)) (glue (glue coupon85 coupon86) (glue coupon87 coupon88))))) (glue (glue (glue (glue coupon89 (glue coupon90 coupon91)) (glue (glue coupon92 coupon93) (glue coupon94 coupon95))) (glue (glue (glue coupon96 coupon97) (glue coupon98 coupon99)) (glue (glue coupon100 coupon101) (glue coupon102 coupon103)))) (glue (glue (glue coupon104 (glue coupon105 coupon106)) (glue (glue coupon107 coupon108) (glue coupon109 coupon110))) (glue (glue (glue coupon111 coupon112) (glue coupon113 coupon114)) (glue (glue coupon115 coupon116) (glue coupon117 coupon118)))))))

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleDebit -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)
variable {L : ℕ → ℕ}

lemma roundUp_bound (h : Certified L 0 16384) (w : Wide (3*Q) n) (hq : r ∣ Q) (hr : legit r) :
    Locust.piece (finRotate n) Q r ≤ (roundUp L r:ℝ)/1000000000000 := by
  unfold roundUp
  split
  · exact dueAt_bound w hq hr
  rename_i he
  let a := scale r * tot r ^ 2
  have ha : 0 < a := by
    rw [show a = scale r * tot r ^ 2 by rfl,←tot_eq hr.1]
    exact Nat.mul_pos (pos_scale hr) (pow_pos (Nat.totient_pos.mpr ((good_iff _).mp hr.1).2.1.pos) _)
  have ha' : 0 < (a:ℝ) := Nat.cast_pos.mpr ha
  have hx : (L r:ℝ)*1000000000000 ≤ (a:ℝ)*↑(L r * 1000000000000 / a + 1) := by
    exact_mod_cast (Nat.lt_mul_div_succ (L r * 1000000000000) ha).le
  refine ((le_div_iff₀ ha').mpr (exact_piece h w hq ⟨hr,he⟩).le).trans ?_
  rw [div_le_div_iff₀ ha' (by norm_num),mul_comm _ (a:ℝ)]
  exact hx

lemma charge_bound (h : Certified L 0 16384) (w : Wide (3*Q) n) (hq : r ∣ Q)
    (hl : r < 16384) (he : ¬r ∣ 35) :
    Locust.piece (finRotate n) Q r ≤ (chargeAt L r:ℝ)/1000000000000 := by
  have hx := hq.trans (dvd_mul_left Q 3)
  have hg := (good_iff r).mpr ⟨hl,w.odd.of_dvd_nat hx,w.sq.squarefree_of_dvd hx⟩
  have hc := (Nat.coprime_of_squarefree_mul w.sq).of_dvd_right hq
  have hn : r % 3 ≠ 0 := fun z => (Nat.prime_three.coprime_iff_not_dvd.mp hc)
    (Nat.dvd_of_mod_eq_zero z)
  rw [chargeAt,ite_eq_left ⟨hn,fun z => he (Nat.dvd_of_mod_eq_zero z)⟩]
  exact roundUp_bound h w hq ⟨hg,hc⟩

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleHead -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)
variable {L : ℕ → ℕ}
open Redwood (core)

lemma head (h : Certified L 0 16384) (w : Wide (3*Q) n)
    (hd : ∀ r ∈ S, r ∣ Q) (hl : ∀ r ∈ S, r < 16384) (he : ∀ r ∈ S, ¬r ∣ 35) :
    (∑ r ∈ S, Locust.piece (finRotate n) Q r) ≤ (debit L:ℝ)/1000000000000 := by
  have hm : S ⊆ oddSquarefreeDenominators 16383 := by
    rw [head_eq]
    intro r hr
    have hx := (hd r hr).trans (dvd_mul_left Q 3)
    exact mem_filter.mpr ⟨mem_range.mpr (hl r hr),(good_iff r).mpr
      ⟨hl r hr,w.odd.of_dvd_nat hx,w.sq.squarefree_of_dvd hx⟩⟩
  have hb := sum_le_sum (s:=S) fun r hr => charge_bound h w (hd r hr) (hl r hr) (he r hr)
  rw [←sum_div,←Nat.cast_sum] at hb
  rw [debit,Sumac.test_eq]
  exact hb.trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => Nat.zero_le _))) (by norm_num))

lemma sum_upper (h : Certified L 0 16384) (w : Wide (3*Q) n) :
    Kiln.cost core * Caper.gain^2 / 512 *
      (∑ r ∈ Q.divisors \ Nat.divisors 35, Locust.piece (finRotate n) Q r) ≤
    2.92741 * Caper.gain^2 / 512 * ((debit L:ℝ)/1000000000000) + 0.01217307 := by
  let S := Q.divisors \ Nat.divisors 35
  have hd (r : ℕ) (hr : r ∈ S) := Nat.dvd_of_mem_divisors (mem_sdiff.mp hr).1
  have he (r : ℕ) (hr : r ∈ S) : ¬ r ∣ 35 :=
    fun e => (mem_sdiff.mp hr).2 (Nat.mem_divisors.mpr ⟨e,by decide⟩)
  rw [←sum_filter_add_sum_filter_not S (· < 16384),mul_add]
  refine add_le_add ?_ (Locust.tail_cap _ w
    (fun _ t => hd _ (mem_filter.mp t).1) (fun _ t => le_of_not_gt (mem_filter.mp t).2))
  have ha := head h w (S:=S.filter (· < 16384))
    (fun _ t => hd _ (mem_filter.mp t).1) (fun _ t => (mem_filter.mp t).2)
    (fun _ t => he _ (mem_filter.mp t).1)
  refine (mul_le_mul_of_nonneg_left ha (by unfold Kiln.cost; positivity)).trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right Butternut.ratio (sq_nonneg Caper.gain)) (by norm_num)) (by positivity)

end
end Linnik2.Butternut.Myrtle

end

/- MyrtlePayment -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)
variable {L : ℕ → ℕ}

end
end Linnik2.Butternut.Myrtle

end

/- MyrtleUpper -/
section
namespace Linnik2.Butternut.Myrtle
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)
variable {L : ℕ → ℕ}
open Redwood (core)
lemma upper (w : Wide (3*Q) n) : Kiln.cost core * Caper.gain^2/512 * (∑ r ∈ Q.divisors \ Nat.divisors 35, Locust.piece (finRotate n) Q r) ≤ 0.06457036 := by
  refine (sum_upper bookBook w).trans ?_
  rw [debit_book]
  norm_num [sumBook,Caper.gain]

end
end Linnik2.Butternut.Myrtle

end

/- MesquiteGate -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
variable {D T : Type} [Add T] [Sub T]
variable {b₀ b₁ b₂ : D}

def readPair (r h a b : ℕ) [NeZero r] (t : ZMod (3*r)) :=
  sumPair (fun c d => exactCorr (3*r) h c d t) r a b

lemma corr_order (h a b : ℕ) :
    Holds (w:=w) (common m h (orderRun h) a b) (exactCorr m h a b) := by
  have e : orderRun (w:=w) (m:=m) h = leanRun h := by
    funext v
    rw [orderRun,snap_eq,exactRun_eq]
  rw [e]
  exact fast_corr _ _ _

lemma grid_hold [NeZero r] (h a b : ℕ) :
    Holds (gridPair w r h a b) (readPair r h a b) := by
  have ho := corr_order (m:=3*r) (w:=w) h
  exact (((ho _ _).add (ho _ _)).sub ((ho _ _).add (ho _ _)) |>.add
    (((ho _ _).add (ho _ _)).sub ((ho _ _).add (ho _ _)))).add
    (((ho _ _).add (ho _ _)).sub ((ho _ _).add (ho _ _)))

theorem grid_mean [NeZero r] (a b : ℕ) (hv : (gridPair w r h a b).valid) :
    (𝔼 t, readPair r h a b t) = ((gridPair w r h a b).value:ℂ) :=
  (grid_hold h a b).mean hv

end
end Linnik2.Meranti

end

/- MesquiteCross -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
variable {D T : Type} [Add T] [Sub T]
variable {b₀ b₁ b₂ : D}
def dot2 (z w : ℂ) : ℝ := (z * conj w + w * conj z).re

lemma cross_re (z w : ℂ) : ((dot2 z w : ℝ) : ℂ) = z * conj w + w * conj z := by
  rw [dot2]
  have h : (z * conj w + w * conj z).im = 0 := by simp [Complex.mul_im]; ring
  exact Complex.ext (by simp) (by simp [h])

lemma phase_slot (x y z s t u : ℝ) :
    dot2 ((x:ℂ) + conj root * y + root * z) ((s:ℂ) + conj root * t + root * u) =
      slotPair (· * ·) x y z s t u := by
  apply Complex.ofReal_injective
  rw [cross_re]
  simp only [slotPair,map_add,map_mul,starRingEnd_self_apply,Complex.conj_ofReal,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul]
  have hs : root^2 + (conj root)^2 = -1 := by
    linear_combination (root + conj root - 1) * root_pair - 2 * root_unit
  linear_combination (x*t+x*u+y*s+z*s)*root_pair + (2*y*t+2*z*u)*root_unit + (y*u+z*t)*hs

end
end Linnik2.Meranti

end

/- MesquiteScaled -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
variable {D T : Type} [Add T] [Sub T]
variable {b₀ b₁ b₂ : D}
def ratePair (n Q : ℕ) [NeZero Q] (r a b : ℕ) :=
  slotPair (toll n)
    (letter n (3*Q) r a) (letter n (3*Q) (3*r) (Butternut.lift r a 1))
    (letter n (3*Q) (3*r) (Butternut.lift r a 2))
    (letter n (3*Q) r b) (letter n (3*Q) (3*r) (Butternut.lift r b 1))
    (letter n (3*Q) (3*r) (Butternut.lift r b 2))

omit [NeZero n] in
lemma scaled_pair (hr : r ∣ Q) (a b : ℕ) :
    scaled (finRotate n) (fun A => dot2 (band Q (flagged A) r a)
      (band Q (flagged A) r b)) = ratePair n Q r a b := by
  have he := Nat.mul_dvd_mul_left 3 hr
  have hq := hr.trans (right 3 Q)
  have ee (p q f g : Row n) (s : ℕ) := at_sym p q f g he s
  have ez (p q f g : Row n) (s : ℕ) := at_sym p q f g hq s
  simp only [scaled,probe0,probe1,probe2,probe3,soft2,soft3,flag_band hr,ez,ee,one_line,
    line_atom,line_wash,polar_zero]
  simp only [polar_one]
  simp only [polar_two]
  simp only [polar_three,phase_slot]
  unfold ratePair slotPair toll mainMix filterMix
  simp only [expect_add_distrib,expect_sub_distrib]
  ring

end
end Linnik2.Meranti

end

/- MesquiteTurn -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
variable {D T : Type} [Add T] [Sub T]
variable {b₀ b₁ b₂ : D}
omit [NeZero n] in
lemma tap_gen [NeZero r] (hr : r ∣ Q) (t : ZMod (3*r)) (a s : ℕ) :
    wave n (3*(a:ZMod (3*r))+(s:ZMod (3*r))*(r:ZMod (3*r))) t =
    duo n Q r ((a:ZMod r)*down (right 3 r) t).val ((s*(down (left 3 r) t).val) % 3) := by
  rw [←ZMod.natCast_zmod_val (down (right 3 r) t),←Nat.cast_mul a _,ZMod.val_natCast,down_num,
    down_num,Nat.mul_mod_mod,Nat.mul_mod_mod,duo_mod hr,←spell hr]
  ext i : 1
  rw [wave,char,letter,Butternut.lift,Butternut.reduce (Nat.mul_dvd_mul_left 3 hr),
    slotChar_std (Nat.mul_dvd_mul_left 3 hr),Arcade.spark,map_pow,map_ofNat]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val]
  congr 1
  ring

def gather (n r a b : ℕ) [NeZero r] (t : ZMod (3*r)) :=
  sumPair (fun i j => toll n (wave n (i:ℕ) t) (wave n (j:ℕ) t)) r a b

lemma gather_eq [NeZero r] (hc : (2:ZMod (3*r))^h = 1) (hd : h ∣ n)
    (a b : ℕ) (t : ZMod (3*r)) :
    readPair r h a b t = (normal h:ℂ)*Complex.ofReal (gather n r a b t) := by
  simp only [readPair,gather,sumPair,slotPair,exact_pair hc hd,Complex.ofReal_add,
    Complex.ofReal_sub,mul_sub,mul_add]
  rfl

end
end Linnik2.Meranti

end

/- MesquiteRotation -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
variable {D T : Type} [Add T] [Sub T]
variable {b₀ b₁ b₂ : D}
lemma slot_swap (g : D → D → ℝ) (x y z s t u : D) :
    slotPair g x z y s u t = slotPair g x y z s t u := by
  unfold slotPair
  ring

omit [NeZero n] in
theorem gathering [NeZero r] (hr : r ∣ Q) (t : ZMod (3*r)) (a b : ℕ) :
    gather n r a b t =
    if (down (left 3 r) t).val = 0 then 0 else
      ratePair n Q r ((a:ZMod r)*down (right 3 r) t).val ((b:ZMod r)*down (right 3 r) t).val := by
  have t0 (c : ℕ) := tap_gen (n:=n) hr t c 0
  have t1 (c : ℕ) := tap_gen (n:=n) hr t c 1
  have t2 (c : ℕ) := tap_gen (n:=n) hr t c 2
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_one,one_mul,Nat.cast_ofNat] at t0 t1 t2
  simp only [gather,sumPair,slotPair,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,t2,t1,t0,
    ratePair,spell hr]
  have hg := ZMod.val_lt (down (left 3 r) t)
  generalize (down (left 3 r) t).val = j at *
  interval_cases j
  · simp [duo_zero]
  · simp only [show 1 % 3 = 1 by rfl,show 2*1 % 3 = 2 by rfl,show 0 % 3 = 0 by rfl,duo_zero,
      ite_eq_right (by decide : ¬1=0)]
  · simp only [show 2 % 3 = 2 by rfl,show 2*2 % 3 = 1 by rfl,show 0 % 3 = 0 by rfl,duo_zero,
      ite_eq_right (by decide : ¬2=0)]
    ring

end
end Linnik2.Meranti

end

/- MesquiteCharged -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
variable {D T : Type} [Add T] [Sub T]
variable {b₀ b₁ b₂ : D}
open Briar (Point)
def fee (Q r a b : ℕ) [NeZero Q] [NeZero r] (A : Point n) : ℝ :=
  𝔼 u : ZMod r, dot2 (band Q (flagged A) r ((a:ZMod r)*u).val)
    (band Q (flagged A) r ((b:ZMod r)*u).val)

omit [NeZero n] in
lemma fee_mean [NeZero r] (hr : r ∣ Q) (hp : Nat.Coprime 3 r) (a b : ℕ) :
    (𝔼 t, gather n r a b t) = 2*scaled (finRotate n) (fee Q r a b)/3 := by
  unfold fee
  simp only [gathering hr,scale_avg,scaled_pair hr]
  rw [on_product (left 3 r) (right 3 r) hp
    (fun v u => if v.val=0 then 0 else
      ratePair n Q r ((a:ZMod r)*u).val ((b:ZMod r)*u).val)]
  rw [zavg (fun j => 𝔼 u : ZMod r, if j = 0 then 0 else
      ratePair n Q r ((a:ZMod r)*u).val ((b:ZMod r)*u).val)]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.succ_ne_zero,
    ↓reduceIte,expect_const univ_nonempty,Nat.cast_ofNat]
  rw [two_mul]

theorem fee_eq [NeZero r] (hr : r ∣ Q) (hp : Nat.Coprime 3 r)
    (hc : (2:ZMod (3*r))^h = 1) (hd : h ∣ n) (a b : ℕ)
    (hv : (gridPair w r h a b).valid) :
    scaled (finRotate n) (fee Q r a b) = 3*((gridPair w r h a b).value:ℝ)/(2*normal h) := by
  have e : (normal h:ℝ) * (𝔼 t, gather n r a b t) = ((gridPair w r h a b).value:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_intCast,←grid_mean a b hv]
    rw [show ((𝔼 t, gather n r a b t : ℝ):ℂ) =
      𝔼 t, (gather n r a b t:ℂ) from RCLike.ofReal_expect (K:=ℂ) _ _]
    rw [mul_expect]
    exact expect_congr rfl fun t _ => (gather_eq hc hd a b t).symm
  rw [fee_mean hr hp] at e
  have hh := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have hz : (normal h:ℝ) ≠ 0 := by unfold normal; positivity
  rw [←e]
  field_simp

end
end Linnik2.Meranti

end

/- MesquiteStamp -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
variable {D T : Type} [Add T] [Sub T]
variable {b₀ b₁ b₂ : D}
open Briar (Point)
open Caper (disp)
abbrev Note (n : ℕ) := Fin n × Fin n × Fin n × Fin n

def distance (q : ℕ) [NeZero q] (u : Note n) : ZMod q :=
  disp u.1 u.2.1 u.2.2.1 u.2.2.2

def stamp (A : Point n) (u : Note n) := flagged A u.1 u.2.1 u.2.2.1 u.2.2.2

omit [NeZero n] in
lemma down_dist [NeZero r] (hr : r ∣ Q) (u : Note n) :
    down hr (distance Q u) = distance r u := down_disp hr _ _ _ _

omit [NeZero n] in
lemma stamp_band [NeZero r] (hr : r ∣ Q) (A : Point n) (a : ℕ) (t : ZMod r) :
    band Q (flagged A) r ((a:ZMod r)*t).val =
      𝔼 i, (stamp A i:ℂ)*char ((a:ZMod r)*distance r i) t := by
  simp only [Note,←univ_product_univ,expect_product]
  simp only [Locust.band,stamp,distance,char,slotChar_std hr,ZMod.natCast_zmod_val,down_disp]
  simp only [mul_right_comm (a:ZMod r) t]

lemma trace_equal (x y : ZMod m) :
    (𝔼 t, char x t * conj (char y t)) = if x = y then 1 else 0 := by
  have hu (t : ZMod m) : char x t * conj (char y t) = char (x-y) t := by
    simp only [char,sub_eq_add_neg,add_mul,neg_mul,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
  have hm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp only [hu,expect_eq_sum_div_card,card_univ,ZMod.card,char_sum,sub_eq_zero]
  split <;> simp [hm]

end
end Linnik2.Meranti

end

/- MesquiteTransit -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
variable {D T : Type} [Add T] [Sub T]
variable {b₀ b₁ b₂ : D}
open Briar (Point)
open Caper (disp)
lemma both_dot (f : I → ℂ) (g : J → ℂ) :
    dot2 (𝔼 i, f i) (𝔼 j, g j) = 𝔼 i, 𝔼 j, dot2 (f i) (g j) := by
  apply Complex.ofReal_injective
  simp only [Arcade.real_mean,cross_re,Cairn.conj_avg,expect_add_distrib]
  congr 1
  · rw [expect_mul]
    simp only [mul_expect]
  · rw [mul_expect]
    simp only [expect_mul]

def mark (x y : ZMod m) : ℝ := if x = y then 1 else 0

lemma dot_mark (p q : ℝ) (x y : ZMod m) :
    (𝔼 t, dot2 ((p:ℂ)*char x t) ((q:ℂ)*char y t)) = 2*(p*q)*mark x y := by
  apply Complex.ofReal_injective
  have e (t : ZMod m) :
      ((p:ℂ)*char x t)*conj ((q:ℂ)*char y t) + ((q:ℂ)*char y t)*conj ((p:ℂ)*char x t) =
      ((p:ℂ)*q)*(char x t*conj (char y t)) + ((p:ℂ)*q)*(char y t*conj (char x t)) := by
    simp only [map_mul,Complex.conj_ofReal]
    ring
  simp only [Arcade.real_mean,cross_re,e,expect_add_distrib,←mul_expect,trace_equal]
  by_cases h : x = y
  · simp [h,mark,two_mul]
  · simp [h,Ne.symm h,mark]

omit [NeZero n] in
lemma fee_transit [NeZero r] (hr : r ∣ Q) (a b : ℕ) (A : Point n) :
    fee Q r a b A =
    2*(𝔼 i, 𝔼 j, stamp A i * stamp A j *
      mark ((a:ZMod r)*distance r i) ((b:ZMod r)*distance r j)) := by
  simp only [fee,stamp_band hr,both_dot]
  rw [expect_comm]
  simp only [mul_expect]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm]
  simp only [dot_mark,mul_assoc]

end
end Linnik2.Meranti

end

/- MesquiteSplice -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
variable {D T : Type} [Add T] [Sub T]
variable {b₀ b₁ b₂ : D}
open Briar (Point)
open Caper (disp)
def impulse (v x : ZMod m) := baseWeight m (x+v)-1

def sliced (A : Point n) (x : ZMod Q) (y : ZMod m) :=
  𝔼 i, stamp A i * baseWeight Q (x+distance Q i) * impulse (distance m i) y

omit [NeZero n] in
lemma stamp_read (A : Point n) (x : ZMod Q) :
    (read A).val Q x = 𝔼 i, stamp A i * baseWeight Q (x+distance Q i) := by
  rw [read_eq]
  simp only [Note,←univ_product_univ,expect_product,stamp,distance]

omit [NeZero n] in
lemma drop_slice (hc : Q.Coprime m) (A : Point n) (z : ZMod (Q*m)) :
    (read A).drop (left Q m) z = sliced A (down (left Q m) z) (down (right Q m) z) := by
  rw [Coherent.drop,stamp_read,stamp_read,←expect_sub_distrib,sliced]
  refine expect_congr rfl fun i _ => ?_
  have h := WheelCRT.baseWeight_mul hc (z+distance (Q*m) i)
  change baseWeight _ _ = baseWeight Q (down (left Q m) (z+distance _ i)) *
    baseWeight m (down (right Q m) (z+distance _ i)) at h
  rw [h,impulse,map_add,map_add,down_dist,down_dist]
  ring

omit [NeZero n] in
lemma removed_slice (hc : Q.Coprime m) (A : Point n) :
    (read A).removed Q m = 𝔼 x : ZMod Q, 𝔼 y : ZMod m, Locust.off x * sliced A x y ^ 2 := by
  simp only [Coherent.removed,drop_slice hc]
  exact on_product (left Q m) (right Q m) hc (fun x y => Locust.off x * sliced A x y ^ 2)

end
end Linnik2.Meranti

end

/- MesquiteConvert -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
variable {D T : Type} [Add T] [Sub T]
variable {b₀ b₁ b₂ : D}
open Briar (Point)
open Caper (disp)
def gapMass (x y : ZMod m) :=
  𝔼 z, Locust.off z * baseWeight m (z+x)*baseWeight m (z+y)

def primesMass (x y : ZMod m) :=
  𝔼 z, impulse x z * impulse y z

lemma commute4 (f : I → J → ZMod Q → ZMod m → ℝ) :
    (𝔼 x, 𝔼 y, 𝔼 i, 𝔼 j, f i j x y) = 𝔼 i, 𝔼 j, 𝔼 x, 𝔼 y, f i j x y := by
  have H : (𝔼 z : ZMod Q × ZMod m, 𝔼 v : I × J, f v.1 v.2 z.1 z.2) =
      𝔼 v : I × J, 𝔼 z : ZMod Q × ZMod m, f v.1 v.2 z.1 z.2 := by rw [expect_comm]
  simpa only [←univ_product_univ,expect_product] using H

omit [NeZero n] in
lemma removed_pair (hc : Q.Coprime m) (A : Point n) :
    (read A).removed Q m =
      𝔼 i, 𝔼 j, stamp A i * stamp A j * gapMass (distance Q i) (distance Q j) *
        primesMass (distance m i) (distance m j) := by
  rw [removed_slice hc]
  simp only [sliced,pow_two,expect_mul,mul_expect]
  rw [commute4]
  simp only [primesMass,gapMass,expect_mul,mul_expect]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun y _ => expect_congr rfl fun x _ => ?_
  ring

end
end Linnik2.Meranti

end
