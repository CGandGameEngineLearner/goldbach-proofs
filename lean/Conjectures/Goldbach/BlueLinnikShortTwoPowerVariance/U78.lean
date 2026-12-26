import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U77
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger078 for the common LinnikFiveUnconditional environment.

/- MesquiteImpulse -/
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
lemma mark_sum (x : ZMod m) : (𝔼 z, mark z x) = 1/(m:ℝ) := by
  simp [expect_eq_sum_div_card,mark,ZMod.card]

omit [NeZero m] in
lemma mark_mul (x y z : ZMod m) :
    mark z (-x) * mark z (-y) = mark x y * mark z (-x) := by
  by_cases h : z = -x
  · simp [h,mark]
  · simp [h,mark]

lemma impulse_eq (hp : m.Prime) (x z : ZMod m) :
    (m-1:ℝ)*impulse x z = 1-(m:ℝ)*mark z (-x) := by
  have hm : 1 < (m:ℝ) := by exact_mod_cast hp.one_lt
  rw [impulse,Redwood.local_weight hp,Juniper.simple,mark]
  simp only [eq_neg_iff_add_eq_zero]
  split
  · ring
  · field_simp
    ring

lemma prime_eq (hp : m.Prime) (x y : ZMod m) :
    primesMass x y = ((m:ℝ)*mark x y - 1)/(m-1:ℝ)^2 := by
  have hm : 1 < (m:ℝ) := by exact_mod_cast hp.one_lt
  have hn : (m:ℝ) ≠ 0 := by positivity
  have e (z : ZMod m) :
      (m-1:ℝ)^2*(impulse x z*impulse y z) =
      1-(m:ℝ)*mark z (-x)-(m:ℝ)*mark z (-y)+(m:ℝ)^2*mark x y*mark z (-x) := by
    rw [show (m-1:ℝ)^2*(impulse x z*impulse y z) =
      (m-1:ℝ)*impulse x z*((m-1:ℝ)*impulse y z) by ring,impulse_eq hp,impulse_eq hp,
      mul_assoc ((m:ℝ)^2),←mark_mul]
    ring
  apply (eq_div_iff (by positivity : (m-1:ℝ)^2 ≠ 0)).mpr
  rw [mul_comm,primesMass,mul_expect]
  simp only [e,expect_add_distrib,expect_sub_distrib,expect_const univ_nonempty,←mul_expect,
    mark_sum]
  field_simp
  ring

end
end Linnik2.Meranti

end

/- MesquiteWeights -/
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

instance (e : Label) : NeZero e.modn := ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos e.dvd (by decide))⟩

lemma checked_key_table (h : (List.range 35).all (fun x => (List.range 35).all (testKey x)) = true)
    (x y : ZMod 35) :
    (∑ j ∈ range 36, recipe x.val y.val j) = 70*(∑ z ∈ range 35, mask x.val y.val z) := by
  have eq (v : ℕ) (f : ℕ → ℤ) : (∑ i ∈ range v, f i) = ((List.range v).map f).sum := by
    induction v with
    | zero => simp
    | succ i ih => rw [sum_range_succ,ih,List.range_succ,List.map_append,List.sum_append]; simp
  rw [eq,eq]
  have hxy := List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_range.mpr (ZMod.val_lt x)))
    _ (List.mem_range.mpr (ZMod.val_lt y))
  exact of_decide_eq_true hxy

end
end Linnik2.Meranti

end

/- MesquiteParity -/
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
def fits (e : Label) (x y : ZMod 35) :=
  mark ((e.fst:ZMod e.modn)*down e.dvd x) ((e.snd:ZMod e.modn)*down e.dvd y)

lemma bit_match (e : Label) (x y : ZMod 35) : (bit e x.val y.val:ℝ) = fits e x y := by
  have h : (e.fst:ZMod e.modn)*down e.dvd x = (e.snd:ZMod e.modn)*down e.dvd y ↔
      e.fst*x.val % e.modn=e.snd*y.val % e.modn := by
    conv_lhs =>
      rw [←ZMod.natCast_zmod_val x,←ZMod.natCast_zmod_val y,map_natCast,map_natCast,
        ←Nat.cast_mul,←Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
    rfl
  simp only [bit,fits,mark,h]
  split <;> simp

lemma mask_value (x y z : ZMod 35) :
    Locust.off z * baseWeight 35 (z+x) * baseWeight 35 (z+y) =
      35^2/576*(mask x.val y.val z.val:ℝ) := by
  have hv (x : ZMod 35) : IsUnit (z+x) ↔ (z.val+x.val).Coprime 35 := by
    rw [←ZMod.isUnit_iff_coprime,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  have hz : IsUnit z ↔ z.val.Coprime 35 := by
    rw [←ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
  simp only [Locust.off,baseWeight,hv,hz,mask,show Nat.totient 35 = 24 by decide]
  split_ifs <;> norm_num <;> tauto

end
end Linnik2.Meranti

end

/- MesquiteTable -/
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

end
end Linnik2.Meranti

end

/- MesquiteGrant -/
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
def twin (e : Label) (x y : ZMod 35) :=
  (e.coeff:ℝ)*(fits e x y + fits e y x)

lemma grant (x y : ZMod 35) :
    1152*gapMass x y = ∑ j ∈ range 36, twin (key j) x y := by
  have h := congrArg (fun u : ℤ => (u:ℝ)) (checked_key_table hand x y)
  simp only [recipe,Int.cast_sum,Int.cast_mul,Int.cast_add,Int.cast_ofNat,bit_match] at h
  simp only [gapMass,mask_value,←mul_expect,twin]
  rw [zavg (fun j => (mask x.val y.val j:ℝ)),h]
  push_cast
  ring

end
end Linnik2.Meranti

end

/- MesquiteCombine -/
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
def multij (r a b : ℕ) [NeZero r] (i j : Note n) :=
  mark ((a:ZMod r)*distance r i) ((b:ZMod r)*distance r j)

omit [NeZero n] in
lemma linked (hc : Q.Coprime m) (a b : ℕ) (i j : Note n) :
    multij (Q*m) (a*m+Q) (b*m+Q) i j =
      multij Q a b i j * mark (distance m i) (distance m j) := by
  have hm := (ZMod.isUnit_iff_coprime m Q).mpr hc.symm
  have hq := (ZMod.isUnit_iff_coprime Q m).mpr hc
  have hi (a : ℕ) (i : Note n) :
      ZMod.chineseRemainder hc (((a*m+Q:ℕ):ZMod (Q*m))*distance (Q*m) i) =
      ((m:ZMod Q)*((a:ZMod Q)*distance Q i),(Q:ZMod m)*distance m i) := by
    rw [splitting _ hc,map_mul,map_mul,down_dist,down_dist,map_natCast,map_natCast]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add,add_zero]
    rw [mul_comm (a:ZMod Q),mul_assoc]
  have e := (ZMod.chineseRemainder hc).injective.eq_iff
    (a:=((a*m+Q:ℕ):ZMod (Q*m))*distance (Q*m) i)
    (b:=((b*m+Q:ℕ):ZMod (Q*m))*distance (Q*m) j)
  rw [hi,hi,Prod.mk.injEq,hm.mul_right_inj,hq.mul_right_inj] at e
  simp only [multij,mark,←e]
  split_ifs <;> norm_num <;> tauto

omit [NeZero n] in
lemma basic_link (e : Label) (i j : Note n) :
    fits e (distance 35 i) (distance 35 j) = multij e.modn e.fst e.snd i j := by
  rw [fits,down_dist,down_dist,multij]

end
end Linnik2.Meranti

end

/- MesquiteFares -/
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
def mix2 (r a b : ℕ) [NeZero r] (i j : Note n) :=
  multij r a b i j + multij r a b j i

omit [NeZero n] in
lemma fee_mix [NeZero r] (hr : r ∣ Q) (a b : ℕ) (A : Point n) :
    fee Q r a b A = 𝔼 i, 𝔼 j, stamp A i * stamp A j * mix2 r a b i j := by
  rw [fee_transit hr,two_mul]
  simp only [mix2,mul_add,expect_add_distrib]
  congr 1
  rw [expect_comm]
  exact expect_congr rfl fun i _ => expect_congr rfl fun j _ => by
    rw [mul_comm (stamp A j)]
    rfl

omit [NeZero n] in
lemma fused (hc : Nat.Coprime 35 m) (e : Label) (i j : Note n) :
    twin e (distance 35 i) (distance 35 j)*((m:ℝ)*mark (distance m i) (distance m j)-1) =
      (e.coeff:ℝ)*((m:ℝ)*mix2 (e.modn*m) (e.fst*m+e.modn) (e.snd*m+e.modn) i j -
        mix2 e.modn e.fst e.snd i j) := by
  have hh := Nat.Coprime.of_dvd_left e.dvd hc
  have hv : mark (distance m j) (distance m i) = mark (distance m i) (distance m j) := by
    simp only [mark,eq_comm]
  rw [twin,basic_link,basic_link,mix2,mix2,linked hh,linked hh,hv]
  ring

end
end Linnik2.Meranti

end

/- MesquiteCoin -/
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
def coin (Q m : ℕ) [NeZero Q] [NeZero m] (e : Label) (A : Point n) : ℝ :=
  (e.coeff:ℝ)*((m:ℝ)*fee Q (e.modn*m) (e.fst*m+e.modn) (e.snd*m+e.modn) A -
    fee Q e.modn e.fst e.snd A)

omit [NeZero n] in
lemma coin_eq (hc : Nat.Coprime 35 m) (hq : 35*m ∣ Q) (e : Label) (A : Point n) :
    coin Q m e A = 𝔼 i, 𝔼 j, stamp A i*stamp A j*
      (twin e (distance 35 i) (distance 35 j)*((m:ℝ)*mark (distance m i) (distance m j)-1)) := by
  have hd := Nat.dvd_trans (Nat.mul_dvd_mul e.dvd (dvd_refl m)) hq
  have he := (left e.modn m).trans hd
  rw [coin,fee_mix hd,fee_mix he]
  simp only [mul_expect,←expect_sub_distrib,fused hc]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  ring

omit [NeZero n] in
theorem removed_total (hp : m.Prime) (hc : Nat.Coprime 35 m) (hq : 35*m ∣ Q) (A : Point n) :
    (1152*(m-1:ℝ)^2)*(read A).removed 35 m =
      ∑ j ∈ range 36, coin Q m (key j) A := by
  have hm : 1 < (m:ℝ) := by exact_mod_cast hp.one_lt
  simp only [removed_pair hc,coin_eq hc hq,←expect_sum_comm,mul_expect]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  rw [prime_eq hp,←mul_sum,←sum_mul,←grant]
  field_simp

end
end Linnik2.Meranti

end

/- MesquiteAlign -/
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
open Butternut.Myrtle (stride legit ord_group)

omit [NeZero m] in
lemma Aligned.cleared (ha : Aligned m h) (hw : Wide (3*Q) n)
    (hq : 35*m ∣ Q) [NeZero r] (hr : r ∣ 35*m)
    (a b : ℕ) (hv : (gridPair (bits h) r h a b).valid) :
    2*(normal h:ℝ)*scaled (finRotate n) (fee Q r a b) =
      3*((gridPair (bits h) r h a b).value:ℝ) := by
  let : NeZero (bits h) := ⟨by unfold bits; omega⟩
  have e := (ord_group ha.good ha.third).trans ha.period
  have hh : h ∣ n := by
    rw [←e]
    apply orderOf_dvd_of_pow_eq_one
    have h₁ := hw.cycle.of_dvd (Nat.mul_dvd_mul_left 3 hq)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h₁
  have ht : (2:ZMod (3*r))^h = 1 := by
    have hf : (2:ZMod (3*(35*m)))^h = 1 := by rw [←e,pow_orderOf_eq_one]
    simpa only [map_pow,map_ofNat,map_one] using
      congrArg (down (Nat.mul_dvd_mul_left 3 hr)) hf
  have hp := Nat.pos_of_dvd_of_pos hh (NeZero.pos n)
  rw [fee_eq (hr.trans hq) (ha.third.of_dvd_right hr) ht hh a b hv,mul_div_cancel₀ _ (by
    unfold normal; positivity)]

end
end Linnik2.Meranti

end

/- MesquiteRedeem -/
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

lemma Aligned.redeem (ha : Aligned m h) (hw : Wide (3*Q) n) (hq : 35*m ∣ Q)
    (e : Label) (hs : sound m h e) :
    2*(normal h:ℝ)*scaled (finRotate n) (coin Q m e) = 3*(units m h e:ℝ) := by
  have he := Bool.and_eq_true _ _ |>.mp hs
  have hd := Nat.mul_dvd_mul e.dvd (dvd_refl m)
  have h₁ := ha.cleared hw hq hd (e.fst*m+e.modn) (e.snd*m+e.modn) he.1
  have h₂ := ha.cleared hw hq ((left e.modn m).trans hd) e.fst e.snd he.2
  unfold coin
  simp only [scale_mul,scale_sub,units,joinedRate,margin,Int.cast_mul,Int.cast_sub,
    Int.cast_natCast]
  linear_combination ((e.coeff:ℝ)*m)*h₁ - (e.coeff:ℝ)*h₂

end
end Linnik2.Meranti

end

/- MesquiteSpan -/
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

omit [NeZero m] in
lemma stackTickets {i j k : ℕ} {a b : ℤ}
    (ha : Interval m h i j a) (hb : Interval m h (i+j) k b) :
    Interval m h i (j+k) (a+b) := by
  intro F hf
  rw [sum_range_add,ha F hf]
  simp only [←Nat.add_assoc i j,hb F hf,Int.cast_add,mul_add]

lemma Aligned.close {v : ℤ} (ha : Aligned m h) (hv : Interval m h 0 36 v)
    (hw : Wide (3*Q) n) (hq : 35*m ∣ Q) :
    scaled (finRotate n) (fun A => (read A).removed 35 m) =
      3*(v:ℝ)/(2304*(normal h:ℝ)*(m-1:ℝ)^2) := by
  have e := hv (fun e => 2*(normal h:ℝ)*scaled (finRotate n) (coin Q m e))
    (ha.redeem hw hq)
  have hh' := Butternut.Myrtle.stride_pos ha.good
  rw [ha.period] at hh'
  have hm : 1 < (m:ℝ) := by exact_mod_cast ha.prime.one_lt
  have hn : 0 < (normal h:ℝ) := by unfold normal; positivity
  have hi := congrArg (scaled (finRotate n)) (funext (removed_total ha.prime ha.away hq (n:=n)))
  simp only [scale_mul,scale_sum] at hi
  simp only [zero_add,←mul_sum,←hi] at e
  apply (eq_div_iff (by positivity)).mpr
  rw [←e]
  ring

end
end Linnik2.Meranti

end

/- MesquiteRun11 -/
section
namespace Linnik2.Meranti
noncomputable section
theorem amount11 : Interval 11 60 0 36 493958924545655101709352960000000 :=
  (stackTickets (stackTickets (stackTickets (stackTickets (stackTickets row11_0 row11_1) (stackTickets row11_2 row11_3)) (stackTickets (stackTickets row11_4 row11_5) (stackTickets row11_6 (stackTickets row11_7 row11_8)))) (stackTickets (stackTickets (stackTickets row11_9 row11_10) (stackTickets row11_11 row11_12)) (stackTickets (stackTickets row11_13 row11_14) (stackTickets row11_15 (stackTickets row11_16 row11_17))))) (stackTickets (stackTickets (stackTickets (stackTickets row11_18 row11_19) (stackTickets row11_20 row11_21)) (stackTickets (stackTickets row11_22 row11_23) (stackTickets row11_24 (stackTickets row11_25 row11_26)))) (stackTickets (stackTickets (stackTickets row11_27 row11_28) (stackTickets row11_29 row11_30)) (stackTickets (stackTickets row11_31 row11_32) (stackTickets row11_33 (stackTickets row11_34 row11_35))))))

end
end Linnik2.Meranti

end

/- MesquiteRun13 -/
section
namespace Linnik2.Meranti
noncomputable section
theorem amount13 : Interval 13 12 0 36 1805421999166368104683929600 :=
  (stackTickets (stackTickets (stackTickets (stackTickets (stackTickets row13_0 row13_1) (stackTickets row13_2 row13_3)) (stackTickets (stackTickets row13_4 row13_5) (stackTickets row13_6 (stackTickets row13_7 row13_8)))) (stackTickets (stackTickets (stackTickets row13_9 row13_10) (stackTickets row13_11 row13_12)) (stackTickets (stackTickets row13_13 row13_14) (stackTickets row13_15 (stackTickets row13_16 row13_17))))) (stackTickets (stackTickets (stackTickets (stackTickets row13_18 row13_19) (stackTickets row13_20 row13_21)) (stackTickets (stackTickets row13_22 row13_23) (stackTickets row13_24 (stackTickets row13_25 row13_26)))) (stackTickets (stackTickets (stackTickets row13_27 row13_28) (stackTickets row13_29 row13_30)) (stackTickets (stackTickets row13_31 row13_32) (stackTickets row13_33 (stackTickets row13_34 row13_35))))))

end
end Linnik2.Meranti

end

/- MesquiteRun17 -/
section
namespace Linnik2.Meranti
noncomputable section
theorem amount17 : Interval 17 24 0 36 1176746267717815414689261158400 :=
  (stackTickets (stackTickets (stackTickets (stackTickets (stackTickets row17_0 row17_1) (stackTickets row17_2 row17_3)) (stackTickets (stackTickets row17_4 row17_5) (stackTickets row17_6 (stackTickets row17_7 row17_8)))) (stackTickets (stackTickets (stackTickets row17_9 row17_10) (stackTickets row17_11 row17_12)) (stackTickets (stackTickets row17_13 row17_14) (stackTickets row17_15 (stackTickets row17_16 row17_17))))) (stackTickets (stackTickets (stackTickets (stackTickets row17_18 row17_19) (stackTickets row17_20 row17_21)) (stackTickets (stackTickets row17_22 row17_23) (stackTickets row17_24 (stackTickets row17_25 row17_26)))) (stackTickets (stackTickets (stackTickets row17_27 row17_28) (stackTickets row17_29 row17_30)) (stackTickets (stackTickets row17_31 row17_32) (stackTickets row17_33 (stackTickets row17_34 row17_35))))))

end
end Linnik2.Meranti

end

/- MesquiteRun19 -/
section
namespace Linnik2.Meranti
noncomputable section
theorem amount19 : Interval 19 36 0 36 7115398684174574831599091712000 :=
  (stackTickets (stackTickets (stackTickets (stackTickets (stackTickets row19_0 row19_1) (stackTickets row19_2 row19_3)) (stackTickets (stackTickets row19_4 row19_5) (stackTickets row19_6 (stackTickets row19_7 row19_8)))) (stackTickets (stackTickets (stackTickets row19_9 row19_10) (stackTickets row19_11 row19_12)) (stackTickets (stackTickets row19_13 row19_14) (stackTickets row19_15 (stackTickets row19_16 row19_17))))) (stackTickets (stackTickets (stackTickets (stackTickets row19_18 row19_19) (stackTickets row19_20 row19_21)) (stackTickets (stackTickets row19_22 row19_23) (stackTickets row19_24 (stackTickets row19_25 row19_26)))) (stackTickets (stackTickets (stackTickets row19_27 row19_28) (stackTickets row19_29 row19_30)) (stackTickets (stackTickets row19_31 row19_32) (stackTickets row19_33 (stackTickets row19_34 row19_35))))))

end
end Linnik2.Meranti

end

/- MesquiteRun31 -/
section
namespace Linnik2.Meranti
noncomputable section
theorem amount31 : Interval 31 60 0 36 2723664121682231372691013632000000 :=
  (stackTickets (stackTickets (stackTickets (stackTickets (stackTickets row31_0 row31_1) (stackTickets row31_2 row31_3)) (stackTickets (stackTickets row31_4 row31_5) (stackTickets row31_6 (stackTickets row31_7 row31_8)))) (stackTickets (stackTickets (stackTickets row31_9 row31_10) (stackTickets row31_11 row31_12)) (stackTickets (stackTickets row31_13 row31_14) (stackTickets row31_15 (stackTickets row31_16 row31_17))))) (stackTickets (stackTickets (stackTickets (stackTickets row31_18 row31_19) (stackTickets row31_20 row31_21)) (stackTickets (stackTickets row31_22 row31_23) (stackTickets row31_24 (stackTickets row31_25 row31_26)))) (stackTickets (stackTickets (stackTickets row31_27 row31_28) (stackTickets row31_29 row31_30)) (stackTickets (stackTickets row31_31 row31_32) (stackTickets row31_33 (stackTickets row31_34 row31_35))))))

end
end Linnik2.Meranti

end

/- MesquiteRun43 -/
section
namespace Linnik2.Meranti
noncomputable section
theorem amount43 : Interval 43 84 0 36 54528878508271677776827662100070400 :=
  (stackTickets (stackTickets (stackTickets (stackTickets (stackTickets row43_0 row43_1) (stackTickets row43_2 row43_3)) (stackTickets (stackTickets row43_4 row43_5) (stackTickets row43_6 (stackTickets row43_7 row43_8)))) (stackTickets (stackTickets (stackTickets row43_9 row43_10) (stackTickets row43_11 row43_12)) (stackTickets (stackTickets row43_13 row43_14) (stackTickets row43_15 (stackTickets row43_16 row43_17))))) (stackTickets (stackTickets (stackTickets (stackTickets row43_18 row43_19) (stackTickets row43_20 row43_21)) (stackTickets (stackTickets row43_22 row43_23) (stackTickets row43_24 (stackTickets row43_25 row43_26)))) (stackTickets (stackTickets (stackTickets row43_27 row43_28) (stackTickets row43_29 row43_30)) (stackTickets (stackTickets row43_31 row43_32) (stackTickets row43_33 (stackTickets row43_34 row43_35))))))

end
end Linnik2.Meranti

end

/- MesquiteRun73 -/
section
namespace Linnik2.Meranti
noncomputable section
theorem amount73 : Interval 73 36 0 36 45438726982931503183771258060800 :=
  (stackTickets (stackTickets (stackTickets (stackTickets (stackTickets row73_0 row73_1) (stackTickets row73_2 row73_3)) (stackTickets (stackTickets row73_4 row73_5) (stackTickets row73_6 (stackTickets row73_7 row73_8)))) (stackTickets (stackTickets (stackTickets row73_9 row73_10) (stackTickets row73_11 row73_12)) (stackTickets (stackTickets row73_13 row73_14) (stackTickets row73_15 (stackTickets row73_16 row73_17))))) (stackTickets (stackTickets (stackTickets (stackTickets row73_18 row73_19) (stackTickets row73_20 row73_21)) (stackTickets (stackTickets row73_22 row73_23) (stackTickets row73_24 (stackTickets row73_25 row73_26)))) (stackTickets (stackTickets (stackTickets row73_27 row73_28) (stackTickets row73_29 row73_30)) (stackTickets (stackTickets row73_31 row73_32) (stackTickets row73_33 (stackTickets row73_34 row73_35))))))

end
end Linnik2.Meranti

end

/- MesquiteRun127 -/
section
namespace Linnik2.Meranti
noncomputable section
theorem amount127 : Interval 127 84 0 36 139122982809192816310005361174118400 :=
  (stackTickets (stackTickets (stackTickets (stackTickets (stackTickets row127_0 row127_1) (stackTickets row127_2 row127_3)) (stackTickets (stackTickets row127_4 row127_5) (stackTickets row127_6 (stackTickets row127_7 row127_8)))) (stackTickets (stackTickets (stackTickets row127_9 row127_10) (stackTickets row127_11 row127_12)) (stackTickets (stackTickets row127_13 row127_14) (stackTickets row127_15 (stackTickets row127_16 row127_17))))) (stackTickets (stackTickets (stackTickets (stackTickets row127_18 row127_19) (stackTickets row127_20 row127_21)) (stackTickets (stackTickets row127_22 row127_23) (stackTickets row127_24 (stackTickets row127_25 row127_26)))) (stackTickets (stackTickets (stackTickets row127_27 row127_28) (stackTickets row127_29 row127_30)) (stackTickets (stackTickets row127_31 row127_32) (stackTickets row127_33 (stackTickets row127_34 row127_35))))))

end
end Linnik2.Meranti

end

/- MesquiteCore -/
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
open Redwood (core core_full core_std core_set)
open Butternut (under equal_set any_phi)
def places : Fin 8 → ℕ := ![11,13,17,19,31,43,73,127]
instance (j : Fin 8) : NeZero (places j) := by
  have e : ∀ i, places i ≠ 0 := by decide +kernel
  exact ⟨e j⟩

lemma prime_list : 35 ∣ core ∧ ∀ i, 35*places i ∣ core := by
  rw [Redwood.core,equal_set]
  decide +kernel

lemma away_list : ∀ i, Nat.Coprime 35 (places i) := by decide +kernel
lemma disjoint_list : Pairwise fun i j => (places i).Coprime (places j) := by
  have h : ∀ i j, i ≠ j → (places i).Coprime (places j) := by decide +kernel
  exact fun i j => h i j

lemma scale_floor : 2.92740 ≤ Kiln.cost core := by
  have hn := Nat.pos_of_ne_zero core_std.1.ne_zero
  have he : (∏ p ∈ under, p) = core := by rw [←equal_set]; rfl
  have ha := any_phi hn (core_set.trans equal_set) he
  rw [Kiln.cost]
  apply (le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hn : (0:ℝ) < core.totient)).mpr
  have hi : 292740 * core.totient ≤ core * 100000 := by
    rw [ha,←he]
    decide +kernel
  have hh : 292740 * (core.totient:ℝ) ≤ (core:ℝ) * 100000 := by exact_mod_cast hi
  linarith

end
end Linnik2.Meranti

end

/- MesquiteBenefit -/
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
open Redwood (core core_full core_std core_set)
open Butternut (under equal_set any_phi)
def correction (Q n : ℕ) [NeZero Q] :=
  Caper.gain^2/512 * ∑ i : Fin 8, scaled (finRotate n)
    (fun A => (read A).removed 35 (places i))

def expense (Q n : ℕ) [NeZero Q] :=
  Caper.gain^2/512 * 𝔼 a, 𝔼 t, scaled (finRotate n)
    (fun A => Locust.bill (Redwood.extras Q core) prime_list.1 A a t^2)

omit [NeZero n] in
theorem benefit (hw : Wide (3*Q) n) (hd : core ∣ Q)
    (ht : Kiln.cost core * Caper.gain^2/512 *
      (∑ r ∈ Q.divisors \ Nat.divisors 35, piece (finRotate n) Q r) ≤ 0.06457036)
    (hr : 0.004521016 ≤ correction Q n) : expense Q n ≤ 0.05133554 := by
  have e := smooth_bound (finRotate n) hw hd prime_list.1 places prime_list.2 away_list disjoint_list
  have ha := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ Caper.gain^2/512)
  have h := mul_le_mul scale_floor hr (by norm_num) (by unfold Kiln.cost; positivity)
  unfold correction at h
  unfold expense
  exact ha.trans (by linarith only [ht,h])

end
end Linnik2.Meranti

end

/- MesquiteSaving -/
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
open Redwood (core core_full core_std core_set)
open Butternut (under equal_set any_phi)
theorem saving (hw : Wide (3*Q) n) (hd : core ∣ Q) :
    0.004521016 ≤ correction Q n := by
  have h11 := period11.close amount11 hw (show 35*11 ∣ Q from (prime_list.2 0).trans hd)
  have h13 := period13.close amount13 hw (show 35*13 ∣ Q from (prime_list.2 1).trans hd)
  have h17 := period17.close amount17 hw (show 35*17 ∣ Q from (prime_list.2 2).trans hd)
  have h19 := period19.close amount19 hw (show 35*19 ∣ Q from (prime_list.2 3).trans hd)
  have h31 := period31.close amount31 hw (show 35*31 ∣ Q from (prime_list.2 4).trans hd)
  have h43 := period43.close amount43 hw (show 35*43 ∣ Q from (prime_list.2 5).trans hd)
  have h73 := period73.close amount73 hw (show 35*73 ∣ Q from (prime_list.2 6).trans hd)
  have h127 := period127.close amount127 hw (show 35*127 ∣ Q from (prime_list.2 7).trans hd)
  unfold correction
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change 0.004521016 ≤ Caper.gain^2/512 * ((scaled (finRotate n) (fun A => (read A).removed 35 11)) +
      ((scaled (finRotate n) (fun A => (read A).removed 35 13)) +
      ((scaled (finRotate n) (fun A => (read A).removed 35 17)) +
      ((scaled (finRotate n) (fun A => (read A).removed 35 19)) +
      ((scaled (finRotate n) (fun A => (read A).removed 35 31)) +
      ((scaled (finRotate n) (fun A => (read A).removed 35 43)) +
      ((scaled (finRotate n) (fun A => (read A).removed 35 73)) +
      (scaled (finRotate n) (fun A => (read A).removed 35 127)))))))))
  rw [h11,h13,h17,h19,h31,h43,h73,h127]
  norm_num [Caper.gain,normal]

end
end Linnik2.Meranti

end

/- MesquiteBound -/
section
namespace Linnik2.Meranti

open Arcade Redwood
theorem expense_le {n Q : ℕ} [NeZero n] [NeZero Q] (hw : Wide (3*Q) n)
    (hd : core ∣ Q) : expense Q n ≤ 0.05133554 :=
  benefit hw hd (Butternut.Myrtle.upper hw) (saving hw hd)

end Linnik2.Meranti

end

/- SequoiaAxis -/
section
namespace Linnik2.Sequoia
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)

def From (h : d ∣ Q) (F : ZMod Q → ℝ) := ∃ f, F = lift h f

omit [NeZero d] [NeZero c] in
lemma From.base (h : c ∣ Q) (hc : c ∣ d) (f : ZMod c → ℝ) :
    From hd (lift h f) := by
  exact ⟨lift hc f, funext fun x => by simp only [lift,chain]⟩

omit [NeZero Q] [NeZero d] in
lemma From.mul (h : From hd F) (k : From hd G) : From hd (fun x => F x * G x) := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨g,rfl⟩ := k
  exact ⟨fun x => f x*g x,rfl⟩

omit [NeZero Q] [NeZero d] in
lemma From.add (h : From hd F) (k : From hd G) : From hd (fun x => F x + G x) := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨g,rfl⟩ := k
  exact ⟨fun x => f x+g x,rfl⟩

omit [NeZero Q] [NeZero d] in
lemma From.sub (h : From hd F) (k : From hd G) : From hd (fun x => F x - G x) := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨g,rfl⟩ := k
  exact ⟨fun x => f x-g x,rfl⟩

omit [NeZero Q] [NeZero d] in
lemma From.const (hd : d ∣ Q) (a : ℝ) : From hd (fun _ => a) := ⟨fun _ => a,rfl⟩

omit [NeZero Q] [NeZero d] in
lemma From.sum {ι : Type} (s : Finset ι) (T : ι → ZMod Q → ℝ)
    (h : ∀ i ∈ s, From hd (T i)) :
    From hd (fun x => ∑ i ∈ s, T i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using From.const hd 0
  | @insert a s ha ih =>
      simp only [sum_insert ha]
      exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

lemma From.integrate (h : From hd F) (hc : p ∣ Q) (hpd : p.Coprime d) (g : ZMod p → ℝ) :
    (𝔼 x, g (down hc x)*F x) = (𝔼 y, g y)*(𝔼 x, F x) := by
  obtain ⟨f,rfl⟩ := h
  simp only [lift]
  rw [on_product hc hd hpd (fun x y => g x*f y),lower hd f]
  simp only [←mul_expect,←expect_mul]

end
end Linnik2.Sequoia

end

/- SequoiaPin -/
section
namespace Linnik2.Sequoia
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)

def spike (x : ZMod p) : ℝ := if x = 0 then 1 else 0

def pin (c : ℕ) (x : ZMod Q) : ℝ := if c ∣ x.val then 1 else 0

omit [NeZero c] in
lemma pin_eq (h : c ∣ Q) (x : ZMod Q) :
    pin c x = spike (down h x) := by
  have hx : down h x = (x.val : ZMod c) := by
    rw [←map_natCast (down h),ZMod.natCast_zmod_val]
  simp only [pin,spike,hx,ZMod.natCast_eq_zero_iff]

omit [NeZero c] in
lemma pin_lift (h : c ∣ Q) : pin c = lift h spike := funext (pin_eq h)

omit [NeZero Q] in
lemma pin_sq (c : ℕ) (x : ZMod Q) : pin c x ^ 2 = pin c x := by
  unfold pin
  split <;> simp

lemma spike_avg (p : ℕ) [NeZero p] : (𝔼 y : ZMod p, spike y) = 1/(p:ℝ) := by
  simp [spike,expect_eq_sum_div_card,ZMod.card]

lemma pin_avg (h : c ∣ Q) :
    (𝔼 x : ZMod Q, pin c x) = 1/(c:ℝ) := by
  simp only [pin_eq h,lower h spike,spike_avg]

omit [NeZero c] in
lemma pin_unit (h : c ∣ Q) (hc : 1 < c) (x : ZMod Q) (hu : IsUnit x) : pin c x = 0 := by
  have : Nontrivial (ZMod c) := ZMod.nontrivial_iff.mpr (by omega)
  rw [pin_eq h,spike,ite_eq_right (IsUnit.ne_zero (hu.map (down h)))]

lemma pin_pair (h : c ∣ Q) (k : l ∣ Q) (hp : c.Coprime l) :
    (𝔼 x : ZMod Q, pin c x * pin l x) = (1/(c:ℝ))*(1/l) := by
  simp only [pin_eq h,pin_eq k]
  rw [on_product h k hp (fun u v => spike u*spike v)]
  simp only [←mul_expect,←expect_mul,spike_avg]

end
end Linnik2.Sequoia

end

/- SequoiaCenter -/
section
namespace Linnik2.Sequoia
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)

def center (p : ℕ) [NeZero p] : ZMod p → ℝ := A.drop (one_dvd p)
def cap (p : ℕ) [NeZero p] := A.residual (one_dvd p)
def ray (hp : p ∣ Q) := lift hp (center A p)
def ridge (hb : b ∣ Q) (hp : b*p ∣ Q) (x : ZMod Q) : ℝ :=
  Locust.off (down hb x) * lift hp (A.drop (left b p)) x

lemma center_eq (p : ℕ) [NeZero p] (x : ZMod p) :
    center A p x = A.val p x - A.val 1 0 := by
  simp only [center,Coherent.drop,Subsingleton.elim (down (one_dvd p) x) 0]

lemma center_mean (p : ℕ) [NeZero p] : (𝔼 x, center A p x) = 0 := by
  have h := A.zero (one_dvd p) 1
  simpa only [center,Pi.one_apply,Pi.zero_apply,one_mul,expect_const univ_nonempty] using h

lemma center_prod (h : From hd F) (hp : p ∣ Q) (hpd : p.Coprime d) :
    (𝔼 x, ray A hp x*F x) = 0 := by
  rw [show (𝔼 x, ray A hp x * F x) = _ from h.integrate hp hpd (center A p),
    center_mean,zero_mul]

lemma square_prod (h : From hd F) (hp : p ∣ Q) (hpd : p.Coprime d) :
    (𝔼 x, (ray A hp x)^2 * F x) = cap A p*(𝔼 x, F x) :=
  h.integrate hp hpd (fun x => (center A p x)^2)

lemma ray_sq (hp : p ∣ Q) : (𝔼 x, (ray A hp x)^2) = cap A p :=
  lower hp (fun x => (center A p x)^2)

lemma ray_mean (hp : p ∣ Q) : (𝔼 x, ray A hp x) = 0 :=
  (lower hp (center A p)).trans (center_mean A p)

omit [NeZero d] in
lemma chain_ray (h : d ∣ Q) (k : p ∣ d) (x : ZMod Q) :
    ray A k (down h x) = ray A (k.trans h) x := by
  simp only [ray,lift,chain]

lemma ray_center (hp : p ∣ Q) :
    (𝔼 x, ray A hp x * center A Q x) = cap A p := by
  have he := (A.map hp) (center A p)
  change (𝔼 x, ray A hp x*A.val Q x) = _ at he
  simp only [center_eq,mul_sub,expect_sub_distrib,←expect_mul,ray_mean,zero_mul,sub_zero,he]
  change _ = 𝔼 x, center A p x ^ 2
  have h := center_mean A p
  simp only [center_eq,expect_sub_distrib,expect_const univ_nonempty] at h
  simp only [center_eq,sq,sub_mul,mul_sub,expect_sub_distrib,←expect_mul,←mul_expect,expect_const univ_nonempty]
  rw [sub_eq_zero.mp h]
  ring

end
end Linnik2.Sequoia

end

/- SequoiaSlice -/
section
namespace Linnik2.Sequoia
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)

lemma ray_add (hp : p ∣ Q) (x : ZMod Q) :
    center A Q x = A.drop hp x + ray A hp x := by
  simp only [ray,lift,center_eq,Coherent.drop]
  ring

lemma cap_diff (hp : p ∣ Q) : A.residual hp = cap A Q - cap A p := by
  have hs (x : ZMod Q) : A.drop hp x ^ 2 =
      (center A Q x)^2 + (ray A hp x)^2 - 2*(ray A hp x * center A Q x) := by
    rw [ray_add A hp x]
    ring
  change (𝔼 x, A.drop hp x ^ 2) = _
  simp only [hs,expect_sub_distrib,expect_add_distrib,←mul_expect,ray_center,ray_sq]
  change cap A Q + _ - _ = _
  ring

lemma ray_prod (hp : p ∣ Q) (hc : c ∣ Q) (hpc : p.Coprime c) :
    (𝔼 x, ray A hp x * ray A hc x) = 0 :=
  center_prod A (hd:=hc) ⟨center A c,rfl⟩ hp hpc

def both (p c : ℕ) [NeZero p] [NeZero c] (x : ZMod (p*c)) :=
  center A (p*c) x - ray A (left p c) x - ray A (right p c) x

lemma both_avg (h : p.Coprime c) :
    (𝔼 x, both A p c x ^ 2) = cap A (p*c) - cap A p - cap A c := by
  let a := left p c
  let b := right p c
  have e (x : ZMod (p*c)) : both A p c x ^ 2 =
      center A (p*c) x ^ 2 + ray A a x ^ 2 + ray A b x ^ 2 +
      2*(ray A a x*ray A b x) - 2*(ray A a x*center A (p*c) x)
      - 2*(ray A b x*center A (p*c) x) := by unfold both;ring
  simp only [e,expect_add_distrib,expect_sub_distrib,←mul_expect,ray_prod A a b h,
    ray_center,ray_sq]
  change cap A (p*c) + _ + _ + _ - _ - _ = _
  ring

lemma both_zero (h : p.Coprime c) :
    (𝔼 x, ray A (left p c) x * both A p c x) = 0 := by
  simp only [both,mul_sub,expect_sub_distrib,ray_prod A _ _ h,ray_center,←pow_two,ray_sq]
  ring

end
end Linnik2.Sequoia

end

/- SequoiaTrial -/
section
namespace Linnik2.Sequoia
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)

lemma young {u : ℝ} (hu : 0 < u) (x y z m : ℝ) (hm : m^2=m) :
    (2-u)*(x^2*m) - (z-x-y)^2/u + 2*(x*(m*y)) ≤ 2*(x*m*z) := by
  rw [sub_add_eq_add_sub,sub_le_iff_le_add',←sub_le_iff_le_add,le_div_iff₀ hu]
  nlinarith only [sq_nonneg (z-x-y+u*x*m),
    congrArg (fun v => u^2*x^2*v) hm]

lemma trial (h : p.Coprime c) {u : ℝ} (hu : 0 < u) :
    (2-u)*(cap A p / c) - (cap A (p*c)-cap A p-cap A c)/u ≤
      2*(𝔼 x : ZMod (p*c), ray A (left p c) x*pin c x*center A (p*c) x) := by
  let a := left p c
  let b := right p c
  have hc : From b (pin c) := ⟨spike,pin_lift b⟩
  have h₁ := square_prod A hc a h
  have h₂ := center_prod A (hc.mul (show From b (ray A b) from ⟨center A c,rfl⟩)) a h
  rw [pin_avg b] at h₁
  have t := expect_le_expect (s:=univ) fun x _ =>
    young hu (ray A a x) (ray A b x) (center A (p*c) x) (pin c x) (pin_sq _ _)
  have he := both_avg A h
  unfold both at he
  simp only [expect_add_distrib,expect_sub_distrib,←mul_expect,←expect_div] at t
  rw [he,h₁,h₂] at t
  simpa only [mul_zero,add_zero,mul_one_div] using t

end
end Linnik2.Sequoia

end

/- SequoiaTransit -/
section
namespace Linnik2.Sequoia
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)

lemma ray_minus (hb : b ∣ Q) (x : ZMod Q) :
    A.drop hb x = center A Q x - ray A hb x := by
  rw [ray_add A hb,add_sub_cancel_right]

lemma centre_lands (h : d ∣ Q) : Lands h (center A Q) (center A d) := by
  intro T
  simp only [center_eq,mul_sub,expect_sub_distrib,←expect_mul,A.map h T,lower h T]

lemma ray_pin (hp : p ∣ Q) (hc : c ∣ Q) (h : p.Coprime c) :
    (𝔼 x, ray A hp x*pin c x*center A Q x) =
    (𝔼 x : ZMod (p*c), ray A (left p c) x*pin c x*center A (p*c) x) := by
  have e := h.mul_dvd_of_dvd_of_dvd hp hc
  have t := centre_lands A e (fun x => ray A (left p c) x*pin c x)
  simpa only [chain_ray,pin_eq (right p c),chain,pin_eq hc] using t

lemma skip (hp : p ∣ Q) (hc : c ∣ Q) (hb : b ∣ Q) (hpc : p.Coprime c)
    (hbp : p.Coprime b) (hbc : c.Coprime b) :
    (𝔼 x, ray A hp x*pin c x*ray A hb x) = 0 := by
  let l := hbc.mul_dvd_of_dvd_of_dvd hc hb
  have e : From l (pin c) := by
    rw [pin_lift hc]
    exact From.base hc (left c b) _
  simp only [mul_assoc]
  exact center_prod A (e.mul (From.base hb (right c b) _)) hp (hpc.mul_right hbp)

lemma remote (hp : p ∣ Q) (hc : c ∣ Q) (hb : b ∣ Q) (hpc : p.Coprime c)
    (hbp : p.Coprime b) (hbc : c.Coprime b) {u : ℝ} (hu : 0 < u) :
    (2-u)*(cap A p / c) - (cap A (p*c)-cap A p-cap A c)/u ≤
      2*(𝔼 x, ray A hp x*pin c x*A.drop hb x) := by
  simp only [ray_minus A hb,mul_sub,expect_sub_distrib,skip A hp hc hb hpc hbp hbc,
    sub_zero,ray_pin A hp hc hpc]
  exact trial A hpc hu

end
end Linnik2.Sequoia

end

/- SequoiaShelf -/
section
namespace Linnik2.Sequoia
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)

structure Rack (p : ℕ) (b : ℕ) (J : Type) where
  atPrime : J → ℕ
  valid : ∀ j, (atPrime j).Prime
  diff : Pairwise fun i j => (atPrime i).Coprime (atPrime j)
  away : ∀ j, p.Coprime (atPrime j)
  base : ∀ j, (atPrime j).Coprime b
  amount : J → ℝ
  amount_nn : ∀ j, 0 ≤ amount j
  rate : J → ℝ
  rate_pos : ∀ j, 0 < rate j

namespace Rack
variable (R : Rack p b J)
instance (j : J) : NeZero (R.atPrime j) := ⟨(R.valid j).ne_zero⟩

def fits (Q : ℕ) := ∀ i, R.atPrime i ∣ Q
def weight := ∑ i, R.amount i / R.atPrime i
def cost := ∑ i, R.amount i^2 * (1/(R.atPrime i:ℝ) - (1/(R.atPrime i:ℝ))^2)
def score (x : ZMod Q) := ∑ i, R.amount i * pin (R.atPrime i) x

omit [NeZero p] [NeZero b] in
lemma safe (h : R.fits Q) (x : ZMod Q) (hu : IsUnit x) : R.score x = 0 := by
  exact sum_eq_zero fun i _ => mul_eq_zero_of_right _ (pin_unit (h i) (R.valid i).one_lt x hu)

omit [NeZero p] [NeZero b] in
lemma nonneg : 0 ≤ R.weight :=
  sum_nonneg fun i _ => div_nonneg (R.amount_nn i) (by positivity)

omit [NeZero p] [NeZero b] [NeZero d] in
lemma from_base (h : R.fits d) (hd : d ∣ Q) : From hd R.score := by
  refine From.sum univ _ fun i _ => (From.const hd _).mul ?_
  rw [pin_lift ((h i).trans hd)]
  exact From.base _ (h i) _

omit [NeZero p] [NeZero b] in
lemma avg (h : R.fits Q) : (𝔼 x : ZMod Q, R.score x) = R.weight := by
  simp only [score,expect_sum_comm,←mul_expect,pin_avg (h _),mul_one_div,weight]

end Rack

end
end Linnik2.Sequoia

end

/- SequoiaSpread -/
section
namespace Linnik2.Sequoia
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)

namespace Rack
variable (R : Rack p b J)
omit [NeZero p] [NeZero b] [Fintype J] in
lemma cross (h : R.fits Q) (i j : J) :
    (𝔼 x : ZMod Q, (R.amount i * pin (R.atPrime i) x)*(R.amount j*pin (R.atPrime j) x)) =
      R.amount i/R.atPrime i*(R.amount j/R.atPrime j) +
      if i = j then R.amount i^2 * (1/(R.atPrime i:ℝ)-(1/(R.atPrime i:ℝ))^2) else 0 := by
  simp only [mul_mul_mul_comm (R.amount i) _ (R.amount j),←mul_expect]
  split
  · subst j
    simp only [←sq,pin_sq,pin_avg (h i)]
    ring
  · next he =>
    rw [pin_pair (h i) (h j) (R.diff he)]
    ring

omit [NeZero p] [NeZero b] in
lemma moment (h : R.fits Q) :
    (𝔼 x : ZMod Q, R.score x ^ 2) = R.weight^2 + R.cost := by
  simp only [score,pow_two,weight,sum_mul,mul_sum,expect_sum_comm,R.cross h]
  simp [sum_add_distrib,cost,sq]

def receipt := ∑ j, R.amount j *
   ((2-R.rate j)*(cap A p/R.atPrime j) -
     (cap A (p*R.atPrime j)-cap A p-cap A (R.atPrime j))/R.rate j)

lemma paid (h : R.fits Q) (hp : p ∣ Q) (hb : b ∣ Q) (hbp : p.Coprime b) :
    R.receipt A ≤ 2 * 𝔼 x, (ray A hp x*R.score x)*A.drop hb x := by
  simp only [receipt,score,mul_sum,sum_mul,expect_sum_comm]
  apply sum_le_sum
  intro j _
  refine (mul_le_mul_of_nonneg_left
    (remote A hp (h j) hb (R.away j) hbp (R.base j) (R.rate_pos j)) (R.amount_nn j)).trans_eq ?_
  rw [mul_left_comm]
  simp only [mul_expect]
  exact expect_congr rfl fun _ _ => by ring

end Rack

end
end Linnik2.Sequoia

end

/- SequoiaOuter -/
section
namespace Linnik2.Sequoia
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)

omit [NeZero p] in
lemma del (hp : p ∣ Q) : ∃ d : ℕ, 0 < d ∧ Q = p*d := by
  obtain ⟨d,he⟩ := hp
  exact ⟨d,Nat.pos_of_ne_zero fun e => NeZero.ne Q (by simp [he,e]),he⟩

omit [NeZero p] [NeZero c] [NeZero Q] in
lemma back {d : ℕ} (he : Q = p*d) (hc : c ∣ Q) (h : c.Coprime p) : c ∣ d :=
  h.dvd_of_dvd_mul_left (he ▸ hc)

lemma From.average (h : From hd F) (hp : p ∣ Q) (hc : p.Coprime d) (hG : From hp G) :
    (𝔼 x, G x * F x) = (𝔼 x, G x)*(𝔼 x, F x) := by
  obtain ⟨g,rfl⟩ := hG
  exact (h.integrate hp hc g).trans (by rw [←lower hp g];rfl)

lemma free (hp : p ∣ Q) (hs : Squarefree Q) (hG : From hp G)
    (hF : ∀ d : ℕ, ∀ [NeZero d], ∀ he : Q = p*d, From ((right p d).trans (dvd_of_eq he.symm)) F) :
    (𝔼 x, G x * F x) = (𝔼 x, G x)*(𝔼 x, F x) := by
  obtain ⟨d,h,e⟩ := del hp
  have : NeZero d := ⟨h.ne'⟩
  exact (hF d e).average hp (Nat.coprime_of_squarefree_mul (e ▸ hs)) hG

lemma ray_outer (hp : p ∣ Q) (hs : Squarefree Q)
    (hF : ∀ d : ℕ, ∀ [NeZero d], ∀ he : Q = p*d, From ((right p d).trans (dvd_of_eq he.symm)) F) :
    (𝔼 x, ray A hp x*F x) = 0 := by
  rw [free hp hs (show From hp (ray A hp) from ⟨_,rfl⟩) hF,ray_mean,zero_mul]

end
end Linnik2.Sequoia

end

/- SequoiaRidge -/
section
namespace Linnik2.Sequoia
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)

def stain (hb : b ∣ Q) := Locust.lift hb Locust.off
def side (hb : b ∣ Q) (hp : p ∣ Q) (x : ZMod Q) := stain hb x*ray A hp x
def share (b : ℕ) [NeZero b] := 𝔼 y : ZMod b, Locust.off y

omit [NeZero Q] in
lemma stain_sq (hb : b ∣ Q) (x : ZMod Q) :
    stain hb x * stain hb x = stain hb x := by
  unfold stain lift Locust.off
  split <;> simp

omit [NeZero d] in
lemma from_ridge (hr : b*p ∣ Q) (hb : b ∣ Q) (hd : d ∣ Q) (h : b*p ∣ d) :
    From hd (ridge A hb hr) :=
  (From.base hb ((left b p).trans h) Locust.off).mul (From.base hr h (A.drop _))

omit [NeZero d] in
lemma from_side (hb : b ∣ Q) (hp : p ∣ Q) (hd : d ∣ Q) (e : b ∣ d) (f : p ∣ d) :
    From hd (side A hb hp) :=
  (From.base hb e Locust.off).mul (From.base hp f (center A p))

lemma side_sq (hb : b ∣ Q) (hp : p ∣ Q) (h : p.Coprime b) :
    (𝔼 x, ray A hp x*side A hb hp x) = cap A p * share b := by
  simp only [side,mul_left_comm (ray _ _ _) (stain _ _),←pow_two,mul_comm (stain _ _) (_^2)]
  rw [square_prod A (show From hb (stain hb) from ⟨_,rfl⟩) hp h]
  exact congrArg _ (lower hb Locust.off)

lemma side_square (hb : b ∣ Q) (hp : p ∣ Q) (h : p.Coprime b) :
    (𝔼 x, side A hb hp x ^ 2) = cap A p * share b := by
  refine Eq.trans ?_ (side_sq A hb hp h)
  exact expect_congr rfl fun x _ => by
    rw [side,sq,mul_mul_mul_comm,stain_sq];ring

lemma ridge_square (hb : b ∣ Q) (hr : b*p ∣ Q) :
    (𝔼 x, ridge A hb hr x^2) = A.removed b p := by
  refine Eq.trans ?_ (A.removed_self hb hr)
  have e (x) := stain_sq hb x
  exact expect_congr rfl fun x _ => by
    change (stain hb x * _)^2 = stain hb x * _ * _
    rw [sq,mul_mul_mul_comm,e,mul_assoc]

end
end Linnik2.Sequoia

end

/- SequoiaPoint -/
section
namespace Linnik2.Sequoia
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)

omit [NeZero Q] in
lemma ray_ridge (hb : b ∣ Q) (hp : p ∣ Q) (hr : b*p ∣ Q) (x : ZMod Q) :
    ray A hp x * ridge A hb hr x = side A hb hp x * ridge A hb hr x := by
  change _ * (stain hb x * _) = (stain hb x * _) * (stain hb x * _)
  rw [mul_mul_mul_comm (stain _ _),stain_sq]
  ring

lemma side_ridge (hb : b ∣ Q) (hp : p ∣ Q) (hr : b*p ∣ Q) :
    (𝔼 x, side A hb hp x*A.drop hb x) = 𝔼 x, ray A hp x*ridge A hb hr x := by
  obtain ⟨f,e⟩ := from_side A hb hp hr (left b p) (right b p)
  have h₀ := A.project_down hb hr f
  refine Eq.trans ?_ (Eq.trans h₀ ?_)
  · rw [e];rfl
  rw [←lower hr (fun x => f x*A.drop (left b p) x)]
  refine expect_congr rfl fun x _ => ?_
  change lift hr f x * _ = _
  rw [←e]
  unfold side stain ridge lift
  ring

lemma traded (hb : b ∣ Q) (hp : p ∣ Q) (hr : b*p ∣ Q) (hbp : p.Coprime b)
    {u : ℝ} (hu : 0 < u) :
    2 * (𝔼 x, side A hb hp x * A.drop hb x) ≤
      u*A.removed b p + cap A p * share b/u := by
  rw [side_ridge A hb hp hr]
  have h (x) : 2*(side A hb hp x*ridge A hb hr x) ≤
      u*ridge A hb hr x^2+side A hb hp x^2/u := by
    rw [←sub_le_iff_le_add',le_div_iff₀ hu]
    nlinarith only [sq_nonneg (u*ridge A hb hr x-side A hb hp x)]
  have he := expect_le_expect (s:=univ) fun x _ => h x
  simp only [←mul_expect,expect_add_distrib,←expect_div,side_square A hb hp hbp,
    ridge_square] at he
  simp only [ray_ridge A hb hp hr]
  exact he

end
end Linnik2.Sequoia

end

/- SequoiaFare -/
section
namespace Linnik2.Sequoia
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)

namespace Rack
variable (R : Rack p b J)
def extra (hp : p ∣ Q) (x : ZMod Q) := ray A hp x * R.score x
def aug (hp : p ∣ Q) (hb : b ∣ Q) (x : ZMod Q) :=
  R.extra A hp x - R.weight*side A hb hp x
def whole (hp : p ∣ Q) (hb : b ∣ Q) (hr : b*p ∣ Q) (x : ZMod Q) :=
  ridge A hb hr x + R.aug A hp hb x

omit [NeZero b] in
lemma extra_square (h : R.fits Q) (hs : Squarefree Q) (hp : p ∣ Q) :
    (𝔼 x, R.extra A hp x^2) = cap A p * (R.weight ^ 2 + R.cost) := by
  have hf : From hp (fun x => ray A hp x ^ 2) := ⟨fun a => (center A p a)^2,rfl⟩
  simp only [extra,mul_pow]
  rw [free hp hs hf,ray_sq,R.moment h]
  intro d _ e
  simp only [sq]
  have y := R.from_base (d:=d) (fun i => back e (h i) (R.away i).symm)
    ((right p d).trans (dvd_of_eq e.symm))
  exact y.mul y

lemma extra_cross (h : R.fits Q) (hs : Squarefree Q) (hp : p ∣ Q)
    (hr : b*p ∣ Q) (hf : From hr F) :
    (𝔼 x, R.extra A hp x * F x) = (𝔼 x, ray A hp x * F x)*R.weight := by
  have ht := From.mul (From.base hp (right b p) (center A p)) hf
  simp only [extra,mul_right_comm (ray _ _ _) (score _ _) (F _)]
  change (𝔼 x, (lift hp (center A p) x * F x)*R.score x) = _
  rw [free hr hs ht,R.avg h]
  · rfl
  intro d _ e
  exact R.from_base (fun i => back e (h i) ((R.base i).mul_right (R.away i).symm)) _

end Rack

end
end Linnik2.Sequoia

end

/- SequoiaShare -/
section
namespace Linnik2.Sequoia
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)

namespace Rack
variable (R : Rack p b J)
lemma aug_orth (h : R.fits Q) (hs : Squarefree Q) (hp : p ∣ Q)
    (hb : b ∣ Q) (hr : b*p ∣ Q) :
    (𝔼 x, R.aug A hp hb x * ridge A hb hr x) = 0 := by
  simp only [aug,sub_mul,expect_sub_distrib,mul_assoc R.weight,
    ←mul_expect,R.extra_cross A h hs hp hr (from_ridge A hr hb hr (dvd_refl _)),
    ray_ridge A hb hp hr]
  ring

def levy (R : Rack p b J) := R.cost+(1-share b)*R.weight^2

lemma aug_square (h : R.fits Q) (hs : Squarefree Q) (hp : p ∣ Q)
    (hb : b ∣ Q) (hr : b*p ∣ Q) (hbp : p.Coprime b) :
    (𝔼 x, R.aug A hp hb x ^ 2) = cap A p * R.levy := by
  have e (x) : R.aug A hp hb x ^ 2 =
    R.extra A hp x ^ 2 + R.weight^2*side A hb hp x^2 -
      2*R.weight*(R.extra A hp x*side A hb hp x) := by unfold aug;ring
  simp only [e,expect_sub_distrib,expect_add_distrib,←mul_expect,
    R.extra_square A h hs hp,side_square A hb hp hbp,
    R.extra_cross A h hs hp hr (from_side A hb hp hr (left b p) (right b p)),
    side_sq A hb hp hbp,levy]
  ring

lemma whole_square (h : R.fits Q) (hs : Squarefree Q) (hp : p ∣ Q)
    (hb : b ∣ Q) (hr : b*p ∣ Q) (hbp : p.Coprime b) :
    (𝔼 x, R.whole A hp hb hr x ^ 2) = A.removed b p + cap A p * R.levy := by
  have e (x) : R.whole A hp hb hr x ^ 2 =
    ridge A hb hr x ^ 2 + R.aug A hp hb x ^ 2 +
      2*(R.aug A hp hb x * ridge A hb hr x) := by unfold whole;ring
  simp only [e,expect_add_distrib,←mul_expect,ridge_square,R.aug_square A h hs hp hb hr hbp,
    R.aug_orth A h hs hp hb hr,mul_zero,add_zero]

end Rack

end
end Linnik2.Sequoia

end

/- SequoiaCredit -/
section
namespace Linnik2.Sequoia
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)

namespace Rack
variable (R : Rack p b J)
def bonus (u : ℝ) := R.receipt A - R.weight *
    (u*A.removed b p + cap A p * share b/u) - R.levy*cap A p

lemma gain (h : R.fits Q) (hs : Squarefree Q) (hp : p ∣ Q)
    (hb : b ∣ Q) (hr : b*p ∣ Q) (hbp : p.Coprime b) {u : ℝ} (hu : 0 < u) :
    A.removed b p + R.bonus A u ≤
    2*(𝔼 x, R.whole A hp hb hr x * A.drop hb x) -
      (𝔼 x, R.whole A hp hb hr x ^ 2) := by
  rw [R.whole_square A h hs hp hb hr hbp]
  have h₁ := R.paid A h hp hb hbp
  change R.receipt A ≤ 2 * 𝔼 x, R.extra A hp x * A.drop hb x at h₁
  have h₂ := mul_le_mul_of_nonneg_left (traded A hb hp hr hbp hu) R.nonneg
  have h₃ : (𝔼 x, ridge A hb hr x * A.drop hb x) = A.removed b p := A.removed_cross hb hr
  simp only [whole,aug,add_mul,sub_mul,mul_assoc R.weight,expect_add_distrib,
    expect_sub_distrib,←mul_expect,h₃,bonus]
  linarith only [h₁,h₂]

lemma vanish (h : R.fits d) (hb : b ∣ d) (hd : d ∣ Q)
    (hp : p ∣ Q) (hr : b*p ∣ Q) (x : ZMod Q) (hu : IsUnit (down hd x)) :
    R.whole A hp (hb.trans hd) hr x = 0 := by
  have h₁ : IsUnit (down (hb.trans hd) x) := by
    rw [←chain hd hb]
    exact hu.map _
  have h₂ : R.score x = 0 := by
    have ht : R.score x = R.score (down hd x) := by
      simp only [score,pin_eq (h _),pin_eq ((h _).trans hd),chain]
    exact ht.trans (R.safe h _ hu)
  simp only [whole,aug,extra,ridge,side,stain,lift,Locust.off,h₁,h₂,ite_true,zero_mul,
    mul_zero,sub_zero,add_zero]

end Rack

end
end Linnik2.Sequoia

end

/- SequoiaZero -/
section
namespace Linnik2.Sequoia
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)

lemma ridge_mean (hbp : p.Coprime b) (x : ZMod b) :
    (𝔼 t : ZMod p, A.drop (left b p) (join hbp.symm x t)) = 0 := by
  have h := A.zero (left b p) (fun u => if u = x then 1 else 0)
  have t := on_product (left b p) (right b p) hbp.symm
    (fun a w => (if a = x then (1:ℝ) else 0)*A.drop (left b p) (join hbp.symm a w))
  have hh (y : ZMod (b*p)) :
      join hbp.symm (down (left b p) y) (down (right b p) y) = y := by
    exact (ZMod.chineseRemainder hbp.symm).injective
      (by rw [join,RingEquiv.apply_symm_apply,splitting])
  simp only [hh] at t
  rw [t] at h
  simp only [Pi.zero_apply,mul_zero,expect_const univ_nonempty,←mul_expect] at h
  simp [expect_eq_sum_div_card,ite_mul,ZMod.card] at h ⊢
  simpa [NeZero.ne b,Nat.cast_eq_zero] using h

lemma ridge_orth (hr : b*p ∣ Q) (hb : b ∣ Q) (hbp : p.Coprime b) (hd : d ∣ Q)
    (hbd : b ∣ d) (hpd : p.Coprime d) (hf : From hd F) :
    (𝔼 x, ridge A hb hr x * F x) = 0 := by
  obtain ⟨f,rfl⟩ := hf
  let hp := (right b p).trans hr
  let T (y : ZMod d) (z : ZMod p) :=
    Locust.off (down hbd y) * A.drop (left b p) (join hbp.symm (down hbd y) z) * f y
  have h := on_product hd hp hpd.symm T
  simp only [T,chain,←recover hr hbp.symm,←expect_mul,←mul_expect,
    ridge_mean A hbp,mul_zero,zero_mul,expect_const univ_nonempty] at h
  exact h

end
end Linnik2.Sequoia

end

/- SequoiaQuiet -/
section
namespace Linnik2.Sequoia
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)

namespace Rack
variable (R : Rack p b J)
omit [NeZero d] in
lemma from_whole (h : R.fits d) (hd : d ∣ Q) (hp : p ∣ Q) (hb : b ∣ Q)
    (hr : b*p ∣ Q) (h' : b*p ∣ d) :
    From hd (R.whole A hp hb hr) := by
  let a := (left b p).trans h'
  let g := (right b p).trans h'
  exact (from_ridge A hr hb hd h').add
    (((From.base hp g (center A p)).mul (R.from_base h hd)).sub
      ((From.const hd R.weight).mul (from_side A hb hp hd a g)))

lemma whole_orth (h : R.fits d) (hr : b*p ∣ Q) (hp : p ∣ Q) (hb : b ∣ Q)
    (hbp : p.Coprime b) (hd : d ∣ Q) (hbd : b ∣ d) (hpd : p.Coprime d)
    (hf : From hd F) :
    (𝔼 x, R.whole A hp hb hr x * F x) = 0 := by
  have h₁ := ridge_orth A hr hb hbp hd hbd hpd hf
  have h₂ := center_prod A ((R.from_base h hd).mul hf) hp hpd
  have h₃ := center_prod A ((From.base hb hbd Locust.off).mul hf) hp hpd
  have e (x) : R.whole A hp hb hr x * F x =
      ridge A hb hr x*F x + ray A hp x*(R.score x*F x) -
      R.weight*(ray A hp x*(lift hb Locust.off x*F x)) := by
    unfold whole aug extra side stain
    ring
  simp only [e,expect_sub_distrib,expect_add_distrib,←mul_expect,h₁,h₂,h₃,mul_zero, add_zero,sub_zero]

lemma orth (S : Rack c b I) (hs : Squarefree Q) (h : R.fits Q) (k : S.fits Q)
    (hr : b*p ∣ Q) (hp : p ∣ Q) (hb : b ∣ Q) (hc : c ∣ Q) (ht : b*c ∣ Q)
    (hbp : p.Coprime b) (hpc : p.Coprime c) (hS : ∀ i, (S.atPrime i).Coprime p) :
    (𝔼 x, R.whole A hp hb hr x*S.whole A hc hb ht x) = 0 := by
  obtain ⟨d,hpos,he⟩ := del hp
  have : NeZero d := ⟨hpos.ne'⟩
  let hd := (right p d).trans (dvd_of_eq he.symm)
  exact R.whole_orth A (fun i => back he (h i) (R.away i).symm) hr hp hb hbp hd
    (back he hb hbp.symm) (Nat.coprime_of_squarefree_mul (he ▸ hs))
    (S.from_whole A (fun i => back he (k i) (hS i)) hd hc hb ht
      (back he ht (hbp.mul_right hpc).symm))

end Rack

end
end Linnik2.Sequoia

end

/- SequoiaExtract -/
section
namespace Linnik2.Sequoia
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)

lemma recoverable (X : J → I → ℝ) (w f : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i j, w i * X j i = X j i)
    (ho : ∀ j k, j ≠ k → (𝔼 x, X j x * X k x) = 0) :
    (∑ j, (2*(𝔼 x, X j x*f x) - 𝔼 x, X j x^2)) ≤ 𝔼 x, w x*f x^2 := by
  let Y (x : I) := ∑ j, X j x
  have hy (x) : w x*Y x = Y x := by simp only [Y,mul_sum,h]
  have pay (x) : 2*(Y x*f x) - Y x^2 ≤ w x*f x^2 := by
    have e : w x * Y x ^ 2 = Y x^2 := by rw [sq,←mul_assoc,hy]
    nlinarith only [mul_nonneg (hw x) (sq_nonneg (Y x - f x)),
      congrArg (fun y => y*f x) (hy x),e]
  have he (j) : (𝔼 x, X j x * Y x) = 𝔼 x, X j x ^ 2 := by
    simp only [Y,mul_sum,expect_sum_comm]
    rw [sum_eq_single j]
    · simp only [pow_two]
    · exact fun k _ hne => ho j k hne.symm
    simp
  have hh : (𝔼 x, Y x^2) = ∑ j, 𝔼 x, X j x^2 := by
    simp only [←he,←expect_sum_comm,←sum_mul,Y]
    simp only [sq]
  have hz := expect_le_expect (s:=univ) fun x _ => pay x
  rw [expect_sub_distrib,hh] at hz
  simpa only [Y,sum_mul,←mul_expect,mul_sum,expect_sum_comm,sum_sub_distrib] using hz

end
end Linnik2.Sequoia

end

/- SequoiaPlan -/
section
namespace Linnik2.Sequoia
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)

structure Plan (b d : ℕ) (I : Type) where
  item : I → ℕ
  nz : ∀ i, NeZero (item i)
  zone : I → Type
  finite : ∀ i, Fintype (zone i)
  pack : ∀ i, Rack (item i) b (zone i)
  level : I → ℝ
  pos : ∀ i, 0 < level i
  hp : ∀ i, b * item i ∣ d
  hc : ∀ i, (item i).Coprime b
  pair : Pairwise fun i j => (item i).Coprime (item j)
  fit : ∀ i, (pack i).fits d
  order : I → ℕ
  unique : Function.Injective order
  past : ∀ i j, order i < order j → ∀ k, ((pack j).atPrime k).Coprime (item i)

namespace Plan
instance planNonzero {c e : ℕ} {J : Type} (P : Plan c e J) (j : J) :
    NeZero (P.item j) := P.nz j
instance planFintype {c e : ℕ} {J : Type} (P : Plan c e J) (j : J) :
    Fintype (P.zone j) := P.finite j
variable (P : Plan b d I)

def amount (i : I) := A.removed b (P.item i) + (P.pack i).bonus A (P.level i)

def w (hd : d ∣ Q) (hb : b ∣ d) (i : I) :=
  (P.pack i).whole A (((right b _).trans (P.hp i)).trans hd) (hb.trans hd) ((P.hp i).trans hd)

omit [NeZero Q] [NeZero d] [NeZero b] [Fintype I] in
lemma all_fits (hd : d ∣ Q) (i : I) : (P.pack i).fits Q :=
  fun j => (P.fit i j).trans hd

omit [NeZero d] [Fintype I] in
lemma ordered (hd : d ∣ Q) (hb : b ∣ d) (hs : Squarefree Q)
    (i j : I) (hlt : P.order i < P.order j) :
    (𝔼 x, P.w A hd hb i x * P.w A hd hb j x) = 0 :=
  (P.pack i).orth A (P.pack j) hs (P.all_fits hd i) (P.all_fits hd j) _ _ _ _ _
    (P.hc i) (P.pair (fun h => hlt.ne (congrArg P.order h))) (P.past i j hlt)

omit [NeZero d] [Fintype I] in
lemma orth (hd : d ∣ Q) (hb : b ∣ d) (hs : Squarefree Q)
    (i j : I) (hne : i ≠ j) :
    (𝔼 x, P.w A hd hb i x * P.w A hd hb j x) = 0 := by
  rcases lt_or_gt_of_ne (P.unique.ne hne) with h | h
  · exact P.ordered A hd hb hs i j h
  simp only [mul_comm (P.w A hd hb i _)]
  exact P.ordered A hd hb hs j i h

end Plan

end
end Linnik2.Sequoia

end

/- SequoiaRestrict -/
section
namespace Linnik2.Sequoia
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)

open Aster Juniper GBLin GBLin.Alias GoldbachLiLiuFourier
namespace Plan
variable (P : Plan b d I)
lemma sum_le (hd : d ∣ Q) (hb : b ∣ d) (hs : Squarefree Q) :
    (∑ i, P.amount A i) ≤ 𝔼 x, Locust.off (down hd x)*A.drop (hb.trans hd) x^2 := by
  refine le_trans ?_ (recoverable (P.w A hd hb) _ _
    (fun _ => off_nn _) ?_ (P.orth A hd hb hs))
  · exact sum_le_sum fun i _ => (P.pack i).gain A (P.all_fits hd i) hs _ _ _ (P.hc i) (P.pos i)
  · intro x i
    unfold Locust.off
    split
    · next h =>
      have e : P.w A hd hb i x = 0 := (P.pack i).vanish A (P.fit i) hb hd _ _ x h
      rw [zero_mul,e]
    rw [one_mul]

theorem restrict (hd : d ∣ Q) (hb : b ∣ d) (hs : Squarefree Q) :
    (𝔼 x, baseWeight d (down hd x)*A.drop (hb.trans hd) x ^ 2) ≤
      Kiln.cost d * (A.residual (hb.trans hd) - ∑ i, P.amount A i) :=
  (Locust.discard hd (dvd_refl d) (A.drop (hb.trans hd))).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (P.sum_le A hd hb hs) _)
      (by unfold Kiln.cost; positivity))

theorem reduction (hd : d ∣ Q) (hb : b ∣ d) (hs : Squarefree Q) (V : Point n) :
    (𝔼 a, 𝔼 t, Locust.bill (Redwood.extras Q d) hb V a t^2) ≤
      Kiln.cost d * ((read V).residual (hb.trans hd) - ∑ i, P.amount (read V) i) := by
  suffices ∀ (v : Aster.Plot), Q = d*Redwood.modulus v →
      (𝔼 a, 𝔼 t, Locust.bill v hb V a t^2) ≤
        Kiln.cost d * ((read V).residual (hb.trans hd) - ∑ i, P.amount (read V) i) from
      this _ (Redwood.extras_eq hd hs)
  intro v he
  subst Q
  exact (reduces v (Nat.coprime_of_squarefree_mul hs) hb V).trans
    (P.restrict (read V) hd hb hs)

end Plan

end
end Linnik2.Sequoia

end

/- SequoiaScale -/
section
namespace Linnik2.Sequoia
open GBLin GBLin.Alias GoldbachLiLiuFourier
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)
variable (σ : Equiv.Perm (Fin n))
variable {S T : Finset ℕ}

lemma scale_add (U V : Point n → ℝ) :
    scaled σ (fun A => U A+V A) = scaled σ U+scaled σ V := by
  simp only [scaled,expect_add_distrib]
  ring

lemma scale_div (U : Point n → ℝ) (x : ℝ) :
    scaled σ (fun A => U A/x) = scaled σ U/x := by
  simpa only [div_eq_inv_mul] using scale_mul σ x⁻¹ U

def total (p : ℕ) [NeZero p] := scaled σ (fun V => cap (read V) p)

lemma total_eq (hw : Wide (3*Q) n) (hp : p ∣ Q) :
    total σ p = ∑ r ∈ p.divisors \ Nat.divisors 1, piece σ Q r := by
  have h₁ : Nat.divisors 1 ⊆ p.divisors := by
    intro a ha
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors ha).trans (one_dvd _),NeZero.ne _⟩
  have h₂ : p.divisors ⊆ Q.divisors := by
    intro a ha
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors ha).trans hp,NeZero.ne _⟩
  have eq : (∑ r ∈ Q.divisors \ p.divisors, piece σ Q r) +
      (∑ r ∈ p.divisors \ Nat.divisors 1, piece σ Q r) =
       ∑ r ∈ Q.divisors \ Nat.divisors 1, piece σ Q r := by
    have a := sum_sdiff h₁ (f:=piece σ Q)
    have b := sum_sdiff h₂ (f:=piece σ Q)
    have c := sum_sdiff (Subset.trans h₁ h₂) (f:=piece σ Q)
    linarith only [a,b,c]
  have ha := scale_residual σ hw hp
  simp only [cap_diff,scale_sub] at ha
  change total σ Q - total σ p = _ at ha
  have ht : total σ Q = _ := scale_residual σ hw (one_dvd Q)
  linarith only [ha,ht,eq]

end
end Linnik2.Sequoia

end

/- SequoiaDelta -/
section
namespace Linnik2.Sequoia
open GBLin GBLin.Alias GoldbachLiLiuFourier
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)
variable (σ : Equiv.Perm (Fin n))
variable {S T : Finset ℕ}

lemma total_sum (hw : Wide (3*Q) n) (hp : p ∣ Q) :
    total σ p + piece σ Q 1 = ∑ r ∈ p.divisors, piece σ Q r := by
  rw [total_eq σ hw hp]
  have h₁ : Nat.divisors 1 ⊆ p.divisors := by
    intro a ha
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors ha).trans (one_dvd _),NeZero.ne _⟩
  simpa only [Nat.divisors_one,sum_singleton] using sum_sdiff h₁ (f:=piece σ Q)

lemma total_single (hw : Wide (3*Q) n) (hp : p ∣ Q) (h : p.Prime) :
    total σ p = piece σ Q p := by
  have e := total_sum σ hw hp
  rw [h.divisors,sum_insert (by simpa using (Ne.symm h.ne_one)),sum_singleton] at e
  linarith

lemma total_pair (hw : Wide (3*Q) n) (hp : p ∣ Q) (hc : c ∣ Q)
    (h : p.Prime) (k : c.Prime) (he : p.Coprime c) :
    total σ (p*c) - total σ p - total σ c = piece σ Q (p*c) := by
  let F := piece σ Q
  let D := p.divisors ×ˢ c.divisors
  have hs : ∑ t ∈ (p*c).divisors, F t = ∑ v ∈ D.attach, F (v.val.1 * v.val.2) := by
    rw [Nat.Coprime.divisors_mul he]
    exact sum_map _ _ _
  have e := total_sum σ hw (he.mul_dvd_of_dvd_of_dvd hp hc)
  have ht := hs.trans (sum_attach D (fun v => F (v.1*v.2)))
  unfold F D at ht
  rw [ht,sum_product,h.divisors,k.divisors] at e
  have ha : 1 ∉ ({p} : Finset ℕ) := by simpa using (Ne.symm h.ne_one)
  have hb : 1 ∉ ({c} : Finset ℕ) := by simpa using (Ne.symm k.ne_one)
  simp only [sum_insert ha,sum_insert hb,sum_singleton,one_mul,mul_one] at e
  rw [total_single σ hw hp h,total_single σ hw hc k]
  linarith

end
end Linnik2.Sequoia

end

/- SequoiaValue -/
section
namespace Linnik2.Sequoia
open GBLin GBLin.Alias GoldbachLiLiuFourier
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)
variable (σ : Equiv.Perm (Fin n))
variable {S T : Finset ℕ}

namespace Rack
variable (R : Rack p b J)
def low (v : ℕ → ℝ) := ∑ i, R.amount i *
  ((2-R.rate i)*(v p/R.atPrime i)-v (p*R.atPrime i)/R.rate i)

def improve (v : ℕ → ℝ) (m u : ℝ) :=
  R.low v - R.weight * (u*m + share b * v p/u) - R.levy * v p

lemma bonus_eq (h : R.fits Q) (hw : Wide (3*Q) n) (hp : p ∣ Q) (ht : p.Prime) (u : ℝ) :
    scaled σ (fun V => R.bonus (read V) u) =
      R.improve (piece σ Q) (scaled σ (fun V => (read V).removed b p)) u := by
  have e := total_single σ hw hp ht
  have f (j : J) := total_pair σ hw hp (h j) ht (R.valid j) (R.away j)
  unfold total at e f
  simp only [bonus,receipt,mul_comm (cap _ p) (share b),scale_sub,scale_mul,scale_div,scale_add,
    scale_sum,f,improve,low]
  rw [e]

end Rack
namespace Plan
variable (P : Plan b d I)

def bonusSum := ∑ i, scaled σ (fun V => (P.pack i).bonus (read V) (P.level i))
def offSum := ∑ i, scaled σ (fun V => (read V).removed b (P.item i))

theorem smooth (hw : Wide (3*Q) n) (hd : d ∣ Q) (hb : b ∣ d) :
    (𝔼 a, 𝔼 t, scaled σ (fun V => Locust.bill (Redwood.extras Q d) hb V a t^2)) ≤
    Kiln.cost d * ((∑ r ∈ Q.divisors \ b.divisors, piece σ Q r) -
      (P.offSum σ + P.bonusSum σ)) := by
  have hs := hw.sq.squarefree_of_dvd (right 3 Q)
  have he := scale_mono σ (P.reduction hd hb hs)
  simpa only [scale_mul,scale_sub,scale_avg,scale_sum,scale_residual σ hw,amount,
    scale_add,sum_add_distrib,offSum,bonusSum] using he

end Plan

end
end Linnik2.Sequoia

end

/- SequoiaBook -/
section
namespace Linnik2.Sequoia
open GBLin GBLin.Alias GoldbachLiLiuFourier
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)
variable (σ : Equiv.Perm (Fin n))
variable {S T : Finset ℕ}
open Butternut.Myrtle
open Meranti (places prime_list away_list disjoint_list)
open Redwood (core)

structure Entry where
  c : ℕ
  a : ℕ
  r : ℕ

def due (m : ℕ) : ℚ := (roundUp rateBook m:ℚ)/1000000000000

namespace Entry
variable (e : Entry)

def valid (p : ℕ) : Prop :=
    e.c.Prime ∧ p.Coprime e.c ∧ e.c.Coprime 35 ∧ e.c ∣ core ∧
    p*e.c < 16384 ∧ e.r ≠ 0 ∧ e.r ≤ 20000

instance (p : ℕ) : Decidable (e.valid p) := by unfold valid; infer_instance

def a₀ := (e.a:ℚ)/1000
def r₀ := (e.r:ℚ)/10000
def wt := e.a₀/e.c
def fee := e.a₀^2 * (1/(e.c:ℚ) - (1/(e.c:ℚ))^2)
def mark (p : ℕ) := e.a₀ *
  ((2-e.r₀)*((due p - 1/1000000000000)/e.c) - due (p*e.c)/e.r₀)

end Entry

structure Book where
  line : List Entry
  rank : ℕ
  rate : ℕ
  cap : ℕ
  lower : ℕ

namespace Book
variable (B : Book)

def level := (B.rate:ℚ)/1000
def weight := (B.line.map Entry.wt).sum
def amount := (B.line.map Entry.fee).sum+(1-11/35)*B.weight^2
def tax := (B.cap:ℚ)/1000000000000
def value (p : ℕ) :=
  (B.line.map (fun e => e.mark p)).sum -
    B.weight*(B.level*B.tax + 11/35*due p/B.level) - B.amount*due p

def sane (p : ℕ) : Prop := p.Prime ∧ chosen rateBook p ∧ B.rate ≠ 0 ∧
  (∀ i : Fin B.line.length, (B.line.get i).valid p) ∧
  Pairwise (fun i j => (B.line.get i).c.Coprime (B.line.get j).c)

instance (p : ℕ) : Decidable (B.sane p) := by
  unfold sane chosen legit Pairwise;infer_instance

def profitable (p : ℕ) := (B.lower:ℚ)/1000000000 ≤ B.value p

instance (p : ℕ) : Decidable (B.profitable p) := by unfold profitable; infer_instance

end Book

end
end Linnik2.Sequoia

end

/- SequoiaFill -/
section
namespace Linnik2.Sequoia
open GBLin GBLin.Alias GoldbachLiLiuFourier
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)
variable (σ : Equiv.Perm (Fin n))
variable {S T : Finset ℕ}
open Butternut.Myrtle
open Meranti (places prime_list away_list disjoint_list)
open Redwood (core)

namespace Book
variable (B : Book) (h : B.sane p)
lemma expand (L : List Entry) (f : Entry → ℚ) :
    ((L.map f).sum:ℝ) = ∑ i : Fin L.length, (f (L.get i):ℝ) := by
  have t : (L.map f).sum = ∑ i : Fin L.length, f (L.get i) := by
    rw [←List.sum_ofFn]
    change _ = (List.ofFn (f ∘ L.get)).sum
    rw [←List.map_ofFn,List.ofFn_get]
  rw [t,Rat.cast_sum]

def fill {p : ℕ} (h : B.sane p) : Rack p 35 (Fin B.line.length) where
  atPrime i := (B.line.get i).c
  valid i := (h.2.2.2.1 i).1
  diff := h.2.2.2.2
  away i := (h.2.2.2.1 i).2.1
  base i := (h.2.2.2.1 i).2.2.1
  amount i := ((B.line.get i).a₀:ℝ)
  amount_nn i := by unfold Entry.a₀; positivity
  rate i := ((B.line.get i).r₀:ℝ)
  rate_pos i := by
    have := Nat.pos_of_ne_zero (h.2.2.2.1 i).2.2.2.2.2.1
    unfold Entry.r₀; positivity

omit [NeZero p] in
lemma fill_fits : (B.fill h).fits core :=
  fun i => (h.2.2.2.1 i).2.2.2.1

omit [NeZero p] in
lemma fill_weight : (B.fill h).weight = (B.weight:ℝ) := by
  rw [weight,expand]
  simp only [Rack.weight,fill,Entry.wt,Rat.cast_div,Rat.cast_natCast]

omit [NeZero p] in
lemma fill_pos (h : B.sane p) : 0 < (B.level:ℝ) := by
  have := Nat.pos_of_ne_zero h.2.2.1
  unfold level
  positivity

end Book

end
end Linnik2.Sequoia

end

/- SequoiaMass -/
section
namespace Linnik2.Sequoia
open GBLin GBLin.Alias GoldbachLiLiuFourier
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)
variable (σ : Equiv.Perm (Fin n))
variable {S T : Finset ℕ}
open Butternut.Myrtle
open Meranti (places prime_list away_list disjoint_list)
open Redwood (core)

lemma share_eq : share 35 = 11/35 := by
  have e (x : ZMod 35) : Locust.off x = 1 - 24/35*(white x*1) := by
    unfold Locust.off white Kiln.cost
    rw [show Nat.totient 35 = 24 by decide +kernel]
    split <;> norm_num
  simp only [share,e,expect_sub_distrib,←mul_expect,
    ←restrict_units (fun _ : ZMod 35 => 1),expect_const univ_nonempty]
  norm_num

namespace Book
variable (B : Book) (h : B.sane p)
omit [NeZero p] in
lemma fill_amount : (B.fill h).levy = (B.amount:ℝ) := by
  rw [Rack.levy,share_eq,B.fill_weight h,amount,Rat.cast_add,expand]
  simp only [Rack.cost,fill,Entry.fee,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_one,
    Rat.cast_sub,Rat.cast_natCast,Rat.cast_ofNat]

omit [NeZero p] in
lemma fill_nn : 0 ≤ (B.fill h).levy := by
  rw [Rack.levy,share_eq]
  refine add_nonneg (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) ?_)
    (mul_nonneg (by norm_num) (sq_nonneg _))
  have hc : (1:ℝ) ≤ ((B.fill h).atPrime i:ℝ) := by exact_mod_cast (B.fill h).valid i |>.one_lt.le
  rw [sq]
  exact sub_nonneg.mpr (mul_le_of_le_one_right (by positivity) ((div_le_iff₀ (by linarith : (0:ℝ) <
    ((B.fill h).atPrime i:ℝ))).mpr (by linarith)))

end Book

end
end Linnik2.Sequoia

end

/- SequoiaLimit -/
section
namespace Linnik2.Sequoia
open GBLin GBLin.Alias GoldbachLiLiuFourier
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)
variable (σ : Equiv.Perm (Fin n))
variable {S T : Finset ℕ}
open Butternut.Myrtle
open Meranti (places prime_list away_list disjoint_list)
open Redwood (core)

open GBLin.AliasPack
variable [NeZero n]

omit [NeZero p] in
lemma ceiling (hw : Wide (3*Q) n) (hp : p ∣ Q) (hl : p < 16384) :
    piece (finRotate n) Q p ≤ (due p:ℝ) := by
  have hx := hp.trans (dvd_mul_left Q 3)
  have hg := (good_iff p).mpr ⟨hl,hw.odd.of_dvd_nat hx,hw.sq.squarefree_of_dvd hx⟩
  have hc := (Nat.coprime_of_squarefree_mul hw.sq).of_dvd_right hp
  simpa only [due,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using
    roundUp_bound bookBook hw hp ⟨hg,hc⟩

omit [NeZero p] in
lemma floor (hw : Wide (3*Q) n) (hp : p ∣ Q) (h : chosen rateBook p) :
    (due p:ℝ)-1/1000000000000 ≤ piece (finRotate n) Q p := by
  let a := Butternut.Myrtle.scale p * tot p ^ 2
  have ha : 0 < a := by
    rw [show a = Butternut.Myrtle.scale p * tot p ^ 2 by rfl,←tot_eq h.1.1]
    exact Nat.mul_pos (pos_scale h.1)
      (pow_pos (Nat.totient_pos.mpr ((good_iff _).mp h.1.1).2.1.pos) _)
  have t := exact_piece bookBook hw hp h
  change piece (finRotate n) Q p * (a:ℝ) = (rateBook p:ℝ) at t
  have hl : ((rateBook p * 1000000000000 / a:ℕ) :ℝ)*a ≤ (rateBook p:ℝ)*1000000000000 := by
    exact_mod_cast Nat.div_mul_le_self (rateBook p*1000000000000) a
  unfold due roundUp
  rw [ite_eq_right h.2,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  rw [←t] at hl
  have hv : ((rateBook p * 1000000000000 / a:ℕ) :ℝ) ≤ piece (finRotate n) Q p*1000000000000 :=
    le_of_mul_le_mul_right (by rw [mul_right_comm (piece _ _ _)] at hl; exact hl)
      (Nat.cast_pos.mpr ha)
  unfold a at hv
  linarith only [hv]

end
end Linnik2.Sequoia

end

/- SequoiaBound -/
section
namespace Linnik2.Sequoia
open GBLin GBLin.Alias GoldbachLiLiuFourier
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)
variable (σ : Equiv.Perm (Fin n))
variable {S T : Finset ℕ}
open Butternut.Myrtle
open Meranti (places prime_list away_list disjoint_list)
open Redwood (core)

variable [NeZero n]

omit [NeZero p] in
lemma valid_mark (hw : Wide (3*Q) n) (hd : core ∣ Q) (hp : p ∣ Q)
    (ht : chosen rateBook p) {e : Entry} (h : e.valid p) :
    (e.mark p:ℝ) ≤ (e.a₀:ℝ) * ((2-(e.r₀:ℝ))*(piece (finRotate n) Q p/e.c) -
      piece (finRotate n) Q (p*e.c)/e.r₀) := by
  have hl := floor hw hp ht
  have hh := ceiling hw (h.2.1.mul_dvd_of_dvd_of_dvd hp (h.2.2.2.1.trans hd)) h.2.2.2.2.1
  have he : 0 ≤ (e.a₀:ℝ) := by unfold Entry.a₀; positivity
  have hr : 0 ≤ (e.r₀:ℝ) := by unfold Entry.r₀; positivity
  have hc : (e.r₀:ℝ) ≤ 2 := by
    have hx : (e.r:ℝ) ≤ 20000 := by exact_mod_cast h.2.2.2.2.2.2
    simp only [Entry.r₀,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    linarith only [hx]
  simp only [Entry.mark,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,
    Rat.cast_one,Rat.cast_natCast]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl
      (Nat.cast_nonneg _)) (by linarith only [hc])) (div_le_div_of_nonneg_right hh hr)) he

namespace Book
variable (B : Book) (h : B.sane p)
omit [NeZero p] in
lemma low_le (hw : Wide (3*Q) n) (hd : core ∣ Q) (hp : p ∣ Q) :
    (((B.line.map (fun e => e.mark p)).sum:ℚ):ℝ) ≤ (B.fill h).low (piece (finRotate n) Q) := by
  rw [expand]
  exact sum_le_sum fun i _ => valid_mark hw hd hp h.2.1 (h.2.2.2.1 i)

end Book

end
end Linnik2.Sequoia

end

/- SequoiaEarn -/
section
namespace Linnik2.Sequoia
open GBLin GBLin.Alias GoldbachLiLiuFourier
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)
variable (σ : Equiv.Perm (Fin n))
variable {S T : Finset ℕ}
open Butternut.Myrtle
open Meranti (places prime_list away_list disjoint_list)
open Redwood (core)

variable [NeZero n]
namespace Book
variable (B : Book) (h : B.sane p)
lemma assign (hw : Wide (3*Q) n) (hd : core ∣ Q) (hp : p ∣ Q) (hv : B.profitable p)
    (hm : scaled (finRotate n) (fun V => (read V).removed 35 p) ≤ B.tax) :
    (B.lower:ℝ)/1000000000 ≤ scaled (finRotate n)
      (fun V => (B.fill h).bonus (read V) (B.level:ℝ)) := by
  have hf : (B.fill h).fits Q := fun i => (B.fill_fits h i).trans hd
  have hx := ceiling hw hp ((GBLin.AliasPack.good_iff _).mp h.2.1.1.1).1
  have he := B.fill_pos h
  have hl := B.low_le h hw hd hp
  rw [Rack.bonus_eq _ _ hf hw hp h.1]
  have ht : (B.lower:ℝ)/1000000000 ≤ (B.value p:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr (show (B.lower:ℚ)/1000000000 ≤ B.value p from hv)
  refine ht.trans ?_
  unfold value Rack.improve
  simp only [Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat,
    share_eq,←B.fill_weight h,←B.fill_amount h]
  exact sub_le_sub (sub_le_sub hl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hm he.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) he.le))
        (B.fill h).nonneg)) (mul_le_mul_of_nonneg_left hx (B.fill_nn h))

end Book

end
end Linnik2.Sequoia

end

/- SequoiaSheet11 -/
section
namespace Linnik2.Sequoia
open GBLin GBLin.Alias GoldbachLiLiuFourier
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)
variable (σ : Equiv.Perm (Fin n))
variable {S T : Finset ℕ}
open Butternut.Myrtle
open Meranti (places prime_list away_list disjoint_list)
open Redwood (core)

def sheet11 : Book := ⟨[⟨13,382,1803⟩,⟨17,278,2709⟩,⟨19,414,1405⟩,⟨23,432,1199⟩,⟨29,444,1045⟩,⟨37,455,902⟩,⟨43,309,2308⟩,⟨47,465,781⟩,⟨53,420,1208⟩,⟨59,426,1137⟩,⟨61,182,3541⟩,⟨67,433,1059⟩,⟨71,229,3069⟩,⟨73,362,1755⟩,⟨79,442,966⟩,⟨83,444,941⟩,⟨89,375,1625⟩,⟨97,381,1555⟩,⟨101,306,2296⟩,⟨103,454,837⟩,⟨107,454,835⟩,⟨109,345,1913⟩,⟨113,302,2331⟩,⟨127,303,2320⟩], 0, 958, 405767435875, 124558816⟩

theorem sane11 : sheet11.sane 11 := by decide +kernel
theorem safe11 : sheet11.profitable 11 := by decide +kernel

end
end Linnik2.Sequoia

end

/- SequoiaSheets -/
section
namespace Linnik2.Sequoia
open GBLin GBLin.Alias GoldbachLiLiuFourier
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)
variable (σ : Equiv.Perm (Fin n))
variable {S T : Finset ℕ}
open Butternut.Myrtle
open Meranti (places prime_list away_list disjoint_list)
open Redwood (core)

def sheet13 : Book := ⟨[⟨23,349,1410⟩,⟨29,189,2926⟩,⟨41,66,4107⟩,⟨43,231,2501⟩,⟨47,330,1523⟩,⟨53,274,2068⟩,⟨59,347,1339⟩,⟨67,241,2378⟩,⟨71,360,1208⟩,⟨79,265,2134⟩,⟨83,369,1110⟩,⟨89,290,1885⟩,⟨101,248,2296⟩,⟨103,166,3112⟩,⟨107,380,985⟩,⟨113,142,3343⟩,⟨127,216,2612⟩], 3, 666, 402311666610, 14851250⟩

theorem sane13 : sheet13.sane 13 := by decide +kernel
theorem safe13 : sheet13.profitable 13 := by decide +kernel

def sheet17 : Book := ⟨[⟨19,361,1505⟩,⟨23,377,1323⟩,⟨29,227,2737⟩,⟨31,202,2970⟩,⟨37,290,2104⟩,⟨41,148,3485⟩,⟨43,254,2451⟩,⟨47,359,1418⟩,⟨53,334,1655⟩,⟨59,375,1242⟩,⟨61,345,1539⟩,⟨67,383,1155⟩,⟨71,386,1118⟩,⟨73,302,1948⟩,⟨79,393,1053⟩,⟨83,395,1024⟩,⟨89,314,1821⟩,⟨97,155,3394⟩,⟨101,305,1910⟩,⟨103,406,910⟩,⟨107,407,891⟩,⟨109,218,2766⟩,⟨113,208,2869⟩,⟨127,238,2565⟩], 1, 764, 576168203774, 62006585⟩

theorem sane17 : sheet17.sane 17 := by decide +kernel
theorem safe17 : sheet17.profitable 17 := by decide +kernel

def sheet19 : Book := ⟨[⟨23,411,1466⟩,⟨29,340,2107⟩,⟨41,362,1857⟩,⟨47,389,1591⟩,⟨53,398,1487⟩,⟨59,403,1427⟩,⟨61,276,2681⟩,⟨67,87,4536⟩,⟨71,414,1313⟩,⟨79,157,3839⟩,⟨83,427,1179⟩,⟨89,215,3270⟩,⟨101,438,1060⟩,⟨103,197,3443⟩,⟨107,441,1027⟩,⟨113,266,2759⟩,⟨127,88,4524⟩], 5, 796, 107406503798, 8756629⟩

theorem sane19 : sheet19.sane 19 := by decide +kernel
theorem safe19 : sheet19.profitable 19 := by decide +kernel

def sheet31 : Book := ⟨[⟨13,400,1726⟩,⟨19,436,1291⟩,⟨23,449,1122⟩,⟨29,462,961⟩,⟨37,415,1385⟩,⟨43,324,2258⟩,⟨47,432,1194⟩,⟨53,439,1107⟩,⟨59,445,1040⟩,⟨61,301,2462⟩,⟨67,452,965⟩,⟨71,304,2419⟩,⟨73,243,3018⟩,⟨79,460,877⟩,⟨83,462,853⟩,⟨89,254,2911⟩,⟨97,400,1456⟩,⟨101,246,2986⟩,⟨103,471,756⟩,⟨107,455,908⟩,⟨109,365,1808⟩,⟨113,317,2277⟩,⟨127,106,4364⟩], 2, 956, 248597865109, 71882666⟩

theorem sane31 : sheet31.sane 31 := by decide +kernel
theorem safe31 : sheet31.profitable 31 := by decide +kernel

def sheet43 : Book := ⟨[⟨19,478,1116⟩,⟨23,492,935⟩,⟨29,104,4642⟩,⟨37,460,1165⟩,⟨41,359,2147⟩,⟨47,474,1005⟩,⟨53,480,933⟩,⟨59,485,877⟩,⟨61,487,859⟩,⟨67,490,814⟩,⟨71,166,4011⟩,⟨73,317,2516⟩,⟨79,488,828⟩,⟨83,492,787⟩,⟨89,326,2421⟩,⟨97,447,1224⟩,⟨101,500,695⟩,⟨103,500,698⟩,⟨107,502,671⟩,⟨109,417,1517⟩,⟨113,64,5011⟩], 4, 965, 172064015387, 44759454⟩

theorem sane43 : sheet43.sane 43 := by decide +kernel
theorem safe43 : sheet43.profitable 43 := by decide +kernel

def sheet73 : Book := ⟨[⟨23,332,2395⟩,⟨29,364,2057⟩,⟨41,256,3076⟩,⟨47,412,1543⟩,⟨53,421,1439⟩,⟨59,384,1798⟩,⟨61,205,3552⟩,⟨67,216,3446⟩,⟨71,406,1569⟩,⟨79,245,3154⟩,⟨83,423,1395⟩,⟨89,228,3317⟩,⟨97,123,4352⟩,⟨101,440,1215⟩,⟨103,295,2652⟩,⟨107,444,1168⟩,⟨113,286,2739⟩], 7, 831, 42868423637, 3629123⟩

theorem sane73 : sheet73.sane 73 := by decide +kernel
theorem safe73 : sheet73.profitable 73 := by decide +kernel

def sheet127 : Book := ⟨[⟨23,417,1864⟩,⟨29,62,5255⟩,⟨37,464,1341⟩,⟨41,346,2474⟩,⟨47,480,1157⟩,⟨53,487,1074⟩,⟨59,493,1009⟩,⟨61,495,988⟩,⟨67,499,936⟩,⟨71,87,4996⟩,⟨73,299,2900⟩,⟨79,450,1412⟩,⟨83,456,1346⟩,⟨89,310,2791⟩,⟨97,449,1409⟩,⟨101,476,1141⟩,⟨103,477,1127⟩,⟨107,481,1088⟩,⟨109,414,1747⟩], 6, 959, 48777536091, 9312253⟩

theorem sane127 : sheet127.sane 127 := by decide +kernel
theorem safe127 : sheet127.profitable 127 := by decide +kernel

end
end Linnik2.Sequoia

end

/- SequoiaRoster -/
section
namespace Linnik2.Sequoia
open GBLin GBLin.Alias GoldbachLiLiuFourier
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)
variable (σ : Equiv.Perm (Fin n))
variable {S T : Finset ℕ}
open Butternut.Myrtle
open Meranti (places prime_list away_list disjoint_list)
open Redwood (core)

def roster : Fin 8 → Book := ![sheet11,sheet13,sheet17,sheet19,sheet31,sheet43,sheet73,sheet127]

lemma sanity (i : Fin 8) : (roster i).sane (places i) := by
  fin_cases i
  · exact sane11
  · exact sane13
  · exact sane17
  · exact sane19
  · exact sane31
  · exact sane43
  · exact sane73
  · exact sane127

lemma profit (i : Fin 8) : (roster i).profitable (places i) := by
  fin_cases i
  · exact safe11
  · exact safe13
  · exact safe17
  · exact safe19
  · exact safe31
  · exact safe43
  · exact safe73
  · exact safe127

lemma before : ∀ i j, (roster i).rank < (roster j).rank →
    ∀ k : Fin (roster j).line.length, (((roster j).line.get k).c).Coprime (places i) := by
  decide +kernel

def prism : Plan 35 core (Fin 8) where
  item := places
  nz _ := inferInstance
  zone i := Fin (roster i).line.length
  finite _ := inferInstance
  pack i := (roster i).fill (sanity i)
  level i := ((roster i).level:ℝ)
  pos i := (roster i).fill_pos (sanity i)
  hp := prime_list.2
  hc i := (away_list i).symm
  pair := disjoint_list
  fit i := (roster i).fill_fits (sanity i)
  order i := (roster i).rank
  unique := by unfold Function.Injective; decide +kernel
  past := before

end
end Linnik2.Sequoia

end

/- SequoiaPrices -/
section
namespace Linnik2.Sequoia
open GBLin GBLin.Alias GoldbachLiLiuFourier
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)
variable (σ : Equiv.Perm (Fin n))
variable {S T : Finset ℕ}
open Butternut.Myrtle
open Meranti (places prime_list away_list disjoint_list)
open Redwood (core)

variable [NeZero n]
open Meranti
lemma under_tax (hw : Wide (3*Q) n) (hd : core ∣ Q) (i : Fin 8) :
    scaled (finRotate n) (fun V => (read V).removed 35 (places i)) ≤ (roster i).tax := by
  fin_cases i
  · change scaled (finRotate n) (fun V => (read V).removed 35 11) ≤ (sheet11.tax:ℝ)
    rw [period11.close amount11 hw (show 35*11 ∣ Q from (prime_list.2 0).trans hd)]
    norm_num [Book.tax,sheet11,normal]
  · change scaled (finRotate n) (fun V => (read V).removed 35 13) ≤ (sheet13.tax:ℝ)
    rw [period13.close amount13 hw (show 35*13 ∣ Q from (prime_list.2 1).trans hd)]
    norm_num [Book.tax,sheet13,normal]
  · change scaled (finRotate n) (fun V => (read V).removed 35 17) ≤ (sheet17.tax:ℝ)
    rw [period17.close amount17 hw (show 35*17 ∣ Q from (prime_list.2 2).trans hd)]
    norm_num [Book.tax,sheet17,normal]
  · change scaled (finRotate n) (fun V => (read V).removed 35 19) ≤ (sheet19.tax:ℝ)
    rw [period19.close amount19 hw (show 35*19 ∣ Q from (prime_list.2 3).trans hd)]
    norm_num [Book.tax,sheet19,normal]
  · change scaled (finRotate n) (fun V => (read V).removed 35 31) ≤ (sheet31.tax:ℝ)
    rw [period31.close amount31 hw (show 35*31 ∣ Q from (prime_list.2 4).trans hd)]
    norm_num [Book.tax,sheet31,normal]
  · change scaled (finRotate n) (fun V => (read V).removed 35 43) ≤ (sheet43.tax:ℝ)
    rw [period43.close amount43 hw (show 35*43 ∣ Q from (prime_list.2 5).trans hd)]
    norm_num [Book.tax,sheet43,normal]
  · change scaled (finRotate n) (fun V => (read V).removed 35 73) ≤ (sheet73.tax:ℝ)
    rw [period73.close amount73 hw (show 35*73 ∣ Q from (prime_list.2 6).trans hd)]
    norm_num [Book.tax,sheet73,normal]
  · change scaled (finRotate n) (fun V => (read V).removed 35 127) ≤ (sheet127.tax:ℝ)
    rw [period127.close amount127 hw (show 35*127 ∣ Q from (prime_list.2 7).trans hd)]
    norm_num [Book.tax,sheet127,normal]

theorem better (hw : Wide (3*Q) n) (hd : core ∣ Q) :
    0.339756776 ≤ prism.bonusSum (finRotate n) := by
  have h (i : Fin 8) : ((roster i).lower:ℝ)/1000000000 ≤
      scaled (finRotate n) (fun V => (prism.pack i).bonus (read V) (prism.level i)) :=
    (roster i).assign (sanity i) hw hd (((right 35 _).trans (prime_list.2 i)).trans hd)
      (profit i) (under_tax hw hd i)
  refine le_trans ?_ (sum_le_sum (s:=univ) (fun i _ => h i))
  rw [←sum_div,←Nat.cast_sum,show (∑ i, (roster i).lower) = 339756776 from by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    decide +kernel]
  norm_num

end
end Linnik2.Sequoia

end

/- SequoiaResult -/
section
namespace Linnik2.Sequoia
open GBLin GBLin.Alias GoldbachLiLiuFourier
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)
variable (σ : Equiv.Perm (Fin n))
variable {S T : Finset ℕ}
open Butternut.Myrtle
open Meranti (places prime_list away_list disjoint_list)
open Redwood (core)

open Meranti
variable [NeZero n]

lemma cut (hw : Wide (3*Q) n) (hd : core ∣ Q) :
    0.00528752 ≤ Caper.gain^2/512 * (prism.offSum (finRotate n) +
      prism.bonusSum (finRotate n)) := by
  have h₁ := saving hw hd
  change 0.004521016 ≤ Caper.gain^2 / 512 * prism.offSum (finRotate n) at h₁
  rw [mul_add]
  refine le_trans ?_ (add_le_add h₁ (mul_le_mul_of_nonneg_left
    (better hw hd) (by positivity : 0 ≤ Caper.gain^2/512)))
  norm_num [Caper.gain]

theorem expense_bound (hw : Wide (3*Q) n) (hd : core ∣ Q) : expense Q n ≤ 0.04909169 := by
  have h₀ := Butternut.Myrtle.upper hw
  have e := prism.smooth (finRotate n) hw hd prime_list.1
  have ha := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ Caper.gain^2/512)
  have h := mul_le_mul scale_floor (cut hw hd) (by norm_num) (by unfold Kiln.cost; positivity)
  unfold expense
  exact ha.trans (by linarith only [h₀,h])

end
end Linnik2.Sequoia

end

/- MadroneTerms -/
section
namespace Linnik2.Madrone
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Caper (gain window)
open Redwood (core newWindow ValidPrice volume)
variable {n Q d : ℕ} [NeZero Q] [NeZero d]
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : Plot) (a : (ZMod d)ˣ) (b : (ZMod 35)ˣ)
variable (W : Point n)

def base := gain * avg4 W
def wall (i : Fin n) := gain * Caper.star W i - 4 * base W
def root (i : Fin n) := Mint.score (Caper.clockKey b.val) (time 12 i)
def linear := (𝔼 i, root b i * (wall W i - root b i)) / 0.27542
def residual (A : Point n) := Redwood.cost W A - Redwood.cost (window b) A
def square := gain^2/512 * Locust.scaled (finRotate n) (fun A => residual b W A^2)
def amount := 0.81661 * base W + square b W + 0.042 * linear b W

lemma wall_mean (i : Fin n) :
    (𝔼 t, wall (newWindow w n a t) i) = Caper.firstMarginal a i := by
  unfold wall base newWindow Caper.firstMarginal Caper.total
  rw [expect_sub_distrib,←mul_expect,←mul_expect,←mul_expect,Redwood.layer_mean]
  congr 2
  unfold Caper.star
  rw [←mul_expect,expect_comm]
  refine congrArg (2 * ·) (expect_congr rfl fun j _ => ?_)
  rw [expect_comm]
  refine expect_congr rfl fun k _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun l _ => ?_
  simp only [Redwood.layer,expect_add_distrib,←mul_expect,Redwood.diluted_one,mul_one]

end
end Linnik2.Madrone

end

/- MadroneAverage -/
section
namespace Linnik2.Madrone
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Caper (gain window)
open Redwood (core newWindow ValidPrice volume)
variable {n Q d : ℕ} [NeZero Q] [NeZero d]
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : Plot) (a : (ZMod d)ˣ) (b : (ZMod 35)ˣ)
variable (W : Point n)

lemma mean_linear (hd : 35 ∣ d) :
    (𝔼 t, linear (ZMod.unitsMap hd a) (newWindow w n a t)) =
      (𝔼 i : Fin n, Caper.frame hd a i * Caper.excess hd a i) / 0.27542 := by
  unfold linear
  rw [←expect_div,expect_comm]
  refine congrArg (· / (0.27542:ℝ)) (expect_congr rfl fun i _ => ?_)
  rw [←mul_expect,expect_sub_distrib,expect_const univ_nonempty,wall_mean]
  rfl

open Meranti (prime_list)
def small (a : (ZMod core)ˣ) := ZMod.unitsMap prime_list.1 a

lemma average_square (Q n : ℕ) [NeZero Q] :
    (𝔼 a : (ZMod core)ˣ, 𝔼 t, square (small a) (newWindow (Redwood.extras Q core) n a t)) =
      Meranti.expense Q n := by
  simp only [square,←mul_expect]
  rfl

variable [NeZero n]

theorem average_linear (h : Wide (3*core) n) (hn : 2520 ∣ n) :
    (𝔼 a : (ZMod core)ˣ, 𝔼 t, linear (small a) (newWindow w n a t)) ≤ 0.024195 := by
  have ht := (Caper.board h prime_list.1 (Redwood.has_pack Redwood.core_full) hn).2
  simp only [small,mean_linear,←expect_div]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.27542),mul_comm (0.024195:ℝ)]
  exact ht

end
end Linnik2.Madrone

end

/- MadronePrice -/
section
namespace Linnik2.Madrone
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Caper (gain window)
open Redwood (core newWindow ValidPrice volume)
variable {n Q d : ℕ} [NeZero Q] [NeZero d]
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : Plot) (a : (ZMod d)ˣ) (b : (ZMod 35)ˣ)
variable (W : Point n)

variable [NeZero n]

lemma arithmetic {B L S : ℝ} (hB : 0.992822 ≤ B)
    (hL : L ≤ 0.024195) (hS : S ≤ 0.04909169) :
    0.81661*B+S+0.042*L ≤ 0.8670972*B := by
  linarith only [hB,hL,hS]

theorem average (hw : Wide (3*Q) n) (hd : core ∣ Q) (hn : 2520 ∣ n) :
    (𝔼 a : (ZMod core)ˣ, 𝔼 t, amount (small a)
      (newWindow (Redwood.extras Q core) n a t)) ≤ 0.8670972 * (gain * volume n core) := by
  have h := Redwood.subwide hw (Nat.mul_dvd_mul_left 3 hd)
  have h₁ := Redwood.scaled_floor h Redwood.core_full hn
  have h₂ := average_linear (Redwood.extras Q core) h hn
  have h₃ := Sequoia.expense_bound hw hd
  simp only [amount,base,expect_add_distrib,←mul_expect,average_square,Redwood.new_mass]
  exact arithmetic h₁ h₂ h₃

theorem reserve (hw : Wide (3*Q) n) (hd : core ∣ Q) (hn : 2520 ∣ n)
    (hp : ∀ a : (ZMod core)ˣ, ∀ t, let W := newWindow (Redwood.extras Q core) n a t
        ValidPrice W (amount (small a) W / gain)) {ε : ℝ} (he : 0 ≤ ε) :
    Redwood.Reserve (Redwood.extras Q core) n core 0.8670972 ε := by
  refine ⟨fun a t => amount (small a) (newWindow (Redwood.extras Q core) n a t)/gain,
    hp,le_add_of_le_of_nonneg ?_ he⟩
  simp only [←expect_div]
  rw [div_le_iff₀ (by norm_num [gain] : 0 < gain),mul_assoc,mul_comm (volume n core)]
  exact average hw hd hn

end
end Linnik2.Madrone

end

/- MadroneRows -/
section
namespace Linnik2.Madrone
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Caper (gain window)
open Redwood (core newWindow ValidPrice volume)
variable {n Q d : ℕ} [NeZero Q] [NeZero d]
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : Plot) (a : (ZMod d)ˣ) (b : (ZMod 35)ˣ)
variable (W : Point n)

structure Regular : Prop where
  nn : ∀ i j k l, 0 ≤ W i j k l
  left : ∀ i j k l, W j i k l = W i j k l
  right : ∀ i j k l, W i j l k = W i j k l

lemma actual (n : ℕ) (t : w.Space) : Regular (newWindow w n a t) where
  nn i j k l := mul_nonneg (Redwood.window_nn ..) (Redwood.diluted_nn ..)
  left i j k l := by
    simp only [newWindow,Redwood.layer,Redwood.drift,Caper.window_left a i j,
      Caper.disp,add_comm (spark j) (spark i)]
  right i j k l := by
    simp only [newWindow,Redwood.layer,Redwood.drift,Caper.window_right a i j k l,
      Caper.disp,sub_right_comm _ (spark l) (spark k)]

def Schedule := ∀ (n : ℕ) [NeZero n], 2520 ∣ n → ∀ (b : (ZMod 35)ˣ) (W : Point n),
    Regular W → ValidPrice W (amount b W / gain)

open Blue Kiln Blue.Lathe Filter
theorem Schedule.bound (H : Schedule) : Redwood.Bound core 0.8670972 := by
  intro ε hε
  filter_upwards [eventually_ge_atTop core,eventually_ge_atTop 2520] with q hq hn
  intro Q _ s
  have hw := Weave.wide s
  have hz := Redwood.divides Redwood.core_std hq s
  have hh := Nat.dvd_factorial (by decide : 0 < 2520) hn
  exact reserve hw hz hh (fun b t => H _ hh _ _ (actual _ _ _ t)) hε.le

end
end Linnik2.Madrone

end

/- MadroneConditional -/
section
namespace Linnik2.Madrone
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Caper (gain window)
open Redwood (core newWindow ValidPrice volume)
variable {n Q d : ℕ} [NeZero Q] [NeZero d]
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : Plot) (a : (ZMod d)ˣ) (b : (ZMod 35)ˣ)
variable (W : Point n)

theorem Schedule.frozen (h : Schedule) :
(
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let R := fun N h : ℕ => ∑ p ∈ Finset.Icc 1 (N-h), w p * w (p+h)
    let twin := fun p : ℕ =>
      if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
    let singular := fun h : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let h := fun d : ℕ × ℕ => (d.1-d.2)+(d.2-d.1)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D := ((Finset.Icc 1 L).powersetCard 2).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)
      let H := (D.product D).filter (fun d => d.1 ≠ d.2 ∧ h d % 3 ≠ 0)
      (∑ d ∈ H, R N (h d)) ≤ (15/8 : ℝ)*(N : ℝ)*(∑ d ∈ H, singular (h d))
) :=
  Redwood.goal h.bound

end
end Linnik2.Madrone

end

/- MadroneAtom -/
section
namespace Linnik2.Madrone
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Caper (gain window)
open Redwood (core newWindow ValidPrice volume)
variable {n Q d : ℕ} [NeZero Q] [NeZero d]
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : Plot) (a : (ZMod d)ˣ) (b : (ZMod 35)ˣ)
variable (W : Point n)

open Locust
open scoped NNRat
variable (L : Point n →ₗ[ℝ] ℝ)
variable {f g : Row n} (σ : Equiv.Perm (Fin n))
open Redwood (cost slice)
open Heron (Pack)

def priced : Point n →ₗ[ℝ] ℝ where
  toFun := cost W
  map_add' A B := by
    simp only [cost,avg4,Pi.add_apply,add_mul,expect_add_distrib]
  map_smul' c A := by
    simp only [cost,avg4,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,mul_expect]

def panel (c : ℝ) := (c*gain) • (priced W - priced (window b))

lemma panel_eq (c : ℝ) (A : Point n) :
    panel b W c A = c*gain*residual b W A := rfl

lemma reconstruct (hf : (𝔼 i, f i) = 0) :
    (𝔼 i, f i • atom i) = f := by
  funext j
  simp only [expect_apply,Pi.smul_apply,smul_eq_mul,atom,mul_sub,mul_one,expect_sub_distrib,
    hf,sub_zero,mul_ite,mul_zero]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.zero_le j.val |>.trans_lt j.isLt)
  simp [expect_eq_sum_div_card,hn]

lemma extract (T : Row n →ₗ[ℝ] ℝ) (hf : (𝔼 i, f i) = 0) :
    (𝔼 i, T (atom i) * f i) = T f := by
  have h := congrArg T (reconstruct hf)
  have e : T (𝔼 i, f i • atom i) = 𝔼 i, T (f i • atom i) :=
    map_expect (T.restrictScalars ℚ≥0) _ _
  simpa only [e,map_smul,smul_eq_mul,mul_comm (f _)] using h

end
end Linnik2.Madrone

end

/- MadroneAxis -/
section
namespace Linnik2.Madrone
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Caper (gain window)
open Redwood (core newWindow ValidPrice volume)
variable {n Q d : ℕ} [NeZero Q] [NeZero d]
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : Plot) (a : (ZMod d)ˣ) (b : (ZMod 35)ˣ)
variable (W : Point n)

open Locust
open scoped NNRat
variable (L : Point n →ₗ[ℝ] ℝ)
variable {f g : Row n} (σ : Equiv.Perm (Fin n))
open Redwood (cost slice)
open Heron (Pack)

lemma evaluate2 (hf : (𝔼 i, f i) = 0) :
    Balsam.quad (fun p => L (probe2 p.1 p.2)) f = L (sym f f 1 1) := by
  have e (i : Fin n) : (𝔼 j, L (probe2 i j) * f j) = L (sym (atom i) f 1 1) :=
    extract (L.comp (axis2 (atom i) 1)) hf
  unfold Balsam.quad Balsam.dot Balsam.prod
  rw [←univ_product_univ,expect_product]
  refine Eq.trans ?_ (extract (L.comp (axis1 f 1)) hf)
  apply expect_congr rfl
  intro i _
  change (𝔼 j, L (probe2 i j)*(f i*f j)) = L (sym (atom i) f 1 1)*f i
  rw [←e,expect_mul]
  simp only [mul_comm (f i),mul_assoc]

lemma evaluate3 (hf : (𝔼 i, f i) = 0) :
    Balsam.cube (fun p => L (probe3 p.1.1 p.1.2 p.2)) f = L (sym f f f 1) := by
  have e (i j : Fin n) : (𝔼 k, L (probe3 i j k) * f k) = L (sym (atom i) (atom j) f 1) :=
    extract (L.comp (axis3 (atom i) (atom j))) hf
  have h (i : Fin n) :
      (𝔼 j, L (sym (atom i) (atom j) f 1) * f j) = L (sym (atom i) f f 1) :=
    extract (L.comp (axis2 (atom i) f)) hf
  unfold Balsam.cube Balsam.dot Balsam.prod
  rw [←univ_product_univ,expect_product,←univ_product_univ,expect_product]
  refine Eq.trans ?_ (extract (L.comp (axis1 f f)) hf)
  apply expect_congr rfl
  intro i _
  change (𝔼 j, 𝔼 k, L (probe3 i j k)*(f i*f j*f k)) = L (sym (atom i) f f 1)*f i
  rw [←h,expect_mul]
  refine expect_congr rfl fun j _ => ?_
  rw [←e,expect_mul,expect_mul]
  refine expect_congr rfl fun k _ => ?_
  ring

end
end Linnik2.Madrone

end

/- MadroneSwitch -/
section
namespace Linnik2.Madrone
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Caper (gain window)
open Redwood (core newWindow ValidPrice volume)
variable {n Q d : ℕ} [NeZero Q] [NeZero d]
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : Plot) (a : (ZMod d)ˣ) (b : (ZMod 35)ˣ)
variable (W : Point n)

open Locust
open scoped NNRat
variable (L : Point n →ₗ[ℝ] ℝ)
variable {f g : Row n} (σ : Equiv.Perm (Fin n))
open Redwood (cost slice)
open Heron (Pack)

def flip1 (A : Point n) : Point n := fun i j k l => A j i k l
def flip2 (A : Point n) : Point n := fun i j k l => A i j l k

variable {W} (hW : Regular W)
include hW

lemma left_cost (A : Point n) : priced W (flip1 A) = priced W A := by
  change cost W (flip1 A) = cost W A
  unfold cost avg4
  rw [expect_comm]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => expect_congr rfl fun k _ =>
    expect_congr rfl fun l _ => ?_
  exact congrArg (A i j k l * ·) (hW.left i j k l)

lemma right_cost (A : Point n) : priced W (flip2 A) = priced W A := by
  change cost W (flip2 A) = cost W A
  unfold cost avg4
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun k _ => expect_congr rfl fun l _ => ?_
  exact congrArg (A i j k l * ·) (hW.right i j k l)

lemma balanced (A B : Point n)
    (h : ∀ i j k l, A i j k l + A j i k l + A i j l k + A j i l k = 4*B i j k l) :
    cost W A = cost W B := by
  have he : A + flip1 A + flip2 A + flip2 (flip1 A) = (4:ℝ) • B := by
    funext i j k l
    exact h i j k l
  have e := congrArg (priced W) he
  simp only [map_add,map_smul,smul_eq_mul,right_cost hW,left_cost hW] at e
  change priced W A = priced W B
  linarith only [e]

end
end Linnik2.Madrone

end

/- MadroneSample -/
section
namespace Linnik2.Madrone
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Caper (gain window)
open Redwood (core newWindow ValidPrice volume)
variable {n Q d : ℕ} [NeZero Q] [NeZero d]
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : Plot) (a : (ZMod d)ˣ) (b : (ZMod 35)ˣ)
variable (W : Point n)

open Locust
open scoped NNRat
variable (L : Point n →ₗ[ℝ] ℝ)
variable {f g : Row n} (σ : Equiv.Perm (Fin n))
open Redwood (cost)
open Heron (Pack)

lemma plain_cost : cost W 1 = avg4 W := by
  simp only [cost,Pi.one_apply,one_mul]

lemma basic : gain * cost W (probe0 n) = base W := by
  have h : probe0 n = 1 := by
    funext i j k l
    norm_num [probe0,sym,tensor]
  rw [h,plain_cost,base]

lemma keyed : Regular (window (n:=n) b) :=
  ⟨Redwood.window_nn b,Caper.window_left b,Caper.window_right b⟩

variable {W} (hW : Regular W)
include hW

lemma at_one (f : Row n) :
    cost W (sym f 1 1 1) = cost W (Redwood.slice f Pack.one) := by
  refine balanced hW _ _ (fun i j k l => ?_)
  simp only [sym,tensor,Pi.one_apply,Redwood.slice,Briar.gather,Pack.one]
  ring

lemma at_two (f : Row n) :
    cost W (sym f f 1 1) = cost W (Redwood.slice f Pack.two) := by
  refine balanced hW _ _ (fun i j k l => ?_)
  simp only [sym,tensor,Pi.one_apply,Redwood.slice,Briar.gather,Pack.two]
  ring

lemma at_three (f : Row n) :
    cost W (sym f f f 1) = cost W (Redwood.slice f Pack.three) := by
  refine balanced hW _ _ (fun i j k l => ?_)
  simp only [sym,tensor,Pi.one_apply,Redwood.slice,Briar.gather,Pack.three]
  ring

end
end Linnik2.Madrone

end

/- MadroneWall -/
section
namespace Linnik2.Madrone
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Caper (gain window)
open Redwood (core newWindow ValidPrice volume)
variable {n Q d : ℕ} [NeZero Q] [NeZero d]
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : Plot) (a : (ZMod d)ˣ) (b : (ZMod 35)ˣ)
variable (W : Point n)

open Locust
open scoped NNRat
variable (L : Point n →ₗ[ℝ] ℝ)
variable {f g : Row n} (σ : Equiv.Perm (Fin n))
open Redwood (cost)
open Heron (Pack)

lemma first_cost (f : Row n) :
    4 * cost W (sym f 1 1 1) = 𝔼 i, Caper.star W i * f i := by
  have h (i j k l : Fin n) :
      4 * (sym f 1 1 1 i j k l * W i j k l) =
      2 * (W i j k l * f i + W i j k l * f k) := by
    simp only [sym,tensor,Pi.one_apply]
    ring
  have u := Caper.reflect_avg (fun i j k l => W i j k l * f k)
  unfold avg4 at u
  simp only [cost,avg4,Caper.star,mul_expect,expect_mul,h,mul_assoc,add_mul]
  simp only [←mul_expect,expect_add_distrib]
  rw [u]

lemma sample (g : Row n) (i : Fin n) :
    (𝔼 j, g j * atom i j) = g i - 𝔼 j, g j := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt)
  simp only [atom,mul_sub,mul_ite,mul_zero,mul_one,expect_sub_distrib]
  simp [expect_eq_sum_div_card,hn]

lemma wall_cost (i : Fin n) :
    4 * gain * cost W (probe1 i) = wall W i := by
  rw [probe1,mul_comm 4,mul_assoc,first_cost,sample,Caper.star_total,wall,base]
  ring

lemma level [NeZero n] (hn : 12 ∣ n) (i : Fin n) :
    wall (window b) i = root b i := by
  change gain * Caper.star (window b) i - 4 * Caper.total n b = _
  rw [Caper.star35 hn,Caper.total35 hn,root]
  ring

end
end Linnik2.Madrone

end

/- MadroneWeights -/
section
namespace Linnik2.Madrone
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Caper (gain window)
open Redwood (core newWindow ValidPrice volume)
variable {n Q d : ℕ} [NeZero Q] [NeZero d]
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : Plot) (a : (ZMod d)ˣ) (b : (ZMod 35)ˣ)
variable (W : Point n)

open Locust
open scoped NNRat
variable (L : Point n →ₗ[ℝ] ℝ)
variable {f g : Row n} (σ : Equiv.Perm (Fin n))
open Redwood (cost)
open Heron (Pack)

open Balsam (dot)

def bin : Balsam.Q n := fun p => panel b W 6 (probe2 p.1 p.2)
def tri : Balsam.C n := fun p => panel b W 4 (probe3 p.1.1 p.1.2 p.2)
def gap : Row n := fun i => wall W i - root b i

lemma pair_eq (i j : Fin n) :
    Tamarack.pair σ (bin b W) (i,j) = 6*gain*residual b W (soft2 σ i j) :=
  (Locust.soft_two σ (panel b W 6) i j).symm

lemma triple_eq (i j k : Fin n) :
    Tamarack.triple σ (tri b W) ((i,j),k) = 4*gain*residual b W (soft3 σ i j k) :=
  (Locust.soft_three σ (panel b W 4) i j k).symm

variable [NeZero n]
lemma zero_eq (hn : 12 ∣ n) : base W - 1 = gain * residual b W (probe0 n) := by
  rw [residual,mul_sub,basic,basic]
  exact congrArg (base W - ·) (Caper.total35 hn b).symm

lemma gap_eq (hn : 12 ∣ n) (i : Fin n) :
    gap b W i = 4*gain*residual b W (probe1 i) := by
  rw [residual,mul_sub,wall_cost,wall_cost,level b hn]
  rfl

end
end Linnik2.Madrone

end

/- MadroneCharge -/
section
namespace Linnik2.Madrone
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Caper (gain window)
open Redwood (core newWindow ValidPrice volume)
variable {n Q d : ℕ} [NeZero Q] [NeZero d]
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : Plot) (a : (ZMod d)ˣ) (b : (ZMod 35)ˣ)
variable (W : Point n)

open Locust
open scoped NNRat
variable (L : Point n →ₗ[ℝ] ℝ)
variable {f g : Row n} (σ : Equiv.Perm (Fin n))
open Redwood (cost)
open Heron (Pack)
open Balsam (dot dot_self dot_nonneg)
open Tamarack (pair triple)
variable [NeZero n]

def highCost (B : Balsam.Q n) (C : Balsam.C n) :=
  (36 * dot B B + 78 * dot (pair σ B) (pair σ B) +
    5 * dot C C + 12 * dot (triple σ C) (triple σ C))/512

def restCost := highCost (finRotate n) (bin b W) (tri b W)

lemma squared (hn : 12 ∣ n) :
    square b W = (352*(base W-1)^2 + 136*dot (gap b W) (gap b W))/512 + restCost b W := by
  simp only [square,scaled,restCost,highCost,dot_self,←univ_product_univ,expect_product,
    pair_eq,triple_eq,zero_eq b W hn,gap_eq b W hn,bin,tri,panel_eq,mul_pow,←mul_expect]
  ring

omit [NeZero n] in
lemma rest_nn : 0 ≤ restCost b W := by
  simp only [restCost,highCost,dot_self]
  positivity

end
end Linnik2.Madrone

end

/- MadronePieces -/
section
namespace Linnik2.Madrone
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
open GBLin GBLin.Alias Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Briar (Point)
open Cinnamon (avg4 time)
open Caper (gain window)
open Redwood (core newWindow ValidPrice volume)
variable {n Q d : ℕ} [NeZero Q] [NeZero d]
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : Plot) (a : (ZMod d)ˣ) (b : (ZMod 35)ˣ)
variable (W : Point n)

open Locust
open scoped NNRat
variable (L : Point n →ₗ[ℝ] ℝ)
variable {f g : Row n} (σ : Equiv.Perm (Fin n))
open Redwood (cost)
open Heron (Pack)
open Blue Finch.Gannet.Canopy
open Mulberry (centre)
open Briar (gather displaced)
open Larch (sqv bend rise fourPay threePay extraPay plusPay pick)
variable (u : Row n)

def tilt (f : Row n) := 𝔼 i, wall W i * f i
def two (f : Row n) := gain * (6 * cost W (Redwood.slice f Pack.two))
def three (f : Row n) := gain * (4 * cost W (Redwood.slice f Pack.three))

lemma two_old (f : Row n) : two (window b) f = Larch.bin (window b) f := by
  have h : Nat.Coprime 3 35 := by decide
  rw [two,Redwood.cost_eq h,←Larch.second_eq h,←Briar.second_mean]
  rfl

lemma three_old (f : Row n) : three (window b) f = Larch.tri (window b) f := by
  have h : Nat.Coprime 3 35 := by decide
  rw [three,Redwood.cost_eq h,←Larch.third_eq h,←Briar.third_mean]
  rfl

variable {W}
lemma two_eq (hW : Regular W) (hf : (𝔼 i, f i) = 0) :
    two W f = Larch.bin (window b) f + Balsam.quad (bin b W) f := by
  unfold bin
  rw [evaluate2 (panel b W 6) hf,panel_eq,residual,at_two hW,at_two (keyed b),←two_old,two,two]
  ring

lemma three_eq (hW : Regular W) (hf : (𝔼 i, f i) = 0) :
    three W f = Larch.tri (window b) f + Balsam.cube (tri b W) f := by
  unfold tri
  rw [evaluate3 (panel b W 4) hf,panel_eq,residual,at_three hW,at_three (keyed b),←three_old,three,three]
  ring

end
end Linnik2.Madrone

end
