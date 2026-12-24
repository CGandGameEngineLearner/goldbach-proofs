import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.CycloCoeffs
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.CycloIndex

namespace M25.Cyclo
noncomputable section

theorem filter_res {x y : ℤ} {w : O} {e : Fin 2} {j k : Fin 5}
    (hx : ¬ 5 ∣ x)
    (h : (x : O) + ξ*y = (1-ξ)^e.val * ξ^j.val * (1+ξ)^k.val * w^5) :
    (e = 0 ∧ j = 0 ∧ k = 0 ∧ 5 ∣ y) ∨
    (e = 0 ∧ j = 0 ∧ k = 1 ∧ 5 ∣ x-y) ∨
    (e = 1 ∧ j = 0 ∧ k = 0) := by
  obtain ⟨r,ha,hb,hc,hd⟩ := rep_dvd h
  have hr : ¬5 ∣ r := fun ht => hx (by
    have hv := dvd_mul_of_dvd_left ht (rep e j k).a
    convert dvd_add ha hv using 1
    ring)
  have hp : Prime (5:ℤ) := by norm_num
  have hm := rep_test e j k ⟨(hp.dvd_or_dvd hc).resolve_left hr,
    (hp.dvd_or_dvd hd).resolve_left hr⟩
  unfold good at hm
  rcases hm with ⟨he,hj,hk⟩ | ⟨he,hj,hk⟩ | ⟨he,hj,hk⟩ | ⟨he,hj,hk⟩
  · left
    refine ⟨Fin.ext he,Fin.ext hj,Fin.ext hk,?_⟩
    have ht : (rep e j k).b = 0 := by rw [he,hj,hk];rfl
    simpa only [ht,mul_zero,sub_zero] using hb
  · have ht : (rep e j k).a = 0 := by rw [he,hj,hk];rfl
    exact (hx (by simpa only [ht,mul_zero,sub_zero] using ha)).elim
  · right; left
    refine ⟨Fin.ext he,Fin.ext hj,Fin.ext hk,?_⟩
    have ht : (rep e j k).b = (rep e j k).a := by rw [he,hj,hk];rfl
    rw [ht] at hb
    convert dvd_sub ha hb using 1
    ring
  · exact Or.inr (Or.inr ⟨Fin.ext he,Fin.ext hj,Fin.ext hk⟩)

def tag (n : Fin 5 × Fin 5) : Oˣ := rootU^n.1.val * plusU^n.2.val

def cls (n : Fin 5 × Fin 5) : Quint := ↑(tag n)

theorem cls_one {n : Fin 5 × Fin 5} (h : cls n = 1) : n = (0,0) := by
  obtain ⟨b,hb⟩ := (QuotientGroup.eq_one_iff (tag n)).mp h
  change b^5 = tag n at hb
  have he : (↑(1:ℤ) : O) + ξ*↑(0:ℤ) = (1-ξ)^(0:Fin 2).val * ξ^n.1.val *
      (1+ξ)^n.2.val * (((b⁻¹:Oˣ):O))^5 := by
    have ha : tag n * (b⁻¹)^5 = 1 := by rw [← hb, inv_pow, mul_inv_cancel]
    have hh := congrArg (fun v : Oˣ => (v:O)) ha
    simp only [tag, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one] at hh
    norm_num
    exact hh.symm
  rcases filter_res (by decide : ¬(5:ℤ) ∣ 1) he with ⟨_,h1,h2,_⟩|⟨_,_,_,hdiv⟩|⟨h0,_⟩
  · exact Prod.ext h1 h2
  · norm_num at hdiv
  · exact absurd h0 (by decide)

private theorem mod_exp (u : Oˣ) (n : ℕ) : (u : Quint)^n = (u : Quint)^(n % 5) := by
  have hu : (u : Quint)^5 = 1 := by
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩
  conv_lhs => rw [← Nat.mod_add_div n 5]
  rw [pow_add, pow_mul, hu, one_pow, mul_one]

theorem cls_add (m n : Fin 5 × Fin 5) : cls (m+n) = cls m * cls n := by
  simp only [cls, tag, Prod.fst_add, Prod.snd_add, Fin.val_add,
    QuotientGroup.mk_mul, QuotientGroup.mk_pow]
  rw [← mod_exp, ← mod_exp, pow_add, pow_add]
  exact congrArg (fun z : Oˣ => (z : Quint)) (mul_mul_mul_comm
    (rootU^m.1.val) (rootU^n.1.val) (plusU^m.2.val) (plusU^n.2.val))

theorem cls_inj : Function.Injective cls := by
  intro m n h
  apply sub_eq_zero.mp
  apply cls_one
  rw [sub_eq_add_neg, cls_add, h, ← cls_add, add_neg_cancel]
  change ((rootU^0 * plusU^0 : Oˣ) : Quint) = 1
  rw [pow_zero, pow_zero, one_mul]
  rfl

theorem class_normal (u : Oˣ) :
    ∃ (j k : Fin 5) (z : O), (u:O) = ξ^j.val * (1+ξ)^k.val * z^5 := by
  classical
  haveI : Finite Quint := Nat.finite_of_card_ne_zero (by rw [quint_card]; decide)
  letI : Fintype Quint := Fintype.ofFinite _
  have hb : Function.Bijective cls := by
    apply (Fintype.bijective_iff_injective_and_card cls).mpr
    exact ⟨cls_inj, by rw [← Nat.card_eq_fintype_card (α := Quint),quint_card];simp⟩
  obtain ⟨n,h⟩ := hb.2 ↑u
  obtain ⟨b,he⟩ := QuotientGroup.eq.mp h
  change b^5 = (tag n)⁻¹*u at he
  have heq : u = tag n * b^5 := by rw [he, mul_inv_cancel_left]
  refine ⟨n.1,n.2,(b:O),?_⟩
  rw [heq, tag, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  rfl

end
end M25.Cyclo
