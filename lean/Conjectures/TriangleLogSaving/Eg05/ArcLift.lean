import Conjectures.TriangleLogSaving.Eg05.Arc
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05.Fourier

variable {K L Q N : ℕ} [NeZero L]

omit [NeZero L] in
lemma major_mono {Q' N' : ℕ} {t : ZMod L} (h : Major Q N t)
    (hQ : Q ≤ Q') (hN : N' ≤ N) : Major Q' N' t := by
  obtain ⟨u,hu,z,hz,h⟩ := h
  exact ⟨u,hu.trans hQ,z,(Nat.mul_le_mul_left _ hN).trans hz,h⟩

lemma major_divisor {m : ℕ} {t : ZMod L} (hm : 0 < m) (hL : ∀ q, 0 < q → q ≤ Q → m*q ∣ L)
    (h : Major Q N ((m:ZMod L)*t)) : Major (m*Q) (m*N) t := by
  obtain ⟨u,hu,z,hz,ht⟩ := h
  let q := addOrderOf u
  have hq : 0 < q := addOrderOf_pos _
  have e : (((m*q : ℕ) : ZMod L)*t) = (q : ZMod L)*z := by
    rw [Nat.cast_mul,mul_comm (m:ZMod L),mul_assoc,ht,mul_add]
    rw [show (q : ZMod L)*u = 0 from order_test.mp (dvd_refl _),zero_add]
  have hd : (m:ℤ) ∣ z := by
    have h0 : ((↑(m*q : ℕ) * (t.val:ℤ) - (q:ℤ)*z : ℤ) : ZMod L) = 0 := by
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast,ZMod.natCast_zmod_val,e,sub_self]
    have hqz : ((m*q : ℕ):ℤ) ∣ (q:ℤ)*z :=
      (dvd_sub_right (dvd_mul_right _ (t.val:ℤ))).mp ((Int.natCast_dvd_natCast.mpr
        (hL q hq hu)).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0))
    rw [Nat.cast_mul, mul_comm (m:ℤ)] at hqz
    exact (mul_dvd_mul_iff_left (by omega : (q:ℤ) ≠ 0)).mp hqz
  obtain ⟨a,rfl⟩ := hd
  refine ⟨t-a, (Nat.le_of_dvd (Nat.mul_pos hm hq) (order_test.mpr ?_)).trans
    (Nat.mul_le_mul_left _ hu), a, ?_, by ring⟩
  · rw [mul_sub,e,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]; ring
  · rw [Int.natAbs_mul,Int.natAbs_natCast] at hz
    rwa [← mul_assoc,mul_comm a.natAbs]

variable [NeZero K]

lemma major_reduce {t : ZMod (K*L)} (h : Major Q (K*N) t) :
    Major Q N (reduce t) := by
  obtain ⟨u,hu,z,hz,rfl⟩ := h
  let f := ZMod.castHom (dvd_mul_left L K) (ZMod L)
  refine ⟨f u,?_,z,?_,by simp [reduce,f]⟩
  · refine (Nat.le_of_dvd (addOrderOf_pos u) (order_test.mpr ?_)).trans hu
    rw [← map_natCast f,← map_mul,order_test.mp (dvd_refl _), map_zero]
  · rw [mul_left_comm] at hz
    exact Nat.le_of_mul_le_mul_left hz (NeZero.pos K)

lemma major_lift {t : ZMod (K*L)} (h : Major Q N (reduce t)) :
    Major (K*Q) (K*N) t := by
  obtain ⟨u,hu,z,hz,ht⟩ := h
  let f := ZMod.castHom (dvd_mul_left L K) (ZMod L)
  have hf : f (t-(z:ZMod (K*L))) = u := by
    rw [map_sub,map_intCast,show f t = u+z from ht,add_sub_cancel_right]
  have h0 (v : ZMod (K*L)) (hv : f v = 0) : (K:ZMod (K*L))*v = 0 := by
    have hd : L ∣ v.val := by
      rw [← ZMod.natCast_eq_zero_iff,← map_natCast f,ZMod.natCast_zmod_val,hv]
    have := Nat.mul_dvd_mul_left K hd
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val] at this
    exact this
  refine ⟨t-z,?_,z,by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hz,by ring⟩
  apply le_trans _ (Nat.mul_le_mul_left K hu)
  apply Nat.le_of_dvd (Nat.mul_pos (NeZero.pos K) (addOrderOf_pos u))
  rw [order_test,Nat.cast_mul,mul_assoc]
  apply h0
  rw [map_mul,map_natCast,hf,order_test.mp (dvd_refl _)]

omit [NeZero K] in
lemma offset_unique {m : ℕ} (hm : 0 < m) (hs : 2*m*Q^2 < N)
    {u v : ZMod L} (hu : addOrderOf u ≤ Q) (hv : addOrderOf v ≤ Q)
    {z w : ℤ} (hz : z.natAbs*N ≤ L) (hw : w.natAbs*N ≤ L)
    (he : (m:ZMod L)*(u+z) = m*(v+w)) : z = w := by
  let q := addOrderOf u * addOrderOf v
  have hq : 0 < q := Nat.mul_pos (addOrderOf_pos _) (addOrderOf_pos _)
  have hq' : q ≤ Q^2 := (Nat.mul_le_mul hu hv).trans_eq (sq Q).symm
  have hd : (q:ZMod L) * (u-v) = 0 := order_test.mp (order_diff (dvd_refl _) (dvd_refl _))
  have h0 : ((((m*q : ℕ) : ℤ)*(z-w):ℤ):ZMod L) = 0 := by
    push_cast
    linear_combination (q:ZMod L)*he - (m:ZMod L)*hd
  have h1 : (((m*q:ℕ):ℤ)*(z-w)).natAbs < L := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    refine Nat.lt_of_mul_lt_mul_right (a := N) ?_
    calc
      _ ≤ m*Q^2*(z.natAbs+w.natAbs)*N :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq') (Int.natAbs_sub_le _ _))
      _ = m*Q^2*(z.natAbs*N+w.natAbs*N) := by ring
      _ ≤ m*Q^2*(L+L) := Nat.mul_le_mul_left _ (Nat.add_le_add hz hw)
      _ = L*(2*m*Q^2) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hs (NeZero.pos L)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (near_zero h1 h0)).resolve_left (by positivity))

omit [NeZero K] in
lemma arc_fiber {m X : ℕ} (hm : 0 < m) (hx : 0 < X) (hs : 2*(m*X)*Q^2 < N)
    (hcop : ∀ q, 0 < q → q ≤ Q → q.Coprime X)
    (S : Finset (ZMod L)) (hS : ∀ u ∈ S, Major Q N u)
    (he : ∀ u ∈ S, ∀ v ∈ S, (↑(m*X):ZMod L)*u = ↑(m*X)*v) :
    S.card ≤ m := by
  rcases S.eq_empty_or_nonempty with h|⟨v,hv⟩
  · simp [h]
  let f (u : ZMod L) := u-v
  have hj : Function.Injective f := fun _ _ h => sub_left_inj.mp h
  rw [← card_image_of_injective S hj]
  apply order_card hm
  intro y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  have he' := he u hu v hv
  obtain ⟨u',hu',z,hz,rfl⟩ := hS _ hu
  obtain ⟨v',hv',w,hw,rfl⟩ := hS _ hv
  have ez := offset_unique (Nat.mul_pos hm hx) hs hu' hv' hz hw he'
  subst w
  let q := addOrderOf u' * addOrderOf v'
  have hc : q.Coprime X :=
    (hcop _ (addOrderOf_pos _) hu').mul_left (hcop _ (addOrderOf_pos _) hv')
  have hdiv : addOrderOf (u'-v') ∣ q := order_diff (dvd_refl _) (dvd_refl _)
  dsimp [f]
  rw [add_sub_add_right_eq_sub]
  refine (hc.of_dvd_left hdiv).dvd_of_dvd_mul_right (order_test.mpr ?_)
  rw [mul_sub]
  linear_combination he'

omit [NeZero K] in
lemma arc_inj (hN : 0 < N) (hs : 2*Q^2 < N) :
    Set.InjOn (fun p : ZMod L × ℤ => p.1 + (p.2 : ZMod L))
      ↑(centers L Q ×ˢ window L N) := by
  rintro ⟨u,z⟩ hu ⟨v,w⟩ hv e
  obtain ⟨hu,hz⟩ := mem_product.mp hu
  obtain ⟨hv,hw⟩ := mem_product.mp hv
  have ez : z = w := offset_unique (m:=1) (by decide) (by simpa) ((mem_centers _).mp hu)
    ((mem_centers _).mp hv) ((mem_window hN _).mp hz) ((mem_window hN _).mp hw)
    (by simpa only [Nat.cast_one,one_mul] using e)
  subst w
  have he : u + (z:ZMod L) = v + z := e
  exact Prod.ext (add_right_cancel he) rfl

end EG05.Fourier
end
