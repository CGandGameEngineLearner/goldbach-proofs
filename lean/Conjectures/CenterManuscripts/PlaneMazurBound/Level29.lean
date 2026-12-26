import Conjectures.CenterManuscripts.PlaneMazurBound.Residues29
import Conjectures.CenterManuscripts.PlaneMazurBound.Local29
import Conjectures.CenterManuscripts.PlaneMazurBound.Sextic29
import Conjectures.CenterManuscripts.PlaneMazurBound.Units29
import Conjectures.CenterManuscripts.PlaneMazurBound.Principal29

namespace Level29
open Polynomial
open Level23 (V E Prim)

private lemma lift_dvd (n : ℕ) (a : ℤ) :
    (2:ℤ)^n ∣ a ↔ V (a:ℚ) n := by
  have hh := padicValInt_dvd_iff (p := 2) n a
  simp only [Nat.cast_ofNat] at hh
  rw [hh,V,padicValRat.of_int,Int.cast_eq_zero,Int.ofNat_le]

private lemma lift_two (a : ℤ) : (2:ℤ) ∣ a ↔ V (a:ℚ) 1 := by
  simpa using lift_dvd 1 a

private lemma lift_four (a : ℤ) : (4:ℤ) ∣ a ↔ V (a:ℚ) 2 := by
  simpa [show (2:ℤ)^2=4 by norm_num] using lift_dvd 2 a

private lemma lift_eight (a : ℤ) : (8:ℤ) ∣ a ↔ V (a:ℚ) 3 := by
  simpa [show (2:ℤ)^3=8 by norm_num] using lift_dvd 3 a

private lemma lift_odd {a : ℤ} (h : E (a:ℚ) 0) : ¬(2:ℤ) ∣ a := by
  intro hd
  have := h.bound ((lift_two a).mp hd)
  omega

private lemma lift_exact {a : ℤ} (h : (2:ℤ) ∣ a) (h' : ¬(4:ℤ) ∣ a) : E (a:ℚ) 1 := by
  exact ((lift_two a).mp h).next.resolve_right (fun hv => h' ((lift_four a).mpr hv))

private lemma lift_int (a : ℤ) : V (a:ℚ) 0 := by
  right
  rw [padicValRat.of_int]
  exact Int.natCast_nonneg _

private lemma pull_exact {k x : ℚ} (hk : E k 0) (h : E (k*x) 1) : E x 1 := by
  have hq := h.div hk
  rw [mul_div_cancel_left₀ _ hk.ne] at hq
  exact hq

theorem filter_link {a b c : ℤ} {k : ℚ} {W : ℚ[X]} (hg : X29.good a b c)
    (he : C k*W=C (c:ℚ)+C (b:ℚ)*X+C (a:ℚ)*X^2)
    (hn : ¬(2∣a ∧ 2∣b ∧ 2∣c)) (_hk : k ≠ 0) (_hw : W.natDegree = 2)
    (hp : Prim W) : Filters W := by
  have eq (i : ℕ) := congrArg (fun P : ℚ[X] => P.coeff i) he
  have e0 : k*W.coeff 0=(c:ℚ) := by
    have et := eq 0
    simp only [coeff_C_mul, coeff_add, coeff_X_pow, coeff_C, coeff_X] at et
    norm_num at et
    exact et
  have e1 : k*W.coeff 1=(b:ℚ) := by
    have et := eq 1
    simp only [coeff_C_mul, coeff_add, coeff_X_pow, coeff_C, coeff_X] at et
    norm_num at et
    exact et
  have e2 : k*W.coeff 2=(a:ℚ) := by
    have et := eq 2
    simp only [coeff_C_mul, coeff_add, coeff_X_pow, coeff_C, coeff_X] at et
    norm_num at et
    exact et
  obtain ⟨ha,hb,hc,hu⟩ := hp
  have hv : V k 0 := by
    rcases hu with hh|hh|hh
    · exact (show V (k*W.coeff 0) 0 by rw [e0]; exact lift_int c).unmulR hh
    · exact (show V (k*W.coeff 1) 0 by rw [e1]; exact lift_int b).unmulR hh
    exact (show V (k*W.coeff 2) 0 by rw [e2]; exact lift_int a).unmulR hh
  have hk : E k 0 := by
    rcases hv.next with h|h
    · exact h
    apply False.elim
    apply hn
    rw [lift_two,lift_two,lift_two,← e0,← e1,← e2]
    exact ⟨h.mul hc,h.mul hb,h.mul ha⟩
  have h0 (h : E (W.coeff 0) 0) : ¬2∣c := lift_odd (by rw [← e0]; exact hk.mul h)
  have h1 (h : E (W.coeff 1) 0) : ¬2∣b := lift_odd (by rw [← e1]; exact hk.mul h)
  have h2 (h : E (W.coeff 2) 0) : ¬2∣a := lift_odd (by rw [← e2]; exact hk.mul h)
  refine ⟨?_,?_,?_⟩
  · intro h0' h2'
    obtain ⟨h,h',h8⟩ := hg.1 (h0 h0') (h2 h2')
    refine ⟨pull_exact hk (by rw [e1]; exact lift_exact h h'),?_⟩
    have hh := (lift_eight _).mp h8
    rw [Int.cast_sub,← e0,← e2,← mul_sub] at hh
    exact hh.unmul hk
  · intro h1'
    obtain ⟨_,_,h,h'⟩ := hg.2.1 (h1 h1')
    apply pull_exact hk
    rw [mul_add,mul_add,e0,e1,e2,← Int.cast_add,← Int.cast_add]
    exact lift_exact h h'
  · intro h0' h1' h2'
    have hd : 4∣c := (lift_four _).mpr (by rw [← e0]; exact hk.v.mul h0')
    have hb' : 2∣b := (lift_two _).mpr (by rw [← e1]; exact hk.v.mul h1')
    have hh := (lift_four _).mp (hg.2.2 hd hb' (h2 h2'))
    rw [← e1] at hh
    exact hh.unmul hk

end Level29

noncomputable section
namespace Level29
open NumberField Polynomial
open Level23 (E Prim change_d)
open X29 (K θ α)

def FilterLemma : Prop :=
  ∀ a b c : ℤ, ¬(2∣a ∧ 2∣b ∧ 2∣c) →
    ∀ (ε : (𝓞 K)ˣ) (e f : Bool) (w : 𝓞 K),
      (a:𝓞 K)+b*α+c*α^2 = (ε:𝓞 K)*(if e then θ else 1)*(if f then 1+θ else 1)*w^2 →
      0 < Algebra.norm ℤ ((a:𝓞 K)+b*α+c*α^2) →
      ((∃ s : 𝓞 K, (a:𝓞 K)+b*α+c*α^2=s^2 ∨ (a:𝓞 K)+b*α+c*α^2= -(s^2)) ∧
        X29.good a b c) ∨ X29.bad a b c

theorem all_squares [IsPrincipalIdealRing (𝓞 K)] (hf : FilterLemma)
    (W V : ℚ[X]) (hw : W.natDegree = 2) (hv : W ∣ F-V^2) :
    (∃ (d : ℚ) (s : ℚ[X]), (E d 0 ∨ E d 1) ∧ F ∣ s^2-C d*W) ∧
    (Prim W → Filters W) := by
  obtain ⟨a,b,c,k,hk,hp,hu,hn,hd,L,M,hc,hm⟩ := integral W V hw hv
  obtain ⟨h0,hs⟩ := norm_single hw hv hk hp
  have eq : aeval α (intU a b c) = (a:𝓞 K)+b*α+c*α^2 := by simp [intU]
  have hpos : 0 < Algebra.norm ℤ ((a:𝓞 K)+b*α+c*α^2) := by
    obtain ⟨x,hx⟩ := hs
    have h1 := lt_of_le_of_ne (mul_self_nonneg x)
      (show (0:ℚ) ≠ x*x by rw [←hx]; exact h0.symm)
    rw [←hx] at h1
    exact_mod_cast h1
  obtain ⟨ε,e,f,w,he⟩ := X29.descent X29.prime_theta X29.prime_succ (intU a b c)
    M L hu hd hc hm (by rw [eq];exact h0) (by rw [eq];exact hs)
  rw [eq] at he
  obtain ⟨v,hv⟩ := X29.Lift.denominator hc hm
  obtain ⟨⟨t,ht⟩,hg⟩ := (hf a b c hn ε e f w he hpos).resolve_right
    (X29.Test.not_bad a b c v hv)
  refine ⟨?_,filter_link hg hp hn hk hw⟩
  have hd : ∃ d : ℤ, d ≠ 0 ∧ IsSquare ((d:𝓞 K)*((a:𝓞 K)+b*α+c*α^2)) := by
    rcases ht with h|h
    · exact ⟨1,by decide,t,by rw [h];simp [sq]⟩
    · exact ⟨-1,by decide,t,by rw [h];simp [sq]⟩
  obtain ⟨d,hd,hs⟩ := hd
  have hx : ix * liftK α = 1 := ix_mul
  obtain ⟨p,he⟩ := root_mod gen_ix hx hp d hs
  exact change_d (mul_ne_zero (Int.cast_ne_zero.mpr hd) hk) he

end Level29
end

namespace PlaneReduction
open NumberField
open Level29 (FilterLemma)

theorem at_twenty_nine (h : IsPrincipalIdealRing (𝓞 X29.K)) (hf : FilterLemma)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point) :
    addOrderOf P ≠ 29 := by
  intro he
  obtain ⟨x,y,hx,hv,hy⟩ := Plane29.reduction E P he
  let _ : IsPrincipalIdealRing (𝓞 X29.K) := h
  exact Level29.no_point x y hx hv hy (fun W V hw hh =>
    (Level29.all_squares hf W V hw hh).1) (fun W V hw hp hh =>
    (Level29.all_squares hf W V hw hh).2 hp) Level29.half_special
end PlaneReduction
