import Mathlib
import Conjectures.GaussianBeal.SeventeenTwice.STInner
import Conjectures.GaussianBeal.SeventeenTwice.CompactMath
import Conjectures.GaussianBeal.SeventeenTwice.CompactTest
namespace ST.Cb
open Ideal NumberField
set_option maxHeartbeats 1000000 in
lemma findShort {e f p : G} (hp : Prime p)  (hn : p.norm.natAbs ≤ 7*(e*f).norm.natAbs)
    (h : ¬p ∣ 3*e*f) (l : Deck) (hMax : 7*(e*f).norm.natAbs ≤ 58534)
    (test : Sweep e f l fullGrid)
    (hu0 : 0 < p.re) (hv0 : 0 ≤ p.im) : brief e f p ∨ meets e f p (entries l) := by
  by_cases h0 : brief e f p
  · exact .inl h0
  right
  intro L _ _ F u hz hq hu
  let _ := Fintype.ofFinite L
  obtain ⟨m,hm,k,hp',hk⟩ := FiniteField.card' L
  rw [Nat.card_eq_fintype_card,hk] at hq
  have hm' : p.norm.natAbs.minFac=m := by
    rw [← hq]
    have ht : 1 < m^(k:ℕ) := one_lt_pow₀ hp'.one_lt k.ne_zero
    have hmin := Nat.minFac_prime ht.ne'
    exact (Nat.prime_dvd_prime_iff_eq hmin hp').mp (hmin.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have hh : 1 < p.norm.natAbs := hq ▸ one_lt_pow₀ hp'.one_lt k.ne_zero
  have hd : dv p (p.norm.natAbs.minFac:G)=true :=
    (dvIff hp.ne_zero).mpr ((hz _).mp (by rw [hm',map_natCast,CharP.cast_eq_zero L m]))
  have sk : ¬ (p.norm.natAbs ≠ p.norm.natAbs.minFac ∧ p.norm.natAbs.minFac % 4 ≠ 3) := by
    rw [hm']
    rintro ⟨he,hh'⟩
    have h2 : m^2 ≤ p.norm.natAbs := by
      have hk' : 2 ≤ (k:ℕ) := by
        have ht := k.pos
        by_contra! he'
        rw [show (k:ℕ)=1 by omega,pow_one] at hq
        exact he hq.symm
      exact (Nat.pow_le_pow_right hp'.pos hk').trans hq.le
    have hy := (dvIff hp.ne_zero).mp hd
    rw [hm'] at hy
    obtain ⟨y,hy⟩ := hy
    have hm0 : ((m:G).norm).natAbs=m^2 := by simp [Zsqrtd.norm_natCast,Int.natAbs_mul,sq]
    have hx := (Nat.cast_ne_zero.mpr hp'.ne_zero : (m:G) ≠ 0)
    rw [hy] at hx hm0
    rw [Zsqrtd.norm_mul,Int.natAbs_mul] at hm0
    have hpos := Int.natAbs_pos.mpr (GaussianInt.norm_eq_zero.not.mpr (right_ne_zero_of_mul hx))
    have hu : IsUnit y := Zsqrtd.norm_eq_one_iff.mp (by nlinarith)
    have : Fact m.Prime := ⟨hp'⟩
    apply hh'
    rw [← GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime m,hy]
    obtain ⟨w,rfl⟩ := hu
    exact (Associated.prime (show Associated p (p*w.val) from ⟨w,rfl⟩)) hp
  have hsum := hn.trans hMax
  rw [normxy] at hsum
  have small (k : ℕ) (hh : k^2 ≤ 58534) : k < 242 := by nlinarith
  have ha := small p.re.natAbs (by omega)
  have hb := small p.im.natAbs (by omega)
  let t := p.re.natAbs+256*p.im.natAbs
  have hx : t % 256 = p.re.natAbs := by dsimp [t];omega
  have hy : t/256 % 256 = p.im.natAbs := by dsimp [t];omega
  have eq : (pole t).g=p := by
    apply Zsqrtd.ext <;> simp [pole,D.g,hx,hy,abs_of_pos hu0,abs_of_nonneg hv0]
  have hs : t ∈ fullGrid := by
    rw [fullGrid,List.mem_flatMap]
    refine ⟨p.re.natAbs,List.mem_range.mpr ha,List.mem_filter.mpr ⟨?_,?_⟩⟩
    · exact List.mem_map.mpr ⟨p.im.natAbs,List.mem_range.mpr hb,rfl⟩
    · simp only [keep,div_g,dn_g,eq,hx,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
      refine ⟨by omega,⟨hh,hn.trans hMax⟩,?_⟩
      by_cases hm0 : p.norm.natAbs=p.norm.natAbs.minFac
      · exact .inl hm0
      · refine .inr ⟨Classical.byContradiction fun hn0 => sk ⟨hm0,hn0⟩,?_⟩
        have hcast (n : ℕ) : (⟨n,0,0,0⟩:D).g=(n:G) := by apply Zsqrtd.ext <;> simp [D.g]
        rw [hcast];exact hd
  obtain ⟨v,hv⟩ := test _ hs
  have hp0 : (pole t).g ≠ 0 := by rw [eq];exact hp.ne_zero
  have fail : ¬ brief e f (pole t).g := by rw [eq];exact h0
  unfold checkV at hv
  rw [ite_eq_right (by rw [dn_g,eq];exact hn.not_gt)] at hv
  split at hv
  · exact (fail (oneV_g hp0 _ hv)).elim
  split at hv
  · exact (fail (threeV_g hp0 _ _ _ hv)).elim
  have H := atPoint (e:=e) (f:=f) l t _ (by rw [eq];exact hp) (by rw [eq];exact hn) (by rw [eq];exact h) hv
  rw [eq] at H
  exact H L F u hz (by rw [Nat.card_eq_fintype_card,hk,hq]) hu

set_option maxHeartbeats 1000000 in
lemma coverShort {e f : G} (sqf : Squarefree (e*f)) (r : G)
    (hr : multiple 3 (e*f^2-r^3))
    (hn : 0 < (e*f^2-r^3).norm.natAbs)
    (hn' : (e*f^2-r^3).norm.natAbs.gcd (729^2) < 81 ∨
      (e*f^2-r^3).norm.natAbs.gcd (729^2) ≤ 81)
    (l : Deck) (hm : 7*(e*f).norm.natAbs ≤ 58534)
    (test : Sweep e f l fullGrid)
    (loose : Bool) (hw : loose = true → width f = 5)
    (extra : ∀ (K : Type) [Field K] [NumberField K] [Cut K] (φ : Cb e f →+* 𝓞 K),
      Function.Injective φ → (∀ s ∈ entries l, cl (col φ s.1)=0) →
      (3:G) ∣ e*f ∨ (e*f^2-r^3).norm.natAbs.gcd (729^2) < 81 ∨ cl (col φ (9,r))=0)
    (killAll : ∀ (K : Type) [Field K] [NumberField K] [Cut K] (φ : Cb e f →+* 𝓞 K),
      Function.Injective φ → (loose = true → cl (col φ (readAt l 1).1)=0) → ∀ s ∈ entries l, cl (col φ s.1)=0) : Short e f := by
  intro K _ _ φ hd hi hs
  refine ⟨if loose then col φ (readAt l 1).1 else span {1},?_,?_⟩
  · intro h0
    split
    next he => exact (show (1:ℕ) ≠ 5 by decide) (h0.symm.trans (hw he)) |>.elim
    next => exact fullOne _
  intro _ ht P _ hN
  have kill := killAll K φ hi (by intro he;rw [ite_eq_left he] at ht;exact ht)
  by_contra h
  obtain ⟨Q,hQ,hB⟩ := least h
  obtain ⟨p,hp,he⟩ := below φ hQ
  obtain ⟨q,hq,hu,hv⟩ := quadrant p hp.ne_zero
  have hnq : q ≠ 0 := by intro hz; rw [hz] at hu;exact lt_irrefl 0 hu
  have hpr := (span_singleton_prime hnq).mp (by rw [hq];exact (span_singleton_prime hp.ne_zero).mpr hp)
  have eq := hq.trans he
  have H : ¬ q ∣ 3 := by
    intro ht0
    exact avoidThree φ hi hs hd hQ q hpr eq r hr ⟨hn,by
    rcases extra K φ hi kill with hh|hh|hh
    · exact (avoidEF φ hi hs hd hQ q hpr eq sqf (dvd_trans ht0 hh)).elim
    · exact .inl hh
    · exact .inr ⟨by omega,hh⟩⟩ ht0
  have H' := avoidEF φ hi hs hd hQ q hpr eq sqf
  have hn : ¬ q ∣ 3*e*f := by rw [mul_assoc,hpr.dvd_mul];exact not_or.mpr ⟨H,H'⟩
  have hc : IsCoprime q (3*f) := hpr.coprime_iff_not_dvd.mpr
    (fun ht => hn (by rw [mul_right_comm];exact dvd_mul_of_dvd_left ht _))
  have hqN := (residue φ hi hs hd hQ q hpr eq).1.symm.le.trans (hB.trans hN)
  rcases findShort hpr hqN hn l hm test hu hv with
    (⟨w,ht,⟨hw,hm'⟩,hn',hz⟩|⟨a,b,c,ha,hb,hc',hx,hy,hz⟩)|meet
  · exact shortSingle φ hi hs hd hQ hpr eq hn ht w hw hm' hn' hz
  · exact shortTriple φ hi hs hd hQ hpr eq a b c ha hb hc' hx hy hz
  · exact elimPrime φ hi hs hd hQ q hpr eq (entries l) hc kill meet
lemma shortClass (e f r : G) (d : Deck) (t : ℕ) (a b : ℕ × ℕ) (loose : Bool)
    (sq : Squarefree (e*f)) (hr : multiple 3 (e*f^2-r^3))
    (hn : 0 < (e*f^2-r^3).norm.natAbs) (hm : 7*(e*f).norm.natAbs ≤ 58534)
    (hw : loose = true → width f = 5)
    (q : matrixOK e f d a b loose) (hs : Walk e f d t (d.2+1)) (ht : Sweep e f d fullGrid)
    (init : Heads d t e f)
    (hh : (e*f^2-r^3).norm.natAbs.gcd (729^2) < 81 ∨
      (e*f^2-r^3).norm.natAbs.gcd (729^2) ≤ 81 ∧
      ((3:G) ∣ e*f ∨ ∃ (x : Cb e f) (i j k : ℕ), row x [(9,r),(readAt d i).1,(readAt d j).1,(readAt d k).1])) :
    Short e f := by
  apply coverShort sq r hr hn (hh.imp_right And.left) d hm ht loose hw _
    (fun K _ _ _ φ hi hz => kill φ hi d t hs a b loose q hz (init K φ hi))
  intro K _ _ _ φ hi h
  rcases hh with h0|⟨_,h0|⟨x,i,j,k,hx⟩⟩
  · exact .inr (.inl h0)
  · exact .inl h0
  · exact .inr (.inr (extra3 d φ hi h r x i j k hx))
end ST.Cb
