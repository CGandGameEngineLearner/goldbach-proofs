import Mathlib
import Conjectures.SunTwentyFour.FixedNLargeSquarePartElimination

/-! Local counting, including the full tower of singular solutions.
The primitive estimates are from SunD. -/

noncomputable section
open Finset SunD
namespace SunLow

def sing (p d N : ℕ) := (sol d N).filter fun z => p ∣ z.1 ∧ p ∣ z.2

lemma split_count {p : ℕ} (hp : p.Prime) (hc : p.Coprime L) (k N : ℕ) :
    (sol (p^(k+1)) N).card ≤ 4*p^(k+1) + (sing p (p^(k+1)) N).card := by
  have h : (sing p (p^(k+1)) N).card + (primitive p (p^(k+1)) N).card =
      (sol (p^(k+1)) N).card := card_filter_add_card_filter_not _
  rw [← h, add_comm]
  exact Nat.add_le_add_right (primitive_bound hp hc N k) _

lemma singular_dvd {p d N : ℕ} (h : (sing p d N).Nonempty) {b : ℕ}
    (hd : b ∣ d) (hp : b ∣ p^4) : b ∣ N := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨hz,ha,ht⟩ := mem_filter.mp hz
  exact ((mem_sol.mp hz).2.dvd_iff hd).mp (hp.trans (fourth_dvd ha ht))

lemma singular_small {p : ℕ} (hp : p.Prime) (N k : ℕ) :
    (sing p (p^(k+1)) N).card ≤ (p^k)^2 := by
  refine le_trans (card_le_card ?_) (fib_bound (g:=p^k) (N:=N) hp.pos (0,0))
  intro z hz
  obtain ⟨hz,h1,h2⟩ := mem_filter.mp hz
  rw [← pow_succ']
  exact mem_fib.mpr ⟨hz, by simp [red,Nat.mod_eq_zero_of_dvd h1,Nat.mod_eq_zero_of_dvd h2]⟩

lemma singular_step {p : ℕ} (hp : p.Prime) (N k : ℕ) :
    (sing p (p^(k+4)) (p^4*N)).card ≤ (sol (p^k) N).card * (p^3)^2 := by
  let f := fun z : Pt => (red (p^k) (z.1/p,z.2/p), (z.1/p/p^k,z.2/p/p^k))
  have hk : 0 < p^k := pow_pos hp.pos _
  have bound {x : ℕ} (hx : x < p^(k+4)) : x / p / p^k < p^3 := by
    rw [Nat.div_lt_iff_lt_mul hk, Nat.div_lt_iff_lt_mul hp.pos]
    convert hx using 1
    ring
  have hcard : (sing p (p^(k+4)) (p^4*N)).card ≤
      ((sol (p^k) N) ×ˢ (range (p^3) ×ˢ range (p^3))).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro z hz
      obtain ⟨hz,ha,ht⟩ := mem_filter.mp hz
      obtain ⟨⟨h1,h2⟩,he⟩ := mem_sol.mp hz
      refine mem_product.mpr ⟨?_,mem_product.mpr
        ⟨mem_range.mpr (bound h1),mem_range.mpr (bound h2)⟩⟩
      have hscale : F z.1 z.2 = p^4 * F (z.1/p) (z.2/p) := by
        calc
          _ = F (p*(z.1/p)) (p*(z.2/p)) := by rw [Nat.mul_div_cancel' ha,Nat.mul_div_cancel' ht]
          _ = _ := by unfold F; ring
      rw [hscale, add_comm k 4, pow_add] at he
      have hred : F (z.1/p) (z.2/p) ≡ N [MOD p^k] := by
        unfold Nat.ModEq at he ⊢
        rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at he
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 4) he
      have ha' := Nat.mod_modEq (z.1/p) (p^k)
      have ht' := Nat.mod_modEq (z.2/p) (p^k)
      exact mem_sol.mpr ⟨⟨Nat.mod_lt _ hk,Nat.mod_lt _ hk⟩,
        ((ha'.pow 4).add ((ht'.mul (ha'.add (ht'.mul_left 6))).pow 2)).trans hred⟩
    · intro z hz w hw h
      obtain ⟨_,hz1,hz2⟩ := mem_filter.mp hz
      obtain ⟨_,hw1,hw2⟩ := mem_filter.mp hw
      have h1 : z.1/p = w.1/p := mod_cancel
        (congrArg Prod.fst (congrArg Prod.fst h)) (congrArg Prod.fst (congrArg Prod.snd h))
      have h2 : z.2/p = w.2/p := mod_cancel
        (congrArg Prod.snd (congrArg Prod.fst h)) (congrArg Prod.snd (congrArg Prod.snd h))
      exact Prod.ext (mod_cancel ((Nat.mod_eq_zero_of_dvd hz1).trans
        (Nat.mod_eq_zero_of_dvd hw1).symm) h1) (mod_cancel ((Nat.mod_eq_zero_of_dvd hz2).trans
        (Nat.mod_eq_zero_of_dvd hw2).symm) h2)
  simpa only [card_product, card_range, sq] using hcard

lemma squareCube {p k : ℕ} (hk : 2 ≤ k) : ∃ a b : ℕ, p^k = a^2 * b^3 := by
  by_cases h : k % 2 = 0
  · exact ⟨p^(k/2),1,by rw [← pow_mul, show k/2*2=k by omega, one_pow,mul_one]⟩
  · exact ⟨p^((k-3)/2),p,by rw [← pow_mul,← pow_add,show (k-3)/2*2+3=k by omega]⟩

lemma tower {p : ℕ} (hp : p.Prime) (hc : p.Coprime L) (k N : ℕ) :
    ∃ a b c t : ℕ, p^k = a^2*b^3*c ∧ c ∣ p*N ∧ t^2 ∣ c ∧
      (sol (p^k) N).card ≤ 4*(k+1)*p^k*t := by
  induction k using Nat.strong_induction_on generalizing N with
  | ind k ih =>
    cases k with
    | zero =>
      have h : (sol 1 N).card ≤ (range 1 ×ˢ range 1).card := card_le_card (filter_subset _ _)
      refine ⟨1,1,1,1,by simp, one_dvd _,by simp,?_⟩
      simp at h ⊢
      omega
    | succ e =>
      have h := split_count hp hc e N
      by_cases hy : (sing p (p^(e+1)) N).Nonempty
      · by_cases he : e+1 ≤ 4
        · have hd := singular_dvd hy dvd_rfl (pow_dvd_pow p he)
          have hb := singular_small hp N e
          refine ⟨1,1,p^(e+1),p^((e+1)/2),by simp,hd.trans (dvd_mul_left _ _),?_,?_⟩
          · rw [← pow_mul]
            exact pow_dvd_pow p (by omega)
          · have hh : (p^e)^2 ≤ p^(e+1)*p^((e+1)/2) := by
              rw [← pow_mul, ← pow_add]
              exact Nat.pow_le_pow_right hp.pos (by omega)
            have hpos : 1 ≤ p^((e+1)/2) := pow_pos hp.pos _
            apply h.trans
            have ht := hb.trans hh
            nlinarith [Nat.mul_le_mul_left (p^(e+1)) hpos,
              Nat.zero_le (e*p^(e+1)*p^((e+1)/2))]
        · obtain ⟨j,hj⟩ : ∃ j, e+1 = j+4 := ⟨e-3,by omega⟩
          have hd := singular_dvd hy (pow_dvd_pow p (by omega : 4 ≤ e+1)) dvd_rfl
          obtain ⟨N',rfl⟩ := hd
          obtain ⟨a,b,c,t,hq,hc',ht,hb⟩ := ih j (by omega) N'
          refine ⟨a,b,p^4*c,p^2*t,?_,?_,?_,?_⟩
          · rw [hj,pow_add,hq];ring
          · rw [mul_left_comm p]
            exact Nat.mul_dvd_mul dvd_rfl hc'
          · rw [mul_pow,← pow_mul]
            exact Nat.mul_dvd_mul dvd_rfl ht
          · have ht0 : 0 < t := by
              by_contra! hz
              have heq : c = 0 := by simpa [Nat.eq_zero_of_le_zero hz] using ht
              have := pow_pos hp.pos j
              rw [hq,heq,mul_zero] at this
              omega
            refine h.trans ?_
            rw [hj]
            have hg := (singular_step hp N' j).trans (Nat.mul_le_mul_right _ hb)
            have hh : 4*p^(j+4) ≤ 4*p^(j+4)*(p^2*t) :=
              Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos hp.pos _) ht0)
            refine (Nat.add_le_add hh hg).trans ?_
            rw [pow_add]
            nlinarith [Nat.zero_le (p^j*p^6*t)]
      · rw [not_nonempty_iff_eq_empty.mp hy,card_empty,add_zero] at h
        cases e with
        | zero =>
          exact ⟨1,1,p,1,by simp,dvd_mul_right _ _,by simp,by simpa using
            (h.trans (Nat.mul_le_mul_right _ (show 4 ≤ 4*(0+1+1) by decide)))⟩
        | succ e =>
          obtain ⟨a,b,he⟩ := squareCube (p:=p) (by omega : 2 ≤ e+1+1)
          exact ⟨a,b,1,1,by rw [he,mul_one],one_dvd _,by simp,
            by rw [mul_one];exact h.trans (Nat.mul_le_mul_right _ (by omega))⟩

lemma badPower {p k N : ℕ} (hp : p.Prime) (hc : p.Coprime L) (hk : 0 < k)
    (hbad : k ≠ 1 ∨ p ∣ N) :
    ∃ a b c t : ℕ, p^k = a^2*b^3*c ∧ c ∣ N^2 ∧ t^2 ∣ c ∧
      (sol (p^k) N).card ≤ (p^k).divisors.card^3*p^k*t := by
  have ht : 4*(k+1) ≤ (p^k).divisors.card^3 := by
    rw [Nat.divisors_prime_pow hp,card_map,card_range]
    nlinarith [Nat.mul_le_mul_right (k+1) (Nat.pow_le_pow_left (by omega : 2 ≤ k+1) 2)]
  by_cases h : p ∣ N
  · obtain ⟨a,b,c,t,hq,hc',ht',hb⟩ := tower hp hc k N
    exact ⟨a,b,c,t,hq,hc'.trans (by rw [sq];exact Nat.mul_dvd_mul h dvd_rfl),ht',
      hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht))⟩
  obtain ⟨a,b,hq⟩ := squareCube (p:=p) (show 2 ≤ k by omega)
  refine ⟨a,b,1,1,by rw [hq,mul_one],one_dvd _,by simp,?_⟩
  rw [mul_one]
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h1 := split_count hp hc e N
  have he : sing p (p^(e+1)) N = ∅ := not_nonempty_iff_eq_empty.mp
    (fun hy => h (singular_dvd hy (dvd_pow_self p (by omega)) (dvd_pow_self p (by decide))))
  rw [he,card_empty,add_zero] at h1
  exact h1.trans (Nat.mul_le_mul_right _ ((show 4 ≤ 4*(e+1+1) by omega).trans ht))

def GoodMod (N m : ℕ) := Squarefree m ∧ m.Coprime (L*N)

def BadMod (N v : ℕ) := ∃ a b c t : ℕ, v = a^2*b^3*c ∧ c ∣ N^2 ∧ t^2 ∣ c ∧
    (sol v N).card ≤ v.divisors.card^3*v*t

lemma BadMod.one (N : ℕ) : BadMod N 1 := by
  have h : (sol 1 N).card ≤ (range 1 ×ˢ range 1).card := card_le_card (filter_subset _ _)
  exact ⟨1,1,1,1,by simp,one_dvd _,by simp,by simpa using h⟩

lemma BadMod.mul {N u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hc : u.Coprime v)
    (h : BadMod N u) (g : BadMod N v) : BadMod N (u*v) := by
  obtain ⟨a,b,c,t,he,hc',ht,hb⟩ := h
  obtain ⟨a',b',d,t',he',hd,ht',hb'⟩ := g
  have hcd : c.Coprime d := (hc.of_dvd_left (by rw [he];exact dvd_mul_left _ _ :
    c ∣ u)).of_dvd_right (by rw [he'];exact dvd_mul_left _ _)
  refine ⟨a*a',b*b',c*d,t*t',by rw [he,he'];ring,
    hcd.mul_dvd_of_dvd_of_dvd hc' hd,by rw [mul_pow];exact Nat.mul_dvd_mul ht ht',?_⟩
  rw [hc.card_divisors_mul]
  refine (sol_mul hu hv hc N).trans ((Nat.mul_le_mul hb hb').trans_eq ?_)
  ring

theorem factor_modulus {N r : ℕ} (hr : 0 < r) (hc : r.Coprime L) :
    ∃ m v : ℕ, r = m*v ∧ m.Coprime v ∧ GoodMod N m ∧ BadMod N v := by
  induction r using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    by_cases hk : k = 0
    · subst k
      exact ⟨1,1,by simp,by simp,by simp [GoodMod], BadMod.one N⟩
    have hpL := hc.of_dvd_left (dvd_pow_self p hk)
    by_cases h : k ≠ 1 ∨ p ∣ N
    · exact ⟨1,p^k,by simp,by simp,by simp [GoodMod],badPower hp hpL (by omega) h⟩
    push Not at h
    rw [h.1, pow_one]
    exact ⟨p,1,by simp,by simp,⟨hp.squarefree,hpL.mul_right (hp.coprime_iff_not_dvd.mpr h.2)⟩,BadMod.one N⟩
  | coprime a b ha hb hab ia ib =>
    obtain ⟨m,u,rfl,hmu,⟨hm,hmc⟩,hu⟩ := ia (by omega) (hc.of_dvd_left (dvd_mul_right _ _))
    obtain ⟨n,v,rfl,hnv,⟨hn,hnc⟩,hv⟩ := ib (by omega) (hc.of_dvd_left (dvd_mul_left _ _))
    rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right] at hab
    obtain ⟨⟨hmn,hmv⟩,hun,huv⟩ := hab
    exact ⟨m*n,u*v,by ring,(hmu.mul_right hmv).mul_left (hun.symm.mul_right hnv),
      ⟨(Nat.squarefree_mul hmn).mpr ⟨hm,hn⟩,hmc.mul_left hnc⟩,
      BadMod.mul (Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) (Nat.zero_lt_of_lt ha))
        (Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) (Nat.zero_lt_of_lt hb)) huv hu hv⟩

end SunLow
