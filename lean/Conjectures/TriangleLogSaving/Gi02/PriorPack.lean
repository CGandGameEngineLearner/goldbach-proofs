import Conjectures.TriangleLogSaving.Gi02.PriorBase
import Conjectures.TriangleLogSaving.Gh08.Pack
import Conjectures.TriangleLogSaving.Dc04.Fourier

-- Adapted from our own GI01 proof (allezgavin), with the original credits.
-- Adapted from our verified GH08 Pack and DC04 Fourier.
open Finset Filter Real DR AreaH
open scoped Topology Classical
noncomputable section
namespace FArc

private def triples (n : ℕ) (hi j : Bool) (η : ℝ) :=
  (part n hi η).sigma fun p => (mults n p η j).sigma fun r => win n (p*r)

private def sendP (t : Σ _ : ℕ, Σ _ : ℕ, ℕ) := (t.1, t.2.1*t.2.2)

private theorem reprP (n : ℕ) (hi j : Bool) (η a : ℝ) :
    pattern n hi j η a = ∑ t ∈ triples n hi j η, e (a*((sendP t).1*(sendP t).2:ℕ)) := by
  simp only [triples, sum_sigma, pattern, signal, sendP, mul_assoc]

private theorem leastP {r v : ℕ} (hr : r.Prime) (hv : v.Prime) (hle : r ≤ v) :
    (r*v).minFac = r := by
  have hm := Nat.minFac_prime (n := r*v) (by have := hr.two_le; have := hv.two_le; nlinarith)
  refine le_antisymm (Nat.minFac_le_of_dvd hr.two_le (dvd_mul_right r v)) ?_
  rcases hm.dvd_mul.mp (Nat.minFac_dvd _) with h | h
  · exact ((Nat.prime_dvd_prime_iff_eq hm hr).mp h).ge
  · exact hle.trans ((Nat.prime_dvd_prime_iff_eq hm hv).mp h).ge

private theorem twoP {n p u : ℕ} (h : n < p^3) (hl : p*u < n) (hp : 0 < p)
    (hu : 2 ≤ u) (hm : n < u.minFac^4) (hn : ¬u.Prime) :
    ∃ v : ℕ, u.minFac ≤ v ∧ v.Prime ∧ u.minFac*v = u := by
  let r := u.minFac
  let v := u / r
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hv : r ≤ v := Nat.minFac_le_div (by omega) hn
  have eq : r*v = u := Nat.mul_div_cancel' (Nat.minFac_dvd u)
  refine ⟨v,hv,?_,eq⟩
  have hv2 := hr.two_le.trans hv
  have hr2 := hr.two_le
  by_contra hc
  have hrv : r ≤ v.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (n := v) (by omega)).two_le
    (dvd_trans (Nat.minFac_dvd v) (show v ∣ u by rw [← eq]; exact dvd_mul_left v r))
  have hsq := (Nat.pow_le_pow_left hrv 2).trans (Nat.minFac_sq_le_self (by omega) hc)
  have hu3 : r^3 ≤ u := by rw [← eq, pow_succ', Nat.mul_le_mul_left_iff hr.pos]; exact hsq
  change n < r^4 at hm
  rcases le_total r p with hle | hle
  · exact hm.not_ge (calc
      r^4 = r*r^3 := pow_succ' _ _
      _ ≤ p*u := Nat.mul_le_mul hle hu3
      _ ≤ n := hl.le)
  · have h3 := (Nat.pow_le_pow_left hle 3).trans hu3
    have hu' : u ≤ p*u := Nat.le_mul_of_pos_left _ hp
    omega

private theorem insideP {n : ℕ} (hn : 100 ≤ n) (hi j : Bool)
    (t : Σ _ : ℕ, Σ _ : ℕ, ℕ) (ht : t ∈ triples n hi j (margin n)) :
    sendP t ∈ tagged n hi j ∧ 0 < t.2.1 ∧
    t.2.1 = if j then (sendP t).2.minFac else 1 := by
  rcases t with ⟨p,r,v⟩
  simp only [triples, mem_sigma, win, mem_filter, mem_Icc, mul_assoc] at ht
  obtain ⟨hp,hr,⟨_,_⟩,hv,hl,hh⟩ := ht
  have h' : n < 2*n := by omega
  obtain ⟨_,ha,hpu,hb⟩ := tightP hi hn le_rfl h' hl hp
  have hpp : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
  have hu2 : 2 ≤ r*v := hpp.two_le.trans hpu
  have hu : r*v ≤ n := (Nat.le_mul_of_pos_left _ hpp.pos).trans (by omega)
  have key : n < (r*v).minFac^4 ∧
      (if j then ¬(r*v).Prime else (r*v).Prime) ∧ 0 < r ∧
      r = if j then (r*v).minFac else 1 := by
    cases j
    · simp [mults] at hr
      subst r
      simp only [one_mul, Bool.false_eq_true, ite_false, hv.minFac_eq]
      rw [one_mul] at hpu
      exact ⟨ha.trans_le ((Nat.pow_le_pow_left hpu 3).trans
        (Nat.pow_le_pow_right hv.pos (by decide : 3 ≤ 4))), hv, by decide, trivial⟩
    · change r ∈ splitP n p (margin n) at hr
      obtain ⟨_,hm,hle⟩ := tightR hn le_rfl h' hpp.pos hl hr
      have hrp : r.Prime := (mem_filter.mp (mem_filter.mp hr).1).2
      rw [leastP hrp hv hle]
      exact ⟨hm, Nat.not_prime_mul hrp.ne_one hv.ne_one, hrp.pos, rfl⟩
  obtain ⟨hm,hj,hrp,he⟩ := key
  refine ⟨?_,hrp,he⟩
  simp only [sendP, tagged, tones, mem_filter, mem_product, mem_Icc]
  exact ⟨⟨⟨⟨hpp.two_le,hpu.trans hu⟩,hu2,hu⟩,hpp,ha,hpu,hl,hh,hm⟩,hb,hj⟩

private theorem tightInj {n : ℕ} (hn : 100 ≤ n) (hi j : Bool) :
    Set.InjOn sendP (triples n hi j (margin n)) := by
  rintro ⟨p,r,v⟩ ht ⟨q,s,z⟩ ht' eq
  obtain ⟨_,hr,er⟩ := insideP hn hi j _ ht
  obtain ⟨_,_,es⟩ := insideP hn hi j _ ht'
  rw [eq] at er
  have hrs : r = s := er.trans es.symm
  have hpq : p = q := congrArg Prod.fst eq
  have hu : r*v = s*z := congrArg Prod.snd eq
  subst s q
  have hv : v = z := Nat.eq_of_mul_eq_mul_left hr hu
  subst z
  rfl

private theorem wideSurj {n : ℕ} (hn : 100 ≤ n) (hi j : Bool) :
    Set.SurjOn sendP (triples n hi j (-margin n)) (tagged n hi j) := by
  rintro ⟨p,u⟩ ht
  change (p,u) ∈ tagged n hi j at ht
  simp only [tagged, tones, mem_filter, mem_product, mem_Icc] at ht
  obtain ⟨⟨⟨⟨_,hpn⟩,hu2,hun⟩,hp,ha,hpu,hl,hh,hm⟩,hb,hj⟩ := ht
  have ht : p*u < n := by omega
  have h' : n < 2*n := by omega
  have hs : p^2 ≤ n := by rw [sq]; exact (Nat.mul_le_mul_left p hpu).trans ht.le
  have hpool : ∀ z : ℕ, z.Prime → z ≤ n → z ∈ pool n := by
    intro z hz hzn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hz.two_le, by omega⟩,hz⟩
  have hpl := wideP hi hn le_rfl h' (hpool p hp hpn) ha hs hb
  have hk : ∃ r v : ℕ, r ∈ mults n p (-margin n) j ∧ v.Prime ∧ v ≤ n ∧ r*v = u := by
    cases j
    · exact ⟨1,u,by simp [mults],hj,hun,one_mul _⟩
    · obtain ⟨v,hv,hvp,he⟩ := twoP ha ht hp.pos hu2 hm hj
      have hr := Nat.minFac_prime (n := u) (by omega)
      have hrs : p*u.minFac^2 ≤ n :=
        (Nat.mul_le_mul_left p (Nat.minFac_sq_le_self (by omega) hj)).trans ht.le
      have hrp := hpool _ hr ((Nat.minFac_le (by omega)).trans hun)
      have hvn : v ≤ n := (Nat.le_mul_of_pos_left v hr.pos).trans (he.le.trans hun)
      exact ⟨_,v,wideR hn le_rfl h' hp.pos hrp hm hrs,hvp,hvn,he⟩
  obtain ⟨r,v,hr,hv,hvn,he⟩ := hk
  refine ⟨⟨p,r,v⟩,?_,?_⟩
  · change (⟨p,r,v⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ triples n hi j (-margin n)
    simp only [triples, mem_sigma, win, mem_filter, mem_Icc, mul_assoc, he]
    exact ⟨hpl,hr,⟨hv.two_le,hvn⟩,hv,hl,hh⟩
  · simp only [sendP, he]

private theorem zeroP (n : ℕ) (hi j : Bool) (η : ℝ) :
    pattern n hi j η 0 = ((triples n hi j η).card : ℂ) := by
  rw [reprP]
  simp [DR.e]

theorem sandwich (n : ℕ) (hn : 100 ≤ n) (hi j : Bool) (a : ℝ) :
    ‖wave n hi j a - pattern n hi j (margin n) a‖ ≤
      ‖pattern n hi j (-margin n) 0 - pattern n hi j (margin n) 0‖ := by
  let S := triples n hi j (margin n)
  let R := S.image sendP
  let f (h : ℕ × ℕ) := e (a*(h.1*h.2:ℕ))
  have hr : R ⊆ tagged n hi j := by
    intro h hh
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hh
    exact (insideP hn hi j t ht).1
  have he : pattern n hi j (margin n) a = ∑ h ∈ R, f h := by
    rw [reprP]
    exact (sum_image (f := f) (tightInj hn hi j)).symm
  have hc : R.card = S.card := card_image_of_injOn (tightInj hn hi j)
  have hu := card_le_card_of_surjOn sendP (wideSurj hn hi j)
  rw [he, zeroP, zeroP]
  change ‖(∑ h ∈ tagged n hi j, f h) - ∑ h ∈ R, f h‖ ≤ _
  rw [← sum_sdiff_eq_sub hr]
  apply (norm_sum_le _ _).trans
  simp only [f, norm_e, sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset hr]
  apply le_trans _ (Complex.re_le_norm _)
  rw [Nat.cast_sub (card_le_card hr), hc, Complex.sub_re, Complex.natCast_re, Complex.natCast_re]
  exact sub_le_sub (by exact_mod_cast hu) le_rfl
end FArc
