import Conjectures.TwinPrimes.Bgp212BilinearBombieriVinogradov

noncomputable section
open Finset Filter
open scoped Classical
namespace SAPB

def ind (s : Finset ℕ) (n : ℕ) : ℂ := if n ∈ s then 1 else 0

def hits (T : Finset (ℕ × ℕ)) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  ((T.filter fun z => P (z.1*z.2)).card : ℝ)

/- Finite support conversion, using the indexing of TB.twist_conv from
   Bgp212BilinearBombieriVinogradov.Characters. -/
lemma count_conv {s t : Finset ℕ} (hs : ∀ p ∈ s, 0 < p) (ht : ∀ q ∈ t, 0 < q)
    (H : Set ℕ) [DecidablePred (· ∈ H)] :
    (∑ᶠ n ∈ H, TB.conv (ind s) (ind t) n) = (hits (s ×ˢ t) (· ∈ H) : ℂ) := by
  let a := s.sup id
  let b := t.sup id
  have ha : ∀ p ∈ s, p ≤ a := fun p hp => le_sup (f := id) hp
  have hb : ∀ p ∈ t, p ≤ b := fun p hp => le_sup (f := id) hp
  have sa : TB.Supp (ind s) a := fun n hn => if_neg (fun h => hn.not_ge (ha n h))
  have sb : TB.Supp (ind t) b := fun n hn => if_neg (fun h => hn.not_ge (hb n h))
  let S := (Icc 1 (a*b)).sigma fun n => n.divisors
  let f := fun z : (n : ℕ) × ℕ => if z.1 ∈ H then ind s z.2 * ind t (z.1/z.2) else (0:ℂ)
  have eq : (∑ᶠ n ∈ H, TB.conv (ind s) (ind t) n) = ∑ z ∈ S, f z := by
    rw [TB.sum_conv_on sa sb, sum_sigma]
    refine sum_congr rfl fun n hn => ?_
    by_cases h : n ∈ H <;> simp [TB.conv, f, h]
  rw [eq]
  let W := (s ×ˢ t).filter fun z => z.1*z.2 ∈ H
  have e : (hits (s ×ˢ t) (· ∈ H) : ℂ) = ∑ _ ∈ W, (1:ℂ) := by simp [hits,W]
  rw [e]
  symm
  apply sum_bij_ne_zero (fun z _ _ => ⟨z.1*z.2,z.1⟩)
  · rintro ⟨p,q⟩ h _
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp h).1
    have hpos := Nat.mul_pos (hs _ hp) (ht _ hq)
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos,Nat.mul_le_mul (ha p hp) (hb q hq)⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hpos.ne'⟩⟩
  · rintro ⟨m,n⟩ h _ ⟨x,y⟩ _ _ he
    have em : m = x := congrArg (fun z : (j : ℕ) × ℕ => z.2) he
    have en : m*n = x*y := congrArg Sigma.fst he
    subst x
    rw [Nat.eq_of_mul_eq_mul_left (hs m (mem_product.mp (mem_filter.mp h).1).1) en]
  · rintro ⟨n,d⟩ hz hn
    have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hz).2)
    have hnH : n ∈ H := by by_contra h; simp [f,h] at hn
    have hd : d ∈ s := by by_contra h; simp [f,ind,h] at hn
    have hq : n/d ∈ t := by by_contra h; simp [f,ind,h] at hn
    refine ⟨(d,n/d),mem_filter.mpr ⟨mem_product.mpr ⟨hd,hq⟩,?_⟩,one_ne_zero,?_⟩
    · simpa only [he] using hnH
    · dsimp only; rw [he]
  · rintro ⟨m,n⟩ h _
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp h).1
    have hh : m*n ∈ H := (mem_filter.mp h).2
    simp [f,ind,hp,hq,hh,Nat.mul_div_cancel_left n (hs m hp)]

lemma rectangle {s t : Finset ℕ} (hs : ∀ p ∈ s, 0 < p) (ht : ∀ q ∈ t, 0 < q)
    {d N : ℕ} (hd : 0 < d) (hc : d.Coprime N) :
    |hits (s ×ˢ t) (fun x => x ≡ N [MOD d]) -
      hits (s ×ˢ t) (fun x => x.Coprime d) / d.totient| ≤ TB.loss (ind s) (ind t) d := by
  have hm : N % d ∈ (range d).filter (fun a => a.Coprime d) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd), by simpa using hc.symm⟩
  have hb : ‖TB.err (TB.conv (ind s) (ind t)) d (N % d)‖ ≤ TB.loss (ind s) (ind t) d :=
    Finset.le_sup (f := fun a => ‖TB.err (TB.conv (ind s) (ind t)) d a‖₊) hm
  have he : {n : ℕ | n ≡ N % d [MOD d]} = {n : ℕ | n ≡ N [MOD d]} := by
    ext n; simp [Nat.ModEq]
  unfold TB.err at hb
  rw [he, count_conv hs ht, count_conv hs ht] at hb
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  simpa only [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,one_div,
    div_eq_mul_inv,mul_comm,mul_one,one_mul,Complex.ofReal_mul,Complex.ofReal_inv,Set.mem_ofPred_eq] using hb

end SAPB
