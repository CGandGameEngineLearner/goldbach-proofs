import Conjectures.Goldbach.PoleLong.MidPacking

/-! A quantitative integer obstruction. An n-th difference of the function
stays strictly between the error neighbourhoods of 0 and 1. -/
noncomputable section
namespace HeckeShadow.Mid
open Finset

def jet : ℕ → (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → Prop
  | 0, f, a, b, l, u => ∀ x, a ≤ x → x ≤ b → l ≤ f x ∧ f x ≤ u
  | n+1, f, a, b, l, u => ∃ g : ℝ → ℝ,
      (∀ x, a ≤ x → x ≤ b → HasDerivAt f (g x) x) ∧ jet n g a b l u

theorem jet_step {n : ℕ} {f : ℝ → ℝ} {a b l u h : ℝ}
    (hf : jet (n+1) f a b l u) (hh : 0 < h) :
    jet n (fun x => f (x+h) - f x) a (b-h) (l*h) (u*h) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨g,hg,hg'⟩ := hf
    intro x hx hy
    have hd (t : ℝ) (ht : t ∈ Set.Icc x (x+h)) := hg t (hx.trans ht.1)
      (ht.2.trans (by linarith))
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g (by linarith : x < x+h)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
    have hm := hg' t (hx.trans ht.1.le) (ht.2.le.trans (by linarith))
    rw [add_sub_cancel_left,eq_div_iff hh.ne'] at he
    dsimp only
    rw [← he]
    exact ⟨mul_le_mul_of_nonneg_right hm.1 hh.le,mul_le_mul_of_nonneg_right hm.2 hh.le⟩
  | succ n ih =>
    obtain ⟨g,hg,hg'⟩ := hf
    refine ⟨_,?_,ih hg'⟩
    intro x hx hy
    exact ((hg (x+h) (by linarith) (by linarith)).comp_add_const x h).sub
      (hg x hx (by linarith))

def close (f : ℝ → ℝ) (e : ℝ) (x : ℕ) := ∃ z : ℤ, |f x - z| ≤ e

theorem sparse {n Y D K T : ℕ} {S : Finset ℕ} {f : ℝ → ℝ} {a b l u e : ℝ}
    (hd : 0 < D) (ht : 0 < T) (hK : (8*D)^(2^n) ≤ K) (htop : K*T ≤ Y)
    (hs : ∀ x ∈ S, 0 < x ∧ x ≤ Y ∧ a ≤ (x:ℝ) ∧ (x:ℝ) ≤ b ∧ close f e x)
    (hf : jet n f a b l u) (hl : 0 < l) (hu : 0 < u)
    (hlo : 2^n*e < l*(T:ℝ)^n) (hhi : u*((K:ℝ)*T)^n + 2^n*e < 1) :
    D * S.card ≤ Y := by
  induction n generalizing D S f b l u e with
  | zero =>
    simp only [pow_zero,one_mul,mul_one] at hlo hhi
    have hempty : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_,_,ha,hb,z,hz⟩ := hs x hx
      obtain ⟨h₁,h₂⟩ := hf x ha hb
      obtain ⟨h₃,h₄⟩ := abs_le.mp hz
      have hpos : 0 < z := by exact_mod_cast (show 0 < (z:ℝ) by linarith)
      have hlt : z < 1 := by exact_mod_cast (show (z:ℝ) < 1 by linarith)
      omega
    simp [hempty]
  | succ n ih =>
    have hdk : 4*D ≤ K :=
      (show 4*D ≤ 8*D by omega).trans ((Nat.le_pow (by positivity)).trans hK)
    apply pack hd ((Nat.mul_le_mul_right _ hdk).trans htop)
      (fun x hx => ⟨(hs x hx).1,(hs x hx).2.1⟩)
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_Ioc.mp hk
    let h : ℝ := ↑(k*T)
    have hh : 0 < h := by unfold h; positivity
    have h₁ : (T:ℝ) ≤ h := by unfold h; exact_mod_cast Nat.le_mul_of_pos_left T hk₁
    have h₂ : h ≤ (K:ℝ)*T := by unfold h; exact_mod_cast Nat.mul_le_mul_right T (hk₂.trans hdk)
    have hK' : (8*(8*D^2))^(2^n) ≤ K := by
      rw [show 8*(8*D^2) = (8*D)^2 by ring,← pow_mul,← pow_succ']
      exact hK
    refine ih (e:=2*e) (by positivity) hK' ?_ (jet_step hf hh)
      (by positivity) (by positivity) ?_ ?_
    · intro x hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      obtain ⟨hp,hxY,hxa,_,z,hz⟩ := hs x hx
      obtain ⟨_,_,_,hyb,w,hw⟩ := hs (x+k*T) hy
      rw [Nat.cast_add] at hyb hw
      refine ⟨hp,hxY,hxa,le_sub_iff_add_le.mpr hyb,w-z,?_⟩
      rw [Int.cast_sub]
      change |f (↑x + h) - f ↑x - (↑w - ↑z)| ≤ _
      rw [show f (↑x+h)-f ↑x-((w:ℝ)-z) = (f (↑x+h)-w)-(f ↑x-z) by ring]
      exact (abs_sub _ _).trans ((add_le_add hw hz).trans_eq (two_mul _).symm)
    · rw [pow_succ,pow_succ] at hlo
      linarith only [hlo,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ l*(T:ℝ)^n)]
    · rw [pow_succ,pow_succ] at hhi
      linarith only [hhi,mul_le_mul_of_nonneg_left h₂
        (by positivity : 0 ≤ u*((K:ℝ)*T)^n)]

end HeckeShadow.Mid
