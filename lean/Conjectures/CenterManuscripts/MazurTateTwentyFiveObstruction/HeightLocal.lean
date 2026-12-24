import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.HeightFlags

namespace M25.Height

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

noncomputable section

variable {p : Nat.Primes} {u v : PadicAlgCl p.val} {a b c m : ℝ}

structure Pattern (p : Nat.Primes) (m a b c : ℝ) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  le : a+b+c ≤ m
  two : p.val = 2 → m = 0
  five : p.val = 5 → m ≤ 1
  gap : p.val ≠ 5 → (m = 0 ∨ 5 ≤ m) ∧ (a = 0 ∨ a = m) ∧
    (b = 0 ∨ b = m) ∧ (c = 0 ∨ c = m)

lemma Pattern.cases (h : Pattern p m a b c) (h5 : p.val ≠ 5) :
    (a = 0 ∧ b = 0 ∧ c = 0) ∨ (5 ≤ a ∧ b = 0 ∧ c = 0) ∨
    (a = 0 ∧ 5 ≤ b ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ 5 ≤ c) := by
  obtain ⟨hm,h1,h2,h3⟩ := h.gap h5
  have ha := h.ha
  have hb := h.hb
  have hc := h.hc
  have hl := h.le
  rcases hm with h0|hm
  · left
    exact ⟨by linarith,by linarith,by linarith⟩
  rcases h1 with h1|h1
  · rcases h2 with h2|h2
    · rcases h3 with h3|h3
      · exact Or.inl ⟨h1,h2,h3⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h1,h2,by linarith⟩))
    exact Or.inr (Or.inr (Or.inl ⟨h1,by linarith,by linarith⟩))
  exact Or.inr (Or.inl ⟨by linarith,by linarith,by linarith⟩)

lemma Pattern.content (h : Pattern p m a b c) :
    0 ≤ min (b/2) (c/2) ∧ min (b/2) (c/2) ≤ atFive p.val := by
  refine ⟨le_min (by linarith [h.hb]) (by linarith [h.hc]),?_⟩
  by_cases h5 : p.val = 5
  · simp only [atFive,ite_eq_left h5]
    exact (min_le_left ..).trans (by linarith [h.le,h.five h5,h.ha,h.hc])
  simp only [atFive,ite_eq_right h5]
  rcases h.cases h5 with ⟨_,hb,_⟩|⟨_,hb,_⟩|⟨_,_,hc⟩|⟨_,hb,_⟩
  · exact (min_le_left ..).trans (by linarith)
  · exact (min_le_left ..).trans (by linarith)
  · exact (min_le_right ..).trans (by linarith)
  · exact (min_le_left ..).trans (by linarith)

lemma flag_bound (h : Pattern p m a b c)
    (hu : JExact u (b/2) (b/2 - (loss p.val b + atTwo p.val)))
    (hv : JExact v (c/2) (c/2 - (loss p.val c + atTwo p.val)))
    (hd : JExact (u^2-v^2) a (a-loss p.val a)) :
    Both p u v (9/8*a - 2*atTwo p.val - 6*atFive p.val) := by
  by_cases h5 : p.val = 5
  · have h2 : p.val ≠ 2 := by omega
    simp only [loss,atFive,atTwo,ite_eq_left h5,ite_eq_right h2,add_zero] at hu hv ⊢
    have hh := inactive (g:=-2) hu hv (by norm_num) (by simp [atTwo,h2])
      (by linarith only [abs_nonneg (b/2-c/2)])
    exact hh.mono (by linarith [h.le,h.five h5,h.hb,h.hc])
  by_cases h2 : p.val = 2
  · have ha : a = 0 := by linarith [h.two h2,h.le,h.ha,h.hb,h.hc]
    have hb : b = 0 := by linarith [h.two h2,h.le,h.ha,h.hb,h.hc]
    have hc : c = 0 := by linarith [h.two h2,h.le,h.ha,h.hb,h.hc]
    simp only [ha,hb,hc,loss,atFive,atTwo,ite_eq_right h5,ite_eq_left h2,ite_true,
      zero_add,zero_div] at hu hv ⊢
    have hh := inactive (g:=-1) hu hv (by norm_num) (by simp [atTwo,h2]) (by norm_num)
    exact hh.mono (by norm_num)
  simp only [atFive,atTwo,ite_eq_right h5,ite_eq_right h2,add_zero,mul_zero,sub_zero] at hu hv ⊢
  rcases h.cases h5 with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
  · simp only [ha,hb,hc,loss,ite_eq_right h5,ite_true,zero_div,mul_zero] at hu hv ⊢
    exact (inactive (g:=0) hu hv (by norm_num) (by simp [atTwo,h2]) (by norm_num)).mono
      (by norm_num)
  · have h0 : a ≠ 0 := by linarith
    simp only [hc,loss,ite_eq_right h5,ite_eq_right h0,ite_true,zero_div] at hv hd
    exact active_pair h2 ha hd hv
  · have h0 : b ≠ 0 := by linarith
    simp only [ha,hc,loss,ite_eq_right h5,ite_eq_right h0,ite_true,zero_div,mul_zero] at hu hv ⊢
    have hv' := hv.mono (by norm_num : (0:ℝ)-1 ≤ 0-0)
    exact (inactive (g:=0) hu hv' (by norm_num) (by simp [atTwo,h2])
      (by linarith [le_abs_self (b/2-0)])).mono (by norm_num)
  · have h0 : c ≠ 0 := by linarith
    simp only [ha,hb,loss,ite_eq_right h5,ite_eq_right h0,ite_true,zero_div,mul_zero] at hu hv ⊢
    have hu' := hu.mono (by norm_num : (0:ℝ)-1 ≤ 0-0)
    exact (inactive (g:=0) hu' hv (by norm_num) (by simp [atTwo,h2])
      (by linarith [neg_le_abs (0-c/2)])).mono (by norm_num)

variable {x y : ℤ} {t : PadicAlgCl p.val}

def Full (x y : ℤ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 5 → 5 ∣ padicValInt l (form x y)

lemma pattern (hf : 0 < form x y) (hc : IsCoprime x y) (h : Full x y)
    (ht : IsPrimitiveRoot t 5) :
    Pattern p (mass p.val x y) (weight x y t) (weight x y (t^2)) (weight x y (t^3)) := by
  have h2 := ht.pow_of_coprime 2 (by decide)
  have h3 := ht.pow_of_coprime 3 (by decide)
  have h4 := ht.pow_of_coprime 4 (by decide)
  refine ⟨weight_nonneg hf ht,weight_nonneg hf h2,weight_nonneg hf h3,
    by linarith only [weight_nonneg hf h4,weight_total hf ht],?_,?_,?_⟩
  · intro hp
    rw [mass,hp,vtwo hc,Nat.cast_zero]
  · intro hp
    rw [mass,hp]
    exact_mod_cast vfive hc
  · intro hp
    refine ⟨?_,weight_gap hp hc hf ht,weight_gap hp hc hf h2,weight_gap hp hc hf h3⟩
    have hd := h p.val hp
    by_cases hm : padicValInt p.val (form x y) = 0
    · left;rw [mass,hm,Nat.cast_zero]
    right
    unfold mass
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd

lemma local_root (hf : 0 < form x y) (hc : IsCoprime x y) (h : Full x y)
    (ht : IsPrimitiveRoot t 5)
    (hu : u^2 = (1+t)*atom x y (t^2)) (hv : v^2 = atom x y (t^3)) :
    ∃ d : Bool → ℝ, (∀ b, Shape.Local .square p (5/2) (sign b u / v) (d b) ∧
          Shape.square.padMin (sign b u) v ≤ atFive p.val) ∧
      9/8*weight x y t - 2*atTwo p.val - 6*atFive p.val ≤
        (d true + Shape.square.padMin (sign true u) v) +
        (d false + Shape.square.padMin (sign false u) v) := by
  have hp := pattern hf hc h ht
  obtain ⟨hu',hv',hd⟩ := roots_jets hc hf ht hu hv
  obtain ⟨d,d1,d2⟩ := flag_bound hp hu' hv' hd
  have hw (b : Bool) : 0 ≤ Shape.square.padMin (sign b u) v ∧
      Shape.square.padMin (sign b u) v ≤ atFive p.val := by
    have hs : padVal (sign b u) = weight x y (t^2)/2 := by
      cases b
      · exact hu'.neg.padVal
      · exact hu'.padVal
    simpa only [Shape.padMin,Shape.n,Nat.cast_ofNat,show (2:ℝ)/2 = 1 by norm_num,
      one_mul,hs,hv'.padVal] using hp.content
  exact ⟨d,fun b => ⟨d1 b,(hw b).2⟩,by linarith only [d2,(hw true).1,(hw false).1]⟩

end

end M25.Height
