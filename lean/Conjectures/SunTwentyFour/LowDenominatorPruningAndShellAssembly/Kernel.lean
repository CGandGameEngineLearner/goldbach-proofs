import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Tower

noncomputable section
open Finset SunD

namespace SunLow

def wave (z : ℂ) (h k : ℕ) (x : Pt) : ℂ := z ^ (h*x.1+k*x.2)

def kernel (q N : ℕ) (z : ℂ) (h k : ℕ) := ∑ x ∈ sol q N, wave z h k x

def PrimeBound : Prop :=
  ∃ j : ℕ, ∀ (p N : ℕ), p.Prime → p.Coprime (L*N) →
    ∀ z : ℂ, IsPrimitiveRoot z p → ∀ h k : ℕ, ¬(p ∣ h ∧ p ∣ k) →
      ‖kernel p N z h k‖ ≤ (2:ℝ)^j * Real.sqrt p

lemma pmod {z : ℂ} {q : ℕ} (hz : z^q = 1) (x : ℕ) : z^(x % q) = z^x := by
  calc
    _ = z^(x % q + q*(x/q)) := by rw [pow_add,pow_mul,hz,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

lemma peq {z : ℂ} {q a b : ℕ} (hz : z^q = 1) (he : a ≡ b [MOD q]) : z^a = z^b :=
  (pmod hz a).symm.trans ((congrArg (fun t : ℕ => z^t) he).trans (pmod hz b))

lemma root_split {a b : ℕ} (hc : a.Coprime b) {z : ℂ}
    (hz : IsPrimitiveRoot z (a*b)) :
    ∃ u v : ℂ, IsPrimitiveRoot u a ∧ IsPrimitiveRoot v b ∧ z = u*v := by
  have part {m n : ℕ} (hm : m.Coprime n) (hr : IsPrimitiveRoot z (m*n)) (t : ℕ)
      (ht : t ≡ 1 [MOD m]) (hs : t ≡ 0 [MOD n]) : IsPrimitiveRoot (z^t) m := by
    have hn : n ∣ t := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hs)
    constructor
    · rw [← pow_mul]
      exact (hr.pow_eq_one_iff_dvd _).mpr (by rw [mul_comm t];exact Nat.mul_dvd_mul dvd_rfl hn)
    · intro k hk
      rw [← pow_mul,hr.pow_eq_one_iff_dvd] at hk
      have hd := (dvd_mul_right m n).trans hk
      have he : t*k ≡ k [MOD m] := by simpa using ht.mul_right k
      exact (he.dvd_iff dvd_rfl).mp hd
  obtain ⟨i,hi,hi'⟩ := Nat.chineseRemainder hc 1 0
  obtain ⟨j,hj,hj'⟩ := Nat.chineseRemainder hc.symm 1 0
  refine ⟨z^i,z^j,part hc hz i hi hi',part hc.symm (by rwa [mul_comm]) j hj hj',?_⟩
  rw [← pow_add]
  have he : i+j ≡ 1 [MOD a*b] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨by simpa using hi.add hj', by simpa using hi'.add hj⟩
  exact (pow_one z).symm.trans (peq hz.pow_eq_one he).symm

lemma wave_red {q : ℕ} {z : ℂ} (hz : z^q = 1) (h k : ℕ) (x : Pt) :
    wave z h k (red q x) = wave z h k x :=
  peq hz (((Nat.mod_modEq x.1 q).mul_left h).add ((Nat.mod_modEq x.2 q).mul_left k))

lemma kernel_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    {u v : ℂ} (hu : u^a = 1) (hv : v^b = 1) (N h k : ℕ) :
    kernel (a*b) N (u*v) h k = kernel a N u h k * kernel b N v h k := by
  unfold kernel
  rw [sum_mul_sum,← sum_product']
  refine sum_bij (fun z _ => (red a z, red b z)) ?_ ?_ ?_ ?_
  · intro z hz
    exact mem_product.mpr ⟨red_sol ha (dvd_mul_right _ _) hz,red_sol hb (dvd_mul_left _ _) hz⟩
  · intro z hz w hw he
    have h1 := (mem_sol.mp hz).1
    have h2 := (mem_sol.mp hw).1
    have hr : red a z = red a w := congrArg Prod.fst he
    have hs : red b z = red b w := congrArg Prod.snd he
    exact Prod.ext
      (((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨congrArg Prod.fst hr,congrArg Prod.fst hs⟩).eq_of_lt_of_lt h1.1 h2.1)
      (((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨congrArg Prod.snd hr,congrArg Prod.snd hs⟩).eq_of_lt_of_lt h1.2 h2.2)
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have crt (i j : ℕ) : ∃ k, k < a*b ∧ k ≡ i [MOD a] ∧ k ≡ j [MOD b] := by
      let c := Nat.chineseRemainder hc i j
      have he := Nat.mod_modEq c.val (a*b)
      exact ⟨_, Nat.mod_lt _ (Nat.mul_pos ha hb),
        (he.of_dvd (dvd_mul_right _ _)).trans c.property.1,
        (he.of_dvd (dvd_mul_left _ _)).trans c.property.2⟩
    obtain ⟨i,hi,him,hiv⟩ := crt x.1 y.1
    obtain ⟨j,hj,hjm,hjv⟩ := crt x.2 y.2
    have he : red a (i,j) = x := (show red a (i,j) = red a x from
      Prod.ext him hjm).trans (red_id hx)
    have hf : red b (i,j) = y := (show red b (i,j) = red b y from
      Prod.ext hiv hjv).trans (red_id hy)
    refine ⟨(i,j), mem_sol.mpr ⟨⟨hi,hj⟩,?_⟩,Prod.ext he hf⟩
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨((him.pow 4).add ((hjm.mul (him.add (hjm.mul_left 6))).pow 2)).trans (mem_sol.mp hx).2,
       ((hiv.pow 4).add ((hjv.mul (hiv.add (hjv.mul_left 6))).pow 2)).trans (mem_sol.mp hy).2⟩
  · intro x _
    dsimp only
    rw [wave_red hu,wave_red hv]
    exact mul_pow _ _ _

lemma kernel_le {q : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z q) (hq : 0 < q) (N h k : ℕ) :
    ‖kernel q N z h k‖ ≤ (sol q N).card := by
  refine (norm_sum_le _ _).trans ?_
  simp [wave, norm_pow, hz.norm'_eq_one hq.ne']

theorem good_kernel (hp : PrimeBound) :
    ∃ j : ℕ, ∀ (q N h k w : ℕ) (z : ℂ), 0 < q → GoodMod N q → IsPrimitiveRoot z q →
      (w = h ∨ w = k) →
      ‖kernel q N z h k‖ ≤ tau q^j * Real.sqrt q * (w.gcd q : ℝ) := by
  obtain ⟨j,hprime⟩ := hp
  refine ⟨j+2,?_⟩
  intro q N h k w z hq hg hz hw
  induction q using Nat.recOnPrimeCoprime generalizing z with
  | zero => omega
  | prime_pow p e hp =>
    have h2 : e ≤ 1 := by
      by_contra! he
      have hd : p*p ∣ p^e := by rw [← sq]; exact pow_dvd_pow p he
      exact hp.not_isUnit (hg.1 p hd)
    rcases show e = 0 ∨ e = 1 by omega with rfl | rfl
    · simp only [pow_zero] at *
      have h1 : (sol 1 N).card ≤ 1 := by
        simpa using (card_le_card (filter_subset _ _) :
          (sol 1 N).card ≤ (range 1 ×ˢ range 1).card)
      exact (kernel_le hz hq N h k).trans (by simpa using h1)
    simp only [pow_one] at *
    have ht : tau p = 2 := by
      unfold tau
      rw [Nat.Prime.divisors hp]
      simp [hp.ne_one.symm]
    rw [ht, pow_add]
    have hsq : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)
    have hj : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    by_cases hd : p ∣ h ∧ p ∣ k
    · have hw' : p ∣ w := by rcases hw with rfl|rfl;exact hd.1;exact hd.2
      rw [Nat.gcd_eq_right hw']
      refine (kernel_le hz hp.pos N h k).trans
        ((show ((sol p N).card:ℝ) ≤ 4*p by exact_mod_cast quartic_count hp N).trans ?_)
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    · have h1 : (1:ℝ) ≤ w.gcd p := by exact_mod_cast Nat.gcd_pos_of_pos_right w hp.pos
      refine (hprime p N hp hg.2 z hz h k hd).trans ?_
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h1)
      exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
  | coprime a b ha hb hab ia ib =>
    obtain ⟨hfa,hfb⟩ := (Nat.squarefree_mul hab).mp hg.1
    obtain ⟨hca,hcb⟩ := Nat.coprime_mul_iff_left.mp hg.2
    obtain ⟨u,v,hu,hv,rfl⟩ := root_split hab hz
    have ha' : 0 < a := by omega
    have hb' : 0 < b := by omega
    rw [kernel_mul ha' hb' hab hu.pow_eq_one hv.pow_eq_one, norm_mul]
    have h1 := ia u ha' ⟨hfa,hca⟩ hu
    have h2 := ib v hb' ⟨hfb,hcb⟩ hv
    refine (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)).trans ?_
    have ht : tau (a*b) = tau a * tau b := by unfold tau;rw [hab.card_divisors_mul,Nat.cast_mul]
    have hgcd : w.gcd a * w.gcd b ≤ w.gcd (a*b) := by
      simpa only [Nat.gcd_comm w] using gcd_pair ha' hb' hab w
    rw [ht,Nat.cast_mul,Real.sqrt_mul (by positivity),mul_pow]
    have hh : (w.gcd a : ℝ)*(w.gcd b:ℝ) ≤ w.gcd (a*b) := by exact_mod_cast hgcd
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh
      (mul_nonneg (mul_nonneg (pow_nonneg (tau_nonneg _) _) (pow_nonneg (tau_nonneg _) _))
        (by positivity)))
    ring

def Majorizes (r N : ℕ) (D : ℝ) : Prop :=
  ∀ (z : ℂ), IsPrimitiveRoot z r → ∀ h k w : ℕ, w = h ∨ w = k →
    ‖kernel r N z h k‖ ≤ D * (w.gcd r : ℝ)

lemma size_factor {m v a b c t : ℕ} (hm : 0 < m) (hv : 0 < v)
    (he : v = a^2*b^3*c) (ht : t^2 ∣ c) :
    Real.sqrt m * v * t ≤
      Real.sqrt (↑(m*v) : ℝ) * (↑(m*v) : ℝ) * (mass 0 m * mass 0 a * mass 0 b) := by
  have h : 0 < a ∧ 0 < b ∧ 0 < c := by
    rw [he] at hv
    exact ⟨Nat.pos_of_ne_zero (fun hn => by simp [hn] at hv),
      Nat.pos_of_ne_zero (fun hn => by simp [hn] at hv),
      Nat.pos_of_ne_zero (fun hn => by simp [hn] at hv)⟩
  obtain ⟨ha,hb,hc⟩ := h
  have hsq : ((t:ℝ)*a*b)^2 ≤ (v:ℝ) := by
    exact_mod_cast (show (t*a*b)^2 ≤ v by
      rw [he, mul_pow,mul_pow]
      calc
        _ = a^2*b^2*t^2 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by decide)))
          (Nat.le_of_dvd hc ht))
  have hs : (t:ℝ)*a*b ≤ Real.sqrt v := Real.le_sqrt_of_sq_le hsq
  simp only [mass,pow_zero,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)]
  field_simp
  <;> nlinarith only [hs, mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg m)]

theorem full_kernel (hp : PrimeBound) :
    ∃ j : ℕ, ∀ (r N : ℕ), 0 < r → r.Coprime L →
      ∃ m a b c : ℕ, r = m*(a^2*b^3*c) ∧ c ∣ N^2 ∧
        Majorizes r N (tau r^j * (Real.sqrt r * r * (mass 0 m * mass 0 a * mass 0 b))) := by
  obtain ⟨j,hj⟩ := good_kernel hp
  refine ⟨j+3,?_⟩
  intro r N hr hc
  obtain ⟨m,v,rfl,hcop,hg,a,b,c,t,he,hc',ht,hv'⟩ := factor_modulus (N:=N) hr hc
  have hm := Nat.pos_of_dvd_of_pos (dvd_mul_right m v) hr
  have hv := Nat.pos_of_dvd_of_pos (dvd_mul_left v m) hr
  refine ⟨m,a,b,c,by rw [← he],hc',?_⟩
  intro z hz h k w hw
  obtain ⟨x,y,hx,hy,rfl⟩ := root_split hcop hz
  rw [kernel_mul hm hv hcop hx.pow_eq_one hy.pow_eq_one,norm_mul]
  have hm' := hj m N h k w x hm hg hx hw
  have h1 : ‖kernel v N y h k‖ ≤ tau v^3 * v * t :=
    (kernel_le hy hv N h k).trans (by unfold tau;exact_mod_cast hv')
  refine (mul_le_mul hm' h1 (norm_nonneg _) ((norm_nonneg _).trans hm')).trans ?_
  have h2 : tau m^j * tau v^3 ≤ tau (m*v)^(j+3) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (tau_nonneg _) (tau_mono hr.ne' (dvd_mul_right _ _)) _)
      (pow_le_pow_left₀ (tau_nonneg _) (tau_mono hr.ne' (dvd_mul_left _ _)) _)
      (pow_nonneg (tau_nonneg _) _) (pow_nonneg (tau_nonneg _) _)
  have h3 : (w.gcd m:ℝ) ≤ w.gcd (m*v) := by
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right w hr)
      (Nat.gcd_dvd_gcd_of_dvd_right w (dvd_mul_right _ _))
  have h4 := size_factor hm hv he ht
  have h5 := mul_le_mul h2 h4 (by positivity) (pow_nonneg (tau_nonneg _) _)
  refine le_trans (le_of_eq ?_) (mul_le_mul h5 h3 (by positivity)
    ((mul_nonneg (mul_nonneg (pow_nonneg (tau_nonneg _) _) (pow_nonneg (tau_nonneg _) _))
      (by positivity)).trans h5))
  ring

end SunLow
