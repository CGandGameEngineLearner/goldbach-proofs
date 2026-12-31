import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.SharpCutoff
-- SPDX-License-Identifier: Apache-2.0

/-! From the Hecke recurrence at powers of one prime to global
bounds for the rows of the two discrete spectra. -/

/-! ## Prime Ladder -/

section
/-! Growth along the powers of a single fixed prime. The recurrence
on the norms is the Cauchy inequality for two neighbouring coefficients.
Even a bound on an unbounded subsequence can be made uniform. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Filter

def Ladder (w : ℕ → ℝ) : Prop :=
  ∀ n, w (n+1)^2 ≤ w 0 ^ 2 + w n * w (n+2)

namespace Ladder
variable {w : ℕ → ℝ}

theorem sustained (h : Ladder w) (hw : ∀ n, 0 ≤ w n)
    {d : ℝ} (hd : w 0 < d) {n : ℕ} (hnd : d ≤ w (n+1)-w n) :
    d ≤ w (n+2)-w (n+1) := by
  have he := h n
  have hn : (w 0)^2 < (w (n+1)-w n)^2 := by
    exact pow_lt_pow_left₀ (hd.trans_le hnd) (hw 0) (by decide)
  have a : w n * (w (n+1)-w n) < w n * (w (n+2)-w (n+1)) := by
    nlinarith only [he,hn]
  exact hnd.trans (lt_of_mul_lt_mul_left a (hw n)).le

theorem linear (h : Ladder w) (hw : ∀ n, 0 ≤ w n)
    {C : ℝ} (hb : ∃ᶠ n in atTop, w n ≤ C) (n : ℕ) :
    w n ≤ (n+1:ℝ)*w 0 := by
  have hd (k : ℕ) : w (k+1)-w k ≤ w 0 := by
    by_contra! e
    let d := w (k+1)-w k
    have hp : 0 < d := (hw 0).trans_lt e
    have a (j : ℕ) : d ≤ w (k+j+1)-w (k+j) := by
      induction j with
      | zero => exact le_rfl
      | succ j ih => exact h.sustained hw e ih
    have b (j : ℕ) : (j:ℝ)*d ≤ w (k+j) := by
      induction j with
      | zero => simpa using hw k
      | succ j ih =>
        rw [Nat.cast_succ,Nat.add_succ]
        linarith only [ih,a j]
    obtain ⟨N,hN⟩ := exists_nat_gt (C/d)
    obtain ⟨m,hm,t⟩ := frequently_atTop.mp hb (k+N)
    have u : C < (N:ℝ)*d := (div_lt_iff₀ hp).mp hN
    have v : (N:ℝ) ≤ ↑(m-k) := by exact_mod_cast (by omega : N ≤ m-k)
    apply (u.trans_le (mul_le_mul_of_nonneg_right v hp.le)).not_ge
    simpa only [Nat.add_sub_of_le (by omega : k ≤ m)] using (b (m-k)).trans (by
      rwa [Nat.add_sub_of_le (by omega : k ≤ m)])
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ];linarith only [ih,hd n]

theorem normalized (h : Ladder w) {a : ℝ} (ha : 1 ≤ a) :
    Ladder (fun j => w j / a^j) := by
  intro n
  have h0 := one_pos.trans_le ha
  simp only [pow_zero,div_one,div_pow,← pow_mul,div_mul_div_comm,← pow_add,
    show n+(n+2)=(n+1)*2 by omega]
  have u := le_mul_of_one_le_right (sq_nonneg (w 0)) (one_le_pow₀ (n:=(n+1)*2) ha)
  have v : 0 < a ^ ((n+1)*2) := by positivity
  rw [div_le_iff₀ v,add_mul,div_mul_cancel₀ _ v.ne']
  exact (h n).trans (add_le_add u le_rfl)

theorem amplified (h : Ladder w) (hw : ∀ n, 0 ≤ w n)
    {C a : ℝ} (ha : 1 ≤ a) (hb : ∃ᶠ n in atTop, w n ≤ C*a^n) (n : ℕ) :
    w n ≤ (n+1:ℝ)*a^n*w 0 := by
  have h0 := one_pos.trans_le ha
  have ht := (h.normalized ha).linear (C:=C) (fun i => div_nonneg (hw i) (by positivity))
    (hb.mono fun i hi => (div_le_iff₀ (by positivity : 0 < a^i)).mpr hi) n
  simp only [pow_zero,div_one] at ht
  exact ((div_le_iff₀ (by positivity : 0 < a^n)).mp ht).trans_eq (by ring)

end Ladder

def PrimeLadders (w : ℕ → ℝ) : Prop :=
  ∀ p n : ℕ, p.Prime → 0 < n → ¬p ∣ n → Ladder (fun r => w (p^r*n))

def SparseGrowth (w : ℕ → ℝ) (θ : ℝ) : Prop :=
  ∀ p n : ℕ, p.Prime → 0 < n → ¬p ∣ n →
    ∃ C : ℝ, ∃ᶠ r : ℕ in atTop, w (p^r*n) ≤ C*((p:ℝ)^θ)^r

theorem multiply_of_sparse {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (L : PrimeLadders w) {θ : ℝ} (ht : 0 ≤ θ) (H : SparseGrowth w θ)
    (a : ℕ) : 0 < a → ∀ n : ℕ, 0 < n → a.Coprime n →
      w (a*n) ≤ (a.divisors.card:ℝ)*(a:ℝ)^θ*w n := by
    induction a using Nat.recOnPrimeCoprime with
    | zero => simp
    | prime_pow p r hp =>
      intro _ n hn hc
      by_cases hr : r = 0
      · simp [hr]
      have nd : ¬p ∣ n := hp.coprime_iff_not_dvd.mp ((Nat.coprime_pow_left_iff (by omega : 0 < r) p n).mp hc)
      obtain ⟨C,hC⟩ := H p n hp hn nd
      have ha := Real.one_le_rpow (show (1:ℝ) ≤ p by exact_mod_cast hp.one_lt.le) ht
      have h := (L p n hp hn nd).amplified (fun i => hw _) ha hC r
      rw [Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range,Nat.cast_add,Nat.cast_one,
        Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _),mul_comm (r:ℝ) θ,
        Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      simpa using h
    | coprime a b ha hb hc ia ib =>
      intro _ n hn cp
      have ha0 := zero_lt_one.trans ha
      have hb0 := zero_lt_one.trans hb
      have e := ia ha0 (b*n) (by positivity) (hc.mul_right (Nat.coprime_mul_iff_left.mp cp).1)
      have f := ib hb0 n hn (Nat.coprime_mul_iff_left.mp cp).2
      rw [Nat.mul_assoc,hc.card_divisors_mul,Nat.cast_mul,Nat.cast_mul,
        Real.mul_rpow (by positivity) (by positivity)]
      exact (e.trans (mul_le_mul_of_nonneg_left f (by positivity))).trans_eq (by ring)

theorem uniform_of_sparse {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (L : PrimeLadders w) {θ : ℝ} (ht : 0 ≤ θ) (H : SparseGrowth w θ)
    (m : ℕ) (hm : 0 < m) :
    w m ≤ (m.divisors.card:ℝ)*(m:ℝ)^θ*w 1 := by
  simpa using multiply_of_sparse hw L ht H m hm 1 one_pos (Nat.coprime_one_right _)

def PrimeGrowth (w : ℕ → ℝ) (θ : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ C : ℝ, ∃ᶠ r : ℕ in atTop, w (p^r) ≤ C*((p:ℝ)^θ)^r

theorem sparse_of_prime {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (L : PrimeLadders w) {α : ℝ} (ha : 0 ≤ α) (A : SparseGrowth w α)
    {θ : ℝ} (H : PrimeGrowth w θ) : SparseGrowth w θ := by
  intro p n hp hn nd
  obtain ⟨C,hC⟩ := H p hp
  refine ⟨(n.divisors.card:ℝ)*(n:ℝ)^α*C, hC.mono ?_⟩
  intro r h
  rw [mul_comm (p^r), mul_assoc _ C]
  have cp := (hp.coprime_iff_not_dvd.mpr nd).symm.pow_right r
  exact (multiply_of_sparse hw L ha A n hn _ (pow_pos hp.pos r) cp).trans
    (mul_le_mul_of_nonneg_left h (by positivity))

end UniformDivisor.Spectral
end
end

/-! ## Prime Selberg -/

section
/-! The two neighbouring entries of a Selberg kernel telescope.
This works for the full modulus sum when it converges absolutely. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Complex DiAdditiveResearch.Arithmetic DiAdditiveResearch.Signed

def wholePair (Φ : ℝ → ℂ) (m n : ℕ) : ℂ := ∑' q, ordSlot 1 Φ m n q

lemma ordSlot_zero (Φ : ℝ → ℂ) (m n : ℕ) : ordSlot 1 Φ m n 0 = 0 := by
  simp [ordSlot,klDensity]

lemma wholePair_selberg {Φ : ℝ → ℂ}
    (hs : ∀ n : ℕ, 0 < n → Summable (ordSlot 1 Φ 1 n)) :
    SelbergRule (wholePair Φ) := by
  intro m n hm hn
  let g (r q : ℕ) := if r ∣ q then ordSlot 1 Φ 1 ((m/r)*(n/r)) (q/r) else 0
  have eq : ordSlot 1 Φ m n = fun q => ∑ r ∈ (m.gcd n).divisors, g r q := by
    funext q
    rcases Nat.eq_zero_or_pos q with rfl|h
    · simp [g,ordSlot_zero]
    · exact ordSlot_selberg (Or.inl rfl) h hm Φ
  have a (r) (hr : r ∈ (m.gcd n).divisors) :
      HasSum (g r) (wholePair Φ 1 ((m/r)*(n/r))) := by
    have hp := Nat.pos_of_mem_divisors hr
    have hi : Function.Injective fun q : ℕ => r*q :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h
    obtain ⟨hd,he⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hr)
    have hh := hs _ (Nat.mul_pos (pos_quotient hm hd) (pos_quotient hn he))
    rw [←hi.hasSum_iff (by
      intro x hx
      exact ite_eq_right (fun h : r ∣ x => hx (by obtain ⟨y,rfl⟩ := h;exact ⟨y,rfl⟩)))]
    simpa only [g,Function.comp_def,ite_eq_left (dvd_mul_right r _),Nat.mul_div_cancel_left _ hp,
      wholePair] using hh.hasSum
  unfold wholePair
  rw [eq]
  exact (hasSum_sum a).tsum_eq

lemma selberg_plus {K F : ℕ → ℕ → ℂ} (hk : SelbergRule K) (hf : SelbergRule F) :
    SelbergRule (fun m n => K m n + F m n) := by
  intro m n hm hn
  dsimp only
  rw [hk _ _ hm hn,hf _ _ hm hn,Finset.sum_add_distrib]

lemma delta_selberg : SelbergRule (fun m n => if m=n then 1 else 0) := by
  intro m n hm hn
  dsimp only
  by_cases h : m=n
  · subst n
    rw [ite_eq_left rfl,Nat.gcd_self,Finset.sum_eq_single_of_mem m (Nat.mem_divisors_self _ hm.ne')]
    · simp [Nat.div_self hm]
    intro r hr ne
    apply ite_eq_right
    intro e
    have q : m/r = 1 := Nat.eq_one_of_dvd_one ⟨_,e⟩
    exact ne (by simpa [q] using Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr))
  rw [ite_eq_right h]
  symm
  refine Finset.sum_eq_zero fun r hr => ite_eq_right ?_
  intro e
  have h1 : m/r = 1 := Nat.eq_one_of_dvd_one ⟨_,e⟩
  have h2 : n/r = 1 := Nat.eq_one_of_dvd_one ⟨_,e.trans (mul_comm ..)⟩
  obtain ⟨u,v⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hr)
  apply h
  calc
    m = r*(m/r) := (Nat.mul_div_cancel' u).symm
    _ = r*(n/r) := by rw [h1,h2]
    _ = n := Nat.mul_div_cancel' v

lemma prime_divisor_split {p n : ℕ} (hp : p.Prime) (_hn : 0 < n)
    (hpn : ¬p ∣ n) (k : ℕ) (F : ℕ → ℂ) :
    ∑ d ∈ (p^(k+1)*n).divisors, F d =
      (∑ d ∈ n.divisors, F d) + ∑ d ∈ (p^k*n).divisors, F (p*d) := by
  have cp := hp.coprime_iff_not_dvd.mpr hpn
  have s (r : ℕ) : ∑ d ∈ (p^r*n).divisors, F d =
      ∑ i ∈ Finset.range (r+1), ∑ d ∈ n.divisors, F (p^i*d) := by
    rw [(cp.pow_left r).divisors_mul,Finset.sum_map]
    change ∑ z ∈ ((p^r).divisors ×ˢ n.divisors).attach, F (z.val.1*z.val.2) = _
    rw [Finset.sum_attach _ (fun z : ℕ × ℕ => F (z.1*z.2)),
      Finset.sum_product,Nat.divisors_prime_pow hp,Finset.sum_map]
    rfl
  rw [s (k+1),Finset.sum_range_succ',add_comm]
  simp only [pow_zero,one_mul,pow_succ',mul_assoc]
  congr 1
  rw [(cp.pow_left k).divisors_mul,Finset.sum_map]
  change _ = ∑ z ∈ ((p^k).divisors ×ˢ n.divisors).attach, F (p*(z.val.1*z.val.2))
  rw [Finset.sum_attach _ (fun z : ℕ × ℕ => F (p*(z.1*z.2))),
    Finset.sum_product,Nat.divisors_prime_pow hp,Finset.sum_map]
  rfl

lemma selberg_telescope {K : ℕ → ℕ → ℂ} (L : SelbergRule K)
    {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hpn : ¬p ∣ n) (k : ℕ) :
    K (p^(k+1)*n) (p^(k+1)*n) = K n n + K (p^k*n) (p^(k+2)*n) := by
  let F (z : ℕ) := K 1 (z*z)
  have diag (a : ℕ) (ha : 0 < a) : K a a = ∑ r ∈ a.divisors, F r := by
    rw [L _ _ ha ha,Nat.gcd_self,← Nat.sum_div_divisors a F]
  have pp := hp.pos
  rw [diag _ (by positivity),diag _ hn,prime_divisor_split hp hn hpn k F]
  congr 1
  rw [L _ _ (by positivity) (by positivity)]
  have e : p^(k+2)*n = p^2*(p^k*n) := by ring
  rw [Nat.gcd_eq_left (show p^k*n ∣ p^(k+2)*n by rw [e];exact dvd_mul_left _ _),
    ← Nat.sum_div_divisors (p^k*n) (fun r => F (p*r))]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [e,Nat.mul_div_assoc _ (Nat.dvd_of_mem_divisors hr)]
  unfold F
  congr 1
  ring

theorem ladders_of_selberg {K : ℕ → ℕ → ℂ} (L : SelbergRule K) {w : ℕ → ℝ}
    (hd : ∀ m, 0 < m → ‖K m m‖ = w m^2)
    (hb : ∀ m n, 0 < m → 0 < n → ‖K m n‖ ≤ w m*w n) : PrimeLadders w := by
  intro p n hp hn hpn k
  have h := hp.pos
  dsimp only
  rw [pow_zero,one_mul,← hd _ (by positivity),← hd _ hn,selberg_telescope L hp hn hpn]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (hb _ _ (by positivity) (by positivity)))

end UniformDivisor.Spectral
end
end

/-! ## Petersson Rows -/

section
/-! Selberg's rule on the holomorphic trace in the level-one basis.
The summability proof includes the order-one Bessel function at weight two. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Erdos287 Erdos287.MaassPoincare Erdos287.HolomorphicPoincare
open DiAdditiveResearch.Arithmetic DiAdditiveResearch.Signed
open scoped ComplexConjugate

def holTest (k : ℕ) (x : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) * (-Complex.I)^k * Complex.besselJ (k-1 : ℕ) x

def holGram (k m n : ℕ) : ℂ := (if m=n then 1 else 0) + wholePair (holTest k) m n

lemma modulus_term (k m n q : ℕ) [NeZero q] :
    ordSlot 1 (holTest k) m n q =
      Erdos287.MaassPoincare.kloostermanSum q m n * normalizedBesselKernel k m n q := by
  have t : klDensity (m:ℤ) n q = signedKl q m n / (q:ℂ) := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => rfl
  rw [ordSlot,one_mul,t,kloostermanSum_eq_project,signed_sum_blue,signedKl_swap q n m]
  simp only [holTest,normalizedBesselKernel,argument,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

lemma holTest_decay {k : ℕ} (hk : 2 ≤ k) {X : ℝ} (hX : 0 ≤ X) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ q : ℝ, 1 ≤ q → ‖holTest k (X/q)‖ ≤ D/q := by
  let v := k-1
  have hv : 1 ≤ v := by unfold v;omega
  refine ⟨(2*Real.pi)*((X/2)^v / v.factorial * exp ((X/2)^2 / (v+1:ℝ))),
    by positivity,?_⟩
  intro q hq
  have h := one_pos.trans_le hq
  have hπ := Real.pi_pos
  have e := BlueMod.FI.PLBessel.norm_besselJ_natCast_le v ((X/q:ℝ):ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)] at e
  rw [holTest,norm_mul,norm_mul,norm_pow,norm_neg,Complex.norm_I,one_pow,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have u : X/q/2 ≤ X/2 := by gcongr;exact div_le_self hX hq
  have a : (X/q/2)^v ≤ (X/2)^v / q := by
    rw [div_right_comm,div_pow]
    exact div_le_div_of_nonneg_left (by positivity) h (le_self_pow₀ hq (by omega))
  refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2*Real.pi)).trans ?_
  calc
    _ ≤ (2*Real.pi)*((X/2)^v / q / v.factorial * exp ((X/2)^2 / (v+1:ℝ))) := by gcongr
    _ = _ := by ring

lemma modulus_inj : Function.Injective (fun q : Modulus 1 => q.val) :=
  fun _ _ => Subtype.ext

lemma modulus_range {q : ℕ} (h : q ∉ Set.range (fun q : Modulus 1 => q.val)) : q = 0 := by
  by_contra t
  exact h ⟨⟨q,Nat.pos_of_ne_zero t,one_dvd _⟩,rfl⟩

lemma modulus_summable {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (hn : 0 < n) :
    Summable (ordSlot 1 (holTest k) 1 n) := by
  let X := 4*Real.pi*√(((1:ℕ):ℝ)*n)
  obtain ⟨D,hD,d⟩ := holTest_decay hk (show 0 ≤ X by unfold X;positivity)
  have su : Summable (ordSlot 1 (holTest k) 1 n ∘ (fun q : Modulus 1 => q.val)) := by
    have s := ((SinglePrimeMoment.divisor_rpow_summable
      (by norm_num : (0:ℝ) < 1/2)).comp_injective modulus_inj).mul_left (D*√n)
    refine s.of_norm_bounded fun q => ?_
    have hq : (1:ℝ) ≤ q.val := by exact_mod_cast q.property.1
    have hq0 := one_pos.trans_le hq
    have t : klDensity ((1:ℕ):ℤ) (n:ℤ) q.val =
        Erdos287.MaassPoincare.kloostermanSum q.val 1 n / (q.val:ℂ) := by
      rw [kloostermanSum_eq_project,signed_sum_blue,signedKl_swap]
      have aux (b : ℕ) [NeZero b] : klDensity 1 n b = signedKl b 1 n / (b:ℂ) := by
        cases b with
        | zero => exact (NeZero.ne 0 rfl).elim
        | succ b => rfl
      simpa using aux q.val
    change ‖ordSlot 1 (holTest k) 1 n q.val‖ ≤ _
    rw [ordSlot,one_mul,t,norm_mul,norm_div,Complex.norm_natCast]
    apply (mul_le_mul (div_le_div_of_nonneg_right
      (norm_kloostermanSum_le_seed q.val 1 n hn) hq0.le) (d _ hq)
        (norm_nonneg _) (by positivity)).trans_eq
    have he : √q.val / (q.val:ℝ)^2 = (q.val:ℝ)^(-1 - (1/2:ℝ)) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_sub hq0];norm_num
    change _ = D*√n*((q.val.divisors.card:ℝ)*(q.val:ℝ)^(-1 - (1/2:ℝ)))
    rw [← he]
    ring
  exact ((modulus_inj.hasSum_iff (f:=ordSlot 1 (holTest k) 1 n)
    (fun _ h => by rw [modulus_range h,ordSlot_zero])).mp su.hasSum).summable

theorem holGram_selberg {k : ℕ} (hk : 2 ≤ k) : SelbergRule (holGram k) :=
  selberg_plus delta_selberg (wholePair_selberg (modulus_summable hk))

theorem holGram_sum {w n m : ℕ} (hw : 1 ≤ w) (hn : 0 < n) (hm : 0 < m) :
    HasSum (fun i => ((2*w-2).factorial:ℂ) *
      (spectralCoefficient ((nAtiveSpectralBasis 1 (2*w)).forms i) n *
        conj (spectralCoefficient ((nAtiveSpectralBasis 1 (2*w)).forms i) m)))
      (holGram (2*w) n m) := by
  unfold holGram wholePair
  rw [← modulus_inj.tsum_eq (by
    intro q hq
    by_contra h
    exact hq (by rw [modulus_range h,ordSlot_zero]))]
  simp_rw [modulus_term]
  exact (nAtiveSpectralBasis 1 (2*w)).hasSum_normalized_petersson_trace hw hn hm

end UniformDivisor.Spectral
end
end

/-! ## Hol Ladders -/

section
/-! The prime-power inequality for the actual weighted holomorphic mass.
The basis need not be simultaneous Hecke eigenvectors. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Erdos287 Erdos287.MaassPoincare Erdos287.HolomorphicPoincare
open BlueMod.FI Filter
open scoped ComplexConjugate Topology

lemma finite_gram_cs {ι : Type*} (s : Finset ι) (a b : ι → ℂ) (c : ℝ) (hc : 0 ≤ c) :
    ‖∑ i ∈ s, (c:ℂ)*(a i*conj (b i))‖ ≤
      √‖∑ i ∈ s, (c:ℂ)*(a i*conj (a i))‖ * √‖∑ i ∈ s, (c:ℂ)*(b i*conj (b i))‖ := by
  have e (z : ι → ℂ) :
      ‖∑ i ∈ s, (c:ℂ)*(z i*conj (z i))‖ = c*∑ i ∈ s, ‖z i‖^2 := by
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,
      ←Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg
        (Finset.sum_nonneg (fun i (_ : i ∈ s) => mul_nonneg hc (sq_nonneg ‖z i‖))),
      Finset.mul_sum]
  rw [e,e,Real.sqrt_mul hc,Real.sqrt_mul hc,mul_mul_mul_comm,Real.mul_self_sqrt hc]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc,Complex.norm_conj,
    ←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖a i‖)
    (fun i => ‖b i‖)) hc

lemma holGram_cs {w : ℕ} (hw : 1 ≤ w) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ‖holGram (2*w) m n‖ ≤ √‖holGram (2*w) m m‖*√‖holGram (2*w) n n‖ := by
  have a := holGram_sum hw hm hm
  have b := holGram_sum hw hn hn
  have c := holGram_sum hw hm hn
  unfold HasSum at a b c
  apply le_of_tendsto_of_tendsto' c.norm
    (a.norm.sqrt.mul b.norm.sqrt)
  intro s
  simpa using finite_gram_cs s
    (fun i => spectralCoefficient ((nAtiveSpectralBasis 1 (2*w)).forms i) m)
    (fun i => spectralCoefficient ((nAtiveSpectralBasis 1 (2*w)).forms i) n)
    (↑(2*w-2).factorial) (by positivity)

def holUnit (k m : ℕ) := specModel.hol 1 {(m:ℤ)} BlueMod.FI.one k

lemma holUnit_nonneg (k m) : 0 ≤ holUnit k m := specModel.hol_nonneg _ _ _ _

lemma holUnit_eq {w : ℕ} (hw : 1 ≤ w) (m : ℕ) (hm : 0 < m) :
    holUnit (2*w) m = ((2*w-1:ℕ):ℝ) * ‖holGram (2*w) m m‖ := by
  have e := (holGram_sum hw hm hm).tsum_eq.symm
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,tsum_mul_left,← Complex.ofReal_tsum] at e
  change repoHol 1 {(m:ℤ)} BlueMod.FI.one (2*w) = _
  unfold repoHol
  rw [dite_eq_left (show 0 < (1:ℕ) ∧ 2 ≤ 2*w ∧ Even (2*w) from
    ⟨one_pos,by omega,even_two_mul w⟩),e,norm_mul,Complex.norm_natCast,Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg (fun _ => sq_nonneg _))]
  simp [BlueMod.FI.one,mul_assoc]

theorem holUnit_ladder (k : ℕ) : PrimeLadders (fun m => √(holUnit k m)) := by
  by_cases he : 2 ≤ k ∧ Even k
  · obtain ⟨t,⟨w,rfl⟩⟩ := he
    rw [←two_mul]
    have hw : 1 ≤ w := by omega
    have a := ladders_of_selberg (holGram_selberg (k:=2*w) (by omega))
      (fun m _ => (Real.sq_sqrt (norm_nonneg (holGram (2*w) m m))).symm)
      (holGram_cs hw)
    intro p n hp hn hpn i
    have pp := hp.pos
    have z := a p n hp hn hpn i
    dsimp only at z ⊢
    simp only [Real.sq_sqrt (holUnit_nonneg _ _)]
    rw [holUnit_eq hw _ (by positivity),holUnit_eq hw _ (by positivity),
      holUnit_eq hw _ (by positivity),holUnit_eq hw _ (by positivity),Real.sqrt_mul (by positivity),
      Real.sqrt_mul (Nat.cast_nonneg (α:=ℝ) (2*w-1)),mul_mul_mul_comm (√(((2*w-1:ℕ):ℝ))),
      Real.mul_self_sqrt (by positivity),←mul_add]
    simp only [Real.sq_sqrt (norm_nonneg _)] at z
    exact mul_le_mul_of_nonneg_left z (by positivity)
  · have a (m : ℕ) : holUnit k m = 0 := by
      change repoHol 1 {(m:ℤ)} BlueMod.FI.one k = _
      simp [repoHol,he]
    intro p n hp hn nd j
    simp [a]

theorem holRow_ladder (K : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    PrimeLadders (fun m => √(holRow m K y)) := by
  intro p n hp hn hpn i
  let U (m k : ℕ) := wdec y k * holUnit k m
  have u (m k) : 0 ≤ U m k := mul_nonneg (wdec_nonneg hy k (Nat.cast_nonneg k))
    (holUnit_nonneg _ _)
  have e (m) : holRow m K y = ∑ k ∈ Finset.range K, U m k := rfl
  dsimp only
  simp only [e,Real.sq_sqrt (Finset.sum_nonneg (fun k _ => u _ k))]
  apply le_trans _ (add_le_add le_rfl
    (Real.sum_sqrt_mul_sqrt_le (Finset.range K) (u (p^i*n)) (u (p^(i+2)*n))))
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have z := holUnit_ladder k p n hp hn hpn i
  dsimp only at z
  simp only [Real.sq_sqrt (holUnit_nonneg _ _)] at z
  have a := wdec_nonneg hy k (Nat.cast_nonneg k)
  unfold U
  rw [Real.sqrt_mul a,Real.sqrt_mul a,mul_mul_mul_comm (√(wdec y k)),Real.mul_self_sqrt a,
    ←mul_add]
  exact mul_le_mul_of_nonneg_left z a

end UniformDivisor.Spectral
end
end

/-! ## Local Power -/

section
/-! Recover uniformity from growth at each fixed prime, with no
uniformity in the prime, spectral cutoff, or height as input. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Filter BlueMod.FI MeasureTheory

def LocalPower (W : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → PrimeGrowth (fun n => √(W n)) (0+δ)

def LocalHol : Prop := ∀ k : ℕ, LocalPower (fun n => holRow n k 1)

def LocalMaass : Prop := ∀ U : ℝ, LocalPower (fun n => maassRow n U 1)

def WeilEnergy (W : ℕ → ℝ) (y ε C : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → W m ≤ C*(y^2+√m)*((m:ℝ)*y)^ε

lemma WeilEnergy.coarse {W : ℕ → ℝ} {y ε C : ℝ} (h : WeilEnergy W y ε C)
    (hy : 1 ≤ y) (he : ε ≤ 1/2) (hc : 0 ≤ C) : SparseGrowth (fun n => √(W n)) 1 := by
  intro p n hp hn _
  have yp := one_pos.trans_le hy
  have pp := hp.pos
  refine ⟨√(C*(y^2+1)*y)*(n:ℝ),frequently_atTop.mpr ?_⟩
  intro r
  refine ⟨r,le_rfl,?_⟩
  rw [Real.rpow_one,mul_assoc,mul_comm (n:ℝ),← Nat.cast_pow,← Nat.cast_mul]
  let m := p^r*n
  have hm : 0 < m := by unfold m;positivity
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have a : √(m:ℝ) ≤ m := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have b := Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le h1 hy)
    (show ε ≤ (1:ℝ) by linarith)
  rw [Real.rpow_one] at b
  change √(W m) ≤ √(C*(y^2+1)*y)*(m:ℝ)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(h _ hm).trans ?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ C*((y^2+1)*m)*((m:ℝ)*y) := by
      have hu : y^2+√m ≤ (y^2+1)*m := by
        nlinarith only [a,mul_le_mul_of_nonneg_left h1 (sq_nonneg y)]
      gcongr
    _ = _ := by ring

lemma LocalPower.mono {W V : ℕ → ℝ} (h : LocalPower V)
    {B : ℝ} (hb : 0 ≤ B) (hv : ∀ n, 0 < n → W n ≤ B*V n) : LocalPower W := by
  intro δ hd p hp
  obtain ⟨C,hC⟩ := h δ hd p hp
  refine ⟨√B*C,hC.mono ?_⟩
  intro r hr
  apply (Real.sqrt_le_sqrt (hv _ (pow_pos hp.pos r))).trans
  rw [Real.sqrt_mul hb,mul_assoc]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

lemma WeilEnergy.unit {W : ℕ → ℝ} {y ε C : ℝ} (h : WeilEnergy W y ε C)
    (hy : 1 ≤ y) (hc : 0 ≤ C) : W 1 ≤ 2*C*y^2*y^ε := by
  have u := h 1 one_pos
  simp only [Nat.cast_one,Real.sqrt_one,one_mul] at u
  apply u.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) hy) hc]

set_option maxHeartbeats 700000 in
theorem uniform_energy {ε y C D : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) (hc : 0 < C)
    (hd : 0 < D) (d : ∀ m : ℕ, 1 ≤ m → (m.divisors.card:ℝ) ≤ D*(m:ℝ)^(ε/4))
    (hy : 1 ≤ y) {W : ℕ → ℝ} (hw : ∀ n, 0 ≤ W n) (h : WeilEnergy W y ε C)
    (L : PrimeLadders (fun n => √(W n))) (A : LocalPower W) (m : ℕ) (hm : 0 < m) :
    W m ≤ (2*C*D^2)*(y^2*(m:ℝ)^(0:ℝ))*((m:ℝ)*y)^ε := by
  have h0 (n) := Real.sqrt_nonneg (W n)
  have s := sparse_of_prime h0 L zero_le_one (h.coarse hy he' hc.le) (A (ε/4) (by positivity))
  have u := uniform_of_sparse h0 L (by positivity) s m hm
  have v := pow_le_pow_left₀ (h0 _) u 2
  rw [Real.sq_sqrt (hw _),mul_pow,Real.sq_sqrt (hw _)] at v
  have m0 : (0:ℝ) < m := by positivity
  have yp := one_pos.trans_le hy
  apply v.trans
  calc
    _ ≤ (D*(m:ℝ)^(ε/4)*(m:ℝ)^(0+ε/4))^2 * (2*C*y^2*y^ε) := by
      have j := d _ hm
      have k := h.unit hy hc.le
      have z := hw 1
      gcongr
    _ = _ := by
      have a : ((m:ℝ)^(ε/4)*(m:ℝ)^(0+ε/4))^2 = (m:ℝ)^(0:ℝ)*(m:ℝ)^ε := by
        rw [←Real.rpow_add m0,sq,←Real.rpow_add m0,←Real.rpow_add m0]
        congr 1
        ring
      rw [mul_assoc D,mul_pow D,a,Real.mul_rpow m0.le yp.le]
      ring

lemma wdec_compare {y : ℝ} (hy : 1 ≤ y) (t : ℝ) :
    wdec y t ≤ y^3 * wdec 1 t := by
  have a := one_pos.trans_le hy
  have b : 0 < max 1 t := lt_of_lt_of_le one_pos (le_max_left ..)
  unfold wdec
  rw [←mul_pow,←mul_div_assoc,mul_one]
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left a.le b (max_le_max hy le_rfl)) 3

lemma holRow_compare {y : ℝ} (hy : 1 ≤ y) (m k : ℕ) :
    holRow m k y ≤ y^3 * holRow m k 1 := by
  unfold holRow massH
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (wdec_compare hy _) (specModel.hol_nonneg _ _ _ _)

theorem hol_power (H : LocalHol) : HolPower := by
  intro ε he he'
  obtain ⟨C,hC,h⟩ := mside_hol he he'
  obtain ⟨D,hD,d⟩ := tau_bound (show 0 < ε/4 by positivity)
  refine ⟨2*C*D^2,by positivity,?_⟩
  intro m k y hm hy
  have y0 := (one_pos.trans_le hy).le
  have u : WeilEnergy (fun n => holRow n k y) y ε C := by
    intro n hn
    simpa only [holRow,Nat.gcd_one_left,Nat.cast_one,one_mul,div_one] using h 1 n k y one_pos hn hy
  exact uniform_energy he he' hC hD d hy (fun n => massH_nonneg _ _ _ _ _ y0)
    u (holRow_ladder k y0) ((H k).mono (by positivity : 0 ≤ y^3)
      (fun i _ => holRow_compare hy i k)) m hm

end UniformDivisor.Spectral
end
end
