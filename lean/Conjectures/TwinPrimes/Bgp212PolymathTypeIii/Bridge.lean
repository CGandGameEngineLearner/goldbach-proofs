import Conjectures.TwinPrimes.Bgp212PolymathTypeIii.Global
-- Finite support identities adapted from Bgp212HarmanReduction.Core (Apache-2.0).
namespace BgpSingle
open PrimeGap186 Finset
def AsympEq' (lo hi x y : ℝ) : Prop := lo * y ≤ x ∧ x ≤ hi * y

def IsCoeff' (C : ℝ) (k l : ℕ) (α : ℕ → ℂ) : Prop :=
  ∀ n ≥ (1 : ℕ), ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ k * (1 + Real.log n) ^ l

def LocScale' (c₀ c₁ : ℝ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
  ∀ n ≥ (1 : ℕ), α n ≠ 0 → c₀ * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ c₁ * N

def DConv' (α β : ℕ → ℂ) : ℕ → ℂ :=
  fun n ↦ ∑ d ∈ n.divisors, α d * β (n / d)

noncomputable def SumErr' (f : ℕ → ℂ) (d a : ℕ) : ℂ :=
  (∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD d]}, f n) -
    (1 / (Nat.totient d : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n d}, f n

def CopBelow' (a : ℕ) (x : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → Nat.Coprime a p

def IsSmooth' (c C : ℝ) (b : ℕ → ℝ) (m : ℕ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
  ∃ ψ : ℝ → ℂ, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) ψ ∧
    (∀ t : ℝ, ψ t ≠ 0 → t ∈ Set.Icc c C) ∧
    (∀ (j : ℕ) (t : ℝ), ‖iteratedDeriv j ψ t‖ ≤ b j * (Real.log N) ^ m j) ∧
    ∀ n : ℕ, α n = ψ ((n : ℝ) / N)

lemma coprime_of_coprimeBelow {a q : ℕ} {x : ℝ}
    (hq1 : 1 ≤ q) (hqx : (q : ℝ) ≤ x) (ha : CopBelow' a x) :
    Nat.Coprime a q := by
  by_contra hnc
  have hg : a.gcd q ≠ 1 := hnc
  have hp : (a.gcd q).minFac.Prime := Nat.minFac_prime hg
  have hpdvd : (a.gcd q).minFac ∣ a.gcd q := Nat.minFac_dvd _
  have hpa : (a.gcd q).minFac ∣ a := hpdvd.trans (Nat.gcd_dvd_left a q)
  have hpq : (a.gcd q).minFac ∣ q := hpdvd.trans (Nat.gcd_dvd_right a q)
  have hqpos : 0 < q := by omega
  have hple : (a.gcd q).minFac ≤ q := Nat.le_of_dvd hqpos hpq
  have hpx : ((a.gcd q).minFac : ℝ) ≤ x := (Nat.cast_le.mpr hple).trans hqx
  have hcop : Nat.Coprime a (a.gcd q).minFac := ha _ hp hpx
  have hd1 : (a.gcd q).minFac ∣ 1 := by
    have := Nat.dvd_gcd hpa (dvd_refl _)
    rwa [hcop.gcd_eq_one] at this
  exact hp.not_dvd_one hd1

lemma finsum_mem_finsupp (f : ℕ →₀ ℂ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ᶠ n ∈ {n : ℕ | P n}, f n) = ∑ n ∈ f.support, if P n then f n else 0 := by
  rw [finsum_mem_def]
  have hsub : Function.support (Set.indicator {n : ℕ | P n} (fun n => f n)) ⊆ (f.support : Set ℕ) := by
    intro n hn
    rw [Function.mem_support] at hn
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0
    apply hn
    simp [Set.indicator_apply, h0]
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [Set.indicator_apply]

lemma coeff_mul_eq_dconv (u v : MonoidAlgebra ℂ ℕ)
    (hu0 : u.coeff 0 = 0) (hv0 : v.coeff 0 = 0) (n : ℕ) :
    (u * v).coeff n = DConv' (fun k => u.coeff k) (fun k => v.coeff k) n := by
  unfold DConv'
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.divisors_zero, Finset.sum_empty]
    by_contra hne
    have hmem : (0 : ℕ) ∈ (u * v).coeff.support := Finsupp.mem_support_iff.mpr hne
    have hsub := MonoidAlgebra.support_coeff_mul_subset u v hmem
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_mul.mp hsub
    rcases mul_eq_zero.mp hab with rfl | rfl
    · exact Finsupp.mem_support_iff.mp ha hu0
    · exact Finsupp.mem_support_iff.mp hb hv0
  · rw [MonoidAlgebra.coeff_mul_antidiag u v n n.divisorsAntidiagonal
      (by simp [Nat.mem_divisorsAntidiagonal, hn])]
    exact Nat.sum_divisorsAntidiagonal (fun d k => u.coeff d * v.coeff k)

noncomputable def mods (x om δ : ℝ) := by
  classical
  exact (Finset.Icc 1 ⌊x ^ (1/2 + 2*om)⌋₊).filter (fun d => ∃ r : ℕ, r ∣ d ∧
    x ^ (1/3 + 4*δ/3 - 4*om/3 - δ) < r ∧ (r:ℝ) < x ^ (1/3 + 4*δ/3 - 4*om/3))

lemma modBounds {x om δ : ℝ} (hx : 1 ≤ x) (ho : om < 1/12) {q : ℕ}
    (hq : q ∈ mods x om δ) : 1 ≤ q ∧ (q:ℝ) ≤ x ^ (1/2 + 2*om) ∧
      (q:ℝ) ≤ x ∧ Cut x om (4*δ) q := by
  classical
  obtain ⟨hmem,r,hr,hlo,hhi⟩ := mem_filter.mp hq
  have hi := (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hx) (1/2+2*om))).trans'
    (Nat.cast_le.mpr (mem_Icc.mp hmem).2)
  refine ⟨(mem_Icc.mp hmem).1, hi, hi.trans ?_,r,hr,?_,hhi⟩
  · simpa using Real.rpow_le_rpow_of_exponent_le hx (by linarith : 1/2+2*om ≤ 1)
  · rwa [show 4*δ/4 = δ by ring]

lemma smoothLoc {c b N : ℝ} {B : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℂ}
    (hn : 1 ≤ N) (hf : IsSmooth' c b B m f N) : LocScale' c b f N := by
  obtain ⟨ψ,_,hs,_,h⟩ := hf
  intro n _ hh
  rw [h] at hh
  have hp := zero_lt_one.trans_le hn
  exact ⟨(le_div_iff₀ hp).mp (hs _ hh).1, (div_le_iff₀ hp).mp (hs _ hh).2⟩

lemma scale_bounds {M R S T H x : ℝ} (hm : 1 ≤ M) (hr : 1 ≤ R) (hs : 1 ≤ S) (ht : 1 ≤ T)
    (h : M*R*S*T ≤ H*x) : M ≤ H*x ∧ R ≤ H*x ∧ S ≤ H*x ∧ T ≤ H*x := by
  have hmr := one_le_mul_of_one_le_of_one_le hm hr
  have hmrs := one_le_mul_of_one_le_of_one_le hmr hs
  have h' := (le_mul_of_one_le_right (zero_le_one.trans hmrs) ht).trans h
  have h'' := (le_mul_of_one_le_right (zero_le_one.trans hmr) hs).trans h'
  exact ⟨(le_mul_of_one_le_right (zero_le_one.trans hm) hr).trans h'',
    (le_mul_of_one_le_left (zero_le_one.trans hr) hm).trans h'',
    (le_mul_of_one_le_left (zero_le_one.trans hs) hmr).trans h',
    (le_mul_of_one_le_left (zero_le_one.trans ht) hmrs).trans h⟩

def Env (R : ℝ) (F : ℕ → ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 0 < n → (‖f n‖ ≤ F n ∧ (f n ≠ 0 → (n:ℝ) ≤ R))

noncomputable def mix (F G : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, F d * G (n/d)

lemma envConv {R S : ℝ} {F G : ℕ → ℝ} {f g : ℕ → ℂ} (hf : Env R F f) (hg : Env S G g) :
    Env (R*S) (mix F G) (DConv' f g) := by
  intro n hn
  have pos (d : ℕ) (hd : d ∈ n.divisors) : 0 < d ∧ 0 < n/d := by
    exact ⟨Nat.pos_of_mem_divisors hd, Nat.div_pos (Nat.le_of_dvd hn
      (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)⟩
  constructor
  · exact (norm_sum_le _ _).trans (sum_le_sum fun d hd =>
      (norm_mul (f d) (g (n/d))).le.trans
        (mul_le_mul (hf d (pos d hd).1).1 (hg (n/d) (pos d hd).2).1 (norm_nonneg _)
          ((norm_nonneg _).trans (hf d (pos d hd).1).1)))
  · intro h
    obtain ⟨d,hd,he⟩ := exists_ne_zero_of_sum_ne_zero h
    have hab := mul_ne_zero_iff.mp he
    have heq : (d:ℝ) * ((n/d : ℕ):ℝ) = n := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    rw [← heq]
    exact mul_le_mul ((hf d (pos d hd).1).2 hab.1) ((hg _ (pos d hd).2).2 hab.2)
      (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ((hf d (pos d hd).1).2 hab.1))

lemma envSum {R : ℝ} {F : ℕ → ℝ} {f : ℕ → ℂ} (hf : Env R F f) (h0 : f 0 = 0)
    (s : Set ℕ) : ‖∑ᶠ n ∈ s, f n‖ ≤ ∑ n ∈ Icc 1 ⌊R⌋₊, F n := by
  classical
  rw [finsum_mem_def]
  have hsub : Function.support (s.indicator f) ⊆ ↑(Icc 1 ⌊R⌋₊) := by
    intro n hn
    have hne : f n ≠ 0 := fun e => hn (by simp [Set.indicator_apply,e])
    have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hne h0)
    exact mem_Icc.mpr ⟨hn0,Nat.le_floor ((hf _ hn0).2 hne)⟩
  rw [finsum_eq_sum_of_support_subset _ hsub]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n hn
  have h := (hf n (mem_Icc.mp hn).1).1
  by_cases hns : n ∈ s
  · simpa [hns] using h
  · simpa [hns] using (norm_nonneg _).trans h

lemma smallRange (D : ℝ) (k l : ℕ) (c b H A X : ℝ) (hb : 0 < b) (hH : 0 < H)
    (hA : 0 < A) (hX : 1 < X) :
    ∃ K : ℝ, ∀ x : ℝ, 3 ≤ x → x ≤ X → ∀ (om δ : ℝ), om < 1/12 →
      ∀ (α f g h : ℕ → ℂ) (M R S T : ℝ) (a : ℕ),
      1 ≤ M → 1 ≤ R → 1 ≤ S → 1 ≤ T → M*R*S*T ≤ H*x →
      IsCoeff' D k l α → IsCoeff' D k l f → IsCoeff' D k l g → IsCoeff' D k l h →
      LocScale' c b α M → LocScale' c b f R → LocScale' c b g S → LocScale' c b h T →
      ∑ q ∈ mods x om δ with Squarefree q, ‖SumErr' (DConv' (DConv' (DConv' α f) g) h) q a‖ ≤
        K*x/(Real.log x)^A := by
  let F : ℕ → ℝ := fun n => D * (n.divisors.card : ℝ) ^ k * (1+Real.log n)^l
  let B := b * (H*X)
  let L := ∑ n ∈ Icc 1 ⌊B*B*B*B⌋₊, mix (mix (mix F F) F) F n
  let U := ∑ _q ∈ Icc 1 ⌊X⌋₊, (|L| + |L|)
  refine ⟨U * (Real.log X)^A, ?_⟩
  intro x hx hxX om δ ho α f g h M R S T a hM hR hS hT ht ha hf hg hh la lf lg lh
  have hx1 : 1 < x := by linarith
  have hx0 := zero_lt_one.trans hx1
  obtain ⟨m,r,s,t⟩ := scale_bounds hM hR hS hT (ht.trans (mul_le_mul_of_nonneg_left hxX hH.le))
  have mk (v : ℕ → ℂ) (V : ℝ) (hv : IsCoeff' D k l v) (lv : LocScale' c b v V)
      (hV : V ≤ H*X) : Env B F v := fun n hn => ⟨hv n hn, fun he =>
    (lv n hn he).2.trans (mul_le_mul_of_nonneg_left hV hb.le)⟩
  have env := envConv (envConv (envConv (mk α M ha la m) (mk f R hf lf r)) (mk g S hg lg s))
    (mk h T hh lh t)
  have h0 : DConv' (DConv' (DConv' α f) g) h 0 = 0 := by simp [DConv']
  have hsum (s : Set ℕ) : ‖∑ᶠ n ∈ s, DConv' (DConv' (DConv' α f) g) h n‖ ≤ |L| :=
    (envSum env h0 s).trans (le_abs_self L)
  have hu : 0 ≤ U := by unfold U; positivity
  have hlx := Real.log_pos hx1
  have hlX := Real.log_pos hX
  refine le_trans (b := U) ?_ ?_
  · refine (sum_le_sum (g := fun _ => |L|+|L|) ?_).trans
      (sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity))
    · intro q hq
      have hq1 := (modBounds hx1.le ho (mem_filter.mp hq).1).1
      have hz : (1:ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq1)
      unfold SumErr'
      rw [one_div_mul_eq_div]
      refine (norm_sub_le _ _).trans (add_le_add (hsum _) ?_)
      rw [norm_div, Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) hz).trans (hsum _)
    · intro q hq
      have hhq := modBounds hx1.le ho (mem_filter.mp hq).1
      exact mem_Icc.mpr ⟨hhq.1,Nat.le_floor (hhq.2.2.1.trans hxX)⟩
  · apply (le_div_iff₀ (Real.rpow_pos_of_pos hlx A)).mpr
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlx.le (Real.log_le_log hx0 hxX) hA.le)
      hu).trans (le_mul_of_one_le_right (by positivity) hx1.le)
end BgpSingle

namespace BgpSingle
open PrimeGap186 Finset

lemma zeroConv (α β : ℕ → ℂ) : DConv' α β 0 = 0 := by simp [DConv']

lemma joinConv (α β : ℕ →₀ ℂ) (f g : ℕ → ℂ)
    (hf : ∀ n, α n = f n) (hg : ∀ n, β n = g n) (h0 : f 0 = 0) (h1 : g 0 = 0) :
    ∀ n, finiteConvolution α β n = DConv' f g n := by
  intro n
  have h := coeff_mul_eq_dconv (MonoidAlgebra.ofCoeff α) (MonoidAlgebra.ofCoeff β)
    ((hf 0).trans h0) ((hg 0).trans h1) n
  simpa only [finiteConvolution, MonoidAlgebra.coeff_ofCoeff, hf, hg] using h

lemma fourConv (α β γ ξ : ℕ →₀ ℂ) (a b c d : ℕ → ℂ)
    (ha : α 0 = 0) (ha' : ∀ n : ℕ, 1 ≤ n → α n = a n)
    (hb : ∀ n, β n = b n) (hc : ∀ n, γ n = c n) (hd : ∀ n, ξ n = d n)
    (hb0 : b 0 = 0) (hc0 : c 0 = 0) (hd0 : d 0 = 0) :
    (fun n => finiteConvolution α (finiteConvolution β (finiteConvolution γ ξ)) n) =
      DConv' (DConv' (DConv' a b) c) d := by
  have hab (n : ℕ) : finiteConvolution α β n = DConv' a b n := by
    rw [joinConv α β α b (fun _ => rfl) hb ha hb0 n]
    exact sum_congr rfl fun m hm => by rw [ha' _ (Nat.pos_of_mem_divisors hm)]
  have habc := joinConv _ _ _ _ hab hc (zeroConv _ _) hc0
  have habcd := joinConv _ _ _ _ habc hd (zeroConv _ _) hd0
  funext n
  rw [← habcd n]
  simp only [finiteConvolution,MonoidAlgebra.ofCoeff_coeff,mul_assoc]

lemma errorBridge (F : ℕ →₀ ℂ) (d : ℕ+) (a : ℕ) :
    SumErr' F d a =
      (∑ n ∈ F.support, if (n : ZMod (d:ℕ)) = ((a:ℤ) : ZMod (d:ℕ)) then F n else 0) -
      ((d:ℕ).totient : ℂ)⁻¹ * (∑ n ∈ F.support, if Nat.Coprime n d then F n else 0) := by
  classical
  unfold SumErr'
  rw [finsum_mem_finsupp F (fun n => n ≡ a [MOD (d:ℕ)]),
      finsum_mem_finsupp F (fun n => Nat.Coprime n d)]
  simp only [Int.cast_natCast,ZMod.natCast_eq_natCast_iff,one_div]

noncomputable def qset (x om δ : ℝ) : Finset ℕ+ := by
  classical
  exact ((mods x om δ).filter Squarefree).preimage (fun q : ℕ+ => (q:ℕ))
    (fun _ _ _ _ h => PNat.eq h)

lemma geom {x om δ C e : ℝ} (hx : 1 ≤ x) (ho : om < 1/12) (hC : 1 ≤ C) (he : 0 < e)
    (q : ℕ+) (hq : q ∈ qset x om δ) :
    Squarefree (q:ℕ) ∧ Cut x om (4*δ) (q:ℕ) ∧
      (q:ℝ) ≤ C*x^(1/2+2*om+e/4) := by
  classical
  obtain ⟨hq',hs⟩ := mem_filter.mp (mem_preimage.mp hq)
  obtain ⟨_,h1,_,hcut⟩ := modBounds hx ho hq'
  have hx0 := zero_lt_one.trans_le hx
  exact ⟨hs,hcut,h1.trans ((Real.rpow_le_rpow_of_exponent_le hx
    (show 1/2+2*om ≤ 1/2+2*om+e/4 by linarith)).trans
    (le_mul_of_one_le_left (by positivity) hC))⟩

lemma qUnit {x om δ : ℝ} {a : ℕ} (hx : 1 ≤ x) (ho : om < 1/12) (ha : CopBelow' a x)
    (q : ℕ+) (hq : q ∈ qset x om δ) : IsUnit ((a:ℤ) : ZMod (q:ℕ)) := by
  classical
  obtain ⟨hq',_⟩ := mem_filter.mp (mem_preimage.mp hq)
  rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
  exact coprime_of_coprimeBelow q.pos (modBounds hx ho hq').2.2.1 ha

lemma sumQ (x om δ : ℝ) (F : ℕ →₀ ℂ) (a : ℕ) :
    (∑ d ∈ mods x om δ with Squarefree d, ‖SumErr' F d a‖) =
      ∑ q ∈ qset x om δ,
        ‖(∑ n ∈ F.support, if (n : ZMod (q:ℕ)) = ((a:ℤ) : ZMod (q:ℕ)) then F n else 0) -
          ((q:ℕ).totient : ℂ)⁻¹ * (∑ n ∈ F.support, if Nat.Coprime n q then F n else 0)‖ := by
  classical
  symm
  refine sum_bij (fun q _ => (q:ℕ)) (fun q hq => mem_preimage.mp hq)
    (fun _ _ _ _ h => PNat.eq h) ?_ (fun q _ => congrArg norm (errorBridge F q a).symm)
  intro d hd
  have hp := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  exact ⟨⟨d,hp⟩,mem_preimage.mpr hd,rfl⟩

end BgpSingle
