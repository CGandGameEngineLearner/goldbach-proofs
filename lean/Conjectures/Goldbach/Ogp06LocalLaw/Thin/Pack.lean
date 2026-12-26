import Conjectures.Goldbach.Ogp06LocalLaw.Tauber.Terms

section
/-! Harmonic packing for a fixed, arbitrarily long interval of primes.
The small prime cutoff is independent of the sampling scale. -/
noncomputable section
open Finset Filter OGP.Sieve
open DeltaTransfer (sift tri tripos total total_nn partial_le logCost logCost_nn)
open scoped Classical
namespace OGP.Thin

def band (A B : ℕ) := Nat.primesLE B \ Nat.primesLE A

variable {W : ℕ → ℝ} {A B H p : ℕ} {ε : ℝ}

lemma band_mem : p ∈ band A B ↔ p.Prime ∧ A < p ∧ p ≤ B := by
  rw [band,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
  rw [← not_le]
  tauto

lemma pack (hW : Weight W) (hb : B ≤ H) {P : Finset ℕ} (hs : Nat.primesLE B ⊆ P) :
    (∑ n ∈ Icc 1 B, w W n) * mass W H P ≤ ∑ n ∈ Icc 1 (H*H), w W n := by
  have hc (n m : ℕ) (hn : n ∈ Icc 1 B) (hm : m ∈ sift H P) :
      n.Coprime m := by
    apply Nat.coprime_of_dvd
    intro p hp hpn hpm
    have he := (Nat.le_of_dvd (mem_Icc.mp hn).1 hpn).trans (mem_Icc.mp hn).2
    exact (mem_filter.mp hm).2 p (hs (Nat.mem_primesLE.mpr ⟨he,hp⟩)) hpm
  unfold mass
  rw [sum_mul_sum,← sum_product']
  refine sum_le_sum_of_injOn (fun t : ℕ × ℕ => t.1*t.2) ?_ ?_ ?_ (fun n _ _ => wpos hW n)
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd heq
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc',hd⟩ := mem_product.mp hcd
    change a*b = c*d at heq
    have h : a = c := Nat.dvd_antisymm
      ((hc a d ha hd).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a b : a ∣ c*d))
      ((hc c b hc' hb).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right c d : c ∣ a*b))
    subst c
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (mem_Icc.mp ha).1 heq)
  · intro t ht
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ht
    obtain ⟨ha,hb'⟩ := mem_product.mp hab
    obtain ⟨ha1,ha2⟩ := mem_Icc.mp ha
    obtain ⟨hb1,hb2⟩ := mem_Icc.mp (mem_filter.mp hb').1
    exact mem_Icc.mpr ⟨Nat.mul_pos ha1 hb1,Nat.mul_le_mul (ha2.trans hb) hb2⟩
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    exact (wmul hW (mem_Icc.mp ha).1 (mem_Icc.mp (mem_filter.mp hb).1).1 (hc a b ha hb)).symm.le

lemma harmonic_growth (hW : Weight W) :
    Tendsto (fun B => ∑ n ∈ Icc 1 B, w W n) atTop atTop := by
  obtain ⟨c,hc,h⟩ := hW.lower
  exact tendsto_atTop_mono' atTop h (Shift.log_lim.const_mul_atTop hc)

lemma sift_loss (hW : Weight W) (hd : Power W) (A : ℕ) (he : 0 < ε) :
    ∃ B : ℕ, A ≤ B ∧ ∀ᶠ H : ℕ in atTop, ∑ n ∈ sift H (band A B), W n ≤ ε*H := by
  obtain ⟨C,hC,h⟩ := upper_square hW
  let D := Real.exp (8*total*(∑ p ∈ Nat.primesLE A, 1/(p:ℝ)))
  have hD : 0 < D := Real.exp_pos _
  have hh : 0 < 1 + logCost := add_pos_of_pos_of_nonneg one_pos logCost_nn
  let K := (1+logCost)*D
  have hk : 0 < K := mul_pos hh hD
  obtain ⟨B,hb,hB⟩ := ((eventually_ge_atTop A).and
    ((harmonic_growth hW).eventually_ge_atTop (K*C/ε))).exists
  refine ⟨B,hb,?_⟩
  filter_upwards [eventually_ge_atTop B,Shift.log_lim.eventually_ge_atTop 1] with H hhB hl
  let P := Nat.primesLE A ∪ band A B
  have hs : Nat.primesLE B ⊆ P := fun p hp => by
    by_cases h : p ∈ Nat.primesLE A
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h⟩)
  have hp : 0 < Real.log H := zero_lt_one.trans_le hl
  have hm := (mul_le_mul_of_nonneg_right hB (mass_pos hW H P)).trans
    ((pack hW hhB hs).trans (h H hl))
  have hv : K * mass W H P ≤ ε * Real.log H := by
    rw [div_mul_eq_mul_div,div_le_iff₀ he] at hm
    apply (mul_le_mul_iff_right₀ hC).mp
    linarith only [hm]
  have hu : mass W H (band A B) ≤ D * mass W H P :=
    put_all hW hd H _ (Nat.primesLE A) fun p h => (Nat.mem_primesLE.mp h).2
  refine (mean_by_mass hW hd hl _).trans
    ((mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (1+logCost)*H/Real.log H)).trans ?_)
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  unfold K at hv
  linarith only [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) H)]

end OGP.Thin
end
end

section
/-! Uniform bounds for all multiples of a large prime square.
Use the exact multiplicity decomposition of the weight. -/
noncomputable section
open Finset Filter
open DeltaTransfer (tri tripos total total_nn partial_le)
open scoped Classical
namespace OGP.Thin

def UpperBy (W : ℕ → ℝ) (D : ℝ) :=
  ∀ X : ℕ, ∀ S : Finset ℕ, S ⊆ Icc 1 X → ∑ n ∈ S, W n ≤ D * X

variable {W : ℕ → ℝ} {X p j : ℕ} {S : Finset ℕ} {D ε : ℝ}

lemma upper (hw : Weight W) : ∃ D, 0 < D ∧ UpperBy W D := by
  obtain ⟨D,hD,h⟩ := hw.upper
  refine ⟨D,hD,fun X S hs => ?_⟩
  rw [show Icc 1 X = Ioc 0 X by ext; simp; omega] at hs
  exact (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => hw.pos _).trans (h X)

lemma small_tail {g : ℕ → ℝ} (hs : Summable g) (he : 0 < ε) :
    ∃ A : ℕ, ∀ J : Finset ℕ, (∀ j ∈ J, A < j) → ∑ j ∈ J, g j ≤ ε := by
  obtain ⟨K,hK⟩ := summable_iff_vanishing_norm.mp hs ε he
  refine ⟨K.sup id,fun J hJ => ?_⟩
  have hd : Disjoint J K := disjoint_left.mpr fun j hj hk =>
    (not_le.mpr (hJ j hj)) (le_sup (f := id) hk)
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (hK J hd).le)

lemma multiple_price (hw : Weight W) (hp : p.Prime) (hD : 0 ≤ D)
    (h : ∑ m ∈ pieces X p j S, W m ≤ D*((X/p^j:ℕ):ℝ)) :
    W (p^j) * (∑ m ∈ pieces X p j S, W m) ≤ localW p W j * (D*X) := by
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  refine (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left Nat.cast_div_le hD)) (hw.pos _)).trans_eq ?_
  rw [localW,Nat.cast_pow]
  field_simp

lemma high_local (hw : Weight W) (hd : Power W) (hp : p.Prime) (hj : 2 ≤ j) :
    localW p W j ≤ 16/(p:ℝ)^2 * tri j := by
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hpow : (p:ℝ)^2 * 2^j ≤ 4 * (p:ℝ)^j := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [pow_add,pow_add]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p) l
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (p:ℝ))]
  have hval : W (p^j) ≤ 4 * (j:ℝ)^3 := by
    refine (hd _ hp j).trans ?_
    have ht := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ j+1) (by linarith : (j:ℝ)+1 ≤ 2*j) 2
    linarith only [ht,mul_le_mul_of_nonneg_right hj1 (sq_nonneg (j:ℝ))]
  unfold localW tri
  rw [one_div,inv_pow]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hpow (hw.pos (p^j)),
    mul_le_mul_of_nonneg_right hval (by positivity : 0 ≤ (p:ℝ)^j)]

theorem square_weight (hw : Weight W) (hd : Power W) (hD : 0 ≤ D) (hu : UpperBy W D)
    (hp : p.Prime) (hs : S ⊆ Icc 1 X) (hv : ∀ n ∈ S, p^2 ∣ n) :
    ∑ n ∈ S, W n ≤ (1/(p:ℝ)^2) * ((16*total*D)*X) := by
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [piece_weight hw hp hs]
  calc
    _ ≤ ∑ j ∈ range (X+1), (16/(p:ℝ)^2 * tri j) * (D*X) := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : 2 ≤ j
      · exact (multiple_price hw hp hD
          (hu _ (pieces X p j S) (filter_subset _ _))).trans
          (mul_le_mul_of_nonneg_right (high_local hw hd hp hj) (by positivity))
      have he : pieces X p j S = ∅ := by
        refine eq_empty_of_forall_notMem fun m hm => ?_
        obtain ⟨_,hm',hms⟩ := mem_filter.mp hm
        have h0 : p^j*m ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (hs hms)).1
        have h := (hp.pow_dvd_iff_le_factorization h0).mp (hv _ hms)
        rw [val_mul hp _ hm'] at h
        exact hj h
      rw [he,sum_empty,mul_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (tripos _)) (by positivity)
    _ = 16/(p:ℝ)^2 * (∑ j ∈ range (X+1), tri j) * (D*X) := by rw [← sum_mul,← mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (partial_le _)
      (by positivity : 0 ≤ 16/(p:ℝ)^2)) (by positivity : 0 ≤ D*X)).trans_eq (by ring)

end OGP.Thin
end
end

section
/-! Dividing out a single large prime gives an injection from a
multiplicatively separated set into a much shorter interval. -/
noncomputable section
open Finset Filter
open DeltaTransfer (sift total total_nn)
open scoped Classical
namespace OGP.Thin

def Separated (B : ℕ) (S : Finset ℕ) : Prop :=
  ∀ m u v : ℕ, u ≤ B → v ≤ B → u*m ∈ S → v*m ∈ S → u = v

def Diffuse (W : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
    S ⊆ Icc 1 X → Separated B S → ∑ n ∈ S, W n ≤ ε*X

def Once (A B n : ℕ) := ∃ p ∈ band A B, p ∣ n ∧ ¬ p^2 ∣ n

variable {W : ℕ → ℝ} {X A B p : ℕ} {S T : Finset ℕ} {D ε : ℝ}

lemma Separated.sub (h : Separated B S) (hs : T ⊆ S) : Separated B T :=
  fun m u v hu hv hm hn => h m u v hu hv (hs hm) (hs hn)

lemma Separated.piece (h : Separated B S) (X p j : ℕ) : Separated B (pieces X p j S) := by
  intro m u v hu hv hm hn
  have hh := (mem_filter.mp hm).2.2
  have ht := (mem_filter.mp hn).2.2
  rw [mul_left_comm] at hh ht
  exact h _ u v hu hv hh ht

lemma once_weight (hw : Weight W) (hd : Power W) (hD : 0 ≤ D) (hu : UpperBy W D)
    (ha : 0 < A) (hs : S ⊆ Icc 1 X) (hsep : Separated B S) (hv : ∀ n ∈ S, Once A B n) :
    ∑ n ∈ S, W n ≤ 4*D/A*X := by
  unfold Once at hv
  choose! g hg hdiv hsq using hv
  let q (n : ℕ) := n / g n
  have hpr (n) (hn : n ∈ S) := band_mem.mp (hg n hn)
  have he (n) (hn : n ∈ S) : g n*q n = n := Nat.mul_div_cancel' (hdiv n hn)
  have hm (n) (hn : n ∈ S) : g n*q n ∈ S := by rw [he n hn]; exact hn
  have hi : Set.InjOn q ↑S := by
    intro n hn r hr hh
    have hh' := hm n hn
    rw [hh] at hh'
    have h := hsep _ _ _ (hpr _ hn).2.2 (hpr _ hr).2.2 hh' (hm r hr)
    exact (he _ hn).symm.trans ((congrArg₂ (·*·) h hh).trans (he _ hr))
  refine le_trans (b := ∑ m ∈ Icc 1 (X/A), 4 * W m)
    (sum_le_sum_of_injOn q hi ?_ ?_ (fun m _ _ => mul_nonneg (by norm_num) (hw.pos m))) ?_
  · intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hl,hr⟩ := mem_Icc.mp (hs hn)
    rw [mem_Icc]
    refine ⟨Nat.div_pos (Nat.le_of_dvd hl (hdiv n hn)) (hpr n hn).1.pos,?_⟩
    rw [Nat.le_div_iff_mul_le ha,mul_comm]
    exact (Nat.mul_le_mul_right _ (hpr n hn).2.1.le).trans ((he n hn).le.trans hr)
  · intro n hn
    have hp := (hpr n hn).1
    have hc : (g n).Coprime (q n) := hp.coprime_iff_not_dvd.mpr fun hdv => hsq n hn (by
      rw [sq]
      exact (mul_dvd_mul_left (g n) hdv).trans (dvd_of_eq (he n hn)))
    have hg4 : W (g n) ≤ 4 := by
      have hv := hd _ hp 1
      norm_num at hv
      exact hv
    exact (congrArg W (he n hn)).symm.le.trans ((hw.mul _ _ hc).le.trans
      (mul_le_mul_of_nonneg_right hg4 (hw.pos _)))
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left ((hu _ _ (Subset.rfl)).trans
    (mul_le_mul_of_nonneg_left Nat.cast_div_le hD)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

lemma cover_weight (hw : Weight W) (hs : S ⊆ Icc 1 X) (A B : ℕ) :
    ∑ n ∈ S, W n ≤ (∑ n ∈ S.filter (Once A B), W n) + (∑ n ∈ sift X (band A B), W n) +
      ∑ p ∈ band A B, ∑ n ∈ S.filter (fun n => p^2 ∣ n), W n := by
  let T := sift X (band A B)
  have ht := sum_le_sum_of_subset_of_nonneg (f := W) (inter_subset_right (s₁ := S) (s₂ := T))
    (fun _ _ _ => hw.pos _)
  refine le_trans ?_ (add_le_add (add_le_add le_rfl ht) le_rfl)
  rw [show S ∩ T = S.filter (· ∈ T) by ext; simp]
  simp only [sum_filter]
  rw [sum_comm (s := band A B),← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have hh (p : ℕ) (_ : p ∈ band A B) : 0 ≤ if p^2 ∣ n then W n else 0 :=
    ite_nonneg (hw.pos _) le_rfl
  have hv := sum_nonneg hh
  by_cases h₁ : Once A B n
  · rw [ite_eq_left h₁]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (ite_nonneg (hw.pos _) le_rfl)) hv
  rw [ite_eq_right h₁,zero_add]
  by_cases h₂ : n ∈ T
  · rw [ite_eq_left h₂]; exact le_add_of_nonneg_right hv
  rw [ite_eq_right h₂,zero_add]
  have he : ¬∀ p ∈ band A B, ¬ p ∣ n := fun h => h₂ (mem_filter.mpr ⟨hs hn,h⟩)
  push Not at he
  obtain ⟨p,hp,hd⟩ := he
  have hu : p^2 ∣ n := by_contra fun hv => h₁ ⟨p,hp,hd,hv⟩
  simpa only [ite_eq_left hu] using single_le_sum hh hp

end OGP.Thin
end
end

section
/-! Arbitrarily small mass for separated sets, first with a uniform
bound on every local factor. -/
noncomputable section
open Finset Filter
open DeltaTransfer (total total_nn)
open scoped Classical
namespace OGP.Thin

variable {W : ℕ → ℝ} {X A B : ℕ} {S : Finset ℕ} {D ε : ℝ}

lemma square_total (hw : Weight W) (hd : Power W) (hD : 0 ≤ D) (hu : UpperBy W D)
    (hs : S ⊆ Icc 1 X) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    ∑ p ∈ P, ∑ n ∈ S.filter (fun n => p^2 ∣ n), W n ≤
      (∑ p ∈ P, 1/(p:ℝ)^2) * ((16*total*D)*X) := by
  rw [sum_mul]
  exact sum_le_sum fun p h => square_weight hw hd hD hu (hp p h)
    ((filter_subset _ _).trans hs) fun _ hn => (mem_filter.mp hn).2

lemma choose_lower (hD : 0 < D) (he : 0 < ε) :
    ∃ A : ℕ, 0 < A ∧ 4*D/A ≤ ε ∧
      ∀ B : ℕ, (∑ p ∈ band A B, 1/(p:ℝ)^2) * (16*total*D) ≤ ε := by
  let K := 1+16*total*D
  have hk : 0 < K := by have := total_nn; unfold K; positivity
  obtain ⟨L,hL⟩ := small_tail (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    (div_pos he hk)
  obtain ⟨A,ha,h₁,h₂⟩ := ((eventually_ge_atTop L).and ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (4*D/ε)))).exists
  have h₀ : 0 < (A:ℝ) := Nat.cast_pos.mpr h₁
  refine ⟨A,h₁,(div_le_iff₀ h₀).mpr (by rw [mul_comm ε]; exact (div_le_iff₀ he).mp h₂),fun B => ?_⟩
  have hh := hL (band A B) fun p h => ha.trans_lt (band_mem.mp h).2.1
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (by exact sum_nonneg (fun _ _ => by positivity) : 0 ≤ ∑ p ∈ band A B, 1/(p:ℝ)^2)).trans
      ((le_div_iff₀ hk).mp hh)

theorem diffuse_power (hw : Weight W) (hd : Power W) : Diffuse W := by
  obtain ⟨D,hD,hu⟩ := upper hw
  intro ε he
  have he' : 0 < ε/3 := by positivity
  obtain ⟨A,ha,h₁,h₂⟩ := choose_lower hD he'
  obtain ⟨B,_,hb⟩ := sift_loss hw hd A he'
  refine ⟨B,?_⟩
  filter_upwards [hb] with X hx S hs hsep
  have hov := once_weight hw hd hD.le hu ha ((filter_subset (Once A B) S).trans hs)
    (hsep.sub (filter_subset _ _)) (fun _ h => (mem_filter.mp h).2)
  have hs₁ := hov.trans (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg X))
  have hs₂ := square_total hw hd hD.le hu hs (band A B) (fun _ h => (band_mem.mp h).1)
  rw [← mul_assoc] at hs₂
  have hs₃ := hs₂.trans (mul_le_mul_of_nonneg_right (h₂ B) (Nat.cast_nonneg X))
  exact (cover_weight hw hs A B).trans
    ((add_le_add (add_le_add hs₁ hx) hs₃).trans_eq (by ring))

end OGP.Thin
end
end

section
/-! Remove and restore the finitely many small Euler factors.
The separation property is inherited by each exact-valuation slice. -/
noncomputable section
open Finset Filter OGP.Shift
open scoped Classical
namespace OGP.Thin

variable {W : ℕ → ℝ} {X p j A B T : ℕ} {S : Finset ℕ} {D ε : ℝ}

lemma small_local (hw : Weight W) (hp : p.Prime) (he : Exponential p W) :
    Summable (localW p W) := by
  obtain ⟨δ,hδ,h⟩ := he
  exact .of_nonneg_of_le (hw.local_pos _) (local_le hw hp hδ) h

lemma piece_small (hw : Weight W) (hp : p.Prime) (he : 0 < ε)
    (h : ∀ Y ≥ T, ∀ U : Finset ℕ, U ⊆ Icc 1 Y → Separated B U →
      ∑ n ∈ U, cut p W n ≤ ε*Y)
    (hx : T*p^A ≤ X) (hj : j ≤ A) (hs : Separated B S) :
    W (p^j) * (∑ n ∈ pieces X p j S, W n) ≤ localW p W j * (ε*X) := by
  have hy : T ≤ X/p^j := (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).mpr
    ((Nat.mul_le_mul_left T (Nat.pow_le_pow_right hp.pos hj)).trans hx)
  have ht := h _ hy _ (filter_subset _ _) (hs.piece X p j)
  refine multiple_price hw hp he.le ((sum_congr rfl ?_).le.trans ht)
  intro n hn
  exact (ite_eq_right (mem_filter.mp hn).2.1).symm

lemma restore (hw : Weight W) (hp : p.Prime) (he : Exponential p W)
    (hc : Diffuse (cut p W)) : Diffuse W := by
  intro ε hε
  have hs := small_local hw hp he
  let K := 1 + ∑' j, localW p W j
  have hk : 0 < K := add_pos_of_pos_of_nonneg one_pos (tsum_nonneg (hw.local_pos _))
  obtain ⟨D,hD,hu⟩ := upper hw
  have ht : 0 < ε/2 := by positivity
  obtain ⟨A,hA⟩ := small_tail hs (div_pos ht hD)
  have he' := div_pos ht hk
  obtain ⟨B,h⟩ := hc _ he'
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨B,?_⟩
  filter_upwards [eventually_ge_atTop (T*p^A)] with X hx S hS hsep
  let U := (range (X+1)).filter (· ≤ A)
  let V := (range (X+1)).filter (fun j => ¬j ≤ A)
  let g := fun j => W (p^j) * ∑ n ∈ pieces X p j S, W n
  have h₁ : ∑ j ∈ U, g j ≤ (ε/2)*X := by
    refine (sum_le_sum (s := U) (fun j hj => piece_small hw hp he' hT hx
      (mem_filter.mp hj).2 hsep)).trans ?_
    rw [← sum_mul]
    have hm : ∑ j ∈ U, localW p W j ≤ K :=
      (hs.sum_le_tsum U (fun j _ => hw.local_pos _ _)).trans (le_add_of_nonneg_left zero_le_one)
    exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ ε/2/K*X)).trans_eq
      (by rw [← mul_assoc,mul_div_cancel₀ _ hk.ne'])
  have h₂ : ∑ j ∈ V, g j ≤ (ε/2)*X := by
    refine (sum_le_sum (s := V) (fun j _ => multiple_price hw hp hD.le
      (hu _ (pieces X p j S) (filter_subset _ _)))).trans ?_
    rw [← sum_mul]
    have hm := hA V (fun j hj => lt_of_not_ge (mem_filter.mp hj).2)
    exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ D*X)).trans_eq
      (by rw [← mul_assoc,div_mul_cancel₀ _ hD.ne'])
  rw [piece_weight hw hp hS,← sum_filter_add_sum_filter_not _ (· ≤ A)]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem diffuse (hw : Weight W) (he : ∀ p : ℕ, p.Prime → Exponential p W)
    (P : ℕ) (hd : ∀ p : ℕ, P ≤ p → p.Prime → ∀ n : ℕ, W (p^n) ≤ (n+1:ℝ)^2) :
    Diffuse W := by
  induction P generalizing W with
  | zero => exact diffuse_power hw fun p hp => hd p (Nat.zero_le _) hp
  | succ p ih =>
    by_cases hp : p.Prime
    · refine restore hw hp (he p hp) (ih (cut_weight hw hp (he p hp))
        (fun q hq => cut_exp hw p (he q hq)) ?_)
      intro q hq hpr n
      rcases eq_or_lt_of_le hq with rfl|h
      · rcases n with _|n
        · simp [cut,hpr.not_dvd_one,hw.one]
        rw [cut,ite_eq_left (dvd_pow_self p (Nat.succ_ne_zero _))]
        positivity
      exact (cut_le hw p _).trans (hd q h hpr n)
    exact ih hw he fun q hq hpr => hd q
      (lt_of_le_of_ne hq (fun h => hp (h.symm ▸ hpr))) hpr

theorem form_diffuse {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
    (f : Form N k χ a) : Diffuse (wt k a) := by
  obtain ⟨P,hP⟩ := f.ramanujan
  exact diffuse f.weights (fun _ hp => f.exponential hp) P hP

end OGP.Thin
end
end

section
/-! Two different small multiples cannot both be in the same congruence
once its modulus exceeds the shift times the largest multiplier. -/
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Classical
namespace OGP.Thin

def fixed (N : ℕ) (h : ℤ) := Nat.primesLE (N + h.natAbs)
def rare (N : ℕ) (h : ℤ) (j n : ℕ) := ∃ p ∈ fixed N h, p^j ∣ index h n
def exceptional (N : ℕ) (h : ℤ) (j X : ℕ) := (Icc 1 X).filter (rare N h j)

variable {N j n p r B d X : ℕ} {h : ℤ} {W : ℕ → ℝ} {ε : ℝ}

lemma residue_separated (hh : h ≠ 0) (hd : h.natAbs * B < d) (X : ℕ) :
    Separated B ((Icc 1 X).filter (fun n => d ∣ index h n)) := by
  intro m u v hu hv h₁ h₂
  have ha : (d:ℤ) ∣ ((u*m:ℕ):ℤ)+h := Int.natCast_dvd.mpr (mem_filter.mp h₁).2
  have hb : (d:ℤ) ∣ ((v*m:ℕ):ℤ)+h := Int.natCast_dvd.mpr (mem_filter.mp h₂).2
  have hc : (d:ℤ) ∣ h*((v:ℤ)-u) := by
    have h₃ := dvd_sub (dvd_mul_of_dvd_left ha (v:ℤ)) (dvd_mul_of_dvd_left hb (u:ℤ))
    convert h₃ using 1
    push_cast
    ring
  by_contra he
  have hne : (v:ℤ)-u ≠ 0 := by omega
  have hm := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero hh hne)) (Int.natCast_dvd.mp hc)
  rw [Int.natAbs_mul] at hm
  exact hd.not_ge (hm.trans (Nat.mul_le_mul_left h.natAbs (by omega)))

lemma fixed_mem (hN : 0 < N) (hh : h ≠ 0) (hp : p.Prime) (ha : ¬Admissible N h p) :
    p ∈ fixed N h := by
  refine Nat.mem_primesLE.mpr ⟨le_of_not_gt fun h => ha ?_,hp⟩
  exact ⟨hp,prime_large hp (by omega) hN,prime_large hp (by omega) (Int.natAbs_pos.mpr hh)⟩

lemma regular_gap (hN : 0 < N) (hh : h ≠ 0) (hr : ¬ rare N h j n) :
    omega (index h n) - trim N h (index h n) ≤ (fixed N h).card * j := by
  let r := index h n
  let S := r.primeFactors.filter fun p => ¬Admissible N h p
  have ht : S ⊆ fixed N h := by
    intro p hp
    exact fixed_mem hN hh (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1 (mem_filter.mp hp).2
  have hu : ∑ p ∈ S, r.factorization p ≤ (fixed N h).card*j := by
    refine (sum_le_card_nsmul S (fun p => r.factorization p) j ?_).trans ?_
    · intro p hp
      obtain ⟨hpr,_,hr0⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
      exact le_of_not_ge fun he => hr ⟨p,ht hp,(hpr.pow_dvd_iff_le_factorization hr0).mpr he⟩
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right j (card_le_card ht)
  have he : trim N h r + ∑ p ∈ S, r.factorization p = omega r := by
    rw [omega_sum]
    exact sum_filter_add_sum_filter_not r.primeFactors (Admissible N h) _
  change omega r - trim N h r ≤ _
  omega

lemma exceptional_weight (hw : Weight W) (hh : h ≠ 0) (hb : h.natAbs*B < j)
    (hX : ∀ S : Finset ℕ, S ⊆ Icc 1 X → Separated B S → ∑ n ∈ S, W n ≤ ε*X) (N : ℕ) :
    ∑ n ∈ exceptional N h j X, W n ≤ (fixed N h).card*(ε*X) := by
  have hu (p : ℕ) (hp : p ∈ fixed N h) :
      ∑ n ∈ (Icc 1 X).filter (fun n => p^j ∣ index h n), W n ≤ ε*X := by
    have hl := (Nat.mem_primesLE.mp hp).2.two_le
    have hd : h.natAbs*B < p^j := hb.trans (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left hl j))
    exact hX _ (filter_subset _ _) (residue_separated hh hd X)
  refine le_trans ?_ ((sum_le_card_nsmul _ _ _ hu).trans_eq (nsmul_eq_mul _ _))
  simp only [exceptional,sum_filter]
  rw [sum_comm (s := fixed N h)]
  refine sum_le_sum fun n _ => ?_
  have ht (p : ℕ) (_ : p ∈ fixed N h) : 0 ≤ if p^j ∣ index h n then W n else 0 :=
    ite_nonneg (hw.pos _) le_rfl
  split
  next h =>
    obtain ⟨p,hp,hdiv⟩ := h
    simpa only [ite_eq_left hdiv] using single_le_sum ht hp
  exact sum_nonneg ht

end OGP.Thin
end
end

section
/-! Restore all prime factors omitted at the level and the shift. -/
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Thin
open scoped Classical Real Topology
namespace OGP.CL

def full (h : ℤ) (n : ℕ) := omega (index h n)

variable {N k j n : ℕ} {h : ℤ} {W : ℕ → ℝ} {ε D X : ℝ}
  {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}

lemma exceptional_small (hw : Weight W) (hd : Diffuse W) (hh : h ≠ 0) (N : ℕ) (he : 0 < ε) :
    ∃ j : ℕ, ∀ᶠ X : ℝ in atTop,
      ∑ n ∈ exceptional N h j ⌊X⌋₊, W n/X ≤ ε := by
  let C := ((fixed N h).card:ℝ)
  have hc : 0 ≤ C := Nat.cast_nonneg _
  have he' : 0 < ε/(C+1) := by positivity
  obtain ⟨B,hB⟩ := hd _ he'
  refine ⟨h.natAbs*B+1,?_⟩
  filter_upwards [eventually_gt_atTop 0,tendsto_nat_floor_atTop.eventually hB]
    with X hx hX
  rw [← sum_div,div_le_iff₀ hx]
  refine (exceptional_weight hw hh (Nat.lt_succ_self _) hX N).trans ?_
  change C*(ε/(C+1)*(⌊X⌋₊:ℝ)) ≤ _
  rw [← mul_assoc]
  refine mul_le_mul ?_ (Nat.floor_le hx.le) (Nat.cast_nonneg _) he.le
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he'.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))

lemma probe_error (hN : 0 < N) (hh : h ≠ 0) (t X : ℝ) (j n : ℕ) :
    ‖probe (full h) t X n - probe (trimCount N h) t X n‖ ≤
      ‖unit (freq t X)-1‖ * ↑((fixed N h).card*j) + if rare N h j n then 2 else 0 := by
  by_cases hrare : rare N h j n
  · rw [ite_eq_left hrare]
    refine (norm_sub_le _ _).trans ?_
    rw [probe_norm,probe_norm,one_add_one_eq_two]
    exact le_add_of_nonneg_left (by positivity)
  rw [ite_eq_right hrare,add_zero,probe,probe,centered,centered,← mul_sub,norm_mul,unit_norm,one_mul]
  have hn := reg_le N h (index h n)
  have he := Nat.cast_le (α := ℝ) |>.mpr (regular_gap hN hh hrare)
  rw [Nat.cast_sub hn] at he
  refine (unit_gap (unit_norm _) _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  unfold full trimCount
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hn))]
  exact he

lemma sharp_gap (hw : Weight W) (hN : 0 < N) (hh : h ≠ 0)
    (hx : 0 < X) (hd : meanAt W X ≤ D)
    (he : ∑ n ∈ exceptional N h j ⌊X⌋₊, W n/X ≤ ε) (t : ℝ) :
    ‖sharp W (full h) t X - sharp W (trimCount N h) t X‖ ≤
      D * (‖unit (freq t X)-1‖ * ↑((fixed N h).card*j)) + 2*ε := by
  rw [sharp,sharp,← sum_sub_distrib]
  let b := ‖unit (freq t X)-1‖ * ↑((fixed N h).card*j)
  refine (norm_sum_le _ _).trans (le_trans (b :=
    ∑ n ∈ Icc 1 ⌊X⌋₊, W n/X * (b + if rare N h j n then 2 else 0)) ?_ ?_)
  · refine sum_le_sum fun n _ => ?_
    have h0 := div_nonneg (hw.pos n) hx.le
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (probe_error hN hh t X j n) h0
  simp only [mul_add,mul_ite,mul_zero,← sum_filter,sum_add_distrib,← sum_mul]
  rw [← sum_div]
  exact add_le_add (mul_le_mul_of_nonneg_right hd (by positivity))
    ((mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_comm _ _))

theorem full_limit (f : Form N k χ a) (hh : h ≠ 0) (t : ℝ) :
    Tendsto (sharp (wt k a) (full h) t) atTop (𝓝 ((mean (wt k a):ℂ)*normal t)) := by
  refine approach (sharp_limit f hh t) (Metric.tendsto_nhds.mpr ?_)
  intro ε hε
  obtain ⟨j,hj⟩ := exceptional_small f.weights (form_diffuse f) hh N
    (by positivity : 0 < ε/4)
  obtain ⟨D,hD,hu⟩ := f.weights.upper
  have ht : Frequency (freq t) t := by
    simpa only [Frequency,one_mul] using scaled_freq t zero_lt_one
  have hv := (ht.near.mul_const (↑((fixed N h).card*j):ℝ)).const_mul D
  rw [zero_mul,mul_zero] at hv
  filter_upwards [hj,eventually_gt_atTop 0,hv.eventually (gt_mem_nhds (half_pos hε))]
    with X hX hx hv
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  exact (sharp_gap f.weights f.level hh hx (mean_upper hD.le hu hx) hX t).trans_lt
    (by linarith only [show D*(‖unit (freq t X)-1‖ * ↑((fixed N h).card*j)) < ε/2 from hv])

end OGP.CL
end
end
