import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenLargeConductors
import Conjectures.Goldbach.MultiplicativeLargeSieve
import Conjectures.TwinPrimes.Bgp212BilinearBombieriVinogradov.Parameters

namespace TB.Small
open Finset

variable {α : ℕ → ℂ} {A e r : ℕ}

lemma zero_val (ψ : DirichletCharacter ℂ r) (hn : ψ ≠ 1) : ψ 0 = 0 := by
  rcases subsingleton_or_nontrivial (ZMod r) with h|h
  · apply False.elim
    apply hn
    ext x
    simp only [Subsingleton.elim x 1, Units.val_one, map_one]
  · exact ψ.map_zero

lemma support_cut (hs : Supp α A) (s : Set ℕ) [DecidablePred (· ∈ s)] :
    (∑ᶠ n ∈ s, α n) = ∑ n ∈ Icc 0 A, if n ∈ s then α n else 0 := by
  rw [← sum_filter]
  refine finsum_mem_eq_sum_of_subset α ?_ ?_
  · intro n hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,le_of_not_gt
      (fun h => hn.2 (hs n h))⟩, hn.1⟩
  · exact fun _ h => (mem_filter.mp h).2

lemma twist_eq [NeZero r] (hs : Supp α A) (ψ : DirichletCharacter ℂ r) (hn : ψ ≠ 1) :
    (∑ x : ZMod r, dev α r e x.val * ψ x) = mask α A e ψ := by
  classical
  have hzero : ∑ x : ZMod r, ψ x = 0 := MulChar.sum_eq_zero_of_ne_one hn
  have heq (n : ℕ) (x : ZMod r) : n ≡ x.val [MOD r] ↔ (n : ZMod r) = x := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  simp only [dev, sub_mul, sum_sub_distrib, ← mul_sum, hzero, mul_zero, sub_zero]
  simp_rw [support_cut hs]
  simp only [Set.mem_ofPred_eq, heq, sum_mul]
  rw [sum_comm, show Icc 0 A = insert 0 (Icc 1 A) by ext n; simp; omega,
    sum_insert (by simp)]
  simp only [Nat.cast_zero, ite_mul, zero_mul, ite_and, sum_ite_eq, mem_univ,
    ite_true, zero_val ψ hn, mul_zero]
  simp [mask]

lemma twist_le {W : ℝ} (ψ : DirichletCharacter ℂ r) (hn : ψ ≠ 1) (hr : 1 ≤ r)
    (hs : Supp α A) (hw : 0 ≤ W)
    (h : ∀ a, Nat.Coprime a r → ‖dev α r e a‖ ≤ W) :
    ‖mask α A e ψ‖ ≤ (r : ℝ) * W := by
  have : NeZero r := ⟨by omega⟩
  rw [← twist_eq hs ψ hn]
  refine (norm_sum_le _ _).trans ?_
  have hc (x : ZMod r) : ‖dev α r e x.val * ψ x‖ ≤ W := by
    by_cases hx : Nat.Coprime x.val r
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans (h _ hx)
    · have hu : ¬IsUnit x := by
        intro hu
        exact hx ((ZMod.isUnit_iff_coprime _ _).mp (by rwa [ZMod.natCast_zmod_val]))
      simpa only [MulChar.map_nonunit ψ hu,mul_zero,norm_zero] using hw
  calc
    _ ≤ ∑ _ : ZMod r, W := sum_le_sum fun x _ => hc x
    _ = _ := by simp [ZMod.card]

end TB.Small

namespace TB.Small
open Finset ArithmeticFunction

variable {α : ℕ → ℂ} {A c r d : ℕ}

noncomputable def block (α : ℕ → ℂ) (A : ℕ) {r : ℕ}
    (ψ : DirichletCharacter ℂ r) (d : ℕ) : ℂ :=
  (moebius d : ℂ) * ∑ n ∈ (Icc 1 A).filter (fun n => d ∣ n), α n * ψ (n : ZMod r)

lemma norm_mu (d : ℕ) : ‖(moebius d : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n := d))

lemma indicator (hc : 0 < c) (n : ℕ) :
    ∑ d ∈ c.divisors, (if d ∣ n then (moebius d : ℂ) else 0) =
      if n.Coprime c then 1 else 0 := by
  have h : c.divisors.filter (fun d => d ∣ n) = (n.gcd c).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff, hc.ne',
      (Nat.gcd_pos_of_pos_right n hc).ne',ne_eq,not_false_eq_true,true_and,and_comm]
  rw [← sum_filter,h]
  have e : ∑ d ∈ (n.gcd c).divisors, moebius d = if n.gcd c = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  unfold Nat.Coprime
  exact_mod_cast e

lemma mask_expand (α : ℕ → ℂ) (A : ℕ) (ψ : DirichletCharacter ℂ r) :
    ∀ c > 0, ∑ d ∈ Nat.divisors c, block α A ψ d = mask α A c ψ := by
  intro c hc
  unfold block mask
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simpa only [sum_mul,ite_mul,mul_ite,zero_mul,mul_zero,one_mul] using
    congrArg (· * (α n * ψ (n : ZMod r))) (indicator hc n)

lemma block_inverse (α : ℕ → ℂ) (A : ℕ) (ψ : DirichletCharacter ℂ r) (hd : 0 < d) :
    block α A ψ d = ∑ e ∈ d.divisors, (moebius (d/e) : ℂ) * mask α A e ψ := by
  have h := sum_eq_iff_sum_mul_moebius_eq.mp (mask_expand α A ψ) d hd
  rw [Nat.sum_divisorsAntidiagonal' (fun x y => (moebius x : ℂ) * mask α A y ψ)] at h
  exact h.symm

lemma block_long (ψ : DirichletCharacter ℂ r) :
    ‖block α A ψ d‖ ≤ ∑ n ∈ (Icc 1 A).filter (fun n => d ∣ n), ‖α n‖ := by
  rw [block,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_mu _)).trans ?_
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)

lemma block_short {T W : ℝ} (ψ : DirichletCharacter ℂ r) (hn : ψ ≠ 1) (hr : 1 ≤ r)
    (hd : 1 ≤ d) (ht : (d : ℝ) ≤ T) (hw : 0 ≤ W) (hs : Supp α A)
    (hW : ∀ e : ℕ, 1 ≤ e → (e : ℝ) ≤ T → ∀ a, Nat.Coprime a r → ‖dev α r e a‖ ≤ W) :
    ‖block α A ψ d‖ ≤ tau d * ((r:ℝ) * W) := by
  rw [block_inverse α A ψ hd]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ d.divisors, ((r:ℝ) * W) := by
      apply sum_le_sum
      intro e he
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (norm_mu _)).trans ?_
      have hle := Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors he)
      exact twist_le ψ hn hr hs hw (hW e (Nat.pos_of_mem_divisors he)
        ((Nat.cast_le.mpr hle).trans ht))
    _ = _ := by simp [tau]

end TB.Small

namespace TB
open Finset

theorem small_mask {α : ℕ → ℂ} {A c r k : ℕ} {T W U : ℝ}
    (ψ : DirichletCharacter ℂ r) (hn : ψ ≠ 1) (hr : 1 ≤ r) (hc : 1 ≤ c)
    (ht : 1 ≤ T) (hw : 0 ≤ W) (hu : 0 ≤ U) (hs : Supp α A)
    (hW : ∀ e : ℕ, 1 ≤ e → (e : ℝ) ≤ T → ∀ a, Nat.Coprime a r → ‖dev α r e a‖ ≤ W)
    (hU : ∀ d : ℕ, 1 ≤ d → (∑ n ∈ (Finset.Icc 1 A).filter (fun n => d ∣ n), ‖α n‖) ≤
      U * tau d ^ k / (d:ℝ)) :
    ‖mask α A c ψ‖ ≤ tau c ^ (k+2) * ((r:ℝ) * W + U/T) := by
  have ht' : 0 < T := zero_lt_one.trans_le ht
  have tc : 1 ≤ tau c := by
    have h : 0 < c.divisors.card := card_pos.mpr ⟨c, Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩⟩
    unfold tau
    exact_mod_cast (show 1 ≤ c.divisors.card from h)
  have tn : 0 ≤ tau c := zero_le_one.trans tc
  rw [← Small.mask_expand α A ψ c hc]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ c.divisors, tau c ^ (k+1) * ((r:ℝ) * W + U/T) := by
      apply sum_le_sum
      intro d hd
      have hd' : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have td : tau d ≤ tau c := by
        exact Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd
          (show c ≠ 0 by omega) (Nat.dvd_of_mem_divisors hd)))
      by_cases htD : (d:ℝ) ≤ T
      · have hle : tau d ≤ tau c ^ (k+1) :=
          td.trans ((pow_one _).symm.le.trans (pow_le_pow_right₀ tc (by omega)))
        exact (Small.block_short ψ hn hr hd' htD hw hs hW).trans
          (mul_le_mul hle (le_add_of_nonneg_right (by positivity)) (by positivity)
            (pow_nonneg tn _))
      · have tdn : 0 ≤ tau d := Nat.cast_nonneg _
        have hle : tau d ^ k ≤ tau c ^ (k+1) :=
          (pow_le_pow_left₀ tdn td k).trans (pow_le_pow_right₀ tc (by omega))
        calc
          _ ≤ U * tau d ^ k / (d:ℝ) := (Small.block_long ψ).trans (hU d hd')
          _ ≤ U * tau d ^ k / T :=
            div_le_div_of_nonneg_left (by positivity) ht' (le_of_not_ge htD)
          _ = tau d ^ k * (U/T) := by ring
          _ ≤ _ := mul_le_mul hle (le_add_of_nonneg_left (by positivity)) (by positivity)
            (pow_nonneg tn _)
    _ = _ := by rw [sum_const, nsmul_eq_mul, pow_succ _ (k+1)]; unfold tau; ring

end TB

namespace TB
open Finset

namespace Small

lemma mask_trivial {r : ℕ} (β : ℕ → ℂ) (B c : ℕ) (ψ : DirichletCharacter ℂ r) :
    ‖mask β B c ψ‖ ≤ ∑ n ∈ Icc 1 B, ‖β n‖ := by
  unfold mask
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  split
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)
  · rw [norm_zero]; exact norm_nonneg _

lemma not_one {r : ℕ} {ψ : DirichletCharacter ℂ r} (hψ : ψ ∈ primitive r) : ψ ≠ 1 := by
  classical
  exact (mem_filter.mp hψ).2.2

lemma mass_bound {α β : ℕ → ℂ} {A B c r : ℕ} {P V : ℝ} (hr : 1 ≤ r)
    (hp : 0 ≤ P) (ha : ∀ ψ : DirichletCharacter ℂ r, ψ ≠ 1 → ‖mask α A c ψ‖ ≤ P)
    (hb : (∑ n ∈ Icc 1 B, ‖β n‖) ≤ V) :
    mass α β A B c r / (r:ℝ) ≤ P * V := by
  classical
  have : NeZero r := ⟨by omega⟩
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hf : 0 < (r.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)
  have hv : 0 ≤ V := (sum_nonneg fun _ _ => norm_nonneg _).trans hb
  have hn : (primitive r).card ≤ r.totient := by
    rw [← DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r,
      Nat.card_eq_fintype_card]
    exact card_le_univ _
  have hsum : (∑ ψ ∈ primitive r, ‖mask α A c ψ‖ * ‖mask β B c ψ‖) ≤
      (r.totient:ℝ) * (P * V) := by
    calc
      _ ≤ ∑ _ ∈ primitive r, P * V := by
        apply sum_le_sum
        intro ψ hψ
        exact mul_le_mul (ha ψ (not_one hψ)) ((mask_trivial β B c ψ).trans hb)
          (norm_nonneg _) hp
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (mul_nonneg hp hv)
  unfold mass
  apply (div_le_iff₀ hr').mpr
  refine (mul_le_mul_of_nonneg_left hsum (div_nonneg hr'.le hf.le)).trans_eq ?_
  field_simp

end Small

theorem small_mass {α β : ℕ → ℂ} {A B c R k : ℕ} {T W U V : ℝ}
    (hc : 1 ≤ c) (ht : 1 ≤ T) (hw : 0 ≤ W) (hu : 0 ≤ U) (hs : Supp α A)
    (hW : ∀ r ∈ Icc 1 R, ∀ e : ℕ, 1 ≤ e → (e : ℝ) ≤ T →
      ∀ a, Nat.Coprime a r → ‖dev α r e a‖ ≤ W)
    (hU : ∀ d : ℕ, 1 ≤ d → (∑ n ∈ (Icc 1 A).filter (fun n => d ∣ n), ‖α n‖) ≤
      U * tau d ^ k / (d:ℝ))
    (hV : (∑ n ∈ Icc 1 B, ‖β n‖) ≤ V) :
    ∑ r ∈ Icc 1 R, mass α β A B c r / (r:ℝ) ≤
      (R:ℝ) * tau c ^ (k+2) * ((R:ℝ) * W + U/T) * V := by
  have ht' : 0 < T := zero_lt_one.trans_le ht
  have hτ : 0 ≤ tau c := Nat.cast_nonneg _
  calc
    _ ≤ ∑ _ ∈ Icc 1 R, tau c ^ (k+2) * ((R:ℝ) * W + U/T) * V := by
      apply sum_le_sum
      intro r hr
      obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp hr
      refine Small.mass_bound hr₁ (by positivity) ?_ hV
      intro ψ hn
      refine (small_mask ψ hn hr₁ hc ht hw hu hs (hW r hr) hU).trans ?_
      gcongr
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      ring

end TB

/-!
We apply the verified multiplicative large sieve to each masked sequence.
After two Cauchy–Schwarz steps the dyadic estimate is exactly the previously
verified large-conductor estimate of ChenMoving.
-/
namespace TB
open Finset
open scoped Classical
noncomputable section

private def sqMass (α : ℕ → ℂ) (A c r : ℕ) : ℝ :=
  (r : ℝ) / r.totient * ∑ ψ ∈ primitive r, ‖mask α A c ψ‖ ^ 2

private lemma sqMass_nonneg (α : ℕ → ℂ) (A c r : ℕ) : 0 ≤ sqMass α A c r := by
  unfold sqMass
  positivity

private lemma large_cauchy (α β : ℕ → ℂ) (A B c T : ℕ) :
    ∑ r ∈ Icc 1 T, mass α β A B c r ≤
      Real.sqrt (∑ r ∈ Icc 1 T, sqMass α A c r) *
        Real.sqrt (∑ r ∈ Icc 1 T, sqMass β B c r) := by
  refine le_trans (sum_le_sum ?_) (Real.sum_sqrt_mul_sqrt_le _ (sqMass_nonneg α A c)
    (sqMass_nonneg β B c))
  intro r _
  have hw : 0 ≤ (r : ℝ) / r.totient := by positivity
  unfold sqMass mass
  refine (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt (primitive r)
    (fun ψ => ‖mask α A c ψ‖) (fun ψ => ‖mask β B c ψ‖)) hw).trans_eq ?_
  rw [Real.sqrt_mul hw, Real.sqrt_mul hw]
  conv_lhs => lhs; rw [← Real.mul_self_sqrt hw]
  ring

private lemma subset_all_primitive (r : ℕ) :
    primitive r ⊆ (univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive) := by
  intro ψ hψ
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hψ).2.1⟩

private lemma sqMass_bound (α : ℕ → ℂ) (A c T : ℕ) (M D : ℝ)
    (hm : (A : ℝ) ≤ M) (ha : ∑ a ∈ Icc 1 A, ‖α a‖^2 ≤ M * D^2) :
    ∑ r ∈ Icc 1 T, sqMass α A c r ≤ (4*M + (T:ℝ)^2) * (M * D^2) := by
  let b := fun n => if Nat.Coprime n c then α n else 0
  have hA : Ico 1 (1 + A) = Icc 1 A := by ext n; simp; omega
  have hs := Conjectures.Goldbach.MultiplicativeLargeSieve 1 A T b
  simp only [hA] at hs
  have hT : Icc 1 T = Ico 1 (1 + T) := by ext r; simp; omega
  rw [hT, sum_Ico_eq_sum_range]
  simp only [Nat.add_comm 1, Nat.add_sub_cancel]
  refine le_trans (sum_le_sum ?_) (hs.trans ?_)
  · intro q _
    unfold sqMass
    rw [Nat.cast_add, Nat.cast_one, ← sum_filter]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub := subset_all_primitive (q+1)
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hsub
      (fun ψ _ _ => sq_nonneg _))
    intro ψ _
    simp only [mask, b, ite_mul, zero_mul, le_refl]
  · have hm0 := (Nat.cast_nonneg A).trans hm
    refine mul_le_mul (by gcongr; exact Real.pi_lt_four.le) (le_trans (sum_le_sum ?_) ha)
      (by positivity) (by positivity)
    intro n _
    unfold b
    split
    · exact le_rfl
    · simp

private lemma sqrt_sqMass_bound (α : ℕ → ℂ) (A c T : ℕ) (M D : ℝ)
    (hm : (A : ℝ) ≤ M) (hd : 0 ≤ D)
    (ha : ∑ a ∈ Icc 1 A, ‖α a‖^2 ≤ M * D^2) :
    Real.sqrt (∑ r ∈ Icc 1 T, sqMass α A c r) ≤
      D * (2*M + (T:ℝ) * Real.sqrt M) := by
  have hm0 := (Nat.cast_nonneg A).trans hm
  have h : 4*M + (T:ℝ)^2 ≤ (2 * Real.sqrt M + (T:ℝ))^2 := by
    nlinarith [Real.sq_sqrt hm0, mul_nonneg (Real.sqrt_nonneg M) (Nat.cast_nonneg (α:=ℝ) T)]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, (sqMass_bound α A c T M D hm ha).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ M * D^2)).trans_eq ?_
  have he : 2*M + (T:ℝ) * Real.sqrt M = (2 * Real.sqrt M + (T:ℝ)) * Real.sqrt M := by
    nlinarith [Real.sq_sqrt hm0]
  rw [he, mul_pow D, mul_pow _ (Real.sqrt M), Real.sq_sqrt hm0]
  ring

private lemma mass_sieve (α β : ℕ → ℂ) (A B c T : ℕ) (M N D : ℝ)
    (hm : (A:ℝ) ≤ M) (hn : (B:ℝ) ≤ N) (hd : 0 ≤ D)
    (ha : ∑ a ∈ Icc 1 A, ‖α a‖^2 ≤ M*D^2)
    (hb : ∑ b ∈ Icc 1 B, ‖β b‖^2 ≤ N*D^2) :
    ∑ r ∈ Icc 1 T, mass α β A B c r ≤
      (4*M*N + 2*(T:ℝ)*M*Real.sqrt N + 2*(T:ℝ)*Real.sqrt M*N +
        (T:ℝ)^2*Real.sqrt (M*N)) * D^2 := by
  have hm0 := (Nat.cast_nonneg A).trans hm
  have hn0 := (Nat.cast_nonneg B).trans hn
  refine (large_cauchy α β A B c T).trans ?_
  refine (mul_le_mul (sqrt_sqMass_bound α A c T M D hm hd ha)
    (sqrt_sqMass_bound β B c T N D hn hd hb) (by positivity) (by positivity)).trans_eq ?_
  rw [Real.sqrt_mul hm0]
  ring

theorem large_mass (α β : ℕ → ℂ) (A B c Q R : ℕ) (X M N D τ : ℝ)
    (hx : 0 ≤ X) (hm : (A:ℝ) ≤ M) (hn : (B:ℝ) ≤ N) (hd : 0 ≤ D)
    (ht : 0 < τ) (hvol : M*N ≤ X) (hsmall : 2 ≤ τ*R)
    (hmlo : 1 ≤ τ*Real.sqrt M) (hnlo : 1 ≤ τ*Real.sqrt N)
    (hlarge : (Q:ℝ) ≤ τ*Real.sqrt X)
    (ha : ∑ a ∈ Icc 1 A, ‖α a‖^2 ≤ M*D^2)
    (hb : ∑ b ∈ Icc 1 B, ‖β b‖^2 ≤ N*D^2) :
    ∑ r ∈ Ioc R Q, mass α β A B c r / (r:ℝ) ≤
      D^2 * ((Nat.log 2 Q+1:ℕ)*(16*τ*X)) := by
  have hmass (r : ℕ) : 0 ≤ mass α β A B c r := by unfold mass; positivity
  have hm0 := (Nat.cast_nonneg A).trans hm
  have hn0 := (Nat.cast_nonneg B).trans hn
  by_cases hd0 : D = 0
  · subst D
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    refine sum_nonpos fun r hr => div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _)
    have hi := (mem_Ioc.mp hr).1
    have hb0 := mass_sieve α β A B c r M N 0 hm hn hd ha hb
    simp at hb0
    exact (single_le_sum (fun i _ => hmass i)
      (mem_Icc.mpr ⟨show 1 ≤ r by omega, le_rfl⟩)).trans hb0
  let F := fun r => mass α β A B c r / D^2
  have hF (r : ℕ) : 0 ≤ F r := div_nonneg (hmass r) (sq_nonneg _)
  have hd2 : 0 < D^2 := sq_pos_of_ne_zero hd0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (ChenMoving.large_conductors Q R F hF hx hm0 hn0 ht hvol hsmall hmlo hnlo hlarge ?_)
    hd2.le)
  · rw [mul_sum]
    apply sum_le_sum
    intro r _
    unfold F
    rw [← mul_div_assoc, mul_div_cancel₀ _ hd2.ne']
  · intro T
    unfold F
    rw [← sum_div]
    exact (div_le_iff₀ hd2).mpr (mass_sieve α β A B c T M N D hm hn hd ha hb)

end
end TB

namespace TB
open Finset

private lemma short_budget {M N X U R t : ℝ} (hu : 3 ≤ U)
    (hm : 0 ≤ M) (hn : 0 ≤ N) (hr : 0 ≤ R) (ht : 0 ≤ t)
    (hvol : M*N ≤ X) (hr' : R ≤ U^9) :
    R*t*(R*(M/U^30) + M*U/U^17)*(N*U) ≤ t*(X/U^5) := by
  have h : 0 < U := by linarith
  calc
    _ ≤ U^9*t*(U^9*(M/U^30) + M*U/U^17)*(N*U) := by gcongr
    _ = t*(M*N/U^11 + M*N/U^6) := by field_simp
    _ ≤ t*(M*N/U^6 + M*N/U^6) := by
      have hu' : 1 ≤ U := by linarith
      gcongr <;> norm_num
    _ = t*((2/U)*(M*N)/U^5) := by field_simp; ring
    _ ≤ t*(X/U^5) := by
      have h2 : 2/U ≤ 1 := (div_le_one h).mpr (by linarith)
      have hl := (mul_le_of_le_one_left (mul_nonneg hm hn) h2).trans hvol
      gcongr

private lemma long_budget {g X U : ℝ} (hu : 0 < U) (hx : 0 ≤ X) (hd : g*16 ≤ U) :
    U^2*(g*(16*(1/U^8)*X)) ≤ X/U^5 := by
  calc
    _ = g*16*(X/U^6) := by field_simp
    _ ≤ U*(X/U^6) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by field_simp

private lemma conductor_split (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) (Q R : ℕ) :
    ∑ r ∈ Icc 1 Q, f r ≤ (∑ r ∈ Icc 1 R, f r) + ∑ r ∈ Ioc R Q, f r := by
  have hd : Disjoint (Icc 1 R) (Ioc R Q) :=
    disjoint_left.mpr fun _ h g => (not_lt_of_ge (mem_Icc.mp h).2) (mem_Ioc.mp g).1
  rw [← sum_union hd]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => hf r)
  intro r hr
  simp only [mem_Icc,mem_union,mem_Ioc] at hr ⊢
  omega

theorem major_bound {α β : ℕ → ℂ} {A B Q R k : ℕ} {M N X U : ℝ}
    (hu : 3 ≤ U) (ha : Well α A M U k) (hb : Well β B N U k)
    (hvol : M*N ≤ X) (hml : U^8 ≤ Real.sqrt M) (hnl : U^8 ≤ Real.sqrt N)
    (hR : 2*U^8 ≤ (R:ℝ)) (hR' : (R:ℝ) ≤ U^9) (hQ : (Q:ℝ) ≤ Real.sqrt X / U^8)
    (hd : ((Nat.log 2 Q + 1 : ℕ):ℝ) * 16 ≤ U)
    (hw : ∑ c ∈ Icc 1 Q, tau c^(k+2)/(c.totient:ℝ) ≤ U)
    (hsw : ∀ r ∈ Icc 1 R, ∀ e : ℕ, 1 ≤ e → (e:ℝ) ≤ U^17 →
      ∀ a, Nat.Coprime a r → ‖dev α r e a‖ ≤ M/U^30) :
    major α β A B Q ≤ 2 * X / U^4 := by
  have u : 0 < U := by linarith
  have hm := (Nat.cast_nonneg A).trans ha.upper
  have hn := (Nat.cast_nonneg B).trans hb.upper
  have hx := (mul_nonneg hm hn).trans hvol
  have hU : 1 ≤ U := by linarith
  have h8 : 0 < U^8 := by positivity
  have hlarge (c : ℕ) : ∑ r ∈ Ioc R Q, mass α β A B c r / (r:ℝ) ≤ X/U^5 := by
    have hr : 2 ≤ 1/U^8*(R:ℝ) := by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ h8]
      exact hR
    have hm' : 1 ≤ 1/U^8*Real.sqrt M := by
      rwa [div_mul_eq_mul_div,one_mul,le_div_iff₀ h8,one_mul]
    have hn' : 1 ≤ 1/U^8*Real.sqrt N := by
      rwa [div_mul_eq_mul_div,one_mul,le_div_iff₀ h8,one_mul]
    have hq' : (Q:ℝ) ≤ 1/U^8*Real.sqrt X := by
      rwa [div_mul_eq_mul_div,one_mul]
    exact (large_mass α β A B c Q R X M N U (1/U^8) hx ha.upper hb.upper
      u.le (by positivity) hvol hr hm' hn' hq' ha.l2 hb.l2).trans (long_budget u hx hd)
  have hsmall (c : ℕ) (hc : 1 ≤ c) :
      ∑ r ∈ Icc 1 R, mass α β A B c r / (r:ℝ) ≤ tau c^(k+2) * (X/U^5) := by
    exact (small_mass hc (one_le_pow₀ hU) (by positivity) (mul_nonneg hm u.le)
      ha.supp hsw ha.multiples hb.l1).trans
      (short_budget hu hm hn (Nat.cast_nonneg R) (pow_nonneg (tau_nonneg _) _) hvol hR')
  unfold major
  calc
    _ ≤ ∑ c ∈ Icc 1 Q, (tau c^(k+2)/(c.totient:ℝ)) * (2 * X / U^5) := by
      refine sum_le_sum fun c hc => ?_
      have hc' := (mem_Icc.mp hc).1
      have hb' := (hlarge c).trans (le_mul_of_one_le_left
        (show 0 ≤ X/U^5 by positivity) (one_le_pow₀ (n := k+2) (tau_one_le hc')))
      have hsplit := conductor_split (fun r => mass α β A B c r / (r:ℝ))
        (fun r => by unfold mass; positivity) Q R
      have h := hsplit.trans (add_le_add (hsmall c hc') hb')
      exact (mul_le_mul_of_nonneg_left h
        (show 0 ≤ 1/(c.totient:ℝ) by positivity)).trans_eq (by ring)
    _ = (∑ c ∈ Icc 1 Q, tau c^(k+2)/(c.totient:ℝ)) * (2 * X / U^5) := (sum_mul ..).symm
    _ ≤ U * (2 * X / U^5) := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by field_simp

end TB
