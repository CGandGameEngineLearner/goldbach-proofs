import Conjectures.TriangleLogSaving.Gq03.BThinRowsProd
import Conjectures.TriangleLogSaving.Gq03.BThinRowsScale
import Conjectures.TriangleLogSaving.Gq03.BThinRowsCRT

-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 ThinRows with its original credits.
-- Uses kamyururi's Gf05 discriminant and our GR05 sieve estimates.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace EngineA
open Crown SiftGU RowAux

private lemma budgetRows {L t b N M A B D : ℝ} {k m : ℕ}
    (hl : 200 ≤ L) (ht : 200 ≤ t) (hb : 1 ≤ b) (hbl : b ≤ L)
    (hn : 0 ≤ N) (hm : m ≤ 60) (hk : L^300 ≤ (2:ℝ)^k)
    (ha : A*b^m ≤ t^60) (he : B ≤ (2*(1+4*L))^60)
    (hd : D*L^60 ≤ N) (hd0 : 0 ≤ D)
    (h : M ≤ 41*N*A + (2*(41*N)/2^k)*B + D) :
    M * b^m ≤ N * t^64 := by
  have hl1 : 1 ≤ L := by linarith
  have hl0 : 0 < L := by linarith
  have hb0 : 0 < b := by linarith
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hbm : b^m ≤ L^60 :=
    (pow_le_pow_left₀ hb0.le hbl m).trans (pow_le_pow_right₀ hl1 hm)
  have hB : B * b^m ≤ (2:ℝ)^k := by
    have h2 : 2*(1+4*L) ≤ L^2 := by nlinarith only [hl]
    refine (mul_le_mul he hbm (by positivity) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 60)
      (pow_nonneg hl0.le 60)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact (pow_le_pow_right₀ hl1 (by decide : 2*60+60 ≤ 300)).trans hk
  have hD := (mul_le_mul_of_nonneg_left hbm hd0).trans hd
  have hA := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 41*N)
  have hE := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2*(41*N)/2^k)
  rw [div_mul_cancel₀ _ (by positivity)] at hE
  have ht64 : 41*t^60 + 83 ≤ t^64 := by
    have h4 := (show 200 ≤ t^4 from ht.trans (le_self_pow₀ ht1 (by decide : (4:ℕ) ≠ 0)))
    rw [show 64 = 60+4 by rfl,pow_add]
    linarith only [one_le_pow₀ ht1 (n := 60),mul_le_mul_of_nonneg_left h4
      (show 0 ≤ t^60 by positivity)]
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg hb0.le _)).trans ?_
  linarith only [hD,hA,hE,mul_le_mul_of_nonneg_left ht64 hn]

theorem thinRows : ∀ᶠ N : ℕ in atTop, ∀ (F G : Finset ℤ) (T : Finset ℕ), F ⊆ G → G.card ≤ 30 →
   (∀ a ∈ G, |a| ≤ 100*(N:ℤ)) → (∀ x ∈ T, x ≤ 40*N ∧ (∀ a ∈ G, ∀ p ∈ (Y N).primesLE, ¬(p:ℤ) ∣ (x:ℤ)+a) ∧
     ∀ a ∈ F, ((x:ℤ)+a).natAbs.Prime ∧ N ≤ ((x:ℤ)+a).natAbs) →
    (T.card:ℝ) * (root N)^(G.card+F.card) ≤ (N:ℝ) * (root N)^(1/32:ℝ) := by
  obtain ⟨C,hC,hc⟩ := cheap
  filter_upwards [hc,scales C hC] with N hcheap hs F G T hf hg ha hT
  obtain ⟨z,k,t,hn,hl,hb,hbl,ht,hct,he,hyz,hz,hzn,hy,hz',hk,hpow,hd⟩ := hs
  let d := discr G
  let P := good z 30 d
  let D := shifts F G (Y N)
  have hin (p : ℕ) (hp : p ∈ P) : Set.InjOn (fun a : ℤ => (a : ZMod p)) (D p) := by
    have hsub : D p ⊆ G := by unfold D shifts; split <;> simp [hf]
    intro a h1 b h2 e
    exact negShiftInj (D := G) (p := p) (mem_filter.mp hp).2.2 (hsub h1) (hsub h2)
      (congrArg Neg.neg e)
  have ht' (x : ℕ) (hx : x ∈ T) : x < 41*N ∧ ∀ p ∈ P, ∀ a ∈ D p, ¬(p:ℤ) ∣ (x:ℤ)+a := by
    obtain ⟨h1,h2,h3⟩ := hT x hx
    refine ⟨by omega,?_⟩
    intro p hp a hmem
    have hpr := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
    unfold D shifts at hmem
    split at hmem
    · exact h2 a hmem p (Nat.mem_primesLE.mpr ⟨by assumption,hpr⟩)
    intro hdiv
    obtain ⟨hpa,hna⟩ := h3 a hmem
    have hle := Nat.le_of_mem_primesLE (mem_filter.mp hp).1
    have hdiv' : p ∣ ((x:ℤ)+a).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hdiv
    have heq := (Nat.prime_dvd_prime_iff_eq hpr hpa).mp hdiv'
    omega
  have hu := thinCRT (41*N) z k hz hk P (filter_subset _ _) D hin T ht'
  rw [Nat.cast_mul,Nat.cast_ofNat] at hu
  have hm := mainBound F G (Y N) z d hyz hf hg (by linarith : 1 ≤ t)
    (by linarith : 0 ≤ root N) (discr_pos G) ((hcheap G hg ha).trans hct) hy hz'
  have hi := inflate F G (Y N) z d hz hf hg
  have hlog : log z ≤ level N := log_le_log (by positivity) (by exact_mod_cast hzn.le)
  rw [← he]
  apply budgetRows hl ht hb hbl (Nat.cast_nonneg N) (by have := card_le_card hf; omega)
    hpow hm _ hd (by positivity) hu
  refine hi.trans ?_
  have := log_natCast_nonneg z
  gcongr

end EngineA
