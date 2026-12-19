import Conjectures.Goldbach.PoleLong.HeckeShadowBase

/-!
An unconditional relaxation of TH-8002. Keep every requested moment exact.
Count the remaining unordered reflection pairs by their smaller endpoint.
-/
noncomputable section
namespace HeckeShadow.Partial
open Finset Filter Topology
open scoped Classical

private def extend (S : Finset ℕ) : (S → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun y i := if h : i ∈ S then y ⟨i,h⟩ else 0
  map_add' _ _ := by ext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' _ _ := by ext i; by_cases h : i ∈ S <;> simp [h]

/-- A homogeneous slice of a box has a point with at most as many free
coordinates as equations. The other coordinates are exactly ±1. -/
theorem partial_signs {ι : Type} [Fintype ι]
    (T : (ℕ → ℝ) →ₗ[ℝ] (ι → ℝ)) (hc : Continuous T) (P : Finset ℕ) :
    ∃ x : ℕ → ℝ, (∀ p, -1 ≤ x p ∧ x p ≤ 1) ∧ T x = 0 ∧
      (P.filter (fun p => -1 < x p ∧ x p < 1)).card ≤ Fintype.card ι := by
  let C : Set (ℕ → ℝ) := Set.Icc (-1) 1 ∩ {x | T x = 0}
  have hcompact : IsCompact C :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  have hne : C.Nonempty := ⟨0, ⟨fun i => by simp, fun i => by simp⟩, map_zero T⟩
  obtain ⟨x,hx⟩ := hcompact.extremePoints_nonempty hne
  obtain ⟨⟨hbox,ht⟩,hext⟩ := mem_extremePoints_iff_left.mp hx
  change T x = 0 at ht
  have bx (i : ℕ) : -1 ≤ x i ∧ x i ≤ 1 := ⟨hbox.1 i,hbox.2 i⟩
  refine ⟨x,bx,ht,?_⟩
  let S := P.filter (fun p => -1 < x p ∧ x p < 1)
  change S.card ≤ _
  by_contra! h
  let L := T.comp (extend S)
  have hd : Module.finrank ℝ (ι → ℝ) < Module.finrank ℝ (S → ℝ) := by
    simpa only [Module.finrank_pi, Fintype.card_coe] using h
  obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hd)
  let y := extend S z
  have hy : T y = 0 := LinearMap.mem_ker.mp hz
  have perturb : ∀ᶠ t : ℝ in 𝓝 0, x + t • y ∈ C := by
    have small : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ S, x i + t * y i ∈ Set.Ioo (-1:ℝ) 1 := by
      apply (eventually_all_finset S).mpr
      intro i hi
      have hxi := (mem_filter.mp hi).2
      have cont : Continuous (fun t : ℝ => x i + t * y i) := by fun_prop
      exact cont.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa using hxi))
    filter_upwards [small] with t ht'
    have b (i : ℕ) : -1 ≤ (x + t • y) i ∧ (x + t • y) i ≤ 1 := by
      by_cases hi : i ∈ S
      · exact ⟨(ht' i hi).1.le,(ht' i hi).2.le⟩
      · have hyi : y i = 0 := by simp [y, extend, hi]
        simpa [hyi] using bx i
    exact ⟨⟨fun i => (b i).1, fun i => (b i).2⟩, by
      change T (x + t • y) = 0
      rw [map_add, map_smul, ht, hy, smul_zero, add_zero]⟩
  have neg : ∀ᶠ t : ℝ in 𝓝 0, x - t • y ∈ C := by
    have hm : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
    simpa only [neg_smul, sub_eq_add_neg] using hm.eventually perturb
  have both := (perturb.and neg).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨t,⟨htp,htm⟩,htpos⟩ := (both.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := htpos
  have eq := hext _ htp _ htm (mem_openSegment_add_sub (𝕜 := ℝ) x (t • y))
  have hy0 : y = 0 := (smul_eq_zero.mp (add_eq_left.mp eq)).resolve_left ht0.ne'
  apply hz0
  ext i
  simpa [y,extend,i.property] using congrFun hy0 i.val

/-- Residues of possible endpoints of a reflection pair. -/
def slots (b : ℕ) : Finset (Fin 30) :=
  univ.filter fun a => a.val.Coprime 30 ∧ ((b + 30 - a.val) % 30).Coprime 30

def slotCount (n : ℕ) : ℕ := (if 3 ∣ n then 2 else 1) * (if 5 ∣ n then 4 else 3)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem slots_le (n : ℕ) : (slots (n % 30)).card ≤ slotCount n := by
  have table : ∀ b : Fin 30, (slots b.val).card ≤ slotCount b.val := by decide
  have eq : slotCount (n % 30) = slotCount n := by
    unfold slotCount
    simp only [show 3 ∣ n % 30 ↔ 3 ∣ n by omega, show 5 ∣ n % 30 ↔ 5 ∣ n by omega]
  rw [← eq]
  exact table ⟨n % 30, Nat.mod_lt _ (by decide)⟩

private theorem large_prime {n p : ℕ} (hn : 93 ≤ n) (hp : p ∈ central n) :
    30 < p ∧ p.Prime := by
  obtain ⟨h,hpr⟩ := mem_filter.mp hp
  have := (mem_Icc.mp h).1
  exact ⟨by omega,hpr⟩

theorem reduced {n p : ℕ} (hn : 93 ≤ n) (hp : p ∈ central n) :
    (p % 30).Coprime 30 := by
  obtain ⟨hl,hpr⟩ := large_prime hn hp
  have hc := (hpr.coprime_iff_not_dvd.mpr (show ¬ p ∣ 30 from
    fun h => by have := Nat.le_of_dvd (by decide : 0 < 30) h; omega)).symm
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec] at hc
  exact hc

private theorem compatible {n p : ℕ} (hn : 93 ≤ n) (a : Fin 30)
    (hp : p ∈ cls (central n) a) (hq : n-p ∈ central n) : a ∈ slots (n%30) := by
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  have hle := (mem_Icc.mp (mem_filter.mp hp).1).2
  have eq : (n%30 + 30 - a.val) % 30 = (n-p) % 30 := by omega
  exact mem_filter.mpr ⟨mem_univ _,by rw [← he]; exact reduced hn hp,
    by rw [eq]; exact reduced hn hq⟩

def side (n p : ℕ) : ℝ :=
  if n-p ∈ central n then (if p < n-p then 1 else if n-p < p then -1 else 0) else 0

def delta (n : ℕ) (x : ℕ → ℝ) (p : ℕ) := side n p * x (min p (n-p))

def weight (n : ℕ) (x : ℕ → ℝ) (p : ℕ) :=
  if p ∈ central n then 1 + delta n x p else 0

/-- One linear condition for each requested moment in each compatible class. -/
def momentMap (n D : ℕ) (w v : ℕ → ℝ) :
    (ℕ → ℝ) →ₗ[ℝ] ((↥(slots (n%30)) × Fin (D+1)) → ℝ) where
  toFun x i := ∑ p ∈ cls (central n) i.1.val, delta n x p * w p * (v p)^i.2.val
  map_add' x y := by
    ext i
    simp [delta, mul_add, add_mul, sum_add_distrib]
  map_smul' r x := by
    ext i
    simp only [delta, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro p _
    ring

theorem continuous_momentMap (n D : ℕ) (w v : ℕ → ℝ) : Continuous (momentMap n D w v) := by
  apply continuous_pi
  intro i
  change Continuous (fun x : ℕ → ℝ =>
    ∑ p ∈ cls (central n) i.1.val, side n p * x (min p (n-p)) * w p * (v p)^i.2.val)
  fun_prop

theorem exact_moments {n D : ℕ} (hn : 93 ≤ n) (w v x : ℕ → ℝ)
    (ht : momentMap n D w v x = 0) (a : Fin 30) (k : ℕ) (hk : k ≤ D) :
    (∑ p ∈ cls (central n) a, weight n x p * w p * (v p)^k) =
    ∑ p ∈ cls (central n) a, w p * (v p)^k := by
  have zero : (∑ p ∈ cls (central n) a, delta n x p * w p * (v p)^k) = 0 := by
    by_cases ha : a ∈ slots (n%30)
    · exact congrFun ht (⟨a,ha⟩,⟨k,Nat.lt_succ_of_le hk⟩)
    · apply sum_eq_zero
      intro p hp
      have hq : n-p ∉ central n := fun h => ha (compatible hn a hp h)
      simp [delta,side,hq]
  conv_rhs => rw [← add_zero (∑ p ∈ cls (central n) a, w p * (v p)^k), ← zero, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rw [weight, ite_eq_left (mem_filter.mp hp).1]
  ring

/-- Count both a surviving two-point orbit and a surviving fixed point once. -/
def leftover (n : ℕ) (h : ℕ → ℝ) :=
  (central n).filter (fun p => p ≤ n-p ∧ h p * h (n-p) ≠ 0)

def fixed (n : ℕ) := if 3 ∣ n ∨ 5 ∣ n then (∅ : Finset ℕ) else {n/2}

theorem leftover_subset (n : ℕ) (hn : 93 ≤ n) (x : ℕ → ℝ)
    (bx : ∀ p, -1 ≤ x p ∧ x p ≤ 1) :
    leftover n (weight n x) ⊆
      ((central n).filter (fun p => -1 < x p ∧ x p < 1)) ∪ fixed n := by
  intro p hp
  obtain ⟨hp,hpq,hnz⟩ := mem_filter.mp hp
  obtain ⟨hl,hpr⟩ := large_prime hn hp
  rcases hpq.eq_or_lt with he|hlt
  · apply mem_union_right
    have h3 : ¬ 3 ∣ n := by
      intro hd
      have := (Nat.dvd_prime hpr).mp (show 3 ∣ p by omega)
      omega
    have h5 : ¬ 5 ∣ n := by
      intro hd
      have := (Nat.dvd_prime hpr).mp (show 5 ∣ p by omega)
      omega
    simp [fixed,h3,h5,show p = n/2 by omega]
  · apply mem_union_left
    have hq : n-p ∈ central n := by
      by_contra h
      exact hnz (mul_eq_zero_of_right _ (by simp [weight,h]))
    have hn' : n - (n - p) = p := by omega
    have h₁ : weight n x p = 1 + x p := by
      simp [weight,hp,delta,side,hq,hlt,min_eq_left hlt.le]
    have h₂ : weight n x (n-p) = 1 - x p := by
      simp [weight,hq,delta,side,hn',hp,not_lt.mpr hlt.le,hlt,min_eq_right hlt.le,sub_eq_add_neg]
    rw [h₁,h₂] at hnz
    have hne := mul_ne_zero_iff.mp hnz
    obtain ⟨ha,hb⟩ := bx p
    exact mem_filter.mpr ⟨hp,lt_of_le_of_ne ha (by intro hh; apply hne.1; linarith),
      lt_of_le_of_ne hb (by intro hh; apply hne.2; linarith)⟩

def allowance (n D : ℕ) :=
  slotCount n * (D+1) + (if 3 ∣ n ∨ 5 ∣ n then 0 else 1)

theorem allowance_le (n D : ℕ) : allowance n D ≤ 8*(D+1) := by
  unfold allowance slotCount
  split_ifs <;> omega

/-- No arithmetic hypothesis on w or v. Only pairs in the support may change.
All moment constraints are exact, and every two-point orbit keeps total weight 2. -/
theorem partial_shadow (n D : ℕ) (hn : 93 ≤ n) (w v : ℕ → ℝ) :
    ∃ h : ℕ → ℝ,
      (∀ p, 0 ≤ h p ∧ h p ≤ 2) ∧ (∀ p, p ∉ central n → h p = 0) ∧
      (∀ p ∈ central n, n-p ∉ central n → h p = 1) ∧
      (∀ p ∈ central n, n-p ∈ central n → h p + h (n-p) = 2) ∧
      (leftover n h).card ≤ allowance n D ∧
      ∀ a : Fin 30, ∀ k : ℕ, k ≤ D →
        (∑ p ∈ cls (central n) a, h p * w p * v p^k) =
        ∑ p ∈ cls (central n) a, w p * v p^k := by
  obtain ⟨x,bx,ht,hs⟩ := partial_signs (momentMap n D w v)
    (continuous_momentMap n D w v) (central n)
  refine ⟨weight n x,?_,fun p hp => by simp [weight,hp],?_,?_,?_,exact_moments hn w v x ht⟩
  · intro p
    obtain ⟨ha,hb⟩ := bx (min p (n-p))
    unfold weight delta side
    split_ifs <;> constructor <;> linarith
  · intro p hp hq
    simp [weight,hp,delta,side,hq]
  · intro p hp hq
    have hle := (mem_Icc.mp (mem_filter.mp hp).1).2
    have he : n-(n-p) = p := by omega
    simp only [weight, hp, hq, ite_true, delta, side, he, min_comm (n-p) p]
    split_ifs <;> first | omega | ring
  · have hs' : ((central n).filter (fun p => -1 < x p ∧ x p < 1)).card ≤
        (slots (n%30)).card * (D+1) := by simpa only [Fintype.card_prod,
          Fintype.card_coe, Fintype.card_fin] using hs
    have hf : (fixed n).card = if 3 ∣ n ∨ 5 ∣ n then 0 else 1 := by
      unfold fixed
      split <;> simp
    exact (card_le_card (leftover_subset n hn x bx)).trans ((card_union_le _ _).trans
      (Nat.add_le_add (hs'.trans (Nat.mul_le_mul_right _ (slots_le n))) hf.le))

theorem hecke_partial (n : ℕ) (hn : 93 ≤ n) :
    ∃ h : ℕ → ℝ,
      (∀ p, 0 ≤ h p ∧ h p ≤ 2) ∧ (∀ p, p ∉ central n → h p = 0) ∧
      (leftover n h).card ≤ 8 * (deg n + 1) ∧
      ∀ a : Fin 30, ∀ k : ℕ, k ≤ deg n →
        (∑ p ∈ cls (central n) a, h p * Real.log p * value p^k) =
        ∑ p ∈ cls (central n) a, Real.log p * value p^k := by
  obtain ⟨h,hb,hs,_,_,hc,hm⟩ :=
    partial_shadow n (deg n) hn (fun p => Real.log p) value
  exact ⟨h,hb,hs,hc.trans (allowance_le _ _),hm⟩

end HeckeShadow.Partial
