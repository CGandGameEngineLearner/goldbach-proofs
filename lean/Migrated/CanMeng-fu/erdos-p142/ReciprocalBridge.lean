import Mathlib

namespace Erdos142Bridge

def ReciprocalAP : Prop := by
  classical
  exact ∀ A : Set ℕ, ¬ Summable (fun n : ℕ => if n ∈ A then (n : ℝ)⁻¹ else 0) →
    ∀ k : ℕ, ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A

def Free (B : Finset ℕ) (k : ℕ) : Prop :=
  ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ B

open Finset Filter

theorem small_tails (h : ReciprocalAP) {k : ℕ} (hk : 1 < k)
    {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, ∀ A : Finset ℕ, (∀ a ∈ A, M < a) → Free A k →
      (∑ a ∈ A, (a : ℝ)⁻¹) < ε := by
  classical
  by_contra! hbad
  choose f hf hfree hsum using hbad
  let r : ℕ → ℕ := Nat.rec 0 (fun _ x => x + (f (k * x)).sup id + 1)
  have hr (n : ℕ) : r (n + 1) = r n + (f (k * r n)).sup id + 1 := rfl
  have hm : StrictMono r := strictMono_nat_of_lt_succ fun n => by rw [hr]; omega
  let B (n : ℕ) := f (k * r n)
  have low (n x : ℕ) (hx : x ∈ B n) : k * r n < x := hf _ x hx
  have low' (n x : ℕ) (hx : x ∈ B n) : r n < x :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < k)) (low n x hx)
  have high (n x : ℕ) (hx : x ∈ B n) : x ≤ r (n + 1) := by
    have hs : x ≤ (f (k * r n)).sup id := Finset.le_sup (f := id) hx
    rw [hr]
    omega
  let U : Set ℕ := {x | ∃ n, x ∈ B n}
  have locate (n x : ℕ) (hx : x ∈ U) (hx₁ : r n < x) (hx₂ : x ≤ r (n + 1)) :
      x ∈ B n := by
    obtain ⟨j,hj⟩ := hx
    rcases lt_trichotomy j n with hlt | heq | hgt
    · exact False.elim (hx₁.not_ge (le_trans (high j x hj) (hm.monotone hlt)))
    · exact heq ▸ hj
    · exact False.elim ((low' j x hj).not_ge (le_trans hx₂ (hm.monotone hgt)))
  have hdiv : ¬ Summable (fun n : ℕ => if n ∈ U then (n : ℝ)⁻¹ else 0) := by
    intro hsm
    obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp hsm ε he
    let n := S.sup id
    have dis : Disjoint (B n) S := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hs
      have hxn : x ≤ n := Finset.le_sup (f := id) hs
      exact (low' n x hx).not_ge (hxn.trans (hm.id_le n))
    have hlt := hS (B n) dis
    have heq : (∑ i ∈ B n, if i ∈ U then (i : ℝ)⁻¹ else 0) =
        ∑ i ∈ B n, (i : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      exact ite_eq_left (show i ∈ U from ⟨n,hi⟩)
    rw [heq,Real.norm_of_nonneg (by positivity)] at hlt
    exact hlt.not_ge (hsum (k * r n))
  obtain ⟨a,d,hd,hp⟩ := h U hdiv (k + 1)
  obtain ⟨n,hlast⟩ := hp k (by omega)
  have hlow : r n < a + d := by
    by_contra! hb
    have h₁ := Nat.mul_le_mul_left k hb
    have h₂ : a ≤ k * a := Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.mul_add] at h₁
    exact (low n _ hlast).not_ge (by omega)
  apply hfree (k * r n)
  refine ⟨a+d,d,hd,?_⟩
  intro i hi
  rw [show a + d + i * d = a + (i+1)*d by ring]
  apply locate n _ (hp (i+1) (by omega))
  · exact lt_of_lt_of_le hlow (Nat.add_le_add_left (Nat.le_mul_of_pos_left d (Nat.succ_pos i)) a)
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right d hi) a) (high n _ hlast)

theorem translation_sum {k N M : ℕ} {ε : ℝ} (hk : 1 < k)
    (hM : ∀ A : Finset ℕ, (∀ a ∈ A, M < a) → Free A k →
      (∑ a ∈ A, (a : ℝ)⁻¹) < ε)
    (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) (ha : Free A k) :
    (A.card : ℝ) * (∑ m ∈ Ioc M N, (m : ℝ)⁻¹) ≤ 2 * (N : ℝ) * ε := by
  classical
  let B (t : ℕ) := (Ioc M N).filter (fun m => ∃ a ∈ A, m + N = a + t)
  have free (t : ℕ) : Free (B t) k := by
    rintro ⟨b,d,hd,hp⟩
    obtain ⟨a,ha₀,h₀⟩ := (Finset.mem_filter.mp (hp 0 (by omega))).2
    simp only [zero_mul,add_zero] at h₀
    apply ha
    refine ⟨a,d,hd,?_⟩
    intro i hi
    obtain ⟨x,hx,h₁⟩ := (Finset.mem_filter.mp (hp i hi)).2
    rwa [show a + i*d = x by omega]
  calc
    _ ≤ ∑ t ∈ range (2*N), ∑ m ∈ B t, (m : ℝ)⁻¹ := by
      simp only [B,Finset.sum_filter]
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m hm
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
      apply Finset.card_le_card_of_injOn (fun a => m + N - a)
      · intro a ha'
        have := hA a ha'
        have := Finset.mem_Ioc.mp hm
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,a,ha',?_⟩
        · change m + N - a < 2 * N
          omega
        · change m + N = a + (m + N - a)
          omega
      · intro a ha' b hb' hab
        have h₁ := hA a ha'
        have h₂ := hA b hb'
        dsimp at hab
        omega
    _ ≤ ∑ _t ∈ range (2*N), ε := by
      apply Finset.sum_le_sum
      intro t _
      apply le_of_lt (hM (B t) _ (free t))
      intro m hm
      exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
    _ = _ := by simp [nsmul_eq_mul]

theorem harmonic_tail (M N : ℕ) (hM : M ≤ N) (hN : 1 < N)
    (hlog : 2 * (∑ i ∈ Ioc 0 M, (i : ℝ)⁻¹) ≤ Real.log N) :
    Real.log N / 2 ≤ ∑ i ∈ Ioc M N, (i : ℝ)⁻¹ := by
  have hpos : 0 < (N : ℝ) := by positivity
  have h₀ : Real.log (N : ℝ) ≤ harmonic N :=
    le_trans (Real.log_le_log hpos (Nat.cast_le.mpr (Nat.le_succ N)))
      (log_add_one_le_harmonic N)
  have hcc : Icc 1 N = Ioc 0 N := by
    ext x
    simp only [mem_Icc,mem_Ioc]
    omega
  rw [harmonic_eq_sum_Icc,hcc] at h₀
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h₀
  rw [← Finset.sum_Ioc_consecutive (fun i => (i : ℝ)⁻¹) (Nat.zero_le M) hM] at h₀
  linarith only [hlog,h₀]

theorem from_reciprocal (h : ReciprocalAP) : ((
letI := Classical.propDecidable;
let APFree (B : Finset ℕ) (k : ℕ) : Prop :=
  ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ B;
let r (k N : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ B : Finset ℕ, (∀ b ∈ B, 1 ≤ b ∧ b ≤ N) ∧ APFree B k ∧ B.card = m};
∀ k : ℕ, 1 < k →
  Asymptotics.IsLittleO Filter.atTop (fun N : ℕ => (r k N : ℝ)) (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ))
)) := by
  classical
  intro APFree r k hk
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  obtain ⟨M,hM⟩ := small_tails h hk (show 0 < c / 4 by positivity)
  have ht : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 1,
    ht.eventually (eventually_ge_atTop (2 * ∑ i ∈ Ioc 0 M, (i : ℝ)⁻¹))]
    with N h₁ h₂ h₃
  have hpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast h₂)
  have hempty : APFree ∅ k := by
    rintro ⟨a,d,hd,hp⟩
    exact Finset.notMem_empty _ (hp 0 (by omega))
  let S : Set ℕ := {m : ℕ | ∃ B : Finset ℕ, (∀ b ∈ B, 1 ≤ b ∧ b ≤ N) ∧
    APFree B k ∧ B.card = m}
  have hne : S.Nonempty := ⟨0,∅,by simp,hempty,rfl⟩
  have hb : BddAbove S := by
    refine ⟨(Finset.Icc 1 N).card,?_⟩
    rintro _ ⟨B,hB,_,rfl⟩
    exact Finset.card_le_card (fun b hx => Finset.mem_Icc.mpr (hB b hx))
  obtain ⟨A,ha,hfree,heq⟩ := Nat.sSup_mem hne hb
  have heq' : A.card = r k N := heq
  have hsum := translation_sum hk hM A ha hfree
  have hh := mul_le_mul_of_nonneg_left (harmonic_tail M N h₁ h₂ h₃)
    (show 0 ≤ (A.card : ℝ) by positivity)
  change ‖(r k N : ℝ)‖ ≤ c * ‖(N : ℝ) / Real.log N‖
  rw [← heq',Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    ← mul_div_assoc,le_div_iff₀ hpos]
  linarith only [hh,hsum]

end Erdos142Bridge
