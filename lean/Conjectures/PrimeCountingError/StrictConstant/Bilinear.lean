import Mathlib
import Conjectures.PrimeCountingError.StrictConstant.Moments

-- Prime-counting error project. Strict coefficient bound under RH.

-- PrimeError.HeathBrown
section
noncomputable section

open Finset

open ArithmeticFunction

namespace StrictPCE.HeathBrown

def Vanishes (f : ArithmeticFunction ℝ) (A : ℕ) : Prop :=
  ∀ n < A, f n = 0

theorem Vanishes.one (f : ArithmeticFunction ℝ) : Vanishes f 1 := by
  intro n hn
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn),ArithmeticFunction.map_zero]

theorem Vanishes.mul {f g : ArithmeticFunction ℝ} {A B : ℕ}
    (hf : Vanishes f A) (hg : Vanishes g B) : Vanishes (f * g) (A * B) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun i hi => ?_
  have hm := (Nat.mem_divisorsAntidiagonal.mp hi).1
  by_cases h : i.1 < A
  · rw [hf _ h,zero_mul]
  · have h' : i.2 < B := by
      by_contra! ht
      exact hn.not_ge (hm ▸ Nat.mul_le_mul (not_lt.mp h) ht)
    rw [hg _ h',mul_zero]

theorem Vanishes.pow {f : ArithmeticFunction ℝ} {A : ℕ} (hf : Vanishes f A) (k : ℕ) :
    Vanishes (f^k) (A^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact Vanishes.one _
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul hf

def muTrunc (Y : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ Y then (moebius n:ℝ) else 0,by simp⟩

theorem muTrunc_eq {Y n : ℕ} (h : n ≤ Y) : muTrunc Y n = (moebius n:ℝ) :=
  ite_eq_left h

theorem muTrunc_zero {Y n : ℕ} (h : Y < n) : muTrunc Y n = 0 :=
  ite_eq_right h.not_ge

theorem muTrunc_bound (Y n : ℕ) : |muTrunc Y n| ≤ 1 := by
  by_cases h : n ≤ Y
  · rw [muTrunc_eq h]
    exact_mod_cast (abs_moebius_le_one (n := n))
  · rw [muTrunc_zero (not_le.mp h),abs_zero]
    exact zero_le_one

def error (Y : ℕ) : ArithmeticFunction ℝ :=
  1 - muTrunc Y * zeta

theorem vanishes_error (Y : ℕ) : Vanishes (error Y) (Y+1) := by
  intro n hn
  rw [error,sub_apply,sub_eq_zero]
  calc
    _ = ((moebius : ArithmeticFunction ℝ) * zeta) n := by rw [coe_moebius_mul_coe_zeta]
    _ = _ := by
      rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hm,hp⟩ := Nat.mem_divisorsAntidiagonal.mp hi
      have hd : i.1 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hp) ⟨i.2,hm.symm⟩
      rw [muTrunc_eq (hd.trans (Nat.le_of_lt_succ hn)),ArithmeticFunction.intCoe_apply]

def block (Y j : ℕ) : ArithmeticFunction ℝ :=
  log * (zeta : ArithmeticFunction ℝ)^j * (muTrunc Y)^(j+1)

def coeff (k j : ℕ) : ℤ := (-1:ℤ)^j * k.choose (j+1)

private theorem signed_term {R : Type*} [CommRing R] (x y z : R) (j c : ℕ) :
    x * -((-(y*z))^(j+1) * (c:R)) =
      (-1:R)^j * (c:R) * (x*z*z^j*y^(j+1)) := by
  rw [neg_pow,mul_pow,pow_succ (-1:R),pow_succ z]
  ring

theorem expansion (Y k : ℕ) :
    Λ * (1 - error Y ^ k) = ∑ j ∈ range k, coeff k j • block Y j := by
  have he : error Y = -(muTrunc Y * (zeta:ArithmeticFunction ℝ)) + 1 := by
    rw [error,sub_eq_add_neg,add_comm]
  rw [he,add_pow,sum_range_succ']
  simp only [one_pow,mul_one,pow_zero,Nat.choose_zero_right,Nat.cast_one]
  rw [show ∀ x : ArithmeticFunction ℝ, 1 - (x + 1) = -x by intro x; ring,
    ← sum_neg_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff,block,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,← vonMangoldt_mul_zeta]
  exact signed_term Λ (muTrunc Y) (zeta:ArithmeticFunction ℝ) j (k.choose (j+1))

theorem convolution_identity {Y k n : ℕ} (hn : n < (Y+1)^k) :
    Λ n = (∑ j ∈ range k, coeff k j • block Y j) n := by
  have he : (Λ * (error Y)^k) n = 0 :=
    ((Vanishes.one Λ).mul ((vanishes_error Y).pow k)) n (by rwa [one_mul])
  rw [← expansion,mul_sub,mul_one,sub_apply,he,sub_zero]

theorem identity {Y k n : ℕ} (hn : n < (Y+1)^k) :
    Λ n = ∑ j ∈ range k, (coeff k j:ℝ) * block Y j n := by
  let ev : ArithmeticFunction ℝ →+ ℝ :=
    ⟨⟨fun f => f n,rfl⟩,fun _ _ => rfl⟩
  rw [convolution_identity hn]
  change ev (∑ j ∈ range k, coeff k j • block Y j) = _
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  change (coeff k j • block Y j n : ℝ) = _
  rw [zsmul_eq_mul]

end StrictPCE.HeathBrown
end
end

-- PrimeError.SieveProducts
section
noncomputable section

open Finset

open scoped Classical

namespace StrictPCE.Sieve

theorem character_prefix_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hc : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, χ (n:ZMod q)‖ ≤ (q:ℝ) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hq : q ≤ N
    · have hn := ih (N-q) (Nat.sub_lt (lt_of_lt_of_le (NeZero.pos q) hq) (NeZero.pos _))
      rw [← Nat.add_sub_of_le hq,sum_range_add,range_sum_zmod (fun a => χ a),
        MulChar.sum_eq_zero_of_ne_one hc,zero_add]
      simpa only [Nat.cast_add,ZMod.natCast_self,zero_add] using hn
    · apply le_trans _ (Nat.cast_le.mpr (not_le.mp hq).le : (N:ℝ) ≤ q)
      have hv := norm_sum_le_of_le (range N) (fun n _ => χ.norm_le_one (n:ZMod q))
      simpa using hv

def variation (b : ℕ → ℂ) (N : ℕ) := ‖b N‖ + ∑ n ∈ range N, ‖b n - b (n+1)‖

theorem variation_nonneg (b : ℕ → ℂ) (N : ℕ) : 0 ≤ variation b N := add_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)

theorem discrete_parts (b F : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ range N, b n * F n) =
      b N * (∑ n ∈ range N, F n) +
        ∑ n ∈ range N, (b n - b (n+1)) * ∑ k ∈ range (n+1), F k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih,sum_range_succ,sum_range_succ]
    simp only [sum_range_succ]
    ring

theorem character_variation {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hc : χ ≠ 1) (b : ℕ → ℂ) (N : ℕ) :
    ‖characterSum (range N) b χ‖ ≤ variation b N * q := by
  rw [characterSum,discrete_parts,variation,add_mul,sum_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ (norm_sum_le_of_le _ fun n _ => ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (character_prefix_bound hc _) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (character_prefix_bound hc _) (norm_nonneg _)

def energy (Q : ℕ) (s : Finset ℕ) (b : ℕ → ℂ) :=
  ∑ q ∈ Icc 2 Q, ∑ χ ∈ primitives q, ‖characterSum s b χ‖^2

def productSum (Q : ℕ) (s t : Finset ℕ) (b c : ℕ → ℂ) :=
  ∑ q ∈ Icc 2 Q, ∑ χ ∈ primitives q,
    ‖characterSum s b χ‖ * ‖characterSum t c χ‖

theorem energy_nonneg (Q : ℕ) (s : Finset ℕ) (b : ℕ → ℂ) : 0 ≤ energy Q s b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem energy_bound {Q : ℕ} (hQ : 0 < Q) (s : Finset ℕ) (b : ℕ → ℂ)
    {L : ℝ} (hL : 0 < L) (hl : ∀ n ∈ s, (n:ℝ) ≤ L) :
    energy Q s b ≤ ((Q:ℝ)^2 + 4*Real.pi*L) * ∑ n ∈ s, ‖b n‖^2 := by
  apply le_trans _ (multiplicative_large_sieve hQ s b hL hl)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show Icc 2 Q ⊆ Icc 1 Q from Icc_subset_Icc (by norm_num) le_rfl)
    (f := fun q : ℕ => ((q:ℝ) / q.totient) * ∑ χ ∈ primitives q, ‖characterSum s b χ‖^2)
    (fun _ _ _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)))
  refine sum_le_sum fun q hq => le_mul_of_one_le_left
    (sum_nonneg fun _ _ => sq_nonneg _) ?_
  have hp : 0 < q := lt_of_lt_of_le (by norm_num) (mem_Icc.mp hq).1
  exact (one_le_div (by exact_mod_cast Nat.totient_pos.mpr hp : 0 < (q.totient:ℝ))).mpr
    (by exact_mod_cast Nat.totient_le q)

theorem product_sq (Q : ℕ) (s t : Finset ℕ) (b c : ℕ → ℂ) :
    productSum Q s t b c ^ 2 ≤ energy Q s b * energy Q t c := by
  have hh := sum_mul_sq_le_sq_mul_sq ((Icc 2 Q).sigma primitives)
    (fun i => ‖characterSum s b i.2‖) (fun i => ‖characterSum t c i.2‖)
  simp only [sum_sigma] at hh
  exact hh

theorem balanced {Q : ℕ} (hQ : 0 < Q) (s t : Finset ℕ) (b c : ℕ → ℂ)
    {M L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hm : ∀ n ∈ s, (n:ℝ) ≤ M) (hl : ∀ n ∈ t, (n:ℝ) ≤ L) :
    productSum Q s t b c ^ 2 ≤
      (((Q:ℝ)^2 + 4*Real.pi*M) * ∑ n ∈ s, ‖b n‖^2) *
      (((Q:ℝ)^2 + 4*Real.pi*L) * ∑ n ∈ t, ‖c n‖^2) :=
  (product_sq Q s t b c).trans (mul_le_mul (energy_bound hQ s b hM hm)
    (energy_bound hQ t c hL hl) (energy_nonneg Q t c)
    ((energy_nonneg Q s b).trans (energy_bound hQ s b hM hm)))

theorem card_primitives_le {q : ℕ} (hq : 0 < q) : (primitives q).card ≤ q := by
  let : NeZero q := ⟨hq.ne'⟩
  have hh := card_le_univ (primitives q)
  rw [← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at hh
  exact hh.trans (Nat.totient_le _)

theorem energy_variation (Q N : ℕ) (b : ℕ → ℂ) :
    energy Q (range N) b ≤ (Q:ℝ)^4 * (variation b N)^2 := by
  let B := (variation b N * Q)^2
  have hB : 0 ≤ B := sq_nonneg _
  have hq (q : ℕ) (hq : q ∈ Icc 2 Q) :
      (∑ χ ∈ primitives q, ‖characterSum (range N) b χ‖^2) ≤ (Q:ℝ) * B := by
    obtain ⟨h₂,hq'⟩ := mem_Icc.mp hq
    have hp : 0 < q := by omega
    let : NeZero q := ⟨hp.ne'⟩
    have hc : ((primitives q).card:ℝ) ≤ Q :=
      by exact_mod_cast (card_primitives_le hp).trans hq'
    apply le_trans _ (mul_le_mul_of_nonneg_right hc hB)
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun χ hχ => ?_
    have hn : χ ≠ 1 := by
      intro he
      have hz : χ.conductor = q := (mem_filter.mp hχ).2
      rw [he,DirichletCharacter.conductor_one] at hz
      omega
    exact pow_le_pow_left₀ (norm_nonneg _) ((character_variation hn b N).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hq') (variation_nonneg b N))) 2
  have hu := sum_le_sum hq
  rw [sum_const,nsmul_eq_mul] at hu
  have hc : ((Icc 2 Q).card:ℝ) ≤ Q := by
    exact_mod_cast (show (Icc 2 Q).card ≤ Q by rw [Nat.card_Icc]; omega)
  apply hu.trans
  apply (mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg Q) hB)).trans
  exact le_of_eq (by unfold B; ring)

theorem unbalanced {Q : ℕ} (hQ : 0 < Q) (N : ℕ) (t : Finset ℕ) (b c : ℕ → ℂ)
    {L : ℝ} (hL : 0 < L) (hl : ∀ n ∈ t, (n:ℝ) ≤ L) :
    productSum Q (range N) t b c ^ 2 ≤
      ((Q:ℝ)^4 * (variation b N)^2) *
      (((Q:ℝ)^2 + 4*Real.pi*L) * ∑ n ∈ t, ‖c n‖^2) :=
  (product_sq Q (range N) t b c).trans (mul_le_mul (energy_variation Q N b)
    (energy_bound hQ t c hL hl) (energy_nonneg Q t c) (by positivity))

theorem grouping {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {P : ℝ} (hp : 1 < P) (hz : P^3 ≤ ∏ i ∈ s, f i) :
    (∃ u ⊆ s, P ≤ ∏ i ∈ u, f i ∧ P ≤ ∏ i ∈ s \ u, f i) ∨
    (∃ i ∈ s, P ≤ f i ∧ (∏ j ∈ s.erase i, f j) < P) := by
  by_cases h : ∃ i ∈ s, P ≤ f i
  · obtain ⟨i,hi,hf'⟩ := h
    by_cases hv : P ≤ ∏ j ∈ s.erase i, f j
    · exact .inl ⟨{i},singleton_subset_iff.mpr hi,by simpa using hf',
        by rwa [sdiff_singleton_eq_erase]⟩
    · exact .inr ⟨i,hi,hf',not_le.mp hv⟩
  push Not at h
  have hp' := zero_lt_one.trans hp
  have hp₃ : P ≤ P^3 := le_self_pow₀ hp.le (by norm_num)
  let U := s.powerset.filter fun u => P ≤ ∏ i ∈ u, f i
  have hu : U.Nonempty :=
    ⟨s,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hp₃.trans hz⟩⟩
  obtain ⟨u,hu,hmin⟩ := U.exists_min_image card hu
  obtain ⟨hus,h₁⟩ := mem_filter.mp hu
  have hsub := mem_powerset.mp hus
  have hne : u.Nonempty := by
    by_contra! he
    rw [he,prod_empty] at h₁
    exact hp.not_ge h₁
  obtain ⟨i,hi⟩ := hne
  have h₂ : (∏ j ∈ u.erase i, f j) < P := by
    by_contra! he
    have he' : u.erase i ∈ U :=
      mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) hsub),he⟩
    exact (card_erase_lt_of_mem hi).not_ge (hmin _ he')
  have h₃ : (∏ j ∈ u, f j) ≤ P^2 := by
    rw [← mul_prod_erase _ f hi,sq]
    exact mul_le_mul (h _ (hsub hi)).le h₂.le
      (prod_nonneg fun _ hj => hf _ (hsub (mem_of_mem_erase hj))) hp'.le
  left
  refine ⟨u,hsub,h₁,?_⟩
  have hv := prod_sdiff (f := f) hsub
  apply le_of_mul_le_mul_right _ (hp'.trans_le h₁)
  rw [hv]
  apply le_trans _ hz
  rw [show P^3 = P*P^2 by ring]
  exact mul_le_mul_of_nonneg_left h₃ hp'.le

theorem balanced_scale {Q M L H c : ℝ} (hq : 0 ≤ Q) (hm : 0 ≤ M) (hl : 0 ≤ L) (hc : 0 ≤ c)
    (h₀ : H ≤ Q) (h₁ : H*Q ≤ M) (h₂ : H*Q ≤ L) (h₃ : H*Q^3 ≤ M*L) :
    H * (Q^2+c*M) * (Q^2+c*L) ≤ (1+c)^2 * Q * M * L := by
  have ht₀ := mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ c^2*M*L)
  have ht₁ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ c*Q*L)
  have ht₂ := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ c*Q*M)
  have ht₃ := mul_le_mul_of_nonneg_right h₃ hq
  linarith only [ht₀,ht₁,ht₂,ht₃]

theorem long_scale {Q V H L Z c : ℝ} (hq : 1 ≤ Q) (hv : 1 ≤ V) (hc : 0 ≤ c)
    (hl : 0 ≤ L) (h₀ : H ≤ V^2) (h₁ : L ≤ Q*V)
    (h₂ : Q^3*V^2 ≤ Z) :
    H * Q^4 * (Q^2+c*L) * L ≤ (1+c) * Q * Z^2 := by
  have hq' := zero_le_one.trans hq
  have hv' := zero_le_one.trans hv
  have hm : Q^2 + c*L ≤ (1+c)*Q^2*V := by
    have hu := mul_le_mul_of_nonneg_right (le_self_pow₀ hq (by norm_num : 2 ≠ 0)) hv'
    linarith only [mul_le_mul_of_nonneg_left (h₁.trans hu) hc,
      le_mul_of_one_le_right (sq_nonneg Q) hv]
  calc
    _ ≤ V^2 * Q^4 * ((1+c)*Q^2*V) * (Q*V) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h₀ (by positivity))
        hm (by positivity) (by positivity)) h₁ hl (by positivity)
    _ = (1+c)*Q*(Q^3*V^2)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity)

end StrictPCE.Sieve
end
end

-- PrimeError.SieveWeights
section
noncomputable section

open Finset

open scoped Classical

namespace StrictPCE.Sieve

def delta (b : ℕ → ℂ) (M i : ℕ) :=
  if i = M then b M else b i - b (i+1)

def stop (M i : ℕ) := min M (i+1)

theorem delta_sum (b F : ℕ → ℂ) (M : ℕ) :
    (∑ m ∈ range M, b m * F m) =
      ∑ i ∈ range (M+1), delta b M i * ∑ m ∈ range (stop M i), F m := by
  rw [discrete_parts,sum_range_succ]
  have hs : stop M M = M := min_eq_left (Nat.le_succ _)
  rw [hs,delta,ite_eq_left rfl,add_comm]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hm := mem_range.mp hi
  have ht : stop M i = i+1 := min_eq_right hm
  rw [delta,ite_eq_right hm.ne,ht]

def mixedDelta (W : ℕ → ℕ → ℂ) (M N i j : ℕ) :=
  delta (fun x => delta (W x) N j) M i

theorem tensor_parts (W : ℕ → ℕ → ℂ) (F G : ℕ → ℂ) (M N : ℕ) :
    (∑ m ∈ range M, (∑ n ∈ range N, W m n * G n) * F m) =
      ∑ i ∈ range (M+1), ∑ j ∈ range (N+1), mixedDelta W M N i j *
        (∑ m ∈ range (stop M i), F m) * (∑ n ∈ range (stop N j), G n) := by
  simp_rw [delta_sum (W _) G N,sum_mul]
  rw [sum_comm (s := range M),sum_comm (s := range (M+1))]
  refine sum_congr rfl fun j _ => ?_
  let y := ∑ n ∈ range (stop N j), G n
  calc
    _ = (∑ m ∈ range M, delta (W m) N j * F m) * y := by
      rw [sum_mul]
      exact sum_congr rfl fun m _ => by unfold y; ring
    _ = _ := by rw [delta_sum,sum_mul]; rfl

def weightedSum {q : ℕ} (χ : DirichletCharacter ℂ q) (M N : ℕ)
    (b c : ℕ → ℂ) (W : ℕ → ℕ → ℂ) :=
  ∑ m ∈ range M, (∑ n ∈ range N, W m n * (c n * χ (n:ZMod q))) * (b m * χ (m:ZMod q))

private theorem weighted_point {q : ℕ} (χ : DirichletCharacter ℂ q) (M N : ℕ)
    (b c : ℕ → ℂ) (W : ℕ → ℕ → ℂ) :
    ‖weightedSum χ M N b c W‖ ≤
      ∑ i ∈ range (M+1), ∑ j ∈ range (N+1), ‖mixedDelta W M N i j‖ *
        (‖characterSum (range (stop M i)) b χ‖ * ‖characterSum (range (stop N j)) c χ‖) := by
  rw [weightedSum,tensor_parts]
  refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_
  rw [norm_mul,norm_mul,mul_assoc]
  exact le_rfl

def envelope {q : ℕ} (χ : DirichletCharacter ℂ q) (M N : ℕ)
    (b c : ℕ → ℂ) (E : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range (M+1), ∑ j ∈ range (N+1), E i j *
    (‖characterSum (range (stop M i)) b χ‖ * ‖characterSum (range (stop N j)) c χ‖)

def total (E : ℕ → ℕ → ℝ) (M N : ℕ) :=
  ∑ i ∈ range (M+1), ∑ j ∈ range (N+1), E i j

theorem weighted_envelope {q : ℕ} (χ : DirichletCharacter ℂ q) {M N : ℕ}
    (b c : ℕ → ℂ) {E : ℕ → ℕ → ℝ} {W : ℕ → ℕ → ℂ}
    (he : ∀ i ≤ M, ∀ j ≤ N, ‖mixedDelta W M N i j‖ ≤ E i j) :
    ‖weightedSum χ M N b c W‖ ≤ envelope χ M N b c E := by
  apply (weighted_point χ M N b c W).trans
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  exact mul_le_mul_of_nonneg_right (he _ (Nat.le_of_lt_succ (mem_range.mp hi))
    _ (Nat.le_of_lt_succ (mem_range.mp hj))) (by positivity)

theorem envelope_bound {Q M N : ℕ} {b c : ℕ → ℂ} {B : ℝ}
    (h : ∀ m ≤ M, ∀ n ≤ N, productSum Q (range m) (range n) b c ≤ B)
    (E : ℕ → ℕ → ℝ) (he : ∀ i ≤ M, ∀ j ≤ N, 0 ≤ E i j) :
    (∑ q ∈ Icc 2 Q, ∑ χ ∈ primitives q, envelope χ M N b c E) ≤ total E M N * B := by
  let U := (Icc 2 Q).sigma primitives
  let term (u : Σ q : ℕ, DirichletCharacter ℂ q) (i j : ℕ) :=
    ‖characterSum (range (stop M i)) b u.2‖ * ‖characterSum (range (stop N j)) c u.2‖
  have hv (i j : ℕ) : (∑ u ∈ U, term u i j) ≤ B := by
    unfold U
    rw [sum_sigma]
    exact h _ (min_le_left _ _) _ (min_le_left _ _)
  rw [sum_sigma' (σ := fun q : ℕ => DirichletCharacter ℂ q),total,sum_mul]
  unfold envelope
  rw [sum_comm (s := U)]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm (s := U),sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hv i j) (he _ (Nat.le_of_lt_succ (mem_range.mp hi))
    _ (Nat.le_of_lt_succ (mem_range.mp hj)))

def productWeight (g : ℝ → ℝ) (t : ℝ) (i j : ℕ) : ℂ :=
  g ((i:ℝ)*j*t)

structure Controlled (g : ℝ → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  diff : Differentiable ℝ g
  diff' : Differentiable ℝ (deriv g)
  sup : ∀ x, |g x| ≤ C
  sup' : ∀ x, |deriv g x| ≤ C
  sup'' : ∀ x, |deriv (deriv g) x| ≤ C

private theorem compact_bound {g : ℝ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x| ≤ C := by
  obtain ⟨c,hc⟩ := (show IsCompact (tsupport g) from hs).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max 0 c,le_max_left _ _,fun x => ?_⟩
  by_cases h : x ∈ tsupport g
  · rw [← Real.norm_eq_abs]
    exact (hc x h).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport h,abs_zero]
    exact le_max_left _ _

theorem controlled_of_compact {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hs : HasCompactSupport g) :
    ∃ C : ℝ, Controlled g C := by
  have h' := (contDiff_succ_iff_deriv (n := 1)).mp hg
  have h'' := contDiff_one_iff_deriv.mp h'.2.2
  obtain ⟨c₀,h₀,hb₀⟩ := compact_bound hg.continuous hs
  obtain ⟨c₁,h₁,hb₁⟩ := compact_bound h'.2.2.continuous hs.deriv
  obtain ⟨c₂,h₂,hb₂⟩ := compact_bound h''.2 hs.deriv.deriv
  refine ⟨c₀+c₁+c₂,by positivity,h'.1,h''.1,?_,?_,?_⟩
  · intro x
    linarith [hb₀ x]
  · intro x
    linarith [hb₁ x]
  · intro x
    linarith [hb₂ x]

private theorem diff_bound {g : ℝ → ℝ} {C : ℝ} (hg : Differentiable ℝ g)
    (hb : ∀ x, |deriv g x| ≤ C) {a b : ℝ} (h : a ≤ b) :
    |g b - g a| ≤ C * (b-a) := by
  rcases h.eq_or_lt with he|hlt
  · simp [he]
  obtain ⟨x,_,hx⟩ := exists_deriv_eq_slope g hlt hg.continuous.continuousOn
    hg.differentiableOn
  rw [← (div_le_iff₀ (sub_pos.mpr hlt)),← abs_of_pos (sub_pos.mpr hlt),← abs_div,← hx]
  exact hb x

theorem Controlled.edge {g : ℝ → ℝ} {C : ℝ} (h : Controlled g C)
    {t : ℝ} (ht : 0 ≤ t) (i j : ℕ) :
    ‖productWeight g t i j - productWeight g t (i+1) j‖ ≤ C * ((j:ℝ)*t) := by
  rw [productWeight,productWeight,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_sub_comm,Nat.cast_add,Nat.cast_one]
  have hx : ((i:ℝ)+1)*j*t = (i:ℝ)*j*t + (j:ℝ)*t := by ring
  rw [hx]
  have hh := diff_bound h.diff h.sup' (le_add_of_nonneg_right
    (by positivity : 0 ≤ (j:ℝ)*t) : (i:ℝ)*j*t ≤ (i:ℝ)*j*t + j*t)
  rwa [add_sub_cancel_left] at hh

theorem Controlled.middle {g : ℝ → ℝ} {C : ℝ} (h : Controlled g C)
    {t : ℝ} (ht : 0 ≤ t) {M N i j : ℕ} (hi : i < M) (hj : j < N) :
    ‖mixedDelta (productWeight g t) M N i j‖ ≤
      C*t + C*((M:ℝ)*t)*((N:ℝ)*t) := by
  let a := (j:ℝ)*t
  let b := ((j:ℝ)+1)*t
  let F (x : ℝ) := g (x*b) - g (x*a)
  let D (x : ℝ) := deriv g (x*b)*b - deriv g (x*a)*a
  have hd (x : ℝ) : HasDerivAt F (D x) x := by
    have hu (v : ℝ) : HasDerivAt (fun y => g (y*v)) (deriv g (x*v)*v) x := by
      have he : HasDerivAt (fun y => y*v) v x := by
        simpa using (hasDerivAt_id' x).mul_const v
      exact (h.diff _).hasDerivAt.comp x he
    exact (hu b).sub (hu a)
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope F D
    (show (i:ℝ) < (i:ℝ)+1 by linarith) hf.continuousOn (fun y _ => hd y)
  rw [add_sub_cancel_left,div_one] at he

  have hc := h.nonneg
  have hx₀ : 0 ≤ x := (Nat.cast_nonneg _).trans hx.1.le
  have hx₁ : x ≤ M := hx.2.le.trans (by exact_mod_cast (show i+1 ≤ M from hi))
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ (N:ℝ)*t := mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) ht
  have hdif : x*b - x*a = x*t := by unfold a b; ring
  have hu : |deriv g (x*b) - deriv g (x*a)| ≤ C*((M:ℝ)*t) := by
    have hlo : x*a ≤ x*b := sub_nonneg.mp (hdif.symm ▸ mul_nonneg hx₀ ht)
    have hh := diff_bound h.diff' h.sup'' hlo
    rw [hdif] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx₁ ht) hc)
  have hz : |D x| ≤ C*t + C*((M:ℝ)*t)*((N:ℝ)*t) := by
    have deq : D x = deriv g (x*b)*t + (deriv g (x*b)-deriv g (x*a))*a := by
      unfold D b a
      ring
    rw [deq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg ha]
    exact add_le_add (mul_le_mul_of_nonneg_right (h.sup' _) ht)
      (mul_le_mul hu ha' ha (by positivity))
  rw [he] at hz
  simp only [mixedDelta,delta,ite_eq_right hi.ne,ite_eq_right hj.ne,productWeight,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Nat.cast_add,Nat.cast_one]
  apply le_trans _ hz
  apply le_of_eq
  congr 1
  unfold F a b
  ring_nf

private theorem edge_swap (g : ℝ → ℝ) (t : ℝ) (i j : ℕ) :
    productWeight g t i j = productWeight g t j i := by
  rw [productWeight,productWeight,mul_comm (i:ℝ)]

def profile (C u : ℝ) (M N i j : ℕ) :=
  if i = M then (if j = N then C else C * ((M:ℝ)*u))
  else (if j = N then C * ((N:ℝ)*u) else C*u + C*((M:ℝ)*u)*((N:ℝ)*u))

theorem profile_nonneg {C u : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u) (M N i j : ℕ) :
    0 ≤ profile C u M N i j := by
  unfold profile
  split_ifs <;> positivity

theorem Controlled.profile_bound {g : ℝ → ℝ} {C t u : ℝ} (h : Controlled g C)
    (ht : 0 ≤ t) (hu : t ≤ u) {M N i j : ℕ} (hi : i ≤ M) (hj : j ≤ N) :
    ‖mixedDelta (productWeight g t) M N i j‖ ≤ profile C u M N i j := by
  have hc := h.nonneg
  have hu' := ht.trans hu
  rcases hi.eq_or_lt with he|hi <;> rcases hj.eq_or_lt with he'|hj
  · subst M N
    simp only [mixedDelta,delta,profile,ite_true,productWeight,Complex.norm_real,
      Real.norm_eq_abs]
    exact h.sup _
  · subst M
    simp only [mixedDelta,delta,profile,ite_true,ite_eq_right hj.ne]
    rw [edge_swap _ _ i j,edge_swap _ _ i (j+1)]
    exact (h.edge ht j i).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg i)) hc)
  · subst N
    simp only [mixedDelta,delta,profile,ite_true,ite_eq_right hi.ne]
    exact (h.edge ht i j).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg j)) hc)
  · rw [profile,ite_eq_right hi.ne,ite_eq_right hj.ne]
    apply (h.middle ht hi hj).trans
    gcongr

theorem total_profile (C u : ℝ) (M N : ℕ) :
    total (profile C u M N) M N = C * (1 + 3*((M:ℝ)*N*u) + ((M:ℝ)*N*u)^2) := by
  let G := C*u + C*((M:ℝ)*u)*((N:ℝ)*u)
  have hrow (i : ℕ) (hi : i ∈ range M) :
      (∑ j ∈ range (N+1), profile C u M N i j) = (N:ℝ)*G + C*((N:ℝ)*u) := by
    have hh : (∑ j ∈ range N, profile C u M N i j) = ∑ _ ∈ range N, G :=
      sum_congr rfl fun j hj => by
        rw [profile,ite_eq_right (mem_range.mp hi).ne,ite_eq_right (mem_range.mp hj).ne]
    rw [sum_range_succ,hh,sum_const,card_range,nsmul_eq_mul,profile,
      ite_eq_right (mem_range.mp hi).ne,ite_eq_left rfl]
  have htail : (∑ j ∈ range (N+1), profile C u M N M j) = (N:ℝ)*(C*((M:ℝ)*u)) + C := by
    have hh : (∑ j ∈ range N, profile C u M N M j) = ∑ _ ∈ range N, C*((M:ℝ)*u) :=
      sum_congr rfl fun j hj => by
        rw [profile,ite_eq_left rfl,ite_eq_right (mem_range.mp hj).ne]
    rw [sum_range_succ,hh,sum_const,card_range,nsmul_eq_mul,profile,ite_eq_left rfl,ite_eq_left rfl]
  rw [total,sum_range_succ,htail,sum_congr rfl hrow,sum_const,card_range,nsmul_eq_mul]
  unfold G
  ring

theorem product_envelopes {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hs : HasCompactSupport g) (B : ℝ) :
    ∃ K : ℝ, ∀ M N : ℕ, ∀ u : ℝ, 0 ≤ u → (M:ℝ)*N*u ≤ B →
      ∃ E : ℕ → ℕ → ℝ, total E M N ≤ K ∧ (∀ i j, 0 ≤ E i j) ∧
        ∀ t ∈ Set.Icc (0:ℝ) u, ∀ i ≤ M, ∀ j ≤ N,
          ‖mixedDelta (productWeight g t) M N i j‖ ≤ E i j := by
  obtain ⟨C,hc⟩ := controlled_of_compact hg hs
  refine ⟨C*(1+3*B+B^2),fun M N u hu hb => ⟨profile C u M N,?_,
    profile_nonneg hc.nonneg hu M N,fun _ ht _ hi _ hj => hc.profile_bound ht.1 ht.2 hi hj⟩⟩
  rw [total_profile]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 3)) _)
      (pow_le_pow_left₀ (by positivity) hb _)) hc.nonneg

theorem variation_mono (b : ℕ → ℂ) : Monotone (variation b) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [variation,variation,sum_range_succ]
  have hv : ‖b n‖ ≤ ‖b n - b (n+1)‖ + ‖b (n+1)‖ := by
    simpa only [sub_add_cancel] using norm_add_le (b n - b (n+1)) (b (n+1))
  linarith

theorem balanced_envelope {Q M N : ℕ} (hQ : 0 < Q) (b c : ℕ → ℂ)
    {L R B D : ℝ} (hl : 0 < L) (hr : 0 < R)
    (hm : (M:ℝ) ≤ L) (hn : (N:ℝ) ≤ R)
    (hb : ∀ m ≤ M, (∑ i ∈ range m, ‖b i‖^2) ≤ B)
    (hc : ∀ n ≤ N, (∑ j ∈ range n, ‖c j‖^2) ≤ D)
    (E : ℕ → ℕ → ℝ) (he : ∀ i ≤ M, ∀ j ≤ N, 0 ≤ E i j) :
    (∑ q ∈ Icc 2 Q, ∑ χ ∈ primitives q, envelope χ M N b c E) ≤ total E M N *
      Real.sqrt ((((Q:ℝ)^2+4*Real.pi*L)*B) * (((Q:ℝ)^2+4*Real.pi*R)*D)) := by
  apply envelope_bound _ _ he
  intro m hm' n hn'
  have hb' : 0 ≤ B := (sum_nonneg fun i _ => sq_nonneg ‖b i‖).trans (hb m hm')
  apply Real.le_sqrt_of_sq_le
  apply (balanced hQ (range m) (range n) b c hl hr
    (fun _ hi => (Nat.cast_le.mpr ((mem_range.mp hi).le.trans hm')).trans hm)
    (fun _ hj => (Nat.cast_le.mpr ((mem_range.mp hj).le.trans hn')).trans hn)).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hb m hm') (by positivity))
    (mul_le_mul_of_nonneg_left (hc n hn') (by positivity))
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)

theorem long_envelope {Q M N : ℕ} (hQ : 0 < Q) (b c : ℕ → ℂ)
    {R D : ℝ} (hr : 0 < R) (hn : (N:ℝ) ≤ R)
    (hc : ∀ n ≤ N, (∑ j ∈ range n, ‖c j‖^2) ≤ D)
    (E : ℕ → ℕ → ℝ) (he : ∀ i ≤ M, ∀ j ≤ N, 0 ≤ E i j) :
    (∑ q ∈ Icc 2 Q, ∑ χ ∈ primitives q, envelope χ M N b c E) ≤ total E M N *
      Real.sqrt (((Q:ℝ)^4 * (variation b M)^2) * (((Q:ℝ)^2+4*Real.pi*R)*D)) := by
  apply envelope_bound _ _ he
  intro m hm n hn'
  apply Real.le_sqrt_of_sq_le
  apply (unbalanced hQ m (range n) b c hr
    (fun _ hj => (Nat.cast_le.mpr ((mem_range.mp hj).le.trans hn')).trans hn)).trans
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (variation_nonneg b m)
      (variation_mono b hm) 2) (by positivity))
    (mul_le_mul_of_nonneg_left (hc n hn') (by positivity))
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)

end StrictPCE.Sieve
end
end

-- PrimeError.RectangleBlocks
section
noncomputable section

open Finset StrictPCE.Sieve

open ArithmeticFunction hiding log

open scoped Classical

namespace StrictPCE.Coefficient.Rectangle

def hbCut (T : ℝ) := ⌊T^(3/16:ℝ)⌋₊

def hbLength (T : ℝ) := ⌊T * Real.sqrt T⌋₊

def topIndex (T : ℝ) := ⌊Real.sqrt T⌋₊

theorem hbLength_lt {T : ℝ} (ht : 0 < T) :
    hbLength T < (hbCut T + 1)^8 := by
  have he : (T^(3/16:ℝ))^8 = T * Real.sqrt T := by
    rw [← Real.rpow_mul_natCast ht.le,Real.sqrt_eq_rpow]
    rw [show (3/16:ℝ) * (8:ℕ) = 1 + 1/2 by norm_num,Real.rpow_add ht,Real.rpow_one]
  have h₁ := Nat.lt_floor_add_one (T^(3/16:ℝ))
  have h₂ := pow_lt_pow_left₀ h₁ (by positivity) (by norm_num : (8:ℕ) ≠ 0)
  rw [he] at h₂
  have hh := lt_of_le_of_lt (Nat.floor_le (by positivity : 0 ≤ T * Real.sqrt T)) h₂
  unfold hbLength hbCut
  exact_mod_cast hh

theorem row_length {T : ℝ} (ht : 0 < T) {d k : ℕ} (hd : d ∈ denominators T)
    (hk : k ∈ numerators T) :
    0 < primeScale T (d,k) ∧ primeScale T (d,k) ≤ T * Real.sqrt T := by
  obtain ⟨hd,hv⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hk).1).1
  have hp : 1 ≤ 2*Real.pi*k :=
    one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hk'
  have hw : (d:ℝ) ≤ Real.sqrt T := (Nat.le_floor_iff (Real.sqrt_nonneg T)).mp hv
  change 0 < T * d / (2*Real.pi*k) ∧ T * d / (2*Real.pi*k) ≤ _
  exact ⟨div_pos (by positivity) (zero_lt_one.trans_le hp),
    (div_le_self (by positivity) hp).trans (mul_le_mul_of_nonneg_left hw ht.le)⟩

theorem charMass_extend {g : ℝ → ℝ} (hg : ∀ s, 1 < s → g s = 0)
    {q : ℕ} (ξ : DirichletCharacter ℂ q) {T R : ℝ}
    (hR : 0 < R) (ht : R ≤ T * Real.sqrt T) :
    charMass g q R ξ =
      ∑ n ∈ range (hbLength T + 1), ↑(g (n/R)*Λ n) * ξ (n:ZMod q) := by
  rw [charMass,Nat.range_succ_eq_Icc_zero]
  have hh : ⌊R⌋₊ ≤ hbLength T := Nat.floor_mono ht
  refine sum_subset (Icc_subset_Icc le_rfl hh) ?_
  intro n _ hn
  have he : 1 < (n:ℝ)/R :=
    (one_lt_div hR).mpr (lt_of_not_ge fun h => hn (mem_Icc.mpr ⟨Nat.zero_le n,Nat.le_floor h⟩))
  rw [hg _ he,zero_mul,Complex.ofReal_zero,zero_mul]

def hbBlock (T : ℝ) (j n : ℕ) : ℂ :=
  StrictPCE.HeathBrown.block (hbCut T) j n

def hbCoefficient (j : ℕ) : ℂ := StrictPCE.HeathBrown.coeff 8 j

theorem charMass_blocks {g : ℝ → ℝ} (hg : ∀ s, 1 < s → g s = 0)
    {q : ℕ} (ξ : DirichletCharacter ℂ q) {T : ℝ} (ht : 0 < T)
    {d k : ℕ} (hd : d ∈ denominators T) (hk : k ∈ numerators T) :
    charMass g q (primeScale T (d,k)) ξ =
      ∑ j ∈ range 8, hbCoefficient j * ∑ n ∈ range (hbLength T+1),
        ↑(g (n/primeScale T (d,k))) * (hbBlock T j n * ξ (n:ZMod q)) := by
  obtain ⟨hp,hv⟩ := row_length ht hd hk
  rw [charMass_extend hg ξ hp hv]
  simp only [mul_sum]
  rw [sum_comm (s := range 8)]
  refine sum_congr rfl fun n hn => ?_
  have h₁ : n < (hbCut T + 1)^8 :=
    lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hn)) (hbLength_lt ht)
  rw [StrictPCE.HeathBrown.identity h₁,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul,Complex.ofReal_intCast,hbCoefficient,hbBlock]
  ring

def shortSet (T : ℝ) (ℓ : ℕ) :=
  (range (topIndex T + 1)).filter fun k => ℓ*k ∈ numerators T

def shortCoeff (T : ℝ) (ℓ k : ℕ) : ℂ :=
  if ℓ*k ∈ numerators T then 1 else 0

theorem multiples_row {ℓ : ℕ} (hℓ : 0 < ℓ) (T : ℝ) (F : ℕ → ℂ) :
    (∑ k ∈ numerators T with ℓ ∣ k, F k) =
      ∑ k ∈ shortSet T ℓ, F (ℓ*k) := by
  symm
  refine sum_bij (fun k _ => ℓ*k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    exact mem_filter.mpr ⟨(mem_filter.mp hk).2,dvd_mul_right _ _⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hℓ h
  · intro a ha
    obtain ⟨ha,⟨k,rfl⟩⟩ := mem_filter.mp ha
    have hk := (Nat.le_mul_of_pos_left k hℓ).trans (mem_Icc.mp (mem_filter.mp ha).1).2
    exact ⟨k,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk),ha⟩,rfl⟩

def rowScale (T : ℝ) (d ℓ : ℕ) := 2 * Real.pi * ℓ / (T*d)

def singleProduct (g : ℝ → ℝ) (T : ℝ) (d ℓ j : ℕ)
    {q : ℕ} (ξ : DirichletCharacter ℂ q) :=
  weightedSum ξ (topIndex T + 1) (hbLength T + 1) (shortCoeff T ℓ) (hbBlock T j)
    (productWeight g (rowScale T d ℓ))

theorem singleProduct_eq (g : ℝ → ℝ) (T : ℝ) (d ℓ j : ℕ)
    {q : ℕ} (ξ : DirichletCharacter ℂ q) :
    singleProduct g T d ℓ j ξ =
      ∑ k ∈ shortSet T ℓ, (∑ n ∈ range (hbLength T+1),
        ↑(g (n/primeScale T (d,ℓ*k))) * (hbBlock T j n * ξ (n:ZMod q))) *
            ξ (k:ZMod q) := by
  rw [singleProduct,weightedSum,shortSet,sum_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : ℓ*k ∈ numerators T
  · rw [ite_eq_left hk,shortCoeff,ite_eq_left hk,one_mul]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [productWeight]
    have he : (k:ℝ)*n*rowScale T d ℓ = (n:ℝ) / primeScale T (d,ℓ*k) := by
      simp only [rowScale,primeScale,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
    rw [he]
  · rw [ite_eq_right hk,shortCoeff,ite_eq_right hk,zero_mul,mul_zero]

theorem divisorRow_blocks {g : ℝ → ℝ} (hg : ∀ s, 1 < s → g s = 0)
    {T : ℝ} (ht : 0 < T) {d ℓ : ℕ} (hd : d ∈ denominators T) (hℓ : 0 < ℓ)
    {q : ℕ} (ξ : DirichletCharacter ℂ q) :
    divisorRow g T d ℓ ξ = ξ (ℓ:ZMod q) *
      ∑ j ∈ range 8, hbCoefficient j * singleProduct g T d ℓ j ξ := by
  rw [divisorRow,multiples_row hℓ]
  simp only [singleProduct_eq,mul_sum]
  rw [sum_comm (s := range 8)]
  refine sum_congr rfl fun k hk => ?_
  rw [charMass_blocks hg ξ ht hd (mem_filter.mp hk).2,mul_sum,Nat.cast_mul,map_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem divisorRow_bound {g : ℝ → ℝ} (hg : ∀ s, 1 < s → g s = 0)
    {T : ℝ} (ht : 0 < T) {d ℓ : ℕ} (hd : d ∈ denominators T) (hℓ : 0 < ℓ)
    {q : ℕ} (ξ : DirichletCharacter ℂ q) :
    ‖divisorRow g T d ℓ ξ‖ ≤
      ∑ j ∈ range 8, ‖hbCoefficient j‖ * ‖singleProduct g T d ℓ j ξ‖ := by
  rw [divisorRow_blocks hg ht hd hℓ,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (ξ.norm_le_one _)).trans
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [norm_mul]

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.SieveDivisors
section
noncomputable section

open Finset

namespace StrictPCE.Sieve

def tau (n : ℕ) : ℝ := n.divisors.card

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

theorem tau_anti (n : ℕ) : tau n = (n.divisorsAntidiagonal.card:ℝ) := by
  rw [tau,← Nat.map_div_right_divisors,card_map]

theorem tau_mul (m n : ℕ) : tau (m*n) ≤ tau m * tau n := by
  let s := m.divisors ×ˢ n.divisors
  have hs : (m*n).divisors ⊆ s.image (fun i => i.1*i.2) := by
    intro d hd
    obtain ⟨hd,hp⟩ := Nat.mem_divisors.mp hd
    obtain ⟨a,b,ha,hb,he⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have ha' := Nat.mem_divisors.mpr ⟨ha,(mul_ne_zero_iff.mp hp).1⟩
    have hb' := Nat.mem_divisors.mpr ⟨hb,(mul_ne_zero_iff.mp hp).2⟩
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha',hb'⟩,he.symm⟩
  have hh := (card_le_card hs).trans card_image_le
  unfold s at hh
  rw [card_product] at hh
  unfold tau
  exact_mod_cast hh

def harmonicMoment (X k : ℕ) := ∑ n ∈ Ioc 0 X, tau n ^ k / (n:ℝ)

private theorem harmonicMoment_zero (X : ℕ) : harmonicMoment X 0 ≤ 1 + Real.log X := by
  have h := harmonic_le_one_add_log X
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h
  have he : Ioc 0 X = Icc 1 X := by ext n; simp only [mem_Ioc,mem_Icc]; omega
  simpa only [harmonicMoment,he,pow_zero,one_div,Rat.cast_inv,Rat.cast_natCast] using h

theorem harmonicMoment_step (X k : ℕ) :
    harmonicMoment X (k+1) ≤ harmonicMoment X k ^ 2 := by
  let s := Ioc 0 X
  let u := s ×ˢ s
  let F (i : ℕ × ℕ) := tau i.1 ^ k / (i.1:ℝ) * (tau i.2 ^ k / (i.2:ℝ))
  have hF (i : ℕ × ℕ) : 0 ≤ F i := by
    unfold F
    have h₁ := tau_nonneg i.1
    have h₂ := tau_nonneg i.2
    positivity
  have hn (n : ℕ) (hn : n ∈ s) :
      tau n ^ (k+1) / (n:ℝ) ≤ ∑ i ∈ u with i.1 * i.2 = n, F i := by
    have hp := (mem_Ioc.mp hn).1
    have he : u.filter (fun i => i.1*i.2 = n) = n.divisorsAntidiagonal :=
      (Nat.divisorsAntidiagonal_eq_prod_filter_of_le hp.ne' (mem_Ioc.mp hn).2).symm
    rw [he,pow_succ,mul_comm,mul_div_assoc]
    have hv : tau n * (tau n ^ k / (n:ℝ)) =
        ∑ _ ∈ n.divisorsAntidiagonal, tau n ^ k / (n:ℝ) := by
      rw [sum_const,nsmul_eq_mul]
      exact congrArg (fun r => r * (tau n ^ k / (n:ℝ))) (tau_anti n)
    rw [hv]
    refine sum_le_sum fun i hi => ?_
    have hm := (Nat.mem_divisorsAntidiagonal.mp hi).1
    unfold F
    rw [div_mul_div_comm,← Nat.cast_mul,hm,← mul_pow]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ (tau_nonneg _) (by rw [← hm]; exact tau_mul _ _) k
  have hv := sum_le_sum hn
  rw [sum_fiberwise_eq_sum_filter] at hv
  apply hv.trans
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (f := F) (fun i _ _ => hF i))
  unfold u
  rw [harmonicMoment,sq,sum_mul_sum,sum_product]

theorem harmonicMoment_bound (X k : ℕ) :
    harmonicMoment X k ≤ (1 + Real.log X)^(2^k:ℕ) := by
  induction k with
  | zero => simpa using harmonicMoment_zero X
  | succ k ih =>
    rw [pow_succ,pow_mul]
    apply (harmonicMoment_step X k).trans
    have hp : 0 ≤ harmonicMoment X k := sum_nonneg fun n _ =>
      div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ hp ih _

theorem tau_mono {a n : ℕ} (hn : 0 < n) (ha : a ∣ n) : tau a ≤ tau n := by
  have hs : a.divisors ⊆ n.divisors := fun _ hd =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans ha,hn.ne'⟩
  exact Nat.cast_le.mpr (card_le_card hs)

structure Dominated (f : ArithmeticFunction ℝ) (X k : ℕ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ n ∈ Ioc 0 X, |f n| ≤ C * tau n ^ k

variable {f g : ArithmeticFunction ℝ} {X k l : ℕ} {C D : ℝ}

theorem Dominated.mul (hf : Dominated f X k C) (hg : Dominated g X l D) :
    Dominated (f*g) X (k+l+1) (C*D) := by
  refine ⟨mul_nonneg hf.nonneg hg.nonneg,fun n hn => ?_⟩
  obtain ⟨hp,hx⟩ := mem_Ioc.mp hn
  have h₀ := tau_nonneg n
  have hu : C*D*tau n^(k+l+1) =
      ∑ _ ∈ n.divisorsAntidiagonal, (C*tau n^k) * (D*tau n^l) := by
    rw [sum_const,nsmul_eq_mul,← tau_anti,pow_succ,pow_add]
    ring
  rw [hu,ArithmeticFunction.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i hi => ?_
  have h₁ := Nat.fst_mem_divisors_of_mem_antidiagonal hi
  have h₂ := Nat.snd_mem_divisors_of_mem_antidiagonal hi
  have hu' {d : ℕ} (hd : d ∈ n.divisors) :
      d ∈ Ioc 0 X ∧ tau d ≤ tau n := by
    have h := (Nat.mem_divisors.mp hd).1
    exact ⟨mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd hp h).trans hx⟩,tau_mono hp h⟩
  rw [abs_mul]
  refine mul_le_mul ((hf.bound _ (hu' h₁).1).trans ?_) ((hg.bound _ (hu' h₂).1).trans ?_)
    (abs_nonneg _) (mul_nonneg hf.nonneg (pow_nonneg h₀ _))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tau_nonneg _) (hu' h₁).2 _) hf.nonneg
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tau_nonneg _) (hu' h₂).2 _) hg.nonneg

theorem Dominated.one (X : ℕ) : Dominated 1 X 0 1 := by
  refine ⟨zero_le_one,fun n _ => ?_⟩
  rw [ArithmeticFunction.one_apply,pow_zero,mul_one]
  split <;> simp

theorem Dominated.mass (hf : Dominated f X k C) :
    (∑ n ∈ Ioc 0 X, ‖(f n:ℂ)‖^2) ≤
      C^2 * X * (1 + Real.log X)^(2^(k*2):ℕ) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonicMoment_bound X (k*2))
    (by positivity : 0 ≤ C^2 * X))
  rw [harmonicMoment,mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hp,hx⟩ := mem_Ioc.mp hn
  rw [Complex.norm_real,Real.norm_eq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) (hf.bound n hn) 2).trans
  rw [mul_pow,← pow_mul]
  have ht := tau_nonneg n
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hp
  have hv : C^2 * tau n^(k*2) = C^2 * n * (tau n^(k*2)/(n:ℝ)) := by field_simp
  rw [hv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) (sq_nonneg _)) (by positivity)

theorem Dominated.partialMass (hf : Dominated f X k C) {m : ℕ} (hm : m ≤ X+1) :
    (∑ n ∈ range m, ‖(f n:ℂ)‖^2) ≤ C^2 * X * (1 + Real.log X)^(2^(k*2):ℕ) := by
  have he : range (X+1) = insert 0 (Ioc 0 X) := by
    ext n
    simp only [mem_range,mem_insert,mem_Ioc]
    omega
  have hv := sum_le_sum_of_subset_of_nonneg (range_mono hm)
    (f := fun n => ‖(f n:ℂ)‖^2) (fun _ _ _ => sq_nonneg _)
  rw [he,sum_insert (by simp),ArithmeticFunction.map_zero,Complex.ofReal_zero,norm_zero,
    zero_pow (by norm_num : 2 ≠ 0),zero_add] at hv
  exact hv.trans hf.mass

end StrictPCE.Sieve
end
end

-- PrimeError.SieveConvolution
section
noncomputable section

open Finset

namespace StrictPCE.Sieve

def EndsAt (f : ArithmeticFunction ℝ) (X : ℕ) : Prop := ∀ n, X < n → f n = 0

variable {f g : ArithmeticFunction ℝ} {X Y Z : ℕ}

theorem EndsAt.mul (hf : EndsAt f X) (hg : EndsAt g Y) : EndsAt (f*g) (X*Y) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun i hi => ?_
  by_cases hx : X < i.1
  · rw [hf _ hx,zero_mul]
  · have hy : Y < i.2 := by
      by_contra! he
      apply hn.not_ge
      rw [← (Nat.mem_divisorsAntidiagonal.mp hi).1]
      exact Nat.mul_le_mul (not_lt.mp hx) he
    rw [hg _ hy,mul_zero]

theorem EndsAt.prod {ι : Type*} (s : Finset ι) (a : ι → ArithmeticFunction ℝ) (u : ι → ℕ)
    (ha : ∀ i ∈ s, EndsAt (a i) (u i)) :
    EndsAt (∏ i ∈ s, a i) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    exact fun _ hn => ArithmeticFunction.one_apply_ne hn.ne'
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (ha _ (mem_insert_self _ _)).mul (ih fun j hj => ha j (mem_insert_of_mem hj))

theorem Dominated.prod {ι : Type*} (s : Finset ι) (a : ι → ArithmeticFunction ℝ) {C : ℝ}
    (ha : ∀ i ∈ s, Dominated (a i) X 0 C) :
    Dominated (∏ i ∈ s, a i) X s.card (C^s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,card_empty,pow_zero]; exact Dominated.one X
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ,mul_comm (a i)]
    have hv := (ih fun j hj => ha j (mem_insert_of_mem hj)).mul (ha _ (mem_insert_self _ _))
    simpa only [add_zero] using hv

def twist {q : ℕ} (χ : DirichletCharacter ℂ q) (f : ArithmeticFunction ℝ)
    (Z : ℕ) (w : ℕ → ℂ) :=
  ∑ n ∈ Ioc 0 Z, (f n:ℂ) * χ (n:ZMod q) * w n

theorem twist_mul {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hf : EndsAt f X) (hg : EndsAt g Y)
    (hx : X ≤ Z) (hy : Y ≤ Z) (hz : X*Y ≤ Z) (w : ℕ → ℂ) :
    twist χ (f*g) Z w =
      ∑ i ∈ Ioc 0 X, ∑ j ∈ Ioc 0 Y,
        (f i:ℂ) * g j * χ ((i*j:ℕ):ZMod q) * w (i*j) := by
  let s := Ioc 0 Z
  let u := s ×ˢ s
  let F (i : ℕ × ℕ) := (f i.1:ℂ) * g i.2 * χ ((i.1*i.2:ℕ):ZMod q) * w (i.1*i.2)
  have ht : twist χ (f*g) Z w = ∑ i ∈ u with i.1*i.2 ∈ s, F i := by
    rw [twist,← sum_fiberwise_eq_sum_filter u s (fun i => i.1*i.2) F]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
    have he : u.filter (fun i => i.1*i.2 = n) = n.divisorsAntidiagonal :=
      (Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn₁.ne' hn₂).symm
    rw [he,ArithmeticFunction.mul_apply,Complex.ofReal_sum,sum_mul,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    unfold F
    rw [(Nat.mem_divisorsAntidiagonal.mp hi).1,Complex.ofReal_mul]
  let v := Ioc 0 X ×ˢ Ioc 0 Y
  have hsub : v ⊆ u.filter (fun i => i.1*i.2 ∈ s) := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_product.mp hi
    obtain ⟨hl,hᵢ⟩ := mem_Ioc.mp h₁
    obtain ⟨hr,hⱼ⟩ := mem_Ioc.mp h₂
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hl,hᵢ.trans hx⟩,
      mem_Ioc.mpr ⟨hr,hⱼ.trans hy⟩⟩,mem_Ioc.mpr
        ⟨Nat.mul_pos hl hr,(Nat.mul_le_mul hᵢ hⱼ).trans hz⟩⟩
  have hzero (i : ℕ × ℕ) (hi : i ∈ u.filter (fun i => i.1*i.2 ∈ s)) (hv : i ∉ v) :
      F i = 0 := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hi).1
    by_cases ha : X < i.1
    · simp [F,hf _ ha]
    · have hb : Y < i.2 := by
        by_contra! he
        exact hv (mem_product.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp h₁).1,not_lt.mp ha⟩,
          mem_Ioc.mpr ⟨(mem_Ioc.mp h₂).1,he⟩⟩)
      simp [F,hg _ hb]
  rw [ht,← sum_subset hsub hzero]
  unfold v F
  rw [sum_product]

private theorem range_positive {n : ℕ} {F : ℕ → ℂ} (h : F 0 = 0) :
    ∑ i ∈ range (n+1), F i = ∑ i ∈ Ioc 0 n, F i := by
  have he : range (n+1) = insert 0 (Ioc 0 n) := by
    ext i
    simp only [mem_range,mem_insert,mem_Ioc]
    omega
  rw [he,sum_insert (by simp),h,zero_add]

theorem twist_weighted {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hf : EndsAt f X) (hg : EndsAt g Y)
    (hx : X ≤ Z) (hy : Y ≤ Z) (hz : X*Y ≤ Z) (w : ℝ → ℝ) (t : ℝ) :
    twist χ (f*g) Z (fun n => w ((n:ℝ)*t)) =
      weightedSum χ (X+1) (Y+1) (fun n => f n) (fun n => g n) (productWeight w t) := by
  rw [twist_mul χ hf hg hx hy hz,weightedSum,range_positive (n := X)]
  · refine sum_congr rfl fun i _ => ?_
    rw [range_positive (n := Y)]
    · rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [productWeight,Nat.cast_mul,Nat.cast_mul,map_mul]
      ring
    · simp
  · simp

theorem regroup {ι : Type*} [DecidableEq ι] {q : ℕ} (χ : DirichletCharacter ℂ q)
    (s : Finset ι) (a : ι → ArithmeticFunction ℝ) (u : ι → ℕ)
    (ha : ∀ i ∈ s, EndsAt (a i) (u i)) (hu : ∀ i ∈ s, 0 < u i)
    {v : Finset ι} (hv : v ⊆ s) (w : ℝ → ℝ) (t : ℝ) :
    twist χ (∏ i ∈ s, a i) (∏ i ∈ s, u i) (fun n => w ((n:ℝ)*t)) =
      weightedSum χ ((∏ i ∈ s \ v, u i)+1) ((∏ i ∈ v, u i)+1)
        (fun n => (∏ i ∈ s \ v, a i) n) (fun n => (∏ i ∈ v, a i) n) (productWeight w t) := by
  have hu₁ : 0 < ∏ i ∈ s \ v, u i :=
    prod_pos fun i hi => hu i (mem_sdiff.mp hi).1
  have hu₂ : 0 < ∏ i ∈ v, u i := prod_pos fun i hi => hu i (hv hi)
  have ha₁ := EndsAt.prod (s \ v) a u fun i hi => ha i (mem_sdiff.mp hi).1
  have ha₂ := EndsAt.prod v a u fun i hi => ha i (hv hi)
  rw [← prod_sdiff (f := a) hv,← prod_sdiff (f := u) hv]
  exact twist_weighted χ ha₁ ha₂ (Nat.le_mul_of_pos_right _ hu₂)
    (Nat.le_mul_of_pos_left _ hu₁) le_rfl w t

end StrictPCE.Sieve
end
end

-- PrimeError.SieveBilinear
section
noncomputable section

open Finset

namespace StrictPCE.Sieve

structure Envelope (g : ℝ → ℝ) (B K : ℝ) : Prop where
  nonneg : 0 ≤ K
  bound : ∀ M N : ℕ, ∀ u : ℝ, 0 ≤ u → (M:ℝ)*N*u ≤ B →
    ∃ E : ℕ → ℕ → ℝ, total E M N ≤ K ∧ (∀ i j, 0 ≤ E i j) ∧
      ∀ t ∈ Set.Icc (0:ℝ) u, ∀ i ≤ M, ∀ j ≤ N,
        ‖mixedDelta (productWeight g t) M N i j‖ ≤ E i j

theorem envelope_exists {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hs : HasCompactSupport g) (B : ℝ) : ∃ K, Envelope g B K := by
  obtain ⟨K,hK⟩ := product_envelopes hg hs B
  refine ⟨|K|,abs_nonneg _,fun M N u hu hb => ?_⟩
  obtain ⟨E,h₁,h₂,h₃⟩ := hK M N u hu hb
  exact ⟨E,h₁.trans (le_abs_self _),h₂,h₃⟩

def twoLimit (A Q V Z : ℝ) := (1+8*Real.pi) * A * Z * Real.sqrt (Q/V)

theorem twoLimit_nonneg {A Q V Z : ℝ} (ha : 0 ≤ A) (hz : 0 ≤ Z) :
    0 ≤ twoLimit A Q V Z := by
  unfold twoLimit
  positivity

private theorem twoLimit_sq {A Q V Z : ℝ} (hv : 0 < V) (hq : 0 ≤ Q) :
    V * (twoLimit A Q V Z)^2 = (1+8*Real.pi)^2 * A^2 * Q * Z^2 := by
  rw [twoLimit,mul_pow,Real.sq_sqrt (div_nonneg hq hv.le)]
  field_simp

theorem balanced_limit {M L Q A V : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hv : 1 ≤ V) (hvq : V ≤ Q) (h₁ : Q*V ≤ M) (h₂ : Q*V ≤ L)
    (hz : (Q*V)^3 ≤ M*L) :
    Real.sqrt (((Q^2+4*Real.pi*(2*M))*(A*M))*((Q^2+4*Real.pi*(2*L))*(A*L))) ≤
      twoLimit A Q V (M*L) := by
  have hv' := zero_lt_one.trans_le hv
  have hq := hv'.trans_le hvq
  have h₃ : V*Q^3 ≤ M*L := by
    rw [mul_pow,mul_comm] at hz
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hv (by norm_num : 3 ≠ 0))
      (by positivity)).trans hz
  have hb := balanced_scale hq.le hm hl (show 0 ≤ 8*Real.pi by positivity) hvq
    (by rwa [mul_comm]) (by rwa [mul_comm]) h₃
  apply Real.sqrt_le_iff.mpr
  refine ⟨twoLimit_nonneg ha (mul_nonneg hm hl),?_⟩
  apply le_of_mul_le_mul_left _ hv'
  rw [twoLimit_sq hv' hq.le]
  calc
    _ = (V*(Q^2+8*Real.pi*M)*(Q^2+8*Real.pi*L))*(A^2*M*L) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ A^2*M*L)).trans_eq (by ring)

theorem long_limit {M L Q A V v : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hv : 1 ≤ V) (hvq : V ≤ Q) (hv' : v^2 ≤ A) (h₂ : L ≤ Q*V)
    (hz : (Q*V)^3 ≤ M*L) :
    Real.sqrt ((Q^4*v^2)*((Q^2+4*Real.pi*(2*L))*(A*L))) ≤
      twoLimit A Q V (M*L) := by
  have hv₀ := zero_lt_one.trans_le hv
  have hq := hv₀.trans_le hvq
  have h₃ : Q^3*V^2 ≤ M*L := by
    rw [mul_pow] at hz
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hv (by norm_num : 2 ≤ 3)) (by positivity)).trans hz
  have hb := long_scale (hv.trans hvq) hv (show 0 ≤ 8*Real.pi by positivity)
    hl (le_self_pow₀ hv (by norm_num)) h₂ h₃
  apply Real.sqrt_le_iff.mpr
  refine ⟨twoLimit_nonneg ha (mul_nonneg hm hl),?_⟩
  apply le_of_mul_le_mul_left _ hv₀
  rw [twoLimit_sq hv₀ hq.le]
  calc
    _ = (V*Q^4*(Q^2+8*Real.pi*L)*L)*(v^2*A) := by ring
    _ ≤ ((1+8*Real.pi)*Q*(M*L)^2)*(A*A) :=
      mul_le_mul hb (mul_le_mul_of_nonneg_right hv' ha) (by positivity) (by positivity)
    _ = (1+8*Real.pi)*(A^2*Q*(M*L)^2) := by ring
    _ ≤ (1+8*Real.pi)^2*(A^2*Q*(M*L)^2) := by
      exact mul_le_mul_of_nonneg_right
        (le_self_pow₀ (le_add_of_nonneg_right (by positivity)) (by norm_num)) (by positivity)
    _ = _ := by ring

def HasMass (b : ℕ → ℂ) (M : ℕ) (A : ℝ) :=
  ∀ m ≤ M+1, (∑ i ∈ range m, ‖b i‖^2) ≤ A * M

def pairing (b : ℕ → ℂ) (M N : ℕ) (Q V A : ℝ) : Prop :=
  (Q*V ≤ M ∧ Q*V ≤ N ∧ HasMass b M A) ∨
    ((N:ℝ) ≤ Q*V ∧ (variation b (M+1))^2 ≤ A)

abbrev Characters := (q : ℕ) → DirichletCharacter ℂ q → ℝ

def expense (F : Characters) (Q : ℕ) :=
  ∑ q ∈ Icc 2 Q, ∑ χ ∈ primitives q, F q χ

theorem bilinear_envelope {Q M N : ℕ} {V A B K u : ℝ} {g : ℝ → ℝ}
    (hg : Envelope g B K) (hq : 0 < Q) (hm : 0 < M) (hn : 0 < N)
    (hv : 1 ≤ V) (hvq : V ≤ Q) (ha : 0 ≤ A)
    (hz : ((Q:ℝ)*V)^3 ≤ M*(N:ℝ)) (hu : 0 ≤ u) (hB : 4*M*N*u ≤ B)
    (b c : ℕ → ℂ) (hb : pairing b M N Q V A) (hc : HasMass c N A) :
    ∃ F : Characters, expense F Q ≤ K * twoLimit A Q V (M*N) ∧
      ∀ q (χ : DirichletCharacter ℂ q), ∀ t ∈ Set.Icc (0:ℝ) u,
        ‖weightedSum χ (M+1) (N+1) b c (productWeight g t)‖ ≤ F q χ := by
  have hm' : ((M+1:ℕ):ℝ) ≤ 2 * M := by exact_mod_cast (show M+1 ≤ 2*M by omega)
  have hn' : ((N+1:ℕ):ℝ) ≤ 2 * N := by exact_mod_cast (show N+1 ≤ 2*N by omega)
  have hB' : ((M+1:ℕ):ℝ) * (N+1:ℕ) * u ≤ B := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul hm' hn' (by positivity) (by positivity)) hu).trans
    convert hB using 1
    ring
  obtain ⟨E,h₁,h₂,h₃⟩ := hg.bound (M+1) (N+1) u hu hB'
  refine ⟨fun _ χ => envelope χ (M+1) (N+1) b c E,?_,fun _ χ t ht =>
    weighted_envelope χ b c (h₃ t ht)⟩
  have hw (i : ℕ) (_ : i ≤ M+1) (j : ℕ) (_ : j ≤ N+1) : 0 ≤ E i j := h₂ i j
  rcases hb with ⟨h₄,h₅,h₆⟩ | ⟨h₄,h₅⟩
  · apply (balanced_envelope hq b c (by positivity) (by positivity) hm' hn' h₆ hc E hw).trans
    exact mul_le_mul h₁ (balanced_limit ha (by positivity) (by positivity) hv hvq h₄ h₅ hz)
      (by positivity) hg.nonneg
  · apply (long_envelope hq b c (by positivity) hn' hc E hw).trans
    exact mul_le_mul h₁ (long_limit ha (by positivity) (by positivity) hv hvq h₅ h₄ hz)
      (by positivity) hg.nonneg

end StrictPCE.Sieve
end
end

-- PrimeError.SieveGrouped
section
noncomputable section

open Finset

namespace StrictPCE.Sieve

def cost (k : ℕ) (C X : ℝ) := (C^k)^2 * (1 + Real.log X)^(2^(k*2):ℕ)

theorem cost_nonneg {X C : ℝ} (k : ℕ) (hx : 1 ≤ X) :
    0 ≤ cost k C X := by
  have := Real.log_nonneg hx
  unfold cost
  positivity

theorem cost_mono {k j : ℕ} {X Y C : ℝ} (hk : k ≤ j) (hc : 1 ≤ C) (hx : 1 ≤ X)
    (hy : X ≤ Y) : cost k C X ≤ cost j C Y := by
  have hx' := Real.log_nonneg hx
  have hy' := Real.log_nonneg (hx.trans hy)
  have h₁ := pow_le_pow_right₀ hc hk
  have h₂ : (2:ℕ)^(k*2) ≤ 2^(j*2) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hk)
  unfold cost
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _) ?_ (by positivity) (by positivity)
  exact (pow_le_pow_left₀ (by positivity)
    (add_le_add_right (Real.log_le_log (by positivity) hy) _) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right hy') h₂)

theorem group_mass {ι : Type*} {s : Finset ι} (a : ι → ArithmeticFunction ℝ) (u : ι → ℕ)
    {X C : ℝ} (hc : 1 ≤ C) (hu : ∀ i ∈ s, 0 < u i)
    (hx : ((∏ i ∈ s, u i : ℕ):ℝ) ≤ X)
    (ha : ∀ i ∈ s, ∀ n ≤ ∏ j ∈ s, u j, |a i n| ≤ C)
    {m : ℕ} (hm : s.card ≤ m) :
    HasMass (fun n => ((∏ i ∈ s, a i) n:ℂ)) (∏ i ∈ s, u i) (cost m C X) := by
  let Z := ∏ i ∈ s, u i
  have hz : 0 < Z := prod_pos hu
  have h₁ : ∀ i ∈ s, Dominated (a i) Z 0 C := by
    intro i hi
    refine ⟨zero_le_one.trans hc,fun n hn => ?_⟩
    rw [pow_zero,mul_one]
    exact ha i hi n (mem_Ioc.mp hn).2
  intro n hn
  apply ((Dominated.prod s a h₁).partialMass hn).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (cost_mono hm hc (by exact_mod_cast hz) hx) (Nat.cast_nonneg _)

theorem grouped_envelope {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (a : ι → ArithmeticFunction ℝ) (u : ι → ℕ)
    {Q : ℕ} {V A B K w : ℝ} {g : ℝ → ℝ}
    (hg : Envelope g B K) (hq : 1 < Q) (hv : 1 ≤ V) (hvq : V ≤ Q)
    (ha : ∀ i ∈ s, EndsAt (a i) (u i)) (hu : ∀ i ∈ s, 0 < u i)
    (hA : 0 ≤ A)
    (hM : ∀ v ⊆ s, HasMass (fun n => ((∏ i ∈ v, a i) n:ℂ)) (∏ i ∈ v, u i) A)
    (hlong : ∀ i ∈ s, ((∏ j ∈ s.erase i, u j : ℕ):ℝ) < Q*V →
      (variation (fun n => (a i n:ℂ)) (u i+1))^2 ≤ A)
    (hz : ((Q:ℝ)*V)^3 ≤ ((∏ i ∈ s, u i : ℕ):ℝ))
    (hw : 0 ≤ w) (hB : 4*((∏ i ∈ s, u i : ℕ):ℝ)*w ≤ B) :
    ∃ F : Characters, expense F Q ≤ K * twoLimit A Q V ((∏ i ∈ s, u i : ℕ):ℝ) ∧
      ∀ q (χ : DirichletCharacter ℂ q), ∀ t ∈ Set.Icc (0:ℝ) w,
        ‖twist χ (∏ i ∈ s, a i) (∏ i ∈ s, u i) (fun n => g ((n:ℝ)*t))‖ ≤ F q χ := by
  have hqv : 1 < (Q:ℝ)*V :=
    lt_of_lt_of_le (by exact_mod_cast hq) (le_mul_of_one_le_right (Nat.cast_nonneg Q) hv)
  have hpr (v : Finset ι) : ∏ i ∈ v, (u i:ℝ) = ((∏ i ∈ v, u i : ℕ):ℝ) :=
    (Nat.cast_prod u v).symm
  obtain ⟨v,hv',hp⟩ : ∃ v ⊆ s, pairing
      (fun n => ((∏ i ∈ s \ v, a i) n:ℂ)) (∏ i ∈ s \ v, u i) (∏ i ∈ v, u i) Q V A := by
    rcases grouping s (fun i => (u i:ℝ)) (fun _ _ => Nat.cast_nonneg _) hqv
        (by rw [hpr]; exact hz) with ⟨v,hv',h₁,h₂⟩|⟨i,hi,-,h₁⟩
    · rw [hpr] at h₁ h₂
      exact ⟨v,hv',Or.inl ⟨h₂,h₁,hM (s \ v) sdiff_subset⟩⟩
    · rw [hpr] at h₁
      refine ⟨s.erase i,erase_subset _ _,?_⟩
      rw [sdiff_erase_self hi,prod_singleton,prod_singleton]
      exact Or.inr ⟨h₁.le,hlong i hi h₁⟩
  have hm : 0 < ∏ i ∈ s \ v, u i := prod_pos fun i hi => hu _ (mem_sdiff.mp hi).1
  have hn : 0 < ∏ i ∈ v, u i := prod_pos fun i hi => hu _ (hv' hi)
  have he : ((∏ i ∈ s \ v, u i : ℕ):ℝ)*((∏ i ∈ v, u i : ℕ):ℝ) = ((∏ i ∈ s, u i : ℕ):ℝ) := by
    rw [← Nat.cast_mul,prod_sdiff hv']
  have hB' : 4*((∏ i ∈ s \ v, u i : ℕ):ℝ)*((∏ i ∈ v, u i : ℕ):ℝ)*w ≤ B := by
    rw [mul_assoc 4,he]
    exact hB
  obtain ⟨F,h₁,h₂⟩ := bilinear_envelope hg (Nat.lt_trans Nat.zero_lt_one hq) hm hn
    hv hvq hA (by rw [he]; exact hz) hw hB' _ _ hp (hM _ hv')
  rw [he] at h₁
  refine ⟨F,h₁,fun q χ t ht => ?_⟩
  rw [regroup χ s a u ha hu hv' g t]
  exact h₂ q χ t ht

end StrictPCE.Sieve
end
end

-- PrimeError.SieveDyadic
section
noncomputable section

open Finset

namespace StrictPCE.Sieve

theorem variation_single_peak (f : ℕ → ℝ) (p : ℕ) (hf : ∀ i, 0 ≤ f i)
    (h₁ : ∀ i < p, f i ≤ f (i+1)) (h₂ : ∀ i, p ≤ i → f (i+1) ≤ f i) (M : ℕ) :
    variation (fun n => (f n:ℂ)) M ≤ 2*f p := by
  let b (n : ℕ) := (f n:ℂ)
  have he : variation b p ≤ 2*f p := by
    have hu : (∑ i ∈ range p, ‖b i - b (i+1)‖) = f p - f 0 := by
      rw [← sum_range_sub f]
      refine sum_congr rfl fun i hi => ?_
      unfold b
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (h₁ i (mem_range.mp hi)))]
    rw [variation,hu]
    unfold b
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf p)]
    linarith only [hf 0]
  rcases le_total M p with h|h
  · exact (variation_mono b h).trans he
  induction M, h using Nat.le_induction with
  | base => exact he
  | succ n hn ih =>
    change variation b (n+1) ≤ _
    apply le_trans _ ih
    change variation b (n+1) ≤ variation b n
    rw [variation,variation,sum_range_succ]
    unfold b
    rw [← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Complex.norm_real]
    simp only [Real.norm_eq_abs,abs_of_nonneg (hf _),abs_of_nonneg (sub_nonneg.mpr (h₂ n hn))]
    linarith

def below (f : ArithmeticFunction ℝ) (Y : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n < Y then f n else 0,by simp⟩

def band (f : ArithmeticFunction ℝ) (j : ℕ) :=
  below f (2^(j+1)) - below f (2^j)

theorem below_apply (f : ArithmeticFunction ℝ) (Y n : ℕ) :
    below f Y n = if n < Y then f n else 0 := rfl

theorem band_apply (f : ArithmeticFunction ℝ) (j n : ℕ) :
    band f j n = if 2^j ≤ n ∧ n < 2^(j+1) then f n else 0 := by
  have hu : (2:ℕ)^j ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
  rw [band,sub_apply,below_apply,below_apply]
  split_ifs <;> first | omega | simp

theorem band_sum (f : ArithmeticFunction ℝ) (r : ℕ) :
    (∑ j ∈ range r, band f j) = below f (2^r) := by
  have h₀ : below f 1 = 0 := by
    ext n
    by_cases h : n = 0
    · simp [h]
    · rw [below_apply,ite_eq_right (not_lt.mpr (Nat.pos_of_ne_zero h))]
      rfl
  unfold band
  rw [sum_range_sub (fun j => below f (2^j)),pow_zero,h₀,sub_zero]

theorem band_ends (f : ArithmeticFunction ℝ) (j : ℕ) : EndsAt (band f j) (2^(j+1)) := by
  intro n hn
  rw [band_apply,ite_eq_right (fun h => hn.not_ge h.2.le)]

theorem band_lower (f : ArithmeticFunction ℝ) (j : ℕ) :
    StrictPCE.HeathBrown.Vanishes (band f j) (2^j) := by
  intro n hn
  rw [band_apply,ite_eq_right (fun h => hn.not_ge h.1)]

theorem band_variation {f : ArithmeticFunction ℝ} (hf : Monotone f) (j M : ℕ) :
    variation (fun n => (band f j n:ℂ)) M ≤ 2 * f (2^(j+1)-1) := by
  let p := 2^(j+1)-1
  have hv (n : ℕ) : 0 ≤ f n := by simpa using hf (Nat.zero_le n)
  have h₀ (n : ℕ) : 0 ≤ band f j n := by
    rw [band_apply]
    split
    · exact hv _
    · exact le_rfl
  have h₁ (i : ℕ) (hi : i < p) : band f j i ≤ band f j (i+1) := by
    rw [band_apply]
    split
    · rename_i ht
      rw [band_apply,ite_eq_left (by unfold p at hi; omega)]
      exact hf (Nat.le_succ _)
    · exact h₀ _
  have h₂ (i : ℕ) (hi : p ≤ i) : band f j (i+1) ≤ band f j i := by
    rw [band_apply,ite_eq_right (by unfold p at hi; omega)]
    exact h₀ _
  apply (variation_single_peak (fun n => band f j n) p h₀ h₁ h₂ M).trans
  rw [band_apply]
  split
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (hv _) (by norm_num)

theorem band_support {ι : Type*} (s : Finset ι) (a : ι → ArithmeticFunction ℝ) (r : ι → ℕ) :
    StrictPCE.HeathBrown.Vanishes (∏ i ∈ s, band (a i) (r i)) (∏ i ∈ s, 2^(r i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact StrictPCE.HeathBrown.Vanishes.one _
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (band_lower _ _).mul ih

theorem band_width {ι : Type*} (s : Finset ι) (r : ι → ℕ) :
    (∏ i ∈ s, (2:ℕ)^(r i+1)) = (∏ i ∈ s, 2^(r i))*2^s.card := by
  simp only [pow_succ,prod_mul_distrib,prod_const]

theorem below_prod {ι : Type*} (s : Finset ι) (a : ι → ArithmeticFunction ℝ)
    {n Y : ℕ} (hn : n < Y) : (∏ i ∈ s, below (a i) Y) n = (∏ i ∈ s, a i) n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => rw [prod_empty,prod_empty]
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
    refine sum_congr rfl fun j hj => ?_
    have hp := Nat.pos_of_ne_zero (Nat.mem_divisorsAntidiagonal.mp hj).2
    have hx := Nat.le_of_dvd hp
      (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hj)).1
    have hy := Nat.le_of_dvd hp
      (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hj)).1
    rw [below_apply,ite_eq_left (hx.trans_lt hn),ih (hy.trans_lt hn)]

theorem twist_sum {ι : Type*} {q : ℕ} (χ : DirichletCharacter ℂ q)
    (s : Finset ι) (f : ι → ArithmeticFunction ℝ) (Z : ℕ) (w : ℕ → ℂ) :
    twist χ (∑ i ∈ s, f i) Z w = ∑ i ∈ s, twist χ (f i) Z w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [twist]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,← ih]
    simp only [twist,add_apply,Complex.ofReal_add,add_mul,sum_add_distrib]

theorem twist_adjust {q : ℕ} (χ : DirichletCharacter ℂ q)
    {f : ArithmeticFunction ℝ} {X Z : ℕ} {w : ℕ → ℂ}
    (hf : EndsAt f X) (hw : ∀ n, Z < n → w n = 0) :
    twist χ f Z w = twist χ f X w := by
  rcases le_total Z X with h|h
  · apply sum_subset (Ioc_subset_Ioc_right h)
    intro n hn he
    have hz : Z < n :=
      lt_of_not_ge fun hv => he (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,hv⟩)
    rw [hw _ hz,mul_zero]
  · symm
    apply sum_subset (Ioc_subset_Ioc_right h)
    intro n hn he
    have hx : X < n :=
      lt_of_not_ge fun hv => he (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,hv⟩)
    rw [hf _ hx,Complex.ofReal_zero,zero_mul,zero_mul]

def slice {ι : Type*} [Fintype ι] (a : ι → ArithmeticFunction ℝ) (r : ι → ℕ) :=
  ∏ i, band (a i) (r i)

def lower {ι : Type*} [Fintype ι] (r : ι → ℕ) := ∏ i, (2:ℕ)^r i

def upper {ι : Type*} [Fintype ι] (r : ι → ℕ) := ∏ i, (2:ℕ)^(r i + 1)

theorem slice_ends {ι : Type*} [Fintype ι] (a : ι → ArithmeticFunction ℝ) (r : ι → ℕ) :
    EndsAt (slice a r) (upper r) :=
  EndsAt.prod _ _ _ fun _ _ => band_ends _ _

theorem slice_lower {ι : Type*} [Fintype ι] (a : ι → ArithmeticFunction ℝ) (r : ι → ℕ) :
    StrictPCE.HeathBrown.Vanishes (slice a r) (lower r) := band_support _ _ _

theorem sliced_twist {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (χ : DirichletCharacter ℂ q) (a : ι → ArithmeticFunction ℝ)
    {Z E : ℕ} (hZ : Z < 2^E) {w : ℕ → ℂ} (hw : ∀ n, Z < n → w n = 0) :
    twist χ (∏ i, a i) Z w =
      ∑ r ∈ Fintype.piFinset (fun _ : ι => range E), twist χ (slice a r) (upper r) w := by
  calc
    _ = twist χ (∏ i, below (a i) (2^E)) Z w := by
      exact sum_congr rfl fun n hn => by
        rw [below_prod _ _ ((mem_Ioc.mp hn).2.trans_lt hZ)]
    _ = twist χ (∑ r ∈ Fintype.piFinset (fun _ : ι => range E), slice a r) Z w := by
      unfold slice
      rw [sum_prod_piFinset (range E) (fun i j => band (a i) j)]
      simp only [band_sum]
    _ = _ := by
      rw [twist_sum]
      exact sum_congr rfl fun r _ => twist_adjust χ (slice_ends a r) hw

end StrictPCE.Sieve
end
end

-- PrimeError.SieveLocalized
section
noncomputable section

open Finset

namespace StrictPCE.Sieve

def Regular (f : ArithmeticFunction ℝ) (L : ℝ) : Prop :=
  Monotone f ∨ ∀ n : ℕ, L < n → f n = 0

theorem Regular.band_variation {f : ArithmeticFunction ℝ} {L X C : ℝ}
    (hf : Regular f L) (hc : 1 ≤ C)
    (ha : ∀ n : ℕ, (n:ℝ) ≤ X → |f n| ≤ C)
    {r : ℕ} (hl : L < (2:ℝ)^r) (hx : (2:ℝ)^(r+1) ≤ X) (M : ℕ) :
    variation (fun n => (band f r n:ℂ)) M ≤ 2*C := by
  rcases hf with hm|hs
  · apply (StrictPCE.Sieve.band_variation hm r M).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans (le_abs_self _)
    apply ha
    have he : (((2:ℕ)^(r+1)-1:ℕ):ℝ) ≤ (((2:ℕ)^(r+1) : ℕ):ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le _ _)
    exact he.trans (by exact_mod_cast hx)
  · have he : band f r = 0 := by
      ext n
      rw [band_apply]
      split
      · rename_i h
        exact hs _ (hl.trans_le (by exact_mod_cast h.1))
      · rfl
    rw [he]
    simp only [variation,zero_apply,Complex.ofReal_zero,norm_zero,sub_zero,sum_const_zero,add_zero]
    positivity

def allowance (m : ℕ) (C R : ℝ) :=
  (2*C)^2 + cost m C (2^m*R)

def active {ι : Type*} [Fintype ι] (r : ι → ℕ) (σ R : ℝ) :=
  (lower r:ℝ) ≤ R ∧ σ*R ≤ 8*(upper r:ℝ)

theorem inactive_zero {ι : Type*} [Fintype ι] {r : ι → ℕ} (a : ι → ArithmeticFunction ℝ)
    {σ R : ℝ} (hR : 1 ≤ R) (h : ¬active r σ R)
    {g : ℝ → ℝ} (hg : ∀ x, g x ≠ 0 → x ∈ Set.Icc σ 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {t : ℝ} (ht : t ∈ Set.Icc (1/R) (8/R)) :
    twist χ (slice a r) (upper r) (fun n => g ((n:ℝ)*t)) = 0 := by
  apply sum_eq_zero
  intro n hn
  by_cases hu : n < lower r
  · rw [slice_lower a r n hu,Complex.ofReal_zero,zero_mul,zero_mul]
  by_cases hv : g ((n:ℝ)*t) = 0
  · simp only [hv,Complex.ofReal_zero,mul_zero]
  obtain ⟨h₁,h₂⟩ := hg _ hv
  have hr := zero_lt_one.trans_le hR
  exfalso
  apply h
  constructor
  · have he : (n:ℝ)*(1/R) ≤ 1 :=
      (mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg n)).trans h₂
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hr,one_mul] at he
    exact (Nat.cast_le.mpr (not_lt.mp hu)).trans he
  · apply (le_div_iff₀ hr).mp
    apply h₁.trans
    rw [mul_comm 8,mul_div_assoc]
    exact mul_le_mul (Nat.cast_le.mpr (mem_Ioc.mp hn).2) ht.2
      (le_trans (by positivity) ht.1) (Nat.cast_nonneg _)

theorem slice_envelope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ArithmeticFunction ℝ) (r : ι → ℕ)
    {Q m : ℕ} {V C K R L σ : ℝ} {g : ℝ → ℝ}
    (hg : Envelope g (32*2^m) K) (hs : ∀ x, g x ≠ 0 → x ∈ Set.Icc σ 1)
    (hm : Fintype.card ι ≤ m) (hq : 1 < Q) (hv : 1 ≤ V) (hvq : V ≤ Q)
    (hc : 1 ≤ C) (hR : 1 ≤ R) (_hL : 0 ≤ L)
    (ha : ∀ i, Regular (a i) L)
    (hb : ∀ i, ∀ n : ℕ, (n:ℝ) ≤ 2^m*R → |a i n| ≤ C)
    (hz : 8*((Q:ℝ)*V)^3 ≤ σ*R) (hl : 16*L*(Q*V) ≤ σ*R) :
    ∃ F : Characters, expense F Q ≤ K * twoLimit (allowance m C R) Q V (2^m*R) ∧
      ∀ q (χ : DirichletCharacter ℂ q), ∀ t ∈ Set.Icc (1/R) (8/R),
        ‖twist χ (slice a r) (upper r) (fun n => g ((n:ℝ)*t))‖ ≤ F q χ := by
  have hr := zero_lt_one.trans_le hR
  have hc' := zero_le_one.trans hc
  have hx : 1 ≤ (2:ℝ)^m*R :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR
  have hcost : 0 ≤ cost m C (2^m*R) := cost_nonneg m hx
  have hA : 0 ≤ allowance m C R := add_nonneg (sq_nonneg _) hcost
  by_cases h : active r σ R
  case neg =>
    refine ⟨fun _ _ => 0,?_,fun _ χ _ ht => ?_⟩
    · simp only [expense,sum_const_zero]
      exact mul_nonneg hg.nonneg (twoLimit_nonneg hA (zero_le_one.trans hx))
    · rw [inactive_zero a hR h hs χ ht,norm_zero]
  let u (i : ι) := (2:ℕ)^(r i+1)
  let b (i : ι) := band (a i) (r i)
  have hu : ∀ i ∈ univ, 0 < u i := by intros; unfold u; positivity
  have hu' : 0 < upper r := prod_pos hu
  have hu₁ : (upper r:ℝ) ≤ 2^m*R := by
    rw [upper,band_width,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,card_univ,mul_comm]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hm) h.1 (Nat.cast_nonneg _) (by positivity)
  have hu₂ (v : Finset ι) : ((∏ i ∈ v, u i : ℕ):ℝ) ≤ 2^m*R :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hu' (prod_dvd_prod_of_subset v univ u
      (subset_univ _)))).trans hu₁
  have hM (v : Finset ι) (_ : v ⊆ univ) :
      HasMass (fun n => ((∏ i ∈ v, b i) n:ℂ)) (∏ i ∈ v, u i) (allowance m C R) := by
    have h₁ : ∀ i ∈ v, ∀ n ≤ ∏ j ∈ v, u j, |b i n| ≤ C := by
      intro i _ n hn
      rw [show b i = band (a i) (r i) from rfl,band_apply]
      split
      · exact hb _ _ ((Nat.cast_le.mpr hn).trans (hu₂ v))
      · exact (abs_zero.trans_le hc')
    have h₂ := group_mass b u hc (fun i _ => hu i (mem_univ _))
      (hu₂ v) h₁ ((card_le_univ v).trans hm)
    intro n hn
    apply (h₂ n hn).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (Nat.cast_nonneg _)
  have hlong (i : ι) (hi : i ∈ univ) (hsmall : ((∏ j ∈ univ.erase i, u j : ℕ):ℝ) < Q*V) :
      (variation (fun n => (b i n:ℂ)) (u i+1))^2 ≤ allowance m C R := by
    have htop : (upper r:ℝ) = (2:ℝ)^r i * 2 * ((∏ j ∈ univ.erase i, u j : ℕ):ℝ) := by
      change ((∏ j, u j : ℕ):ℝ) = _
      rw [← mul_prod_erase _ u hi,Nat.cast_mul]
      have hcast : (u i:ℝ) = (2:ℝ)^r i * 2 := by
        unfold u
        rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ]
      rw [hcast]
    have hl' : L < (2:ℝ)^r i := by
      by_contra! he
      have h₁ := hl.trans h.2
      rw [htop] at h₁
      have h₂ := mul_lt_mul_of_pos_left hsmall (by positivity : 0 < (2:ℝ)^r i)
      have h₃ := mul_le_mul_of_nonneg_right he
        (show 0 ≤ (Q:ℝ)*V from mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hv))
      linarith only [h₁,h₂,h₃]
    have hx' : (2:ℝ)^(r i+1) ≤ 2^m*R := by
      simpa only [prod_singleton,u,Nat.cast_pow,Nat.cast_ofNat] using hu₂ {i}
    have h₁ := (ha i).band_variation hc (hb i) hl' hx' (u i+1)
    exact (pow_le_pow_left₀ (variation_nonneg _ _) h₁ _).trans (le_add_of_nonneg_right hcost)
  have hz' : ((Q:ℝ)*V)^3 ≤ upper r := by linarith only [hz,h.2]
  have hB : 4*(upper r:ℝ)*(8/R) ≤ 32*2^m := by
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu₁ (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ 8/R)).trans
    exact le_of_eq (by field_simp; ring)
  obtain ⟨F,h₁,h₂⟩ := grouped_envelope b u hg hq hv hvq
    (fun _ _ => band_ends _ _) hu hA hM hlong hz' (by positivity) hB
  refine ⟨F,h₁.trans ?_,fun _ χ t ht =>
    h₂ _ χ t ⟨(show 0 ≤ 1/R by positivity).trans ht.1,ht.2⟩⟩
  apply mul_le_mul_of_nonneg_left _ hg.nonneg
  unfold twoLimit
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu₁ (by positivity)) (Real.sqrt_nonneg _)

theorem expense_nonneg {F : Characters} (hf : ∀ q χ, 0 ≤ F q χ) (Q : ℕ) :
    0 ≤ expense F Q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf _ _

theorem expense_sum {ι : Type*} (F : ι → Characters) (s : Finset ι) (Q : ℕ) :
    expense (fun q χ => ∑ i ∈ s, F i q χ) Q = ∑ i ∈ s, expense (F i) Q := by
  unfold expense
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem expense_mul (F : Characters) (c : ℝ) (Q : ℕ) :
    expense (fun q χ => c * F q χ) Q = c * expense F Q := by
  simp only [expense,mul_sum]

theorem localized_envelope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ArithmeticFunction ℝ)
    {Q m Z E : ℕ} {V C K R L σ : ℝ} {g : ℝ → ℝ}
    (hg : Envelope g (32*2^m) K) (hs : ∀ x, g x ≠ 0 → x ∈ Set.Icc σ 1)
    (hm : Fintype.card ι ≤ m) (hq : 1 < Q) (hv : 1 ≤ V) (hvq : V ≤ Q)
    (hc : 1 ≤ C) (hR : 1 ≤ R) (hL : 0 ≤ L)
    (ha : ∀ i, Regular (a i) L)
    (hb : ∀ i, ∀ n : ℕ, (n:ℝ) ≤ 2^m*R → |a i n| ≤ C)
    (hz : 8*((Q:ℝ)*V)^3 ≤ σ*R) (hl : 16*L*(Q*V) ≤ σ*R)
    (hRZ : R < Z+1) (hZ : Z < 2^E) :
    ∃ F : Characters, expense F Q ≤ (E:ℝ)^m * (K * twoLimit (allowance m C R) Q V (2^m*R)) ∧
      ∀ q (χ : DirichletCharacter ℂ q), ∀ t ∈ Set.Icc (1/R) (8/R),
        ‖twist χ (∏ i, a i) Z (fun n => g ((n:ℝ)*t))‖ ≤ F q χ := by
  classical
  choose F h₁ h₂ using fun r => slice_envelope a r hg hs hm hq hv hvq hc hR hL ha hb hz hl
  let s := Fintype.piFinset (fun _ : ι => range E)
  refine ⟨fun q χ => ∑ r ∈ s, F r q χ,?_,?_⟩
  · rw [expense_sum]
    apply (sum_le_sum fun r (_ : r ∈ s) => h₁ r).trans
    rw [sum_const,nsmul_eq_mul]
    have he : 1 ≤ E := by
      by_contra! h
      rw [show E = 0 by omega,pow_zero] at hZ
      have : Z = 0 := by omega
      rw [this,Nat.cast_zero,zero_add] at hRZ
      exact hRZ.not_ge hR
    have hcard : s.card ≤ E^m := by
      simp only [s,Fintype.card_piFinset,card_range,prod_const,card_univ]
      exact Nat.pow_le_pow_right he hm
    have hx : 1 ≤ (2:ℝ)^m*R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR
    have hA : 0 ≤ allowance m C R := add_nonneg (sq_nonneg _) (cost_nonneg m hx)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (mul_nonneg hg.nonneg (twoLimit_nonneg hA (zero_le_one.trans hx)))
  · intro q χ t ht
    have hr := zero_lt_one.trans_le hR
    have hw (n : ℕ) (hn : Z < n) : (g ((n:ℝ)*t):ℂ) = 0 := by
      suffices h : g ((n:ℝ)*t) = 0 by rw [h,Complex.ofReal_zero]
      by_contra h
      have he : (n:ℝ)*(1/R) ≤ 1 :=
        (mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg n)).trans (hs _ h).2
      rw [← mul_div_assoc,mul_one,div_le_iff₀ hr,one_mul] at he
      exact hRZ.not_ge ((show (Z:ℝ)+1 ≤ n by exact_mod_cast hn).trans he)
    rw [sliced_twist χ a hZ hw]
    exact norm_sum_le_of_le _ fun r _ => h₂ r _ χ t ht

end StrictPCE.Sieve
end
end

-- PrimeError.RectangleSlices
section
noncomputable section

open Finset StrictPCE.Sieve

open ArithmeticFunction hiding log

open scoped Classical

namespace StrictPCE.Coefficient.Rectangle

def shortAF (T : ℝ) (ℓ : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun k => if ℓ*k ∈ numerators T then 1 else 0,by simp [numerators]⟩

theorem shortAF_apply (T : ℝ) (ℓ k : ℕ) :
    shortAF T ℓ k = if ℓ*k ∈ numerators T then 1 else 0 := rfl

theorem shortAF_ends {ℓ : ℕ} (hℓ : 0 < ℓ) (T : ℝ) :
    EndsAt (shortAF T ℓ) (topIndex T) := by
  intro n hn
  rw [shortAF_apply,ite_eq_right]
  intro h
  exact hn.not_ge ((Nat.le_mul_of_pos_left n hℓ).trans (mem_Icc.mp (mem_filter.mp h).1).2)

theorem shortAF_complex (T : ℝ) (ℓ k : ℕ) :
    (shortAF T ℓ k:ℂ) = shortCoeff T ℓ k := by
  simp [shortAF_apply,shortCoeff,apply_ite]

abbrev HBIndex (j : ℕ) := Unit ⊕ Unit ⊕ Fin j ⊕ Fin (j+1)

def factors (T : ℝ) (ℓ j : ℕ) : HBIndex j → ArithmeticFunction ℝ :=
  Sum.elim (fun _ => shortAF T ℓ) (Sum.elim (fun _ => ArithmeticFunction.log)
    (Sum.elim (fun _ => (zeta : ArithmeticFunction ℝ)) (fun _ =>
      StrictPCE.HeathBrown.muTrunc (hbCut T))))

theorem factors_card {j : ℕ} (hj : j ∈ range 8) : Fintype.card (HBIndex j) ≤ 17 := by
  simp only [HBIndex,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
  have := mem_range.mp hj
  omega

theorem factors_prod (T : ℝ) (ℓ j : ℕ) :
    ∏ i, factors T ℓ j i = shortAF T ℓ * StrictPCE.HeathBrown.block (hbCut T) j := by
  simp only [factors,HBIndex,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,
    prod_const,card_univ,Fintype.card_unit,Fintype.card_fin,pow_one,
    StrictPCE.HeathBrown.block,mul_assoc]

theorem factors_regular {T : ℝ} (ht : 1 ≤ T) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (j : ℕ) (i : HBIndex j) : Regular (factors T ℓ j i) (Real.sqrt T) := by
  rcases i with _|(_|(_|_))
  · right
    intro n hn
    exact shortAF_ends hℓ T n (lt_of_not_ge fun h => hn.not_ge
      ((Nat.le_floor_iff (Real.sqrt_nonneg T)).mp h))
  · left
    change Monotone (ArithmeticFunction.log : ℕ → ℝ)
    intro m n hmn
    rw [log_apply,log_apply]
    by_cases hm : m = 0
    · by_cases hn : n = 0
      · simp [hm,hn]
      · rw [hm,Nat.cast_zero,Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)
    · exact Real.log_le_log (by positivity) (Nat.cast_le.mpr hmn)
  · left
    intro m n hmn
    change (zeta : ArithmeticFunction ℝ) m ≤ (zeta : ArithmeticFunction ℝ) n
    simp only [natCoe_apply,zeta_apply]
    by_cases hm : m = 0
    · by_cases hn : n = 0 <;> simp [hm,hn]
    · have hn : n ≠ 0 := (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hm) hmn).ne'
      simp [hm,hn]
  · right
    intro n hn
    have hr : T^(3/16:ℝ) ≤ Real.sqrt T := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
    have hp := zero_lt_one.trans_le ht
    have he : hbCut T < n := lt_of_not_ge fun h =>
      hn.not_ge (((Nat.le_floor_iff (by positivity : 0 ≤ T^(3/16:ℝ))).mp h).trans hr)
    exact StrictPCE.HeathBrown.muTrunc_zero he

theorem factors_bound (T : ℝ) (ℓ j : ℕ) {X : ℝ} (hx : 1 ≤ X)
    (i : HBIndex j) (n : ℕ) (hn : (n:ℝ) ≤ X) :
    |factors T ℓ j i n| ≤ 1 + Real.log X := by
  have h₁ := Real.log_nonneg hx
  have h₂ : 1 ≤ 1 + Real.log X := le_add_of_nonneg_right h₁
  rcases i with _|(_|(_|_))
  · apply le_trans _ h₂
    change |shortAF T ℓ n| ≤ _
    rw [shortAF_apply]
    split <;> simp
  · change |ArithmeticFunction.log n| ≤ _
    by_cases hp : n = 0
    · rw [hp,ArithmeticFunction.map_zero,abs_zero]
      positivity
    · have hu : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
      rw [log_apply,abs_of_nonneg (Real.log_nonneg hu)]
      exact (Real.log_le_log (by positivity) hn).trans (le_add_of_nonneg_left zero_le_one)
  · apply le_trans _ h₂
    change |(zeta : ArithmeticFunction ℝ) n| ≤ _
    rw [natCoe_apply,zeta_apply]
    split <;> simp
  · exact (StrictPCE.HeathBrown.muTrunc_bound _ _).trans h₂

theorem truncated_product {f b : ArithmeticFunction ℝ} {X Y : ℕ}
    (hf : EndsAt f X) {g : ℝ → ℝ} {t : ℝ}
    (hw : ∀ n : ℕ, Y < n → g ((n:ℝ)*t) = 0)
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    weightedSum χ (X+1) (Y+1) (fun n => f n) (fun n => b n) (productWeight g t) =
      twist χ (f*b) Y (fun n => g ((n:ℝ)*t)) := by
  let c := below b (Y+1)
  let Z := X*Y + X + Y
  have hc : EndsAt c Y := by
    intro n hn
    rw [show c = below b (Y+1) from rfl,below_apply,ite_eq_right (by omega)]
  have he (n : ℕ) (hn : n ≤ Y) : c n = b n :=
    ite_eq_left (Nat.lt_succ_of_le hn)
  have hZ : X*Y ≤ Z := by unfold Z; omega
  have hz : EndsAt (f*c) Z := fun n hn => hf.mul hc n (hZ.trans_lt hn)
  have hw' (n : ℕ) (hn : Y < n) : (g ((n:ℝ)*t):ℂ) = 0 := by rw [hw _ hn,Complex.ofReal_zero]
  calc
    _ = weightedSum χ (X+1) (Y+1) (fun n => f n) (fun n => c n) (productWeight g t) := by
      unfold weightedSum
      refine sum_congr rfl fun i _ => ?_
      congr 1
      refine sum_congr rfl fun n hn => ?_
      simp only [he n (Nat.le_of_lt_succ (mem_range.mp hn))]
    _ = twist χ (f*c) Z (fun n => g ((n:ℝ)*t)) :=
      (twist_weighted χ hf hc (by unfold Z; omega) (by unfold Z; omega) hZ g t).symm
    _ = twist χ (f*c) Y (fun n => g ((n:ℝ)*t)) := (twist_adjust χ hz hw').symm
    _ = _ := by
      refine sum_congr rfl fun n hn => ?_
      have heq : (f*c) n = (f*b) n := by
        rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
        refine sum_congr rfl fun j hj => ?_
        have hd := (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hj)).1
        rw [he _ ((Nat.le_of_dvd (mem_Ioc.mp hn).1 hd).trans (mem_Ioc.mp hn).2)]
      rw [heq]

theorem singleProduct_twist {T : ℝ} {d ℓ : ℕ} (hℓ : 0 < ℓ)
    {g : ℝ → ℝ} (hw : ∀ n : ℕ, hbLength T < n → g ((n:ℝ)*rowScale T d ℓ) = 0)
    (j : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    singleProduct g T d ℓ j χ = twist χ (∏ i, factors T ℓ j i) (hbLength T)
      (fun n => g ((n:ℝ)*rowScale T d ℓ)) := by
  rw [factors_prod,← truncated_product (shortAF_ends hℓ T) hw χ]
  simp only [shortAF_complex]
  rfl

theorem scale_in_range {T : ℝ} (ht : 0 < T) {D d ℓ : ℕ}
    (hD : 0 < D) (hd : D ≤ d) (hd' : d ≤ 2*D) (hℓ : 0 < ℓ) :
    rowScale T d ℓ ∈ Set.Icc (1/(T*D/ℓ)) (8/(T*D/ℓ)) := by
  have hp := hD.trans_le hd
  have hn : (D:ℝ) ≤ d := by exact_mod_cast hd
  have hm : (d:ℝ) ≤ 2*D := by exact_mod_cast hd'
  unfold rowScale
  constructor
  · field_simp
    nlinarith only [hm,mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Nat.cast_nonneg D),
      Nat.cast_nonneg (α := ℝ) D]
  · field_simp
    nlinarith only [hn,mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg D)]

def rowPrice (K : ℝ) (E : ℕ) (R : ℝ) :=
  (∑ j ∈ range 8, ‖hbCoefficient j‖) * (E:ℝ)^17 * K * (1+8*Real.pi) *
    allowance 17 (1+Real.log (2^17*R)) R * 2^17

theorem row_envelope {T V K σ : ℝ} {g : ℝ → ℝ} {D Q ℓ E : ℕ}
    (hg : Envelope g (32*2^17) K) (hs : ∀ x, g x ≠ 0 → x ∈ Set.Icc σ 1)
    (ht : 1 ≤ T) (hD : 0 < D) (hD' : (D:ℝ) ≤ Real.sqrt T) (hℓ : 0 < ℓ)
    (hq : 1 < Q) (hv : 1 ≤ V) (hvq : V ≤ Q) (hr : 1 ≤ T*D/ℓ)
    (hz : 8*((Q:ℝ)*V)^3 ≤ σ*(T*D/ℓ))
    (hl : 16*Real.sqrt T*(Q*V) ≤ σ*(T*D/ℓ)) (hE : hbLength T < 2^E) :
    ∃ F : Characters, expense F Q ≤ rowPrice K E (T*D/ℓ) * (T*D/ℓ) * Real.sqrt (Q/V) ∧
      (∀ q χ, 0 ≤ F q χ) ∧
      ∀ q (χ : DirichletCharacter ℂ q), ∀ d ∈ denominators T, D ≤ d → d ≤ 2*D →
        ‖divisorRow g T d ℓ χ‖ ≤ F q χ := by
  let R := T*D/ℓ
  let C := 1+Real.log (2^17*R)
  have ht' := zero_lt_one.trans_le ht
  have hl' : 1 ≤ (ℓ:ℝ) := by exact_mod_cast hℓ
  have hR : R < (hbLength T:ℝ)+1 :=
    ((div_le_self (by positivity : 0 ≤ T*D) hl').trans
      (mul_le_mul_of_nonneg_left hD' ht'.le)).trans_lt (Nat.lt_floor_add_one _)
  have hx : 1 ≤ (2:ℝ)^17*R := one_le_mul_of_one_le_of_one_le (by norm_num) hr
  have hc : 1 ≤ C := le_add_of_nonneg_right (Real.log_nonneg hx)
  have he (j : ℕ) (hj : j ∈ range 8) :=
    localized_envelope (factors T ℓ j) hg hs (factors_card hj) hq hv hvq hc hr
      (Real.sqrt_nonneg T) (factors_regular ht hℓ j) (factors_bound T ℓ j hx) hz hl hR hE
  choose! F h₁ h₂ using he
  let H (j : ℕ) (q : ℕ) (χ : DirichletCharacter ℂ q) := ‖hbCoefficient j‖ * F j q χ
  refine ⟨fun q χ => ∑ j ∈ range 8, H j q χ,?_,?_,?_⟩
  · rw [expense_sum]
    have hh (j : ℕ) (hj : j ∈ range 8) : expense (H j) Q ≤
        ‖hbCoefficient j‖*((E:ℝ)^17*(K*twoLimit (allowance 17 C R) Q V (2^17*R))) := by
      unfold H
      rw [expense_mul]
      exact mul_le_mul_of_nonneg_left (h₁ j hj) (norm_nonneg _)
    apply (sum_le_sum hh).trans
    rw [← sum_mul]
    unfold rowPrice twoLimit C R
    exact le_of_eq (by ring)
  · intro q χ
    have hp : 1/R ∈ Set.Icc (1/R) (8/R) :=
      ⟨le_rfl,div_le_div_of_nonneg_right (by norm_num) (zero_le_one.trans hr)⟩
    exact sum_nonneg fun j hj => mul_nonneg (norm_nonneg _)
      ((norm_nonneg _).trans (h₂ j hj q χ _ hp))
  · intro q χ d hd h₁' h₂'
    have hw : ∀ x, 1 < x → g x = 0 :=
      fun x h => Classical.byContradiction fun hh => h.not_ge (hs x hh).2
    apply (divisorRow_bound hw ht' hd hℓ χ).trans
    have hu := scale_in_range ht' hD h₁' h₂' hℓ
    have hw' (n : ℕ) (hn : hbLength T < n) : g ((n:ℝ)*rowScale T d ℓ) = 0 := by
      apply hw
      apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hu.1 (Nat.cast_nonneg n))
      rw [← mul_div_assoc,mul_one,one_lt_div (zero_lt_one.trans_le hr)]
      exact hR.trans_le (by exact_mod_cast hn)
    refine sum_le_sum fun j hj => ?_
    rw [singleProduct_twist hℓ hw']
    exact mul_le_mul_of_nonneg_left (h₂ j hj q χ _ hu) (norm_nonneg _)

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.RectangleSmall
section
noncomputable section

open Finset StrictPCE.Sieve

open ArithmeticFunction hiding log

open scoped Classical

namespace StrictPCE.Coefficient.Rectangle

theorem numerators_interval {T : ℝ} (ht : 1 < T) {a b c : ℕ}
    (ha : a ∈ numerators T) (hc : c ∈ numerators T) (h₁ : a ≤ b) (h₂ : b ≤ c) :
    b ∈ numerators T := by
  obtain ⟨ha,ha',-⟩ := mem_filter.mp ha
  obtain ⟨hc,-,hc'⟩ := mem_filter.mp hc
  have hp := (mem_Icc.mp ha).1
  have hp' : 0 < b := hp.trans h₁
  have hl := Real.log_pos ht
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.trans h₁,h₂.trans (mem_Icc.mp hc).2⟩,
    ha'.trans_le ?_,lt_of_le_of_lt ?_ hc'⟩
  · exact div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr h₁)) hl.le
  · exact div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr h₂)) hl.le

theorem shortCoeff_var {T : ℝ} (ht : 1 < T) (ℓ M : ℕ) :
    variation (shortCoeff T ℓ) M ≤ 2 := by
  by_cases h : ∃ i, ℓ*i ∈ numerators T
  · obtain ⟨p,hp⟩ := h
    have h₀ (n : ℕ) : 0 ≤ shortAF T ℓ n := by rw [shortAF_apply]; split <;> simp
    have h₁ (i : ℕ) (hi : i < p) : shortAF T ℓ i ≤ shortAF T ℓ (i+1) := by
      rw [shortAF_apply]
      split
      · rename_i h
        rw [shortAF_apply,ite_eq_left (numerators_interval ht h hp
          (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.mul_le_mul_left _ hi))]
      · exact h₀ _
    have h₂ (i : ℕ) (hi : p ≤ i) : shortAF T ℓ (i+1) ≤ shortAF T ℓ i := by
      rw [shortAF_apply]
      split
      · rename_i h
        rw [shortAF_apply,ite_eq_left (numerators_interval ht hp h
          (Nat.mul_le_mul_left _ hi) (Nat.mul_le_mul_left _ (Nat.le_succ _)))]
      · exact h₀ _
    have hv := variation_single_peak (fun n => shortAF T ℓ n) p h₀ h₁ h₂ M
    simp only [shortAF_complex] at hv
    rw [shortAF_apply,ite_eq_left hp,mul_one] at hv
    exact hv
  · push Not at h
    simp [variation,shortCoeff,h]

theorem weighted_variation {g : ℝ → ℝ} {C : ℝ} (hg : Controlled g C)
    (hs : ∀ x, 1 < x → g x = 0)
    {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1) (h₀ : b 0 = 0)
    {M : ℕ} (hv : variation b M ≤ 2) {β : ℝ} (hβ : 0 < β) :
    variation (fun k => b k * (g ((k:ℝ)*β):ℂ)) M ≤ 3*C := by
  let w (k : ℕ) : ℂ := g ((k:ℝ)*β)
  have hc := hg.nonneg
  have hw (i : ℕ) : ‖w i‖ ≤ C := by
    rw [show w i = (g ((i:ℝ)*β):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs]
    exact hg.sup _
  have h₁ (i : ℕ) : ‖b i * (w i - w (i+1))‖ ≤
      if i ∈ Ioc 0 ⌊1/β⌋₊ then C*β else 0 := by
    split
    · rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hb i)).trans
      simpa only [w,productWeight,Nat.cast_one,mul_one,one_mul] using hg.edge hβ.le i 1
    · rename_i hi
      by_cases hp : i = 0
      · simp [hp,h₀]
      have h₃ : 1 < (i:ℝ)*β := (div_lt_iff₀ hβ).mp
        (lt_of_not_ge fun hh => hi (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hp,Nat.le_floor hh⟩))
      have h₄ := h₃.trans_le (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_succ i)) hβ.le)
      rw [Nat.cast_succ] at h₄
      simp [w,hs _ h₃,hs _ h₄]
  have h₂ (i : ℕ) : ‖b i * w i - b (i+1)*w (i+1)‖ ≤
      ‖b i - b (i+1)‖*C + if i ∈ Ioc 0 ⌊1/β⌋₊ then C*β else 0 := by
    rw [show b i * w i - b (i+1)*w (i+1) =
      (b i - b (i+1))*w (i+1) + b i*(w i - w (i+1)) by ring]
    apply (norm_add_le _ _).trans
    refine add_le_add ?_ (h₁ i)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hw _) (norm_nonneg _)
  have h₃ : (∑ i ∈ range M, if i ∈ Ioc 0 ⌊1/β⌋₊ then C*β else 0) ≤ C := by
    rw [← sum_filter]
    have hu : (range M).filter (· ∈ Ioc 0 ⌊1/β⌋₊) ⊆ Ioc 0 ⌊1/β⌋₊ :=
      fun _ hi => (mem_filter.mp hi).2
    apply (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)).trans
    rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
    apply (mul_le_mul_of_nonneg_right
      (Nat.floor_le (by positivity : 0 ≤ 1/β)) (by positivity : 0 ≤ C*β)).trans
    exact le_of_eq (by field_simp)
  change variation (fun k => b k * w k) M ≤ _
  rw [variation,norm_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left (hw _) (norm_nonneg _))
    (sum_le_sum fun i (_ : i ∈ range M) => h₂ i)).trans
  rw [sum_add_distrib,← sum_mul]
  unfold variation at hv
  linarith only [mul_le_mul_of_nonneg_right hv hc,h₃]

theorem numerators_lower {T : ℝ} (ht : 1 < T) {k : ℕ} (hk : k ∈ numerators T) :
    T^(1/60:ℝ) < k := by
  have hp : 0 < k := (mem_Icc.mp (mem_filter.mp hk).1).1
  have ht' := zero_lt_one.trans ht
  have hh := (lt_div_iff₀ (Real.log_pos ht)).mp (mem_filter.mp hk).2.1
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rwa [Real.log_rpow ht']

theorem denominators_upper {T : ℝ} (ht : 1 < T) {d : ℕ} (hd : d ∈ denominators T) :
    (d:ℝ) < T^(29/60:ℝ) := by
  have hp : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have ht' := zero_lt_one.trans ht
  have hh := (div_lt_iff₀ (Real.log_pos ht)).mp (mem_filter.mp hd).2.2.2
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rwa [Real.log_rpow ht']

theorem charMass_cut {g : ℝ → ℝ} (hs : ∀ x, 1 < x → g x = 0)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {R U : ℝ} (hp : 0 < R) (hu : R ≤ U) :
    charMass g q R χ = ∑ n ∈ Ioc 0 ⌊U⌋₊, ↑(g (n/R)*Λ n) * χ (n:ZMod q) := by
  have he : Icc 0 ⌊R⌋₊ = insert 0 (Ioc 0 ⌊R⌋₊) := by
    ext n
    simp only [mem_Icc,mem_insert,mem_Ioc]
    omega
  rw [charMass,he,sum_insert (by simp),ArithmeticFunction.map_zero,mul_zero,
    Complex.ofReal_zero,zero_mul,zero_add]
  refine sum_subset (Ioc_subset_Ioc_right (Nat.floor_mono hu)) ?_
  intro n hn he'
  have hv : 1 < (n:ℝ)/R := (one_lt_div hp).mpr (lt_of_not_ge fun h =>
    he' (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,Nat.le_floor h⟩))
  rw [hs _ hv,zero_mul,Complex.ofReal_zero,zero_mul]

theorem short_char_bound {g : ℝ → ℝ} {C : ℝ} (hg : Controlled g C)
    (hs : ∀ x, 1 < x → g x = 0) {T : ℝ} (ht : 1 < T)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (ℓ : ℕ) {β : ℝ} (hβ : 0 < β) :
    ‖∑ k ∈ shortSet T ℓ, ↑(g ((k:ℝ)*β)) * χ (k:ZMod q)‖ ≤ 3*C*q := by
  let b (k : ℕ) := shortCoeff T ℓ k * (g ((k:ℝ)*β):ℂ)
  have h₀ : shortCoeff T ℓ 0 = 0 := by simp [shortCoeff,numerators]
  have hb (n : ℕ) : ‖shortCoeff T ℓ n‖ ≤ 1 := by rw [shortCoeff]; split <;> simp
  have hv := weighted_variation hg hs hb h₀ (shortCoeff_var ht ℓ (topIndex T+1)) hβ
  have he : (∑ k ∈ shortSet T ℓ, ↑(g ((k:ℝ)*β)) * χ (k:ZMod q)) =
      characterSum (range (topIndex T+1)) b χ := by
    rw [shortSet,sum_filter,characterSum]
    refine sum_congr rfl fun k _ => ?_
    unfold b
    rw [shortCoeff]
    split <;> simp
  rw [he]
  exact (character_variation hχ b _).trans (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg q))

theorem divisorRow_short {g : ℝ → ℝ} {C : ℝ} (hg : Controlled g C)
    (hs : ∀ x, 1 < x → g x = 0) {T : ℝ} (ht : 1 < T)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {d ℓ : ℕ} (hd : d ∈ denominators T) (hℓ : 0 < ℓ)
    {U : ℝ} (hU : 1 ≤ U) (hu : ∀ k ∈ numerators T, primeScale T (d,k) ≤ U) :
    ‖divisorRow g T d ℓ χ‖ ≤ U * (Real.log U * (3*C*q)) := by
  have ht' := zero_lt_one.trans ht
  have hd' : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hc := hg.nonneg
  have hl := Real.log_nonneg hU
  let w (k n : ℕ) := χ ((ℓ*k:ℕ):ZMod q) * (↑(g (n/primeScale T (d,ℓ*k)) * Λ n) * χ (n:ZMod q))
  have he : divisorRow g T d ℓ χ =
      ∑ n ∈ Ioc 0 ⌊U⌋₊, ∑ k ∈ shortSet T ℓ, w k n := by
    rw [divisorRow,multiples_row hℓ,sum_comm (s := Ioc 0 ⌊U⌋₊)]
    refine sum_congr rfl fun k hk => ?_
    have hv := (mem_filter.mp hk).2
    rw [charMass_cut hs χ (row_length ht' hd hv).1 (hu _ hv),mul_sum]
  have hbound (n : ℕ) (hn : n ∈ Ioc 0 ⌊U⌋₊) :
      ‖∑ k ∈ shortSet T ℓ, w k n‖ ≤ Real.log U * (3*C*q) := by
    obtain ⟨hn,hun⟩ := mem_Ioc.mp hn
    let β := (n:ℝ)*rowScale T d ℓ
    have hβ : 0 < β := by unfold β rowScale; positivity
    have he' : (∑ k ∈ shortSet T ℓ, w k n) =
        ((Λ n:ℂ) * χ (n:ZMod q) * χ (ℓ:ZMod q)) *
          ∑ k ∈ shortSet T ℓ, ↑(g ((k:ℝ)*β)) * χ (k:ZMod q) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have hscale : (n:ℝ)/primeScale T (d,ℓ*k) = (k:ℝ)*β := by
        simp only [β,rowScale,primeScale,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,inv_inv]
        ring
      unfold w
      rw [hscale,Complex.ofReal_mul,Nat.cast_mul,map_mul]
      ring
    have hlog : Λ n ≤ Real.log U :=
      vonMangoldt_le_log.trans (Real.log_le_log (by positivity)
        ((Nat.le_floor_iff (zero_le_one.trans hU)).mp hun))
    rw [he',norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg vonMangoldt_nonneg]
    refine mul_le_mul ?_ (short_char_bound hg hs ht hχ ℓ hβ) (norm_nonneg _) hl
    exact (mul_le_of_le_one_right (mul_nonneg vonMangoldt_nonneg (norm_nonneg _))
      (χ.norm_le_one _)).trans ((mul_le_of_le_one_right vonMangoldt_nonneg
        (χ.norm_le_one _)).trans hlog)
  rw [he]
  apply (norm_sum_le_of_le _ hbound).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (zero_le_one.trans hU)) (by positivity)

theorem divisorRow_small_bound {g : ℝ → ℝ} {C : ℝ} (hg : Controlled g C)
    (hs : ∀ x, 1 < x → g x = 0) {T : ℝ} (ht : 1 < T)
    {q : ℕ} (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hχ : χ ∈ primitives q)
    {D d ℓ : ℕ} (hD : 0 < D) (hD' : (D:ℝ) ≤ Real.sqrt T)
    (hd : d ∈ denominators T) (h₂ : d ≤ 2*D) (hℓ : 0 < ℓ) :
    ‖divisorRow g T d ℓ χ‖ ≤
      (2*T*D/T^(1/60:ℝ)) * (Real.log (2*T*Real.sqrt T) * (3*C*q)) := by
  let : NeZero q := ⟨(Nat.lt_trans Nat.zero_lt_one hq).ne'⟩
  have ht' := zero_lt_one.trans ht
  have hk : 1 ≤ T^(1/60:ℝ) := Real.one_le_rpow ht.le (by norm_num)
  have hk' : T^(1/60:ℝ) ≤ T := by
    exact Real.rpow_le_self_of_one_le ht.le (by norm_num)
  have hD₁ : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  have hm : T^(1/60:ℝ) ≤ 2*T*D :=
    hk'.trans ((le_mul_of_one_le_left ht'.le (by norm_num : (1:ℝ) ≤ 2)).trans
      (le_mul_of_one_le_right (by positivity) hD₁))
  have h₀ : 1 ≤ 2*T*D/T^(1/60:ℝ) := (one_le_div (by positivity)).mpr hm
  have hm' : 2*T*D/T^(1/60:ℝ) ≤ 2*T*Real.sqrt T :=
    (div_le_self (by positivity) hk).trans (mul_le_mul_of_nonneg_left hD' (by positivity))
  have hv (k : ℕ) (hk : k ∈ numerators T) :
      primeScale T (d,k) ≤ 2*T*D/T^(1/60:ℝ) := by
    have hp : 0 < k := (mem_Icc.mp (mem_filter.mp hk).1).1
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · have hh := mul_le_mul_of_nonneg_left (show (d:ℝ) ≤ 2*D by exact_mod_cast h₂) ht'.le
      linarith only [hh]
    · exact (numerators_lower ht hk).le.trans (le_mul_of_one_le_left
        (Nat.cast_nonneg _) (by linarith [Real.pi_gt_three]))
  have hn : χ ≠ 1 := by
    intro he
    have hz : χ.conductor = q := (mem_filter.mp hχ).2
    rw [he,DirichletCharacter.conductor_one] at hz
    omega
  apply (divisorRow_short hg hs ht hn hd hℓ h₀ hv).trans
  have hc := hg.nonneg
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.log_le_log (by positivity) hm') (by positivity)) (by positivity)

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.SieveScales
section
noncomputable section

open Finset

namespace StrictPCE.Sieve

theorem totient_times_tau {n : ℕ} (hn : 0 < n) : (n:ℝ) ≤ tau n * n.totient := by
  have hp := Nat.totient_pos.mpr hn
  have h : (∑ d ∈ n.divisors, d.totient) ≤ ∑ _ ∈ n.divisors, n.totient :=
    sum_le_sum fun _ hd => Nat.le_of_dvd hp (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
  rw [Nat.sum_totient,sum_const,smul_eq_mul] at h
  unfold tau
  exact_mod_cast h

theorem inverse_totient {d : ℕ} (hd : 0 < d) :
    (d:ℝ) / d.totient ≤ (1 + Real.log d)^2 := by
  have ht : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hs : (∑ n ∈ d.divisors, ((d/n).totient:ℝ)) = d := by
    rw [Nat.sum_div_divisors d (fun n => (n.totient:ℝ))]
    exact_mod_cast Nat.sum_totient d
  have hm (n : ℕ) (hn : n ∈ d.divisors) :
      ((d/n).totient:ℝ) / d.totient ≤ tau n / n := by
    have hn' := Nat.pos_of_mem_divisors hn
    have hu := Nat.totient_super_multiplicative (d/n) n
    rw [Nat.div_mul_cancel (Nat.mem_divisors.mp hn).1] at hu
    have hr : ((d/n).totient:ℝ)*n.totient ≤ d.totient := by exact_mod_cast hu
    rw [div_le_div_iff₀ ht (by positivity)]
    apply (mul_le_mul_of_nonneg_left (totient_times_tau hn') (Nat.cast_nonneg _)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hr (tau_nonneg _)
  have hh := sum_le_sum hm
  rw [← sum_div,hs] at hh
  have he : d.divisors ⊆ Ioc 0 d := fun _ hn => mem_Ioc.mpr
    ⟨Nat.pos_of_mem_divisors hn,Nat.le_of_dvd hd (Nat.mem_divisors.mp hn).1⟩
  apply hh.trans
  apply le_trans (sum_le_sum_of_subset_of_nonneg he
    (f := fun n => tau n / n) (fun _ _ _ => div_nonneg (tau_nonneg _) (Nat.cast_nonneg _)))
  simpa only [harmonicMoment,pow_one] using harmonicMoment_bound d 1

theorem squared_totient {d : ℕ} (hd : 0 < d) :
    1 / (d.totient:ℝ)^2 ≤ (1 + Real.log d)^4 / (d:ℝ)^2 := by
  have hm := pow_le_pow_left₀ (by positivity) (inverse_totient hd) 2
  rw [div_pow,← pow_mul] at hm
  rw [div_le_div_iff₀ (by exact_mod_cast pow_pos (Nat.totient_pos.mpr hd) 2) (by positivity),one_mul]
  exact (div_le_iff₀ (by exact_mod_cast pow_pos (Nat.totient_pos.mpr hd) 2)).mp hm

theorem multiple_count (s : Finset ℕ) {R m : ℕ} (hm : 0 < m)
    (hs : ∀ d ∈ s, 0 < d ∧ d ≤ R ∧ m ∣ d) : s.card * m ≤ R := by
  have hc : s.card ≤ (Ioc 0 (R/m)).card := by
    apply card_le_card_of_injOn (fun d => d/m)
    · intro d hd
      obtain ⟨hp,hu,hv⟩ := hs d hd
      exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hv) hm,Nat.div_le_div_right hu⟩
    · intro d hd e he h
      have hh : d / m * m = e / m * m := congrArg (· * m) h
      rwa [Nat.div_mul_cancel (hs d hd).2.2,Nat.div_mul_cancel (hs e he).2.2] at hh
  rw [Nat.card_Ioc,Nat.sub_zero] at hc
  exact (Nat.mul_le_mul_right _ hc).trans (Nat.div_mul_le_self _ _)

theorem dyadic_totient (s : Finset ℕ) {D m : ℕ} (hD : 0 < D) (hm : 0 < m)
    (hs : ∀ d ∈ s, D ≤ d ∧ d ≤ 2*D ∧ m ∣ d) :
    (∑ d ∈ s, 1 / (d.totient:ℝ)^2) ≤
      2*(1 + Real.log (2*D))^4 / (D * (m:ℝ)) := by
  have hc : (s.card:ℝ)*m ≤ 2*D := by
    exact_mod_cast multiple_count s hm fun d hd =>
      ⟨hD.trans_le (hs d hd).1,(hs d hd).2⟩
  have he (d : ℕ) (hd : d ∈ s) :
      1/(d.totient:ℝ)^2 ≤ (1+Real.log (2*D))^4 / (D:ℝ)^2 := by
    obtain ⟨h₁,h₂,-⟩ := hs d hd
    have hp := hD.trans_le h₁
    apply (squared_totient hp).trans
    have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hp
    have h₂' : (d:ℝ) ≤ 2*D := by exact_mod_cast h₂
    have hlog := Real.log_nonneg hd'
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact pow_le_pow_left₀ (by positivity)
        (add_le_add_right (Real.log_le_log (by positivity) h₂') _) _
    · exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr h₁) _
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul]
  calc
    _ = ((s.card:ℝ)*m)*(1+Real.log (2*D))^4 / ((D:ℝ)^2*m) := by field_simp
    _ ≤ (2*D)*(1+Real.log (2*D))^4 / ((D:ℝ)^2*m) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    _ = _ := by field_simp

end StrictPCE.Sieve
end
end

-- PrimeError.RectangleTransfer
section
noncomputable section

open Finset StrictPCE.Sieve

open scoped Classical

namespace StrictPCE.Coefficient.Rectangle

def dBlock (T : ℝ) (D : ℕ) :=
  (denominators T).filter fun d => D ≤ d ∧ d ≤ 2*D

def qBlock (Q : ℕ) := (Icc 2 Q).filter fun q => Q ≤ 2*q

def rowNorm (g : ℝ → ℝ) (T : ℝ) (d q ℓ : ℕ) :=
  Real.sqrt q * ∑ χ ∈ primitives q, ‖divisorRow g T d ℓ χ‖

def weight (d : ℕ) := 1 / (d.totient:ℝ)^2

def blockCost (g : ℝ → ℝ) (T : ℝ) (D Q ℓ : ℕ) :=
  ∑ q ∈ qBlock Q, ∑ d ∈ dBlock T D with q*ℓ ∣ d,
    weight d * rowNorm g T d q ℓ

def Compatible (T : ℝ) (D Q ℓ : ℕ) :=
  ∃ q ∈ qBlock Q, ∃ d ∈ dBlock T D, q*ℓ ∣ d

theorem weight_nonneg (d : ℕ) : 0 ≤ weight d := by unfold weight; positivity

theorem rowNorm_nonneg (g : ℝ → ℝ) (T : ℝ) (d q ℓ : ℕ) : 0 ≤ rowNorm g T d q ℓ :=
  mul_nonneg (Real.sqrt_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)

theorem blockCost_zero {T : ℝ} {D Q ℓ : ℕ}
    (h : ¬ Compatible T D Q ℓ) (g : ℝ → ℝ) : blockCost g T D Q ℓ = 0 := by
  apply sum_eq_zero
  intro q hq
  refine sum_eq_zero fun d hd => ?_
  exact False.elim (h ⟨q,hq,d,(mem_filter.mp hd).1,(mem_filter.mp hd).2⟩)

def logD (D : ℕ) := 1 + Real.log (2*D)

theorem envelope_transfer {T : ℝ} {D Q ℓ : ℕ} {g : ℝ → ℝ}
    (hD : 0 < D) (hQ : 0 < Q) (hℓ : 0 < ℓ)
    {F : Characters} (h₀ : ∀ q χ, 0 ≤ F q χ)
    (hF : ∀ q ∈ qBlock Q, ∀ χ ∈ primitives q, ∀ d ∈ dBlock T D,
      ‖divisorRow g T d ℓ χ‖ ≤ F q χ) :
    blockCost g T D Q ℓ ≤ 4*(logD D)^4 / (D*ℓ*Real.sqrt Q) * expense F Q := by
  let W := 4*(logD D)^4 / (D*ℓ*Real.sqrt Q)
  have hw : 0 ≤ W := by unfold W; positivity
  let s (q : ℕ) := (dBlock T D).filter fun d => q*ℓ ∣ d
  have hd (q : ℕ) (hq : q ∈ qBlock Q) :
      (∑ d ∈ s q, weight d) * Real.sqrt q ≤ W := by
    obtain ⟨hq,h₂⟩ := mem_filter.mp hq
    obtain ⟨hp,hq'⟩ := mem_Icc.mp hq
    have hq₀ : 0 < q := by omega
    have hh (d : ℕ) (hd : d ∈ s q) : D ≤ d ∧ d ≤ 2*D ∧ q*ℓ ∣ d := by
      obtain ⟨hd,h⟩ := mem_filter.mp hd
      exact ⟨(mem_filter.mp hd).2.1,(mem_filter.mp hd).2.2,h⟩
    have he := dyadic_totient _ hD (Nat.mul_pos hq₀ hℓ) hh
    rw [Nat.cast_mul] at he
    apply (mul_le_mul he (Real.sqrt_le_sqrt (Nat.cast_le.mpr hq'))
      (Real.sqrt_nonneg _) (by positivity)).trans
    change 2*(logD D)^4 / (D*((q:ℝ)*ℓ)) * Real.sqrt Q ≤ _
    have hQ' : (Q:ℝ) ≤ 2*q := by exact_mod_cast h₂
    have hQ₀ : 0 < (Q:ℝ) := by exact_mod_cast hQ
    have hq'' : 0 < (q:ℝ) := by exact_mod_cast hq₀
    unfold W
    field_simp
    rw [Real.sq_sqrt hQ₀.le]
    nlinarith only [mul_le_mul_of_nonneg_right hQ' (show 0 ≤ (logD D)^4 by positivity)]
  have he (q : ℕ) (hq : q ∈ qBlock Q) :
      (∑ d ∈ s q, weight d * rowNorm g T d q ℓ) ≤ W * ∑ χ ∈ primitives q, F q χ := by
    have hp : 0 ≤ ∑ χ ∈ primitives q, F q χ := sum_nonneg fun _ _ => h₀ _ _
    apply le_trans _ (mul_le_mul_of_nonneg_right (hd q hq) hp)
    rw [mul_assoc, sum_mul]
    refine sum_le_sum fun d hd' => mul_le_mul_of_nonneg_left ?_ (weight_nonneg _)
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun χ hχ => hF q hq χ hχ _ (mem_filter.mp hd').1)
      (Real.sqrt_nonneg _)
  apply (sum_le_sum he).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hw
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sum_nonneg
    fun _ _ => h₀ _ _)

private theorem sum_covered {α β : Type*} (s : Finset α) (t : Finset β)
    (u : β → Finset α) (f : α → ℝ) (g : β → α → ℝ)
    (h₀ : ∀ i a, 0 ≤ g i a) (h : ∀ a ∈ s, ∃ i ∈ t, a ∈ u i ∧ f a ≤ g i a) :
    (∑ a ∈ s, f a) ≤ ∑ i ∈ t, ∑ a ∈ u i, g i a := by
  calc
    _ ≤ ∑ a ∈ s, ∑ i ∈ t, if a ∈ u i then g i a else 0 := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨i,hi,h₁,h₂⟩ := h a ha
      apply le_trans _ (single_le_sum (f := fun i => if a ∈ u i then g i a else 0)
        (fun j _ => by split; exact h₀ _ _; exact le_rfl) hi)
      rwa [ite_eq_left h₁]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ ha => (mem_filter.mp ha).2) (fun _ _ _ => h₀ _ _)

def fixedDivisors (D d q : ℕ) := (Ioc 0 (2*D)).filter fun ℓ => q*ℓ ∣ d

def costAt (g : ℝ → ℝ) (T : ℝ) (D Q d : ℕ) :=
  ∑ q ∈ qBlock Q, ∑ ℓ ∈ fixedDivisors D d q, weight d * rowNorm g T d q ℓ

theorem sum_costAt (g : ℝ → ℝ) (T : ℝ) (D Q : ℕ) :
    (∑ d ∈ dBlock T D, costAt g T D Q d) = ∑ ℓ ∈ Ioc 0 (2*D), blockCost g T D Q ℓ := by
  simp only [costAt,fixedDivisors,blockCost,sum_filter]
  rw [sum_comm (s := dBlock T D),sum_comm (s := Ioc 0 (2*D))]
  exact sum_congr rfl fun _ _ => sum_comm

theorem divisors_subset {D d q : ℕ} (hd : 0 < d) (hd' : d ≤ 2*D) (hq : q ∣ d) :
    (d/q).divisors ⊆ fixedDivisors D d q := by
  intro ℓ hℓ
  have hp := Nat.pos_of_mem_divisors hℓ
  have hm := Nat.mul_dvd_mul_left q (Nat.mem_divisors.mp hℓ).1
  rw [Nat.mul_div_cancel' hq] at hm
  have he := (Nat.le_mul_of_pos_left ℓ (Nat.pos_of_dvd_of_pos hq hd)).trans
    ((Nat.le_of_dvd hd hm).trans hd')
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp,he⟩,hm⟩

theorem conductorEnvelope_sum (g : ℝ → ℝ) (T : ℝ) :
    conductorEnvelope g T = ∑ d ∈ denominators T, ∑ q ∈ conductors d,
      ∑ ℓ ∈ (d/q).divisors, weight d * rowNorm g T d q ℓ := by
  rw [conductorEnvelope]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm (s := primitives q)]
  simp only [weight,rowNorm,mul_sum]

theorem dyadic_cover {E : ℕ} {T : ℝ} (hE : topIndex T < 2^E) (g : ℝ → ℝ) :
    conductorEnvelope g T ≤ ∑ i ∈ range E, ∑ j ∈ range E,
      ∑ ℓ ∈ Ioc 0 (2*2^i), blockCost g T (2^i) (2^(j+1)) ℓ := by
  rw [conductorEnvelope_sum]
  simp_rw [← sum_costAt]
  rw [sum_congr rfl (fun i (_ : i ∈ range E) => sum_comm
    (s := range E) (t := dBlock T (2^i))
    (f := fun j d => costAt g T (2^i) (2^(j+1)) d))]
  refine sum_covered _ _ _ _ _ (fun i d => sum_nonneg fun j _ =>
    sum_nonneg fun q _ => sum_nonneg fun ℓ _ =>
      mul_nonneg (weight_nonneg _) (rowNorm_nonneg ..)) ?_
  intro d hd
  obtain ⟨hp,hu⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have he : d < 2^E := hu.trans_lt hE
  let D := 2^(Nat.log 2 d)
  have hd' : d ≤ 2*D := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
    rw [pow_succ,mul_comm] at hh
    exact hh.le
  have hd'' : d ∈ dBlock T D :=
    mem_filter.mpr ⟨hd,Nat.pow_log_le_self 2 (Nat.ne_of_gt hp),hd'⟩
  refine ⟨Nat.log 2 d,mem_range.mpr (Nat.log_lt_of_lt_pow (Nat.ne_of_gt hp) he),hd'',?_⟩
  unfold costAt
  refine sum_covered _ _ _ _ _ (fun i q => sum_nonneg fun ℓ _ =>
    mul_nonneg (weight_nonneg _) (rowNorm_nonneg ..)) ?_
  intro q hq
  have hq' := (Nat.mem_divisors.mp (mem_filter.mp hq).1).1
  have hq₁ := (mem_filter.mp hq).2
  have hq₂ : 0 < q := by omega
  have hq₃ := (Nat.le_of_dvd hp hq').trans_lt he
  have hmem : q ∈ qBlock (2^(Nat.log 2 q+1)) := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hq₁,(Nat.lt_pow_succ_log_self (by decide) q).le⟩,?_⟩
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hq₂.ne')
  refine ⟨Nat.log 2 q,mem_range.mpr (Nat.log_lt_of_lt_pow hq₂.ne' hq₃),hmem,?_⟩
  exact sum_le_sum_of_subset_of_nonneg (divisors_subset hp hd' hq')
    (fun _ _ _ => mul_nonneg (weight_nonneg _) (rowNorm_nonneg ..))

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.RectangleHeight
section
noncomputable section

open Finset Filter StrictPCE.Sieve

open scoped Classical Topology

namespace StrictPCE.Coefficient.Rectangle

def sieveGain (T : ℝ) := T^(1/240:ℝ)

def lengthLimit (T : ℝ) := T * Real.sqrt T

def sieveDepth (T : ℝ) := Nat.log 2 (hbLength T) + 1

def heightLog (T : ℝ) := 1 + Real.log (2^17 * lengthLimit T)

theorem height_one {T : ℝ} (ht : 1 ≤ T) : 1 ≤ lengthLimit T :=
  one_le_mul_of_one_le_of_one_le ht (Real.one_le_sqrt.mpr ht)

theorem depth_gt (T : ℝ) : hbLength T < 2^(sieveDepth T) :=
  Nat.lt_pow_succ_log_self (by decide) _

theorem top_lt_depth {T : ℝ} (ht : 1 ≤ T) : topIndex T < 2^(sieveDepth T) :=
  lt_of_le_of_lt (Nat.floor_mono (le_mul_of_one_le_left (Real.sqrt_nonneg T) ht)) (depth_gt T)

theorem sieveGain_one {T : ℝ} (ht : 1 ≤ T) : 1 ≤ sieveGain T := Real.one_le_rpow ht (by norm_num)

theorem sieveGain_four {T : ℝ} (ht : 0 < T) : sieveGain T ^ 4 = T^(1/60:ℝ) := by
  rw [sieveGain,← Real.rpow_mul_natCast ht.le]
  norm_num

structure SieveReady (σ T : ℝ) : Prop where
  ht : 4 ≤ T
  hσ : 0 < σ
  high : 128*(T^(29/60:ℝ))^2*(sieveGain T)^3 ≤ σ*T
  low : 64*Real.sqrt T*sieveGain T ≤ σ*T

theorem ready_eventually {σ : ℝ} (hσ : 0 < σ) : ∀ᶠ T in atTop, SieveReady σ T := by
  filter_upwards [eventually_ge_atTop (4:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/48)).eventually
      (eventually_ge_atTop (128/σ))] with T ht he
  have ht' : 1 ≤ T := by linarith
  have ht₀ := zero_lt_one.trans_le ht'
  have he' : 128*T^(47/48:ℝ) ≤ σ*T := by
    have h := (div_le_iff₀ hσ).mp he
    apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ T^(47/48:ℝ))).trans_eq
    rw [mul_comm _ σ,mul_assoc,← Real.rpow_add ht₀]
    norm_num
  refine ⟨ht,hσ,?_,?_⟩
  · rw [sieveGain,mul_assoc,← Real.rpow_mul_natCast ht₀.le,← Real.rpow_mul_natCast ht₀.le,
      ← Real.rpow_add ht₀]
    norm_num
    exact he'
  · rw [sieveGain,Real.sqrt_eq_rpow,mul_assoc,← Real.rpow_add ht₀]
    apply le_trans _ he'
    exact mul_le_mul (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le ht' (by norm_num)) (by positivity) (by norm_num)

structure ScaleConditions (σ T : ℝ) (D Q ℓ : ℕ) : Prop where
  d_upper : (D:ℝ) ≤ Real.sqrt T
  r_lower : 1 ≤ T*D/ℓ
  sieve : 8*((Q:ℝ)*sieveGain T)^3 ≤ σ*(T*D/ℓ)
  longFactor : 16*Real.sqrt T*(Q*sieveGain T) ≤ σ*(T*D/ℓ)

theorem scale_conditions {T σ : ℝ} (h : SieveReady σ T) {D Q ℓ : ℕ}
    (hQ : 0 < Q) (hℓ : 0 < ℓ) (hc : Compatible T D Q ℓ) : ScaleConditions σ T D Q ℓ := by
  obtain ⟨q,hq,d,hd,hqd⟩ := hc
  obtain ⟨hd,h₁,h₂⟩ := mem_filter.mp hd
  obtain ⟨hp,hu⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have ht : 1 < T := by linarith only [h.ht]
  have ht' := zero_lt_one.trans ht
  have h₃ := (mem_filter.mp hq).2
  have h₄ : q*ℓ ≤ d := Nat.le_of_dvd hp hqd
  have h₅ : Q*ℓ ≤ 4*D := by
    have hh := Nat.mul_le_mul_right ℓ h₃
    rw [mul_assoc] at hh
    omega
  have h₆ : Q ≤ 2*d :=
    h₃.trans (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right q hℓ).trans h₄))
  have h₇ : (Q:ℝ) ≤ 2*T^(29/60:ℝ) :=
    (show (Q:ℝ) ≤ 2*d by exact_mod_cast h₆).trans
      (mul_le_mul_of_nonneg_left (denominators_upper ht hd).le (by norm_num))
  have hr : T*Q ≤ 4*(T*D/ℓ) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have he := mul_le_mul_of_nonneg_left (show (Q:ℝ)*ℓ ≤ 4*D by exact_mod_cast h₅) ht'.le
    linarith only [he]
  have hr₁ : 1 ≤ T*D/ℓ := by
    have hu' : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
    linarith only [h.ht,hr,le_mul_of_one_le_right ht'.le hu']
  have he : σ*(T*Q) ≤ 4*(σ*(T*D/ℓ)) := by
    linarith only [mul_le_mul_of_nonneg_left hr h.hσ.le]
  refine ⟨(Nat.le_floor_iff (Real.sqrt_nonneg T)).mp (h₁.trans hu),hr₁,?_,?_⟩
  · have hv := zero_le_one.trans (sieveGain_one ht.le)
    have h₈ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg Q) h₇ 2)
      (show 0 ≤ (Q:ℝ)*(sieveGain T)^3 by positivity)
    linarith only [h₈,he,mul_le_mul_of_nonneg_right h.high (Nat.cast_nonneg Q)]
  · linarith only [he,mul_le_mul_of_nonneg_right h.low (Nat.cast_nonneg Q)]

theorem heightLog_one {T : ℝ} (ht : 1 ≤ T) : 1 ≤ heightLog T :=
  le_add_of_nonneg_right (Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (by norm_num) (height_one ht)))

theorem logD_le {T : ℝ} (ht : 1 ≤ T) {D : ℕ} (hD : 0 < D) (hD' : (D:ℝ) ≤ Real.sqrt T) :
    logD D ≤ heightLog T := by
  have hh : (D:ℝ) ≤ lengthLimit T := hD'.trans (le_mul_of_one_le_left (Real.sqrt_nonneg T) ht)
  apply add_le_add_right
  exact Real.log_le_log (by positivity)
    (mul_le_mul (by norm_num) hh (Nat.cast_nonneg _) (by norm_num))

theorem logD_pos {D : ℕ} (hD : 0 < D) : 0 < logD D := by
  have h : 1 ≤ 2*(D:ℝ) := by exact_mod_cast (show 1 ≤ 2*D by omega)
  exact add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg h)

theorem allowance_mono {R S : ℝ} (hr : 1 ≤ R) (hrs : R ≤ S) (m : ℕ) :
    allowance m (1+Real.log (2^m*R)) R ≤ allowance m (1+Real.log (2^m*S)) S := by
  have hx : 1 ≤ (2:ℝ)^m*R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hr
  have hx' := zero_lt_one.trans_le hx
  have hy := mul_le_mul_of_nonneg_left hrs (show 0 ≤ (2:ℝ)^m by positivity)
  have h₀ := Real.log_nonneg hx
  have h₁ := Real.log_nonneg (hx.trans hy)
  have h₂ : 1+Real.log (2^m*R) ≤ 1+Real.log (2^m*S) := add_le_add_right (Real.log_le_log hx' hy) _
  unfold allowance cost
  exact add_le_add (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left h₂ (by positivity)) _)
    (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) h₂ _) _)
      (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity) (by positivity))

theorem rowPrice_mono {K R S : ℝ} (hk : 0 ≤ K) (hr : 1 ≤ R) (hrs : R ≤ S) (E : ℕ) :
    rowPrice K E R ≤ rowPrice K E S := by
  unfold rowPrice
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (allowance_mono hr hrs _) (by positivity)) (by positivity)

theorem rowPrice_nonneg {K R : ℝ} (hk : 0 ≤ K) (hr : 1 ≤ R) (E : ℕ) :
    0 ≤ rowPrice K E R := by
  have hx : 1 ≤ (2:ℝ)^17*R := one_le_mul_of_one_le_of_one_le (by norm_num) hr
  have ha : 0 ≤ allowance 17 (1+Real.log (2^17*R)) R := add_nonneg (sq_nonneg _) (cost_nonneg _ hx)
  unfold rowPrice
  positivity

def overhead (C K T : ℝ) :=
  rowPrice K (sieveDepth T) (lengthLimit T) + 6*C*heightLog T

theorem overhead_nonneg {K C T : ℝ} (hk : 0 ≤ K) (hc : 0 ≤ C) (ht : 1 ≤ T) :
    0 ≤ overhead C K T := by
  have h₁ := rowPrice_nonneg hk (height_one ht) (sieveDepth T)
  have h₂ := zero_le_one.trans (heightLog_one ht)
  unfold overhead
  positivity

end StrictPCE.Coefficient.Rectangle
end
end
