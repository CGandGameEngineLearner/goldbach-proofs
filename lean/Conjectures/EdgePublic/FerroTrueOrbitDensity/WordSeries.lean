import Conjectures.EdgePublic.FerroTrueOrbitDensity.Basic

noncomputable section
namespace FTOD
open Finset
open scoped Classical

def wordMix (a : ℝ) (B : ℕ → ℝ) (n : ℕ) :=
  ∑ t ∈ range (n+1), (n.choose t:ℝ) * a^t * B (n-t)

lemma wordMix_succ (a : ℝ) (B : ℕ → ℝ) (n : ℕ) :
    wordMix a B (n+1) =
      a * wordMix a B n + wordMix a (fun m => B (m+1)) n := by
  let d (t : ℕ) := if t = 0 then (0:ℝ)
    else a * ((n.choose (t-1):ℝ) * a^(t-1) * B (n-(t-1)))
  let e (t : ℕ) := (n.choose t:ℝ) * a^t * B (n-t+1)
  have h (t : ℕ) : ((n+1).choose t:ℝ) * a^t * B (n+1-t) = d t + e t := by
    rcases t with _|t
    · simp [d,e]
    simp only [d,e,Nat.succ_ne_zero,↓reduceIte,Nat.sub_zero,Nat.succ_sub_succ_eq_sub,
      Nat.choose_succ_succ,Nat.cast_add]
    simp only [Nat.succ_eq_add_one]
    by_cases ht : t < n
    · rw [show n - (t+1) + 1 = n-t by omega,pow_succ]
      ring
    rw [Nat.choose_eq_zero_of_lt (by omega : n < t+1),pow_succ]
    push_cast
    ring
  unfold wordMix
  rw [sum_congr rfl (fun t _ => h t),sum_add_distrib,
    sum_range_succ' d,sum_range_succ e,mul_sum]
  simp [d,e]

variable {A I : Type} [Fintype I]

def wordSum (τ : I → Equiv.Perm A) (f : Equiv.Perm A → ℝ)
    (u : Equiv.Perm A) (n : ℕ) : ℝ :=
  ∑ p : Fin n → I, f (u * FSM.net τ p)

lemma wordSum_nonneg (τ : I → Equiv.Perm A) {f : Equiv.Perm A → ℝ}
    (hf : ∀ v, 0 ≤ f v) (u : Equiv.Perm A) (n : ℕ) :
    0 ≤ wordSum τ f u n := sum_nonneg fun _ _ => hf _

variable [Fintype A]

lemma wordSum_succ (τ : I → Equiv.Perm A) (f : Equiv.Perm A → ℝ) (u : Equiv.Perm A) (n : ℕ) :
    wordSum τ f u (n+1) = ∑ i, wordSum τ f (u * τ i) n := by
  unfold wordSum
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => I)).sum_comp, Fintype.sum_prod_type]
  simp only [FSM.snoc,mul_assoc]

lemma wordSum_step (τ τ' : I → Equiv.Perm A) (D : Finset I)
    (hτ : ∀ i ∉ D, τ i = τ' i) (f : Equiv.Perm A → ℝ) (hf : ∀ v, 0 ≤ f v)
    (c : ℝ) (hcut : ∀ i ∈ D, ∀ u v, f (u * τ i * v) ≤ c * f (u * v))
    (u : Equiv.Perm A) (n : ℕ) :
    wordSum τ f u (n+1) ≤
      c * D.card * wordSum τ f u n + ∑ i, wordSum τ f (u * τ' i) n := by
  rw [wordSum_succ, ← sum_add_sum_compl D]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ ∑ _i ∈ D, c * wordSum τ f u n := by
        refine sum_le_sum fun i hi => ?_
        unfold wordSum
        rw [mul_sum]
        exact sum_le_sum fun p _ => hcut i hi _ _
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  · have h := sum_le_sum_of_subset_of_nonneg (subset_univ Dᶜ)
      (fun i _ _ => wordSum_nonneg τ hf (u * τ' i) n)
    refine le_trans (le_of_eq ?_) h
    exact sum_congr rfl fun i hi => by rw [hτ i (mem_compl.mp hi)]

lemma wordMix_sum (a : ℝ) (τ : I → Equiv.Perm A)
    (f : Equiv.Perm A → ℝ) (u : Equiv.Perm A) (n : ℕ) :
    (∑ i, wordMix a (wordSum τ f (u * τ i)) n) =
      wordMix a (fun m => wordSum τ f u (m+1)) n := by
  unfold wordMix
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  dsimp only
  rw [wordSum_succ, mul_sum]

theorem word_bound (τ τ' : I → Equiv.Perm A) (D : Finset I)
    (hτ : ∀ i ∉ D, τ i = τ' i) (f : Equiv.Perm A → ℝ) (hf : ∀ v, 0 ≤ f v)
    (c : ℝ) (hc : 1 ≤ c) (hcut : ∀ i ∈ D, ∀ u v, f (u * τ i * v) ≤ c * f (u * v))
    (u : Equiv.Perm A) (n : ℕ) :
    wordSum τ f u n ≤ wordMix (c * D.card) (wordSum τ' f u) n := by
  induction n generalizing u with
  | zero => simp [wordMix,wordSum,FSM.net]
  | succ n ih =>
    rw [wordMix_succ]
    refine (wordSum_step τ τ' D hτ f hf c hcut u n).trans (add_le_add
      (mul_le_mul_of_nonneg_left (ih u) (by positivity)) ?_)
    rw [← wordMix_sum]
    exact sum_le_sum fun i _ => ih _

end FTOD

end

noncomputable section
namespace FTOD
open Finset
open scoped Classical

lemma wordMix_series (a g : ℝ) (B : ℕ → ℝ) (n : ℕ) :
    g^n / (n.factorial:ℝ) * wordMix a B n =
      ∑ t ∈ range (n+1), (g*a)^t / (t.factorial:ℝ) *
        (g^(n-t) / ((n-t).factorial:ℝ) * B (n-t)) := by
  rw [wordMix,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have htn : t ≤ n := Nat.le_of_lt_succ (mem_range.mp ht)
  have hn : 0 < (n.factorial:ℝ) := by positivity
  have he : g^n = g^t * g^(n-t) := by rw [← pow_add, Nat.add_sub_of_le htn]
  rw [Nat.cast_choose ℝ htn, mul_pow, he]
  field_simp

variable {A I : Type} [Fintype A] [Fintype I]

theorem word_total (τ τ' : I → Equiv.Perm A) (D : Finset I)
    (hτ : ∀ i ∉ D, τ i = τ' i) (f : Equiv.Perm A → ℝ) (hf : ∀ v, 0 ≤ f v)
    (c : ℝ) (hc : 1 ≤ c) (hcut : ∀ i ∈ D, ∀ u v, f (u * τ i * v) ≤ c * f (u * v))
    (g : ℝ) (hg : 0 ≤ g) :
    FSM.totf τ g f ≤ Real.exp (g*c*D.card) * FSM.totf τ' g f := by
  let a := c * (D.card:ℝ)
  let B := wordSum τ' f 1
  let b := fun n : ℕ => g^n / (n.factorial:ℝ) * B n
  let d := fun n : ℕ => (g*a)^n / (n.factorial:ℝ)
  have hs : Summable b := by
    simpa only [b,B,wordSum,one_mul] using FSM.tot_summable τ' g f
  have hd : Summable d := Real.summable_pow_div_factorial _
  have hp : 0 ≤ d := fun n => by unfold d a; dsimp; positivity
  have hq : 0 ≤ b := fun n => mul_nonneg (by positivity) (wordSum_nonneg τ' hf 1 n)
  have hdq := hd.mul_of_nonneg hs hp hq
  have he : Real.exp (g*c*D.card) = ∑' t, d t := by
    rw [mul_assoc,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  have htot : FSM.totf τ' g f = ∑' t, b t := by
    simp only [b,B,wordSum,one_mul,FSM.totf]
  rw [he,htot,hd.tsum_mul_tsum_eq_tsum_sum_range hs hdq]
  refine Summable.tsum_le_tsum ?_ (FSM.tot_summable τ g f)
    (summable_sum_mul_range_of_summable_mul hdq)
  intro n
  change _ ≤ ∑ t ∈ range (n+1), (g*a)^t / (t.factorial:ℝ) *
    (g^(n-t) / ((n-t).factorial:ℝ) * B (n-t))
  rw [← wordMix_series]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [wordSum,one_mul] using word_bound τ τ' D hτ f hf c hc hcut 1 n

end FTOD

end

noncomputable section
namespace FTOD

variable {A B I J : Type}

theorem permCongr_swap [DecidableEq A] [DecidableEq B] (e : A ≃ B) (x y : A) :
    e.permCongr (Equiv.swap x y) = Equiv.swap (e x) (e y) := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  simp only [Equiv.permCongr_apply, e.symm_apply_apply, Equiv.swap_apply_def,
    e.injective.eq_iff, apply_ite e]

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype I] [Fintype J]

theorem net_equiv (e : A ≃ B) (s : I ≃ J) (τ : I → Equiv.Perm A) (ρ : J → Equiv.Perm B)
    (hs : ∀ i, ρ (s i) = e.permCongr (τ i)) {n : ℕ} (p : Fin n → I) :
    FSM.net ρ (s ∘ p) = e.permCongr (FSM.net τ p) := by
  induction n with
  | zero =>
    simp only [FSM.net, List.finRange_zero, List.foldl_nil]
    exact e.permCongr_refl.symm
  | succ n ih =>
    obtain ⟨⟨i,q⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (n+1) => I)).surjective p
    have he : s ∘ Fin.snocEquiv (fun _ : Fin (n+1) => I) (i,q) =
        Fin.snocEquiv (fun _ : Fin (n+1) => J) (s i, s ∘ q) :=
      Fin.comp_snoc s q i
    rw [he, FSM.snoc, FSM.snoc, hs, ih, Equiv.permCongr_mul]

theorem totf_equiv (e : A ≃ B) (s : I ≃ J) (τ : I → Equiv.Perm A) (ρ : J → Equiv.Perm B)
    (hs : ∀ i, ρ (s i) = e.permCongr (τ i)) (g : ℝ) (f : Equiv.Perm B → ℝ) :
    FSM.totf ρ g f = FSM.totf τ g (fun σ => f (e.permCongr σ)) := by
  unfold FSM.totf
  refine tsum_congr fun n => congrArg (fun a : ℝ => g^n / (n.factorial:ℝ) * a) ?_
  symm
  exact Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin n => s) _ _
    fun p => congrArg f (net_equiv e s τ ρ hs p).symm

end FTOD

end
