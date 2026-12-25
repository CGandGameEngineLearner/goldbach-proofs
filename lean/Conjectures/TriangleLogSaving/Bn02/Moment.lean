import Mathlib

noncomputable section
namespace BN02
open Finset
open scoped Classical

def probE {E : Type*} [Fintype E] (q : E → ℝ) (f : (E → Bool) → ℝ) : ℝ :=
  ∑ ω : E → Bool, (∏ e : E, if ω e then q e else 1 - q e) * f ω

def etaE {E : Type*} (q : E → ℝ) (e : E) (ω : E → Bool) : ℝ :=
  (if ω e then 1 else 0) - q e

lemma probE_nonneg {E : Type*} [Fintype E] {q : E → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {f : (E → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ probE q f := by
  refine Finset.sum_nonneg fun ω _ => mul_nonneg ?_ (hf ω)
  refine Finset.prod_nonneg fun e _ => ?_
  by_cases h : ω e = true
  · simp [h, (hq e).1]
  · simp [h]; linarith [(hq e).2]

lemma probE_mono {E : Type*} [Fintype E] {q : E → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {f g : (E → Bool) → ℝ} (hfg : ∀ ω, f ω ≤ g ω) : probE q f ≤ probE q g := by
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) ?_
  refine Finset.prod_nonneg fun e _ => ?_
  by_cases h : ω e = true
  · simp [h, (hq e).1]
  · simp [h]; linarith [(hq e).2]

lemma probE_add {E : Type*} [Fintype E] (q : E → ℝ) (f g : (E → Bool) → ℝ) :
    probE q (fun ω => f ω + g ω) = probE q f + probE q g := by
  simp only [probE, mul_add, Finset.sum_add_distrib]

lemma probE_const_mul {E : Type*} [Fintype E] (q : E → ℝ) (c : ℝ) (f : (E → Bool) → ℝ) :
    probE q (fun ω => c * f ω) = c * probE q f := by
  simp only [probE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

lemma probE_sum {E ι : Type*} [Fintype E] (q : E → ℝ) (s : Finset ι)
    (f : ι → (E → Bool) → ℝ) :
    probE q (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, probE q (f i) := by
  simp only [probE, Finset.mul_sum]
  exact Finset.sum_comm

lemma probE_prod_indep {E : Type*} [Fintype E] (q : E → ℝ) (g : E → Bool → ℝ) :
    probE q (fun ω => ∏ e : E, g e (ω e)) =
      ∏ e : E, (q e * g e true + (1 - q e) * g e false) := by
  have h1 : ∀ ω : E → Bool,
      (∏ e : E, if ω e then q e else 1 - q e) * (∏ e : E, g e (ω e)) =
      ∏ e : E, (if ω e then q e * g e true else (1 - q e) * g e false) := by
    intro ω
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    cases ω e <;> simp
  simp only [probE, h1]
  have h2 : ∏ e : E, (q e * g e true + (1 - q e) * g e false) =
      ∏ e : E, ∑ b : Bool, (if b then q e * g e true else (1 - q e) * g e false) := by
    refine Finset.prod_congr rfl fun e _ => by simp
  rw [h2, Fintype.prod_sum]

lemma probE_one {E : Type*} [Fintype E] (q : E → ℝ) : probE q (fun _ => 1) = 1 := by
  have h := probE_prod_indep q (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h]
  exact Finset.prod_eq_one fun e _ => by ring

lemma probE_exists_of_lt_one {E : Type*} [Fintype E] {q : E → ℝ}
    {P : (E → Bool) → Prop}
    (hlt : probE q (fun ω => if P ω then 1 else 0) < 1) : ∃ ω, ¬P ω := by
  by_contra hall
  push Not at hall
  have h1 : probE q (fun ω => if P ω then 1 else 0) = probE q (fun _ => 1) := by
    refine Finset.sum_congr rfl fun ω _ => by simp [hall ω]
  rw [h1, probE_one] at hlt
  exact lt_irrefl 1 hlt

lemma probE_markov {E : Type*} [Fintype E] {q : E → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {f : (E → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) :
    probE q (fun ω => if t ≤ f ω then 1 else 0) ≤ probE q f / t := by
  rw [le_div_iff₀ ht]
  calc probE q (fun ω => if t ≤ f ω then 1 else 0) * t
      = probE q (fun ω => t * (if t ≤ f ω then 1 else 0)) := by rw [probE_const_mul]; ring
    _ ≤ probE q f := probE_mono hq fun ω => by
        split_ifs with h
        · linarith
        · linarith [hf ω]

lemma probE_eta_pow_bound {E : Type*} [Fintype E] {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (a : E → ℕ) :
    |probE q (fun ω => ∏ e : E, etaE q e ω ^ a e)| ≤
      if (∃ e, a e = 1) then 0 else ∏ e ∈ Finset.univ.filter (fun e => 2 ≤ a e), q e := by
  have heq : probE q (fun ω => ∏ e : E, etaE q e ω ^ a e) =
      ∏ e : E, (q e * (1 - q e) ^ a e + (1 - q e) * (-q e) ^ a e) := by
    have := probE_prod_indep q (fun e b => ((if b then (1 : ℝ) else 0) - q e) ^ a e)
    simpa [etaE] using this
  rw [heq]
  split_ifs with h1
  · rcases h1 with ⟨e0, he0⟩
    have hz : q e0 * (1 - q e0) ^ a e0 + (1 - q e0) * (-q e0) ^ a e0 = 0 := by
      rw [he0]; ring
    rw [Finset.prod_eq_zero (Finset.mem_univ e0) hz, abs_zero]
  · rw [Finset.abs_prod]
    calc ∏ e : E, |q e * (1 - q e) ^ a e + (1 - q e) * (-q e) ^ a e|
        = ∏ e ∈ Finset.univ.filter (fun e => 2 ≤ a e),
            |q e * (1 - q e) ^ a e + (1 - q e) * (-q e) ^ a e| := by
          symm
          refine Finset.prod_subset (Finset.filter_subset _ _) fun e _ hne => ?_
          simp only [mem_filter, Finset.mem_univ, true_and, not_le] at hne
          have ha0 : a e = 0 := by
            by_contra h0; exact h1 ⟨e, by omega⟩
          simp only [ha0, pow_zero, mul_one]
          have : q e + (1 - q e) = 1 := by ring
          rw [this, abs_one]
      _ ≤ ∏ e ∈ Finset.univ.filter (fun e => 2 ≤ a e), q e := by
          gcongr with e he
          have ha2 : 2 ≤ a e := (Finset.mem_filter.mp he).2
          have ⟨h0, hle⟩ := hq e
          have h1q : 0 ≤ 1 - q e := by linarith
          calc |q e * (1 - q e) ^ a e + (1 - q e) * (-q e) ^ a e|
              ≤ |q e * (1 - q e) ^ a e| + |(1 - q e) * (-q e) ^ a e| := abs_add_le _ _
            _ = q e * (1 - q e) ^ a e + (1 - q e) * q e ^ a e := by
                rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1q, abs_pow, abs_pow,
                  abs_of_nonneg h1q, abs_neg, abs_of_nonneg h0]
            _ ≤ q e * (1 - q e) ^ 2 + (1 - q e) * q e ^ 2 := by
                refine add_le_add ?_ ?_
                · exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_of_le_one h1q (by linarith) ha2) h0
                · exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_of_le_one h0 hle ha2) h1q
            _ = q e * (1 - q e) := by ring
            _ ≤ q e := by nlinarith

lemma sum_prod_le_pow_div_fact {E : Type*} (S : Finset E) (q : E → ℝ) (hq : ∀ e, 0 ≤ q e) (s : ℕ) :
    ∑ U ∈ S.powersetCard s, ∏ e ∈ U, q e ≤ (∑ e ∈ S, q e) ^ s / (s.factorial : ℝ) := by
  have hfact : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  rw [le_div_iff₀ hfact]
  have hmul : (s.factorial : ℝ) * ∑ U ∈ S.powersetCard s, ∏ e ∈ U, q e =
      ∑ f ∈ (Fintype.piFinset (fun _ : Fin s => S)).filter Function.Injective,
        ∏ i : Fin s, q (f i) := by
    let T := (Fintype.piFinset (fun _ : Fin s => S)).filter Function.Injective
    have hfib : ∑ f ∈ T, ∏ i : Fin s, q (f i) =
        ∑ U ∈ S.powersetCard s, ∑ f ∈ T.filter (fun f => Finset.univ.image f = U),
          ∏ i : Fin s, q (f i) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext f
        simp only [mem_biUnion, mem_filter, mem_powersetCard]
        constructor
        · intro hf
          have hsub : Finset.univ.image f ⊆ S := by
            intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
            exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1 i
          have hcard : (Finset.univ.image f).card = s := by
            rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2,
              Finset.card_univ, Fintype.card_fin]
          exact ⟨Finset.univ.image f, ⟨hsub, hcard⟩, hf, rfl⟩
        · rintro ⟨_, _, hf, _⟩; exact hf
      · intro U1 _ U2 _ hne
        refine Finset.disjoint_left.mpr fun f h1 h2 => hne ?_
        rw [← (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hcardU : U.card = s := (Finset.mem_powersetCard.mp hU).2
    have hsubU : U ⊆ S := (Finset.mem_powersetCard.mp hU).1
    have hconst : ∀ f ∈ T.filter (fun f => Finset.univ.image f = U),
        ∏ i : Fin s, q (f i) = ∏ e ∈ U, q e := by
      intro f hf
      have hinj := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      have himg := (Finset.mem_filter.mp hf).2
      rw [← himg, Finset.prod_image (fun a _ b _ h => hinj h)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard_eq : (T.filter (fun f => Finset.univ.image f = U)).card = s.factorial := by
      have heq_equiv : (T.filter (fun f => Finset.univ.image f = U)).card =
          Fintype.card (Fin s ≃ U) := by
        refine Finset.card_bij
          (fun f hf => Equiv.ofBijective (fun i => ⟨f i, by
            rw [← (Finset.mem_filter.mp hf).2]
            exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩) ⟨by
              intro a b h
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2 (congrArg Subtype.val h),
            by
              rintro ⟨x, hx⟩
              rw [← (Finset.mem_filter.mp hf).2] at hx
              rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
              exact ⟨i, rfl⟩⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro f1 _ f2 _ heq
          funext i
          exact congrArg Subtype.val (Equiv.congr_fun heq i)
        · intro e _
          refine ⟨fun i => (e i).val, ?_, ?_⟩
          · simp only [T, mem_filter, Fintype.mem_piFinset]
            refine ⟨⟨fun i => hsubU (e i).prop, fun a b h => e.injective (Subtype.ext h)⟩, ?_⟩
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩; exact (e i).prop
            · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
          · ext i; rfl
      rw [heq_equiv]
      have hcard_sub : Fintype.card U = s := by simp [hcardU]
      let eqU : U ≃ Fin s := Fintype.equivFinOfCardEq hcard_sub
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin s)) eqU), Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast hcard_eq.symm
  rw [mul_comm] at hmul
  rw [hmul]
  calc ∑ f ∈ (Fintype.piFinset (fun _ : Fin s => S)).filter Function.Injective, ∏ i : Fin s, q (f i)
      ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin s => S), ∏ i : Fin s, q (f i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.prod_nonneg fun i _ => hq _)
    _ = (∑ e ∈ S, q e) ^ s := by
        have hpow : (∑ e ∈ S, q e) ^ s = ∏ _i : Fin s, ∑ e ∈ S, q e := by simp
        rw [hpow, Finset.prod_univ_sum]

lemma chaos_moment_bound {E : Type*} [Fintype E] {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (c : Finset E → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ J ∈ (Finset.univ : Finset E).powersetCard k, |c J| ≤ B) :
    probE q (fun ω =>
      (∑ J ∈ (Finset.univ : Finset E).powersetCard k,
        c J * ∏ e ∈ J, etaE q e ω) ^ (2 * m)) ≤
      B ^ (2 * m) * ∑ s ∈ Finset.Icc k (m * k),
        ((∑ e : E, q e) ^ s / (s.factorial : ℝ)) * ((s.choose k : ℝ) ^ (2 * m)) := by
  let P := (Finset.univ : Finset E).powersetCard k
  have hexpand : ∀ ω, (∑ J ∈ P, c J * ∏ e ∈ J, etaE q e ω) ^ (2 * m) =
      ∑ tuple : Fin (2 * m) → P,
        (∏ i : Fin (2 * m), c (tuple i).val) *
        (∏ e : E, etaE q e ω ^ ((Finset.univ.filter fun i : Fin (2 * m) => e ∈ (tuple i).val).card)) := by
    intro ω
    rw [Finset.sum_pow']
    have hbij : ∑ tuple ∈ (Finset.univ : Finset (Fin (2 * m) → Finset E)).filter
          (fun t => ∀ i, t i ∈ P), ∏ i : Fin (2 * m), (c (tuple i) * ∏ e ∈ tuple i, etaE q e ω) =
        ∑ tuple : Fin (2 * m) → P,
          ∏ i : Fin (2 * m), (c (tuple i).val * ∏ e ∈ (tuple i).val, etaE q e ω) := by
      refine Finset.sum_bij (fun t ht i => ⟨t i, (Finset.mem_filter.mp ht).2 i⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => funext fun i => congrArg Subtype.val (congrFun h i))
        (fun t _ => ⟨fun i => (t i).val, by simp [(fun i => (t i).prop)], by funext i; rfl⟩)
        (fun _ _ => rfl)
    rw [show ∑ tuple ∈ Fintype.piFinset (fun _ : Fin (2 * m) => P),
        ∏ i : Fin (2 * m), (c (tuple i) * ∏ e ∈ tuple i, etaE q e ω) =
        ∑ tuple ∈ (Finset.univ : Finset (Fin (2 * m) → Finset E)).filter
          (fun t => ∀ i, t i ∈ P), ∏ i : Fin (2 * m), (c (tuple i) * ∏ e ∈ tuple i, etaE q e ω) by
      congr 1; ext t; simp [Fintype.mem_piFinset]]
    rw [hbij]
    refine Finset.sum_congr rfl fun tuple _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    trans ∏ i : Fin (2 * m), ∏ e : E, if e ∈ (tuple i).val then etaE q e ω else 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_filter]
      congr 1; ext e; simp
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← Finset.prod_filter, Finset.prod_const]
  rw [show probE q (fun ω => (∑ J ∈ P, c J * ∏ e ∈ J, etaE q e ω) ^ (2 * m)) =
      ∑ tuple : Fin (2 * m) → P,
        (∏ i : Fin (2 * m), c (tuple i).val) *
        probE q (fun ω => ∏ e : E, etaE q e ω ^
          ((Finset.univ.filter fun i : Fin (2 * m) => e ∈ (tuple i).val).card)) by
    simp only [hexpand, probE_sum, probE_const_mul]]
  let mult (tuple : Fin (2 * m) → P) (e : E) : ℕ :=
    (Finset.univ.filter fun i : Fin (2 * m) => e ∈ (tuple i).val).card
  let supp (tuple : Fin (2 * m) → P) : Finset E :=
    Finset.univ.filter fun e => 2 ≤ mult tuple e
  let good : Finset (Fin (2 * m) → P) :=
    Finset.univ.filter fun tuple => ¬∃ e, mult tuple e = 1
  have h1 : ∑ tuple : Fin (2 * m) → P,
        (∏ i : Fin (2 * m), c (tuple i).val) *
        probE q (fun ω => ∏ e : E, etaE q e ω ^ mult tuple e) ≤
      B ^ (2 * m) * ∑ tuple ∈ good, ∏ e ∈ supp tuple, q e := by
    calc _ ≤ ∑ tuple : Fin (2 * m) → P,
          |∏ i : Fin (2 * m), c (tuple i).val| *
          |probE q (fun ω => ∏ e : E, etaE q e ω ^ mult tuple e)| := by
          refine Finset.sum_le_sum fun tuple _ => ?_
          exact (le_abs_self _).trans (by rw [abs_mul])
      _ ≤ ∑ tuple : Fin (2 * m) → P,
          B ^ (2 * m) * (if ¬∃ e, mult tuple e = 1 then ∏ e ∈ supp tuple, q e else 0) := by
          refine Finset.sum_le_sum fun tuple _ => ?_
          refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
          · rw [Finset.abs_prod]
            calc ∏ i : Fin (2 * m), |c (tuple i).val|
                ≤ ∏ _i : Fin (2 * m), B := by
                  gcongr with i _
                  exact hc (tuple i).val (tuple i).prop
              _ = B ^ (2 * m) := by simp
          · have hb := probE_eta_pow_bound hq (mult tuple)
            by_cases h1 : ∃ e, mult tuple e = 1
            · simp [h1] at hb ⊢; exact hb
            · simp [h1] at hb ⊢; exact hb
      _ = B ^ (2 * m) * ∑ tuple ∈ good, ∏ e ∈ supp tuple, q e := by
          rw [← Finset.mul_sum, Finset.sum_filter]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hcard_supp : ∀ tuple ∈ good, (supp tuple).card ∈ Finset.Icc k (m * k) := by
    intro tuple ht
    have hno1 : ¬∃ e, mult tuple e = 1 := (Finset.mem_filter.mp ht).2
    have hsum_mult : ∑ e : E, mult tuple e = 2 * m * k := by
      have : ∑ e : E, mult tuple e = ∑ i : Fin (2 * m), (tuple i).val.card := by
        simp only [mult, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        congr 1; ext e; simp
      rw [this]
      have hcardJ : ∀ i : Fin (2 * m), (tuple i).val.card = k :=
        fun i => (Finset.mem_powersetCard.mp (tuple i).prop).2
      simp [hcardJ]
    have hlow : k ≤ (supp tuple).card := by
      let i0 : Fin (2 * m) := ⟨0, by omega⟩
      have hsub : (tuple i0).val ⊆ supp tuple := by
        intro e he
        simp only [supp, mem_filter, Finset.mem_univ, true_and]
        have hpos : 1 ≤ mult tuple e :=
          Finset.card_pos.mpr ⟨i0, by simp [he]⟩
        by_contra hlt; exact hno1 ⟨e, by omega⟩
      have := Finset.card_le_card hsub
      rwa [(Finset.mem_powersetCard.mp (tuple i0).prop).2] at this
    have hhigh : (supp tuple).card ≤ m * k := by
      have h2le : 2 * (supp tuple).card ≤ ∑ e ∈ supp tuple, mult tuple e := by
        calc 2 * (supp tuple).card = ∑ _e ∈ supp tuple, 2 := by simp [mul_comm]
          _ ≤ ∑ e ∈ supp tuple, mult tuple e :=
            Finset.sum_le_sum fun e he => (Finset.mem_filter.mp he).2
      have hle_tot : ∑ e ∈ supp tuple, mult tuple e ≤ ∑ e : E, mult tuple e :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h2mk : 2 * m * k = 2 * (m * k) := by ring
      omega
    exact Finset.mem_Icc.mpr ⟨hlow, hhigh⟩
  have hgroup : ∑ tuple ∈ good, ∏ e ∈ supp tuple, q e ≤
      ∑ s ∈ Finset.Icc k (m * k),
        ∑ U ∈ (Finset.univ : Finset E).powersetCard s,
          ∑ _tuple ∈ good.filter (fun t => supp t = U), ∏ e ∈ U, q e := by
    have heq : ∑ tuple ∈ good, ∏ e ∈ supp tuple, q e =
        ∑ s ∈ Finset.Icc k (m * k),
          ∑ U ∈ (Finset.univ : Finset E).powersetCard s,
            ∑ tuple ∈ good.filter (fun t => supp t = U), ∏ e ∈ U, q e := by
      have hpart : ∀ s ∈ Finset.Icc k (m * k),
          ∑ U ∈ (Finset.univ : Finset E).powersetCard s,
            ∑ tuple ∈ good.filter (fun t => supp t = U), ∏ e ∈ U, q e =
          ∑ tuple ∈ good.filter (fun t => (supp t).card = s), ∏ e ∈ supp tuple, q e := by
        intro s _
        have heq_in : ∀ U ∈ (Finset.univ : Finset E).powersetCard s,
            ∑ tuple ∈ good.filter (fun t => supp t = U), ∏ e ∈ U, q e =
            ∑ tuple ∈ good.filter (fun t => supp t = U), ∏ e ∈ supp tuple, q e := fun U _ =>
          Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
        rw [Finset.sum_congr rfl heq_in, ← Finset.sum_biUnion]
        · congr 1; ext t
          simp only [mem_biUnion, mem_filter, mem_powersetCard]
          constructor
          · rintro ⟨U, ⟨_, hUc⟩, ht, rfl⟩; exact ⟨ht, hUc⟩
          · rintro ⟨ht, hc⟩; exact ⟨supp t, ⟨Finset.subset_univ _, hc⟩, ht, rfl⟩
        · intro U1 _ U2 _ hne
          refine Finset.disjoint_left.mpr fun t h1 h2 => hne ?_
          rw [← (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      rw [Finset.sum_congr rfl hpart, ← Finset.sum_biUnion]
      · congr 1; ext t
        simp only [mem_biUnion, mem_filter]
        constructor
        · intro ht; exact ⟨(supp t).card, hcard_supp t ht, ht, rfl⟩
        · rintro ⟨_, _, ht, _⟩; exact ht
      · intro s1 _ s2 _ hne
        refine Finset.disjoint_left.mpr fun t h1 h2 => hne ?_
        rw [← (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    exact heq.le
  refine hgroup.trans ?_
  refine Finset.sum_le_sum fun s _ => ?_
  calc ∑ U ∈ (Finset.univ : Finset E).powersetCard s,
        ∑ _tuple ∈ good.filter (fun t => supp t = U), ∏ e ∈ U, q e
      ≤ ∑ U ∈ (Finset.univ : Finset E).powersetCard s,
          ((s.choose k : ℝ) ^ (2 * m)) * ∏ e ∈ U, q e := by
        refine Finset.sum_le_sum fun U hU => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun e _ => (hq e).1)
        have hsub : ∀ tuple ∈ good.filter (fun t => supp t = U),
            ∀ i : Fin (2 * m), (tuple i).val ⊆ U := by
          intro tuple ht i e he
          have hno1 : ¬∃ e, mult tuple e = 1 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
          have hsup : supp tuple = U := (Finset.mem_filter.mp ht).2
          rw [← hsup]
          simp only [supp, mem_filter, Finset.mem_univ, true_and]
          have hpos : 1 ≤ mult tuple e := Finset.card_pos.mpr ⟨i, by simp [he]⟩
          by_contra hlt; exact hno1 ⟨e, by omega⟩
        have hcard_le : (good.filter (fun t => supp t = U)).card ≤ s.choose k ^ (2 * m) := by
          have hcardU : U.card = s := (Finset.mem_powersetCard.mp hU).2
          let Q := U.powersetCard k
          have hcardQ : Q.card = s.choose k := by simp [Q, hcardU]
          have hcard_fn : (Fintype.piFinset (fun _ : Fin (2 * m) => Q)).card = s.choose k ^ (2 * m) := by
            simp [hcardQ]
          rw [← hcard_fn]
          refine Finset.card_le_card_of_injOn (fun t i => (t i).val) ?_ ?_
          · intro t ht
            change (fun i => (t i).val) ∈ Fintype.piFinset (fun _ : Fin (2 * m) => Q)
            rw [Fintype.mem_piFinset]
            intro i
            exact Finset.mem_powersetCard.mpr ⟨hsub t ht i, (Finset.mem_powersetCard.mp (t i).prop).2⟩
          · intro t1 _ t2 _ heq
            funext i; exact Subtype.ext (congrFun heq i)
        exact_mod_cast hcard_le
    _ = (∑ U ∈ (Finset.univ : Finset E).powersetCard s, ∏ e ∈ U, q e) * ((s.choose k : ℝ) ^ (2 * m)) := by
        rw [← Finset.mul_sum, mul_comm]
    _ ≤ ((∑ e : E, q e) ^ s / (s.factorial : ℝ)) * ((s.choose k : ℝ) ^ (2 * m)) :=
        mul_le_mul_of_nonneg_right (sum_prod_le_pow_div_fact Finset.univ q (fun e => (hq e).1) s)
          (by positivity)

lemma probE_chernoff_lower {E : Type*} [Fintype E] {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (S : Finset E) {t : ℝ} :
    probE q (fun ω => if (∑ e ∈ S, if ω e then (1 : ℝ) else 0) ≤ t then 1 else 0) ≤
      Real.exp (t - (1 - Real.exp (-1)) * ∑ e ∈ S, q e) := by
  have hle := probE_markov hq
    (f := fun ω => Real.exp (-(∑ e ∈ S, if ω e then (1 : ℝ) else 0)))
    (fun _ => (Real.exp_pos _).le) (t := Real.exp (-t)) (Real.exp_pos _)
  have hmono : probE q (fun ω => if (∑ e ∈ S, if ω e then (1 : ℝ) else 0) ≤ t then 1 else 0) ≤
      probE q (fun ω => if Real.exp (-t) ≤ Real.exp (-(∑ e ∈ S, if ω e then (1 : ℝ) else 0)) then 1 else 0) :=
    probE_mono hq fun ω => by
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (Real.exp_le_exp.mpr (by linarith))
      · norm_num
      · exact le_rfl
  refine (hmono.trans hle).trans ?_
  have hmgf : probE q (fun ω => Real.exp (-(∑ e ∈ S, if ω e then (1 : ℝ) else 0))) =
      ∏ e ∈ S, (1 - q e * (1 - Real.exp (-1))) := by
    have hprod : ∀ ω : E → Bool,
        Real.exp (-(∑ e ∈ S, if ω e then (1 : ℝ) else 0)) =
        ∏ e : E, if e ∈ S then (if ω e then Real.exp (-1) else 1) else 1 := by
      intro ω
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      symm
      rw [← Finset.prod_filter]
      have hf : Finset.univ.filter (fun e => e ∈ S) = S := by ext e; simp
      rw [hf]
      refine Finset.prod_congr rfl fun e _ => ?_
      cases ω e <;> simp
    simp only [hprod]
    rw [probE_prod_indep q (fun e b => if e ∈ S then (if b then Real.exp (-1) else 1) else 1)]
    have heq_f : ∀ e : E,
        q e * (if e ∈ S then if true = true then Real.exp (-1) else 1 else 1) +
        (1 - q e) * (if e ∈ S then if false = true then Real.exp (-1) else 1 else 1) =
        if e ∈ S then 1 - q e * (1 - Real.exp (-1)) else 1 := by
      intro e; by_cases h : e ∈ S <;> simp [h] <;> ring
    rw [Finset.prod_congr rfl (fun e _ => heq_f e), Finset.prod_ite_mem, Finset.univ_inter]
  rw [hmgf, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  calc (∏ e ∈ S, (1 - q e * (1 - Real.exp (-1)))) * Real.exp t
      ≤ (∏ e ∈ S, Real.exp (-(q e * (1 - Real.exp (-1))))) * Real.exp t := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hple : ∀ (T : Finset E),
            ∏ e ∈ T, (1 - q e * (1 - Real.exp (-1))) ≤
            ∏ e ∈ T, Real.exp (-(q e * (1 - Real.exp (-1)))) := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp
          | @insert e T he ih =>
            rw [Finset.prod_insert he, Finset.prod_insert he]
            have h0 : 0 ≤ 1 - q e * (1 - Real.exp (-1)) := by
              have hle1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
              have hpos : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
              nlinarith [(hq e).1, (hq e).2]
            have hle : 1 - q e * (1 - Real.exp (-1)) ≤ Real.exp (-(q e * (1 - Real.exp (-1)))) := by
              linarith [Real.add_one_le_exp (-(q e * (1 - Real.exp (-1))))]
            exact mul_le_mul hle ih
              (Finset.prod_nonneg fun x _ => by
                have hle1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
                have hpos : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
                nlinarith [(hq x).1, (hq x).2])
              (Real.exp_pos _).le
        exact hple S
    _ = Real.exp (t - (1 - Real.exp (-1)) * ∑ e ∈ S, q e) := by
        rw [← Real.exp_sum, ← Real.exp_add, Finset.sum_neg_distrib, ← Finset.sum_mul]
        congr 1; ring

lemma probE_chebyshev {E : Type*} [Fintype E] {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (w : E → ℝ) {t : ℝ} (ht : 0 < t) :
    probE q (fun ω => if t ≤ |∑ e : E, w e * etaE q e ω| then 1 else 0) ≤
      (∑ e : E, q e * w e ^ 2) / t ^ 2 := by
  have hle := probE_markov hq
    (f := fun ω => (∑ e : E, w e * etaE q e ω) ^ 2)
    (fun _ => sq_nonneg _) (t := t ^ 2) (by positivity)
  have hmono : probE q (fun ω => if t ≤ |∑ e : E, w e * etaE q e ω| then 1 else 0) ≤
      probE q (fun ω => if t ^ 2 ≤ (∑ e : E, w e * etaE q e ω) ^ 2 then 1 else 0) :=
    probE_mono hq fun ω => by
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        have := sq_le_sq' (by linarith) h1
        simpa [sq_abs] using this
      · norm_num
      · exact le_rfl
  refine (hmono.trans hle).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hvar : probE q (fun ω => (∑ e : E, w e * etaE q e ω) ^ 2) =
      ∑ e : E, w e ^ 2 * (q e * (1 - q e)) := by
    have hexp : ∀ ω, (∑ e : E, w e * etaE q e ω) ^ 2 =
        ∑ e1 : E, ∑ e2 : E, (w e1 * w e2) * (etaE q e1 ω * etaE q e2 ω) := by
      intro ω
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e2 _ => by ring
    simp only [hexp, probE_sum, probE_const_mul]
    refine Finset.sum_congr rfl fun e1 _ => ?_
    rw [Finset.sum_eq_single e1]
    · have hsq : probE q (fun ω => etaE q e1 ω * etaE q e1 ω) = q e1 * (1 - q e1) := by
        have hval := probE_prod_indep q (fun e b => if e = e1 then ((if b then (1 : ℝ) else 0) - q e) ^ 2 else 1)
        have hfun : (fun ω => etaE q e1 ω * etaE q e1 ω) =
            (fun ω => ∏ e : E, if e = e1 then ((if ω e then (1 : ℝ) else 0) - q e) ^ 2 else 1) := by
          funext ω
          rw [Finset.prod_ite_eq']
          simp [etaE, sq]
        rw [hfun, hval]
        trans ∏ e : E, if e = e1 then q e * (1 - q e) else 1
        · refine Finset.prod_congr rfl fun e _ => ?_
          by_cases h : e = e1 <;> simp [h]; ring
        · rw [Finset.prod_ite_eq']; simp
      rw [hsq]; ring
    · intro e2 _ hne
      have hfun : (fun ω => etaE q e1 ω * etaE q e2 ω) =
          (fun ω => ∏ e : E, etaE q e ω ^ (if e = e1 then 1 else if e = e2 then 1 else 0)) := by
        funext ω
        have : ∏ e : E, etaE q e ω ^ (if e = e1 then 1 else if e = e2 then 1 else 0) =
            ∏ e ∈ ({e1, e2} : Finset E), etaE q e ω := by
          calc ∏ e : E, etaE q e ω ^ (if e = e1 then 1 else if e = e2 then 1 else 0)
              = ∏ e ∈ ({e1, e2} : Finset E), etaE q e ω ^ (if e = e1 then 1 else if e = e2 then 1 else 0) := by
                symm
                refine Finset.prod_subset (Finset.subset_univ _) fun e _ hnm => ?_
                have hne1 : e ≠ e1 := fun h => hnm (by simp [h])
                have hne2 : e ≠ e2 := fun h => hnm (by simp [h])
                simp [hne1, hne2]
            _ = ∏ e ∈ ({e1, e2} : Finset E), etaE q e ω := by
                refine Finset.prod_congr rfl fun e he => ?_
                rcases Finset.mem_insert.mp he with rfl | he'
                · simp
                · rw [Finset.mem_singleton.mp he']; simp [hne]
        rw [this, Finset.prod_pair hne.symm]
      have hb := probE_eta_pow_bound hq (fun e => if e = e1 then 1 else if e = e2 then 1 else 0)
      rw [hfun]
      have hz : ∃ e : E, (if e = e1 then 1 else if e = e2 then 1 else 0) = 1 := ⟨e1, by simp⟩
      simp only [hz, ↓reduceIte, abs_nonpos_iff] at hb
      rw [hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ e1) h
  rw [hvar]
  refine Finset.sum_le_sum fun e _ => ?_
  have h1 : 0 ≤ q e * w e ^ 2 := mul_nonneg (hq e).1 (sq_nonneg _)
  nlinarith [(hq e).1, (hq e).2]

end BN02
end
