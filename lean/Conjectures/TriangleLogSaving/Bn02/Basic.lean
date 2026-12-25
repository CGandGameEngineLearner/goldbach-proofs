import Mathlib

noncomputable section
namespace BN02
open Finset MeasureTheory Filter Topology Set
open scoped Classical

def d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card

def A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)

def J : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)

def F : (ℕ → Bool) → ℂ → ℂ := fun P s =>
  s+s*(s-1)*(∫ x in Set.Ici (1:ℝ), J P s x)

def Z : ℂ → ℂ := fun s => if s = 1 then 1 else (s-1)*riemannZeta s

def L : (ℕ → Bool) → ℕ → ℝ := fun (P : ℕ → Bool) (n : ℕ) =>
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0

def delta : (ℕ → Bool) → ℕ → ℝ := fun P n => L P n - (ArithmeticFunction.vonMangoldt n : ℝ)

def TV : (ℕ → Bool) → ℕ → ℝ := fun P (N : ℕ) => ∑ n ∈ Finset.Icc 1 N, |delta P n|

def regular : (ℕ → Bool) → ℝ → ℝ → Prop := fun (P : ℕ → Bool) (θ C : ℝ) =>
  0 < θ ∧ 0 < C ∧ (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ C*x^θ) ∧
    ∀ s : ℂ, θ < s.re → MeasureTheory.IntegrableOn (J P s) (Set.Ici (1:ℝ)) ∧
      AnalyticAt ℂ (F P) s ∧ AnalyticAt ℂ Z s

def eqOrd : (ℕ → Bool) → ℂ → Prop := fun P (s : ℂ) =>
  analyticOrderAt (F P) s = analyticOrderAt Z s

def same : (ℕ → Bool) → ℝ → Prop := fun P (θ : ℝ) =>
  ∀ s : ℂ, θ < s.re → eqOrd P s

def Bn02Statement : Prop :=
  ∃ (P : ℕ → Bool) (C : ℝ), regular P (1/5) C ∧ same P (1/5) ∧
    ∀ ε : ℝ, 0 < ε → ε < 2/5 → ∀ M : ℕ, ∃ N : ℕ,
      2 ≤ N ∧ M ≤ N ∧ (N : ℝ) ^ ((2:ℝ)/5 - ε) ≤ TV P N

def muAF (m : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else if n = 1 then 1 else if n = m then -1 else 0, by simp⟩

def geoAF (m : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≠ 0 ∧ ∃ k : ℕ, m ^ k = n then 1 else 0, by simp⟩

lemma muAF_apply (m n : ℕ) (hn : n ≠ 0) :
    muAF m n = if n = 1 then 1 else if n = m then -1 else 0 := by
  change (if n = 0 then (0 : ℝ) else if n = 1 then 1 else if n = m then -1 else 0) = _
  simp [hn]

lemma geoAF_apply (m n : ℕ) :
    geoAF m n = if n ≠ 0 ∧ ∃ k : ℕ, m ^ k = n then 1 else 0 := rfl

lemma geoAF_mul_muAF {m : ℕ} (hm : 2 ≤ m) : geoAF m * muAF m = 1 := by
  ext n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply]
  by_cases hn : n = 0
  · subst hn; simp
  have hsum : ∑ x ∈ n.divisorsAntidiagonal, geoAF m x.1 * muAF m x.2 =
      (if 1 ∣ n then geoAF m n else 0) + (if m ∣ n then -(geoAF m (n / m)) else 0) := by
    have hsplit : ∀ x ∈ n.divisorsAntidiagonal,
        geoAF m x.1 * muAF m x.2 =
          (if x.2 = 1 then geoAF m x.1 else 0) + (if x.2 = m then -(geoAF m x.1) else 0) := by
      intro x hx
      have hx2 : x.2 ≠ 0 := by
        rw [Nat.mem_divisorsAntidiagonal] at hx
        intro h0; exact hn (by rw [← hx.1, h0, mul_zero])
      rw [muAF_apply m x.2 hx2]
      have hm1 : m ≠ 1 := by omega
      by_cases h1 : x.2 = 1
      · simp [h1, hm1.symm]
      · by_cases h2 : x.2 = m
        · simp [h2, hm1]
        · simp [h1, h2]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_ite]
      have hcard : (n.divisorsAntidiagonal.filter (fun x => x.2 = 1)) = {(n, 1)} := by
        ext ⟨a, b⟩
        simp only [Nat.mem_divisorsAntidiagonal, mem_filter, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hab, _⟩, rfl⟩; exact ⟨by simpa using hab, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨⟨by simp, hn⟩, rfl⟩
      simp [hcard]
    · rw [Finset.sum_ite]
      by_cases hd : m ∣ n
      · have hcard : (n.divisorsAntidiagonal.filter (fun x => x.2 = m)) = {(n / m, m)} := by
          ext ⟨a, b⟩
          simp only [Nat.mem_divisorsAntidiagonal, mem_filter, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hab, _⟩, rfl⟩
            exact ⟨(Nat.div_eq_of_eq_mul_left (by omega : 0 < b) hab.symm).symm, rfl⟩
          · rintro ⟨rfl, rfl⟩
            exact ⟨⟨Nat.div_mul_cancel hd, hn⟩, rfl⟩
        simp [hcard, hd]
      · have hcard : (n.divisorsAntidiagonal.filter (fun x => x.2 = m)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ⟨a, b⟩ hab hb
          rw [Nat.mem_divisorsAntidiagonal] at hab
          exact hd ⟨a, by rw [← hab.1, hb, mul_comm]⟩
        simp [hcard, hd]
  rw [hsum]
  by_cases hn1 : n = 1
  · subst hn1
    have hnd : ¬(m ∣ 1) := by
      intro h; have := Nat.le_of_dvd (by norm_num) h; omega
    simp [hnd, geoAF_apply]
  · simp only [hn1, ↓reduceIte, one_dvd]
    by_cases hd : m ∣ n
    · simp only [hd, ↓reduceIte]
      have hdiv0 : n / m ≠ 0 := by
        intro h0
        have := Nat.div_mul_cancel hd
        rw [h0, zero_mul] at this
        exact hn this.symm
      have heq : (∃ k : ℕ, m ^ k = n) ↔ (∃ k : ℕ, m ^ k = n / m) := by
        constructor
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk; exact absurd hk.symm hn1
          | succ k =>
            refine ⟨k, ?_⟩
            have : m ^ k * m = n := by simpa [pow_succ] using hk
            exact Nat.div_eq_of_eq_mul_left (by omega) this.symm |>.symm
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, by rw [pow_succ, hk, Nat.div_mul_cancel hd]⟩
      simp only [geoAF_apply, hn, hdiv0, ne_eq, not_false_eq_true, true_and]
      by_cases hpow : ∃ k : ℕ, m ^ k = n
      · simp [hpow, heq.mp hpow]
      · simp [hpow, mt heq.mpr hpow]
    · simp only [hd, ↓reduceIte, add_zero, geoAF_apply, hn, ne_eq, not_false_eq_true, true_and]
      have hnpow : ¬∃ k : ℕ, m ^ k = n := by
        rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk; exact hn1 hk.symm
        | succ k => exact hd ⟨m ^ k, by rw [← hk, pow_succ, mul_comm]⟩
      simp [hnpow]

lemma muAF_mul_geoAF {m : ℕ} (hm : 2 ≤ m) : muAF m * geoAF m = 1 := by
  rw [mul_comm]; exact geoAF_mul_muAF hm

private def countsFin (S : Finset ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else
  ((S.pi fun _ => Finset.range (n + 1)).filter fun e =>
    ∏ m ∈ S.attach, m.val ^ e m.val m.prop = n).card

private def countsFinAF (S : Finset ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => (countsFin S n : ℝ), by simp [countsFin]⟩

private lemma pow_le_of_prod_eq {S : Finset ℕ} (hS : ∀ m ∈ S, 2 ≤ m) {e : ℕ → ℕ} {n : ℕ}
    (hn : 0 < n) (hprod : ∏ m ∈ S, m ^ e m = n) {m : ℕ} (hm : m ∈ S) :
    e m < n + 1 := by
  have hdvd : m ^ e m ∣ n := hprod ▸ Finset.dvd_prod_of_mem (fun x => x ^ e x) hm
  have hle : m ^ e m ≤ n := Nat.le_of_dvd hn hdvd
  have h2 : 2 ^ e m ≤ m ^ e m := Nat.pow_le_pow_left (hS m hm) _
  have hlt : e m < 2 ^ e m := Nat.lt_two_pow_self
  omega

private lemma countsFin_empty : countsFinAF ∅ = 1 := by
  ext n
  rw [countsFinAF, ArithmeticFunction.one_apply]
  change (countsFin ∅ n : ℝ) = _
  by_cases hn : n = 0
  · simp [countsFin, hn]
  · by_cases h1 : n = 1
    · subst h1
      simp [countsFin]
    · simp only [countsFin, hn, ↓reduceIte, h1]
      have hemp : ((Finset.pi (∅ : Finset ℕ) fun _ => Finset.range (n + 1)).filter fun e =>
          ∏ m ∈ (∅ : Finset ℕ).attach, m.val ^ e m.val m.prop = n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro _ _ h
        simp only [Finset.attach_empty, Finset.prod_empty] at h
        exact h1 h.symm
      rw [hemp]; simp

private lemma countsFin_insert {m : ℕ} {S : Finset ℕ} (hm : 2 ≤ m) (hS : ∀ x ∈ S, 2 ≤ x)
    (hmS : m ∉ S) : countsFinAF (insert m S) = countsFinAF S * geoAF m := by
  ext n
  rw [ArithmeticFunction.mul_apply]
  by_cases hn : n = 0
  · subst hn; simp [countsFinAF, countsFin]
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  change (countsFin (insert m S) n : ℝ) = _
  have hR : ∑ x ∈ n.divisorsAntidiagonal, countsFinAF S x.1 * geoAF m x.2 =
      ((Finset.range (n + 1)).filter (fun k => m ^ k ∣ n)).sum
        (fun k => (countsFin S (n / m ^ k) : ℝ)) := by
    let T := (Finset.range (n + 1)).filter (fun k => m ^ k ∣ n)
    have hfilt : ∑ x ∈ n.divisorsAntidiagonal, countsFinAF S x.1 * geoAF m x.2 =
        ∑ x ∈ n.divisorsAntidiagonal.filter (fun x => ∃ k, m ^ k = x.2),
          (countsFin S x.1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx2 : x.2 ≠ 0 := by
        rw [Nat.mem_divisorsAntidiagonal] at hx
        intro h0; exact hx.2 (by rw [← hx.1, h0, mul_zero])
      simp [geoAF_apply, hx2, countsFinAF]
    rw [hfilt]
    refine (Finset.sum_nbij (fun k => (n / m ^ k, m ^ k)) ?_ ?_ ?_ ?_).symm
    · intro k hk
      simp only [mem_filter, Finset.mem_range] at hk
      rw [mem_filter, Nat.mem_divisorsAntidiagonal]
      exact ⟨⟨Nat.div_mul_cancel hk.2, hn⟩, ⟨k, rfl⟩⟩
    · intro k1 _ k2 _ heq
      have hpow : m ^ k1 = m ^ k2 := congrArg Prod.snd heq
      exact Nat.pow_right_injective (by omega : 1 < m) hpow
    · intro ⟨a, b⟩ hab
      rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hab
      rcases hab.2 with ⟨k, rfl⟩
      refine ⟨k, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨a, by rw [← hab.1.1, mul_comm]⟩⟩
        have hle : m ^ k ≤ n := Nat.le_of_dvd hn0 ⟨a, by rw [← hab.1.1, mul_comm]⟩
        have h2 : 2 ^ k ≤ m ^ k := Nat.pow_le_pow_left hm _
        have hlt : k < 2 ^ k := Nat.lt_two_pow_self
        omega
      · ext
        · exact Nat.div_eq_of_eq_mul_left (Nat.pow_pos (by omega)) hab.1.1.symm
        · rfl
    · intro k _
      rfl
  rw [hR]
  norm_cast
  unfold countsFin
  simp only [hn, ↓reduceIte]
  rw [show (∑ x ∈ Finset.range (n + 1) with m ^ x ∣ n,
      if n / m ^ x = 0 then 0
      else #({e ∈ S.pi fun _ => Finset.range (n / m ^ x + 1) | ∏ m_1 ∈ S.attach, m_1.val ^ e m_1.val m_1.prop = n / m ^ x})) =
      ∑ x ∈ Finset.range (n + 1) with m ^ x ∣ n,
        #({e ∈ S.pi fun _ => Finset.range (n / m ^ x + 1) | ∏ m_1 ∈ S.attach, m_1.val ^ e m_1.val m_1.prop = n / m ^ x}) by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hdvd := (Finset.mem_filter.mp hk).2
    have hdiv0 : n / m ^ k ≠ 0 := fun h0 => hn (by have := Nat.div_mul_cancel hdvd; rw [h0, zero_mul] at this; exact this.symm)
    simp [hdiv0]]
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun f _ => ⟨f m (Finset.mem_insert_self m S), fun x hx => f x (Finset.mem_insert_of_mem hx)⟩)
    ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, Finset.mem_pi, Finset.mem_range] at hf
    have hprod_split : m ^ f m (Finset.mem_insert_self m S) *
        ∏ x ∈ S.attach, x.val ^ f x.val (Finset.mem_insert_of_mem x.prop) = n := by
      have h1 : ∏ x ∈ (insert m S).attach, x.val ^ f x.val x.prop =
          m ^ f m (Finset.mem_insert_self m S) *
          ∏ x ∈ S.attach, x.val ^ f x.val (Finset.mem_insert_of_mem x.prop) := by
        rw [Finset.attach_insert, Finset.prod_insert]
        · congr 1
          rw [Finset.prod_image]
          intro a _ b _ h
          exact Subtype.ext (congrArg (fun x : {y // y ∈ insert m S} => x.val) h)
        · intro hmem
          simp only [Finset.mem_image, Finset.mem_attach, true_and] at hmem
          rcases hmem with ⟨⟨a, ha⟩, heq⟩
          have : a = m := congrArg Subtype.val heq
          exact hmS (this ▸ ha)
      rw [← h1, hf.2]
    have hdvd : m ^ f m (Finset.mem_insert_self m S) ∣ n := ⟨_, hprod_split.symm⟩
    have hdiv0 : n / m ^ f m (Finset.mem_insert_self m S) ≠ 0 := by
      intro h0
      have := Nat.div_mul_cancel hdvd
      rw [h0, zero_mul] at this
      exact hn this.symm
    simp only [Finset.mem_sigma, mem_filter, Finset.mem_range, Finset.mem_pi]
    refine ⟨⟨hf.1 m (Finset.mem_insert_self m S), hdvd⟩, ?_⟩
    exact ⟨fun x hx => by
      have hprod_rest : ∏ y ∈ S.attach, y.val ^ f y.val (Finset.mem_insert_of_mem y.prop) =
          n / m ^ f m (Finset.mem_insert_self m S) :=
        (Nat.div_eq_of_eq_mul_right (Nat.pow_pos (by omega)) hprod_split.symm).symm
      let g : ℕ → ℕ := fun y => if hy : y ∈ S then f y (Finset.mem_insert_of_mem hy) else 0
      have hpg : ∏ y ∈ S, y ^ g y = n / m ^ f m (Finset.mem_insert_self m S) := by
        rw [← hprod_rest, ← Finset.prod_attach S]
        refine Finset.prod_congr rfl fun y _ => by simp [g, y.prop]
      have := pow_le_of_prod_eq hS (Nat.pos_of_ne_zero hdiv0) hpg hx
      simpa [g, hx] using this,
      (Nat.div_eq_of_eq_mul_right (Nat.pow_pos (by omega)) hprod_split.symm).symm⟩
  · intro f1 _ f2 _ heq
    have hk : f1 m (Finset.mem_insert_self m S) = f2 m (Finset.mem_insert_self m S) :=
      congrArg Sigma.fst heq
    have hrest : (fun x hx => f1 x (Finset.mem_insert_of_mem hx)) =
        (fun x hx => f2 x (Finset.mem_insert_of_mem hx)) :=
      eq_of_heq (Sigma.mk.inj heq).2
    funext x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact hk
    · exact congrFun (congrFun hrest x) hxS
  · intro ⟨k, g⟩ hkg
    simp only [Finset.mem_sigma, mem_filter, Finset.mem_range, Finset.mem_pi] at hkg
    rcases hkg with ⟨⟨hk_lt, hdvd⟩, hg⟩
    have hdiv0 : n / m ^ k ≠ 0 := by
      intro h0
      have := Nat.div_mul_cancel hdvd
      rw [h0, zero_mul] at this
      exact hn this.symm
    let f : ∀ a ∈ insert m S, ℕ := fun a ha =>
      if h : a = m then k else g a (by rcases Finset.mem_insert.mp ha with rfl | hS'; exact absurd rfl h; exact hS')
    refine ⟨f, ?_, ?_⟩
    · simp only [mem_filter, Finset.mem_pi, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · intro a ha
        by_cases h : a = m
        · simp [f, h, hk_lt]
        · have haS : a ∈ S := by rcases Finset.mem_insert.mp ha with rfl | hS'; exact absurd rfl h; exact hS'
          have hlt := hg.1 a haS
          have hle : n / m ^ k ≤ n := Nat.div_le_self _ _
          simp only [f, h, ↓reduceDIte]
          omega
      · rw [Finset.attach_insert, Finset.prod_insert]
        · have hrest : ∏ x ∈ S.attach.image (fun x : {y // y ∈ S} => (⟨x.val, Finset.mem_insert_of_mem x.prop⟩ : {y // y ∈ insert m S})),
              x.val ^ f x.val x.prop = ∏ x ∈ S.attach, x.val ^ g x.val x.prop := by
            rw [Finset.prod_image]
            · refine Finset.prod_congr rfl fun x _ => ?_
              have hne : x.val ≠ m := fun h => hmS (h ▸ x.prop)
              simp [f, hne]
            · intro a _ b _ h
              exact Subtype.ext (congrArg (fun z : {y // y ∈ insert m S} => z.val) h)
          rw [hrest, hg.2]
          simp only [f, ↓reduceDIte]
          exact Nat.mul_div_cancel' hdvd
        · intro hmem
          simp only [Finset.mem_image, Finset.mem_attach, true_and] at hmem
          rcases hmem with ⟨⟨a, ha⟩, heq⟩
          have ham : a = m := congrArg (fun z : {y // y ∈ insert m S} => z.val) heq
          exact hmS (ham ▸ ha)
    · ext
      · simp [f]
      · refine heq_of_eq ?_
        funext x hx
        have hne : x ≠ m := fun h => hmS (h ▸ hx)
        simp [f, hne]

private lemma countsFin_eq_prod {S : Finset ℕ} (hS : ∀ m ∈ S, 2 ≤ m) :
    countsFinAF S = ∏ m ∈ S, geoAF m := by
  induction S using Finset.induction_on with
  | empty => simpa using countsFin_empty
  | @insert m S hmS ih =>
    have hm : 2 ≤ m := hS m (Finset.mem_insert_self m S)
    have hS' : ∀ x ∈ S, 2 ≤ x := fun x hx => hS x (Finset.mem_insert_of_mem hx)
    rw [countsFin_insert hm hS' hmS, ih hS', Finset.prod_insert hmS, mul_comm]

private lemma countsFin_eq_d (P : ℕ → Bool) {X n : ℕ} (hnX : n ≤ X) :
    d P n = countsFin ((Finset.Icc 2 X).filter (fun m => P m = true)) n := by
  by_cases hn : n = 0
  · subst hn; simp [d, countsFin]
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  unfold d countsFin
  simp only [hn, ↓reduceIte]
  let S := (Finset.Icc 2 X).filter (fun m => P m = true)
  refine Finset.card_bij
    (fun f _ m _ => if h : 2 ≤ m ∧ m ≤ n then (f ⟨m - 2, by omega⟩).val else 0) ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, Finset.mem_univ, true_and] at hf
    simp only [mem_filter, Finset.mem_pi, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · intro m _
      by_cases h : 2 ≤ m ∧ m ≤ n
      · simp only [h, ↓reduceDIte]
        exact (f ⟨m - 2, by omega⟩).isLt
      · simp [h]
    · have hprod_f : ∏ m ∈ S, m ^ (if h : 2 ≤ m ∧ m ≤ n then (f ⟨m - 2, by omega⟩).val else 0) =
          ∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val := by
        have hsub : S.filter (fun m => m ≤ n ∧ P m = true) =
            ((Finset.univ : Finset (Fin (n - 1))).filter (fun i => P (i.val + 2) = true)).image
              (fun i => i.val + 2) := by
          ext m
          simp only [S, mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨⟨h2, _⟩, hP⟩, hle, _⟩
            exact ⟨⟨m - 2, by omega⟩, by simpa [show m - 2 + 2 = m by omega] using hP, by dsimp; omega⟩
          · rintro ⟨i, hP, rfl⟩
            exact ⟨⟨⟨by omega, by omega⟩, hP⟩, by omega, hP⟩
        have h1 : ∏ m ∈ S, m ^ (if h : 2 ≤ m ∧ m ≤ n then (f ⟨m - 2, by omega⟩).val else 0) =
            ∏ m ∈ S.filter (fun m => m ≤ n ∧ P m = true),
              m ^ (if h : 2 ≤ m ∧ m ≤ n then (f ⟨m - 2, by omega⟩).val else 0) := by
          symm
          refine Finset.prod_subset (Finset.filter_subset _ _) ?_
          intro m hm hnm
          simp only [S, mem_filter, Finset.mem_Icc] at hm hnm
          have hgt : ¬(m ≤ n) := fun hle => hnm ⟨hm, hle, hm.2⟩
          simp [hgt]
        have h2 : ∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val =
            ∏ i ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun i => P (i.val + 2) = true),
              (i.val + 2) ^ (f i).val := by
          symm
          refine Finset.prod_subset (Finset.filter_subset _ _) ?_
          intro i _ hni
          simp only [mem_filter, Finset.mem_univ, true_and] at hni
          have hz : (f i).val = 0 := by
            by_contra hne
            exact hni (hf.2 i hne)
          simp [hz]
        rw [h1, hsub, Finset.prod_image, h2]
        · refine Finset.prod_congr rfl fun i _ => ?_
          have hcond : 2 ≤ i.val + 2 ∧ i.val + 2 ≤ n := by omega
          simp [hcond]
        · intro a _ b _ h; exact Fin.ext (by
          have hv : a.val + 2 = b.val + 2 := h
          omega)
      have hatt : ∏ m ∈ S.attach, m.val ^ (if h : 2 ≤ m.val ∧ m.val ≤ n then (f ⟨m.val - 2, by omega⟩).val else 0) =
          ∏ m ∈ S, m ^ (if h : 2 ≤ m ∧ m ≤ n then (f ⟨m - 2, by omega⟩).val else 0) :=
        Finset.prod_attach S (fun m => m ^ (if h : 2 ≤ m ∧ m ≤ n then (f ⟨m - 2, by omega⟩).val else 0))
      exact hatt.trans (hprod_f.trans hf.1)
  · intro f1 hf1 f2 hf2 heq
    simp only [mem_filter, Finset.mem_univ, true_and] at hf1 hf2
    funext i
    apply Fin.ext
    by_cases hP : P (i.val + 2) = true
    · have hmem : i.val + 2 ∈ S := by
        simp only [S, mem_filter, Finset.mem_Icc]; exact ⟨by omega, hP⟩
      have := congrFun (congrFun heq (i.val + 2)) hmem
      have hcond : 2 ≤ i.val + 2 ∧ i.val + 2 ≤ n := by omega
      simpa [hcond] using this
    · have h1 : (f1 i).val = 0 := by by_contra h; exact hP (hf1.2 i h)
      have h2 : (f2 i).val = 0 := by by_contra h; exact hP (hf2.2 i h)
      rw [h1, h2]
  · intro g hg
    simp only [mem_filter, Finset.mem_pi, Finset.mem_range] at hg
    let f : Fin (n - 1) → Fin (n + 1) := fun i =>
      if hP : P (i.val + 2) = true then
        ⟨g (i.val + 2) (by simp only [S, mem_filter, Finset.mem_Icc]; exact ⟨by omega, hP⟩),
         hg.1 (i.val + 2) (by simp only [S, mem_filter, Finset.mem_Icc]; exact ⟨by omega, hP⟩)⟩
      else ⟨0, by omega⟩
    refine ⟨f, ?_, ?_⟩
    · simp only [mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · have hprod_eq : ∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val =
            ∏ m ∈ S.attach, m.val ^ g m.val m.prop := by
          have h1 : ∏ m ∈ S.attach, m.val ^ g m.val m.prop =
              ∏ m ∈ (S.attach.filter (fun m => m.val ≤ n)), m.val ^ g m.val m.prop := by
            symm
            refine Finset.prod_subset (Finset.filter_subset _ _) ?_
            intro m _ hnm
            simp only [mem_filter, not_and, not_le] at hnm
            have hgt : n < m.val := hnm (Finset.mem_attach _ _)
            have hz : g m.val m.prop = 0 := by
              by_contra hne
              have hdvd : m.val ∣ n := by
                have hdp : m.val ^ g m.val m.prop ∣ n :=
                  hg.2 ▸ Finset.dvd_prod_of_mem (fun x : {x // x ∈ S} => x.val ^ g x.val x.prop)
                    (Finset.mem_attach _ _)
                exact dvd_trans (dvd_pow_self m.val hne) hdp
              have := Nat.le_of_dvd hn0 hdvd
              omega
            simp [hz]
          have h2 : ∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val =
              ∏ i ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun i => P (i.val + 2) = true),
                (i.val + 2) ^ (f i).val := by
            symm
            refine Finset.prod_subset (Finset.filter_subset _ _) ?_
            intro i _ hni
            simp only [mem_filter, Finset.mem_univ, true_and] at hni
            simp [f, hni]
          rw [h1, h2]
          refine Finset.prod_bij (fun i hi => ⟨i.val + 2, by
            simp only [mem_filter, Finset.mem_univ, true_and] at hi
            simp only [S, mem_filter, Finset.mem_Icc]
            exact ⟨by omega, hi⟩⟩) ?_ ?_ ?_ ?_
          · intro i _; simp only [mem_filter, Finset.mem_attach, true_and]; omega
          · intro a _ b _ h; exact Fin.ext (by have hv := congrArg (fun x : {y // y ∈ S} => x.val) h; dsimp at hv; omega)
          · intro ⟨m, hm⟩ hle
            simp only [mem_filter, Finset.mem_attach, true_and] at hle
            simp only [S, mem_filter, Finset.mem_Icc] at hm
            refine ⟨⟨m - 2, by omega⟩, ?_, Subtype.ext (by dsimp; omega)⟩
            simp only [mem_filter, Finset.mem_univ, true_and]
            simpa [show m - 2 + 2 = m by omega] using hm.2
          · intro i hi
            simp only [mem_filter, Finset.mem_univ, true_and] at hi
            simp [f, hi]
        rw [hprod_eq, hg.2]
      · intro i hi
        by_contra hP
        simp [f, hP] at hi
    · funext m hm
      simp only [S, mem_filter, Finset.mem_Icc] at hm
      by_cases hle : m ≤ n
      · have hcond : 2 ≤ m ∧ m ≤ n := ⟨hm.1.1, hle⟩
        simp only [hcond, ↓reduceDIte]
        have hfeq : (f ⟨m - 2, by omega⟩).val = g m (by simp only [S, mem_filter, Finset.mem_Icc]; exact hm) := by
          simp only [f]
          have hm' : m - 2 + 2 = m := by omega
          have hP' : P (m - 2 + 2) = true := by simpa [hm'] using hm.2
          rw [dif_pos hP']; dsimp only; congr 1
        exact hfeq
      · have hcond : ¬(2 ≤ m ∧ m ≤ n) := fun h => hle h.2
        simp only [hcond, ↓reduceDIte]
        symm
        by_contra hne
        have hdvd : m ∣ n := by
          have hdp : m ^ g m (by simp only [S, mem_filter, Finset.mem_Icc]; exact hm) ∣ n :=
            hg.2 ▸ Finset.dvd_prod_of_mem (fun x : {x // x ∈ S} => x.val ^ g x.val x.prop)
              (Finset.mem_attach S ⟨m, by simp only [S, mem_filter, Finset.mem_Icc]; exact hm⟩)
          exact dvd_trans (dvd_pow_self m hne) hdp
        exact hle (Nat.le_of_dvd hn0 hdvd)

private lemma countsFin_primes_eq_one {X n : ℕ} (hn : 1 ≤ n) (hnX : n ≤ X) :
    countsFin ((Finset.Icc 2 X).filter Nat.Prime) n = 1 := by
  have h := countsFin_eq_d (fun m => decide m.Prime) hnX
  simp only [decide_eq_true_eq] at h
  rw [← h]
  have hn0 : n ≠ 0 := by omega
  unfold d
  simp only [hn0, ↓reduceIte, decide_eq_true_eq]
  rw [Finset.card_eq_one]
  let f0 : Fin (n - 1) → Fin (n + 1) := fun i =>
    ⟨n.factorization (i.val + 2), by
      by_cases hp : (i.val + 2).Prime
      · have hle : (i.val + 2) ^ n.factorization (i.val + 2) ≤ n :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n (i.val + 2))
        have h2 : 2 ^ n.factorization (i.val + 2) ≤ (i.val + 2) ^ n.factorization (i.val + 2) :=
          Nat.pow_le_pow_left hp.two_le _
        have hlt := Nat.lt_two_pow_self (n := n.factorization (i.val + 2))
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime n hp]; omega⟩
  refine ⟨f0, ?_⟩
  ext f
  simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hprod, hP⟩
    have hfac : ∀ p : ℕ, n.factorization p =
        if hp : 2 ≤ p ∧ p ≤ n then (f ⟨p - 2, by omega⟩).val else 0 := by
      have hfac_eq : n.factorization =
          (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val).factorization := by rw [hprod]
      rw [hfac_eq, Nat.factorization_prod (fun i _ => pow_ne_zero _ (by omega))]
      intro p
      have hsum_app : ∀ (t : Finset (Fin (n - 1))) (g : Fin (n - 1) → (ℕ →₀ ℕ)),
          (∑ i ∈ t, g i) p = ∑ i ∈ t, g i p := fun t g => by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
      rw [hsum_app]
      by_cases h : 2 ≤ p ∧ p ≤ n
      · rw [dif_pos h]
        rw [Finset.sum_eq_single ⟨p - 2, by omega⟩]
        · by_cases hne : (f ⟨p - 2, by omega⟩).val = 0
          · simp [hne]
          · have hp : p.Prime := by
              have := hP ⟨p - 2, by omega⟩ hne
              simpa [show p - 2 + 2 = p by omega] using this
            rw [show (⟨p - 2, by omega⟩ : Fin (n - 1)).val + 2 = p by dsimp; omega,
              Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
        · intro i _ hne
          by_cases hz : (f i).val = 0
          · simp [hz]
          · have hpi : (i.val + 2).Prime := hP i hz
            have hne_val : i.val + 2 ≠ p := by
              intro heq; apply hne; apply Fin.ext; dsimp; omega
            rw [Nat.Prime.factorization_pow hpi, Finsupp.single_eq_of_ne hne_val.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg h]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hz : (f i).val = 0
        · simp [hz]
        · have hpi : (i.val + 2).Prime := hP i hz
          have hne_val : i.val + 2 ≠ p := by intro heq; apply h; omega
          rw [Nat.Prime.factorization_pow hpi, Finsupp.single_eq_of_ne hne_val.symm]
    funext i
    apply Fin.ext
    have hcond : 2 ≤ i.val + 2 ∧ i.val + 2 ≤ n := by omega
    have := hfac (i.val + 2)
    simpa [f0, hcond] using this.symm
  · rintro rfl
    refine ⟨?_, ?_⟩
    · have hprod : ∏ p ∈ n.factorization.support, p ^ n.factorization p = n := by
        simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn0
      conv_rhs => rw [← hprod]
      have hsub : n.factorization.support ⊆
          ((Finset.univ : Finset (Fin (n - 1))).filter (fun i => n.factorization (i.val + 2) ≠ 0)).image
            (fun i => i.val + 2) := by
        intro p hp
        rw [Finsupp.mem_support_iff] at hp
        have hmem_pf : p ∈ n.primeFactors := by
          have : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hp
          rwa [Nat.support_factorization] at this
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hmem_pf
        have hple : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hmem_pf)
        simp only [Finset.mem_image, mem_filter, Finset.mem_univ, true_and]
        have h2p : 2 ≤ p := hp_prime.two_le
        have hpeq : p - 2 + 2 = p := by omega
        exact ⟨⟨p - 2, by omega⟩, by dsimp; rwa [hpeq], hpeq⟩
      rw [Finset.prod_subset hsub]
      · rw [Finset.prod_image]
        · symm
          refine Finset.prod_subset (Finset.filter_subset _ _) ?_
          intro i _ hni
          simp only [mem_filter, Finset.mem_univ, true_and, not_not] at hni
          simp [f0, hni]
        · intro a _ b _ h; exact Fin.ext (by
            have hv : a.val + 2 = b.val + 2 := h; omega)
      · intro p _ hnp
        rw [Finsupp.mem_support_iff, not_not] at hnp
        simp [hnp]
    · intro i hi
      by_contra hnp
      simp only [f0, Fin.val_mk] at hi
      rw [Nat.factorization_eq_zero_of_not_prime n hnp] at hi
      exact hi rfl

def dFactorAF (P : ℕ → Bool) (m : ℕ) : ArithmeticFunction ℝ :=
  if m.Prime then (if P m then 1 else muAF m) else (if P m then geoAF m else 1)

def dConv (P : ℕ → Bool) (X : ℕ) : ArithmeticFunction ℝ :=
  ∏ m ∈ Finset.Icc 2 X, dFactorAF P m

lemma d_eq_zeta_mul_dConv (P : ℕ → Bool) {X n : ℕ} (hnX : n ≤ X) :
    (d P n : ℝ) = ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * dConv P X) n := by
  by_cases hn : n = 0
  · subst hn; simp [d]
  let I := Finset.Icc 2 X
  let PR := I.filter Nat.Prime
  let SP := I.filter (fun m => P m = true)
  have h1 : countsFinAF SP = countsFinAF PR * dConv P X := by
    rw [countsFin_eq_prod (fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1),
        countsFin_eq_prod (fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1)]
    have hL : ∏ m ∈ SP, geoAF m = ∏ m ∈ I, (if P m then geoAF m else 1) := by
      rw [Finset.prod_filter]
    have hR1 : ∏ m ∈ PR, geoAF m = ∏ m ∈ I, (if m.Prime then geoAF m else 1) := by
      rw [Finset.prod_filter]
    rw [hL, hR1, dConv, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m hm => ?_
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    unfold dFactorAF
    by_cases hp : m.Prime <;> by_cases hP : P m = true <;> simp [hp, hP, geoAF_mul_muAF hm2]
  have hLHS : (d P n : ℝ) = countsFinAF SP n := by
    rw [countsFinAF]; change (d P n : ℝ) = (countsFin SP n : ℝ)
    exact_mod_cast countsFin_eq_d P hnX
  rw [hLHS, h1, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hx
  have hx1_pos : 1 ≤ x.1 := Nat.one_le_iff_ne_zero.mpr (fun h0 => hx.2 (by rw [← hx.1, h0, zero_mul]))
  have hx1_le : x.1 ≤ X := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hx.2) ⟨x.2, hx.1.symm⟩) hnX
  congr 1
  rw [show ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.1) = (ArithmeticFunction.zeta x.1 : ℝ) from rfl,
    ArithmeticFunction.zeta_apply]
  simp only [show x.1 ≠ 0 by omega, ↓reduceIte, Nat.cast_one]
  change (countsFin PR x.1 : ℝ) = 1
  exact_mod_cast countsFin_primes_eq_one hx1_pos hx1_le

lemma A_eq_sum_floor (P : ℕ → Bool) {X : ℕ} {h : ArithmeticFunction ℝ}
    (hh : ∀ m ∈ Finset.Icc 1 X, h m = dConv P X m) {x : ℝ} (hx : x < (X + 1 : ℝ)) :
    A P x = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, h m * (⌊x / (m : ℝ)⌋₊ : ℝ) := by
  have hfl : ⌊x⌋₊ ≤ X := by
    by_cases hx0 : x < 0
    · rw [Nat.floor_eq_zero.mpr (by linarith)]; exact Nat.zero_le X
    · push Not at hx0
      have hx' : x < ((X + 1 : ℕ) : ℝ) := by push_cast; linarith
      have : ⌊x⌋₊ < X + 1 := (Nat.floor_lt hx0).mpr hx'
      omega
  unfold A
  have hstep : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ m ∈ n.divisors, h m := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_le : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
    rw [d_eq_zeta_mul_dConv P (le_trans hn_le hfl), ArithmeticFunction.mul_apply]
    rw [show ∑ y ∈ n.divisorsAntidiagonal, (ArithmeticFunction.zeta : ArithmeticFunction ℝ) y.1 *
        dConv P X y.2 = ∑ y ∈ n.divisorsAntidiagonal, dConv P X y.2 by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Nat.mem_divisorsAntidiagonal] at hy
      have hy1 : y.1 ≠ 0 := fun h0 => hy.2 (by rw [← hy.1, h0, zero_mul])
      simp [ArithmeticFunction.zeta_apply, hy1]]
    refine Finset.sum_bij (fun y _ => y.2) ?_ ?_ ?_ ?_
    · intro y hy; rw [Nat.mem_divisorsAntidiagonal] at hy
      exact Nat.mem_divisors.mpr ⟨⟨y.1, by rw [← hy.1, mul_comm]⟩, hy.2⟩
    · intro y1 hy1 y2 hy2 heq
      rw [Nat.mem_divisorsAntidiagonal] at hy1 hy2
      have h2ne : y1.2 ≠ 0 := fun h0 => hy1.2 (by rw [← hy1.1, h0, mul_zero])
      ext
      · exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h2ne) (by rw [hy1.1, ← hy2.1, heq])
      · exact heq
    · intro m hm
      have ⟨hd, hne⟩ := Nat.mem_divisors.mp hm
      exact ⟨(n / m, m), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.div_mul_cancel hd, hne⟩, rfl⟩
    · intro y hy
      rw [Nat.mem_divisorsAntidiagonal] at hy
      have h2pos : 1 ≤ y.2 := Nat.one_le_iff_ne_zero.mpr (fun h0 => hy.2 (by rw [← hy.1, h0, mul_zero]))
      have h2le : y.2 ≤ X := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hy.2) ⟨y.1, by rw [← hy.1, mul_comm]⟩) (le_trans hn_le hfl)
      exact (hh y.2 (Finset.mem_Icc.mpr ⟨h2pos, h2le⟩)).symm
  rw [hstep]
  have hswap : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ m ∈ n.divisors, h m =
      ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, ∑ _n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => m ∣ n), h m := by
    trans ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, if m ∣ n then h m else 0
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn2 : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
      rw [← Finset.sum_filter]
      congr 1; ext m
      simp only [Nat.mem_divisors, mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), le_trans (Nat.le_of_dvd (by omega) hd) hn2⟩, hd⟩
      · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_filter]
  rw [hswap]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hcard : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => m ∣ n)).card = ⌊x / (m : ℝ)⌋₊ := by
    have hfl_div : ⌊x / (m : ℝ)⌋₊ = ⌊x⌋₊ / m := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      by_cases hx0 : x < 0
      · rw [Nat.floor_eq_zero.mpr (by nlinarith [div_nonpos_of_nonpos_of_nonneg hx0.le hm_pos.le]),
            Nat.floor_eq_zero.mpr (by linarith), Nat.zero_div]
      · push Not at hx0
        exact Nat.floor_div_natCast x m
    rw [hfl_div]
    refine (Finset.card_bij (s := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => m ∣ n))
      (t := Finset.Icc 1 (⌊x⌋₊ / m)) (fun n _ => n / m) ?_ ?_ ?_).trans (by rw [Nat.card_Icc]; omega)
    · intro n hn
      simp only [mem_filter, Finset.mem_Icc] at hn
      simp only [Finset.mem_Icc]
      constructor
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) (by omega)
      · exact Nat.div_le_div_right hn.1.2
    · intro n1 hn1 n2 hn2 heq
      simp only [mem_filter, Finset.mem_Icc] at hn1 hn2
      calc n1 = n1 / m * m := (Nat.div_mul_cancel hn1.2).symm
        _ = n2 / m * m := by rw [heq]
        _ = n2 := Nat.div_mul_cancel hn2.2
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨k * m, ?_, Nat.mul_div_cancel k (by omega)⟩
      simp only [mem_filter, Finset.mem_Icc]
      exact ⟨⟨by nlinarith, by
        have := Nat.div_mul_le_self ⌊x⌋₊ m
        nlinarith⟩, ⟨k, mul_comm k m⟩⟩
  exact_mod_cast hcard

lemma decouple_step {h1 h2 : ArithmeticFunction ℝ} {x B1 η2 θ : ℝ}
    (hx : 1 ≤ x) (hη : 0 ≤ η2) (hθ : 0 ≤ θ)
    (hB1 : ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, |h1 d| / (d : ℝ) ^ θ ≤ B1)
    (h2_err : ∀ y : ℝ, 1 ≤ y → |∑ m ∈ Finset.Icc 1 ⌊y⌋₊, h2 m * (⌊y / (m : ℝ)⌋₊ : ℝ) - (⌊y⌋₊ : ℝ)| ≤ η2 * y ^ θ) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (h1 * h2) n * (⌊x / (n : ℝ)⌋₊ : ℝ)) -
      (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, h1 d * (⌊x / (d : ℝ)⌋₊ : ℝ))| ≤ η2 * B1 * x ^ θ := by
  have hx0 : 0 < x := by linarith
  have hsum_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (h1 * h2) n * (⌊x / (n : ℝ)⌋₊ : ℝ) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, h1 d * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊,
        h2 m * (⌊(x / (d : ℝ)) / (m : ℝ)⌋₊ : ℝ) := by
    trans ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ p ∈ n.divisorsAntidiagonal,
        h1 p.1 * h2 p.2 * (⌊x / (n : ℝ)⌋₊ : ℝ)
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
    rw [Finset.sum_sigma']
    symm
    conv_lhs =>
      arg 2; ext d
      rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, (p.1, p.2)⟩) ?_ ?_ ?_ ?_
    · intro ⟨d, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      have hd0 : 0 < d := by omega
      have hm0 : 0 < m := by omega
      have hdm : d * m ≤ ⌊x⌋₊ := by
        have hle : (m : ℝ) ≤ x / (d : ℝ) := by
          exact le_trans (by exact_mod_cast hp.2.2) (Nat.floor_le (by positivity))
        have hmul : ((d * m : ℕ) : ℝ) ≤ x := by
          have := (le_div_iff₀ (show (0 : ℝ) < d by exact_mod_cast hd0)).mp hle
          push_cast; linarith
        exact Nat.le_floor hmul
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
      exact ⟨⟨by nlinarith, hdm⟩, ⟨trivial, by nlinarith⟩⟩
    · intro ⟨d1, m1⟩ _ ⟨d2, m2⟩ _ heq
      have h2 := eq_of_heq (Sigma.mk.inj heq).2
      have hfst : d1 = d2 := congrArg Prod.fst h2
      have hsnd : m1 = m2 := congrArg Prod.snd h2
      exact Sigma.ext hfst (heq_of_eq hsnd)
    · intro ⟨n, d, m⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at h
      have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h0 => h.2.2 (by rw [← h.2.1, h0, zero_mul]))
      have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h0 => h.2.2 (by rw [← h.2.1, h0, mul_zero]))
      have hdm : (d * m : ℝ) ≤ x := by
        have : (n : ℝ) ≤ x := le_trans (by exact_mod_cast h.1.2) (Nat.floor_le hx0.le)
        have hcast : (d * m : ℝ) = n := by exact_mod_cast h.2.1
        linarith
      refine ⟨⟨d, m⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc]
        refine ⟨⟨hd0, le_trans (Nat.le_mul_of_pos_right d hm0) (h.2.1 ▸ h.1.2)⟩,
          ⟨hm0, Nat.le_floor ?_⟩⟩
        rw [le_div_iff₀ (show (0 : ℝ) < d by exact_mod_cast hd0)]
        linarith
      · simp [h.2.1]
    · intro ⟨d, m⟩ _
      dsimp only
      rw [div_div, mul_assoc]
      push_cast; rfl
  rw [hsum_eq, ← Finset.sum_sub_distrib]
  calc |∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
        (h1 d * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, h2 m * (⌊(x / (d : ℝ)) / (m : ℝ)⌋₊ : ℝ) -
          h1 d * (⌊x / (d : ℝ)⌋₊ : ℝ))|
      ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
          |h1 d| * |(∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, h2 m * (⌊(x / (d : ℝ)) / (m : ℝ)⌋₊ : ℝ)) -
            (⌊x / (d : ℝ)⌋₊ : ℝ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun d _ => ?_
        rw [← mul_sub, abs_mul]
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, |h1 d| * (η2 * (x / (d : ℝ)) ^ θ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd2 : d ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hd).2
        have hd_le_x : (d : ℝ) ≤ x := le_trans (by exact_mod_cast hd2) (Nat.floor_le hx0.le)
        have hxd : 1 ≤ x / (d : ℝ) := (one_le_div (by exact_mod_cast (by omega : 0 < d))).mpr hd_le_x
        exact h2_err (x / (d : ℝ)) hxd
    _ = η2 * x ^ θ * ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, |h1 d| / (d : ℝ) ^ θ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
        rw [Real.div_rpow hx0.le hd0]
        ring
    _ ≤ η2 * x ^ θ * B1 := mul_le_mul_of_nonneg_left hB1 (by positivity)
    _ = η2 * B1 * x ^ θ := by ring

lemma TV_ge_of_removed_primes (P : ℕ → Bool) (N : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ N ∧ P p = false) :
    ∑ p ∈ S, Real.log (p : ℝ) ≤ TV P N := by
  have hsub : S ⊆ Finset.Icc 1 N := by
    intro p hp
    have ⟨hpr, hle, _⟩ := hS p hp
    exact Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hle⟩
  calc ∑ p ∈ S, Real.log (p : ℝ)
      = ∑ p ∈ S, |delta P p| := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have ⟨hpr, _, hPf⟩ := hS p hp
        have hLp : L P p = 0 := by
          unfold L
          refine Finset.sum_eq_zero fun q hq => ?_
          split_ifs with hc
          · rcases Finset.card_pos.mp hc.2 with ⟨k, hk⟩
            simp only [mem_filter, Finset.mem_Icc] at hk
            have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
            have hdvd : q ∣ p := hk.2 ▸ dvd_pow_self q (by omega)
            have hqp : q = p := (hpr.eq_one_or_self_of_dvd q hdvd).resolve_left (by omega)
            rw [hqp, hPf] at hc
            exact absurd hc.1 (by simp)
          · rfl
        have hvm : (ArithmeticFunction.vonMangoldt p : ℝ) = Real.log (p : ℝ) :=
          ArithmeticFunction.vonMangoldt_apply_prime hpr
        rw [delta, hLp, hvm, zero_sub, abs_neg,
          abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))]
    _ ≤ TV P N := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)

end BN02
end
