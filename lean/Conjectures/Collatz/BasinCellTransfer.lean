import Mathlib

namespace BasinCellTransferAux

noncomputable def ccnt (n : ℕ) (p : ℕ → Prop) : ℕ :=
  (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card

def Tc (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def Tnc (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => Tc y) k

def Rc (x t : ℕ) : Prop := ∃ k : ℕ, Tnc k x = t

theorem Tnc_succ (k x : ℕ) : Tnc (k + 1) x = Tc (Tnc k x) := rfl

theorem Tnc_add (m n x : ℕ) : Tnc (m + n) x = Tnc m (Tnc n x) := by
  induction m with
  | zero => simp [Tnc]
  | succ m ih =>
    rw [Nat.succ_add, Tnc_succ, Tnc_succ, ih]

theorem Tc_ge (x : ℕ) : x / 2 ≤ Tc x := by
  unfold Tc
  split_ifs
  · exact le_refl _
  · exact Nat.div_le_div_right (by omega)

theorem Tnc_ge (k x : ℕ) : x / 2 ^ k ≤ Tnc k x := by
  induction k with
  | zero => simp [Tnc]
  | succ k ih =>
    rw [Tnc_succ, pow_succ, ← Nat.div_div_eq_div_mul]
    exact le_trans (Nat.div_le_div_right ih) (Tc_ge _)

theorem reach_iff (h t a : ℕ) (ht : 0 < t) (ha : t * 2 ^ h < a) :
    Rc a t ↔ Rc (Tnc h a) t := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases hkh : k < h
    · exfalso
      have h1 : a / 2 ^ k ≤ t := hk ▸ Tnc_ge k a
      have hp : 2 ^ h = 2 ^ k * 2 ^ (h - k) := by
        rw [← pow_add]; congr 1; omega
      have h2 : 2 ≤ 2 ^ (h - k) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (h - k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : t * 2 ^ (h - k) ≤ a / 2 ^ k := by
        rw [Nat.le_div_iff_mul_le (by positivity)]
        have : t * 2 ^ (h - k) * 2 ^ k = t * 2 ^ h := by rw [hp]; ring
        omega
      nlinarith
    · refine ⟨k - h, ?_⟩
      rw [← Tnc_add, Nat.sub_add_cancel (by omega)]
      exact hk
  · rintro ⟨k, hk⟩
    exact ⟨k + h, by rw [Tnc_add]; exact hk⟩

theorem ccnt_mono (n : ℕ) (P Q : ℕ → Prop) (hPQ : ∀ j, j < n → P j → Q j) :
    ccnt n P ≤ ccnt n Q := by
  unfold ccnt
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
  exact ⟨hx.1, hPQ x hx.1 hx.2⟩

theorem ccnt_congr (n : ℕ) (P Q : ℕ → Prop) (hPQ : ∀ j, j < n → (P j ↔ Q j)) :
    ccnt n P = ccnt n Q :=
  le_antisymm (ccnt_mono n P Q (fun j hj h => (hPQ j hj).1 h))
    (ccnt_mono n Q P (fun j hj h => (hPQ j hj).2 h))

theorem ccnt_add (a b : ℕ) (P : ℕ → Prop) :
    ccnt (a + b) P = ccnt a P + ccnt b (fun k => P (a + k)) := by
  unfold ccnt
  rw [← @Nat.count_eq_card_filter_range P (fun i => Classical.propDecidable (P i)),
    ← @Nat.count_eq_card_filter_range P (fun i => Classical.propDecidable (P i)),
    ← @Nat.count_eq_card_filter_range (fun k => P (a + k))
      (fun i => Classical.propDecidable (P (a + i)))]
  exact @Nat.count_add P (fun i => Classical.propDecidable (P i)) a b

theorem ccnt_zero (P : ℕ → Prop) : ccnt 0 P = 0 := by
  simp [ccnt]

theorem card_mul_eq (s : Finset ℕ) (L : ℕ) : s.card * L = (s ×ˢ Finset.range L).card := by
  rw [Finset.card_product, Finset.card_range]

theorem cell_inj (L j i j' i' : ℕ) (hi : i < L) (hi' : i' < L)
    (he : j * L + i = j' * L + i') : j = j' ∧ i = i' := by
  rcases lt_trichotomy j j' with h | h | h
  · exfalso
    have : (j + 1) * L ≤ j' * L := Nat.mul_le_mul_right _ h
    nlinarith
  · subst h; omega
  · exfalso
    have : (j' + 1) * L ≤ j * L := Nat.mul_le_mul_right _ h
    nlinarith

theorem comb_lo (p : ℕ → Prop) (K L : ℕ) :
    ccnt K (fun j => ∀ i, i < L → p (j * L + i)) * L ≤ ccnt (K * L) p := by
  classical
  unfold ccnt
  rw [card_mul_eq _ L]
  refine Finset.card_le_card_of_injOn (fun q => q.1 * L + q.2) ?_ ?_
  · intro q hq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range] at hq
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, hq.1.2 q.2 hq.2⟩
    have : (q.1 + 1) * L ≤ K * L := Nat.mul_le_mul_right _ hq.1.1
    nlinarith
  · intro q hq q' hq' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range] at hq hq'
    obtain ⟨h1, h2⟩ := cell_inj L q.1 q.2 q'.1 q'.2 hq.2 hq'.2 he
    exact Prod.ext h1 h2

theorem comb_hi (p : ℕ → Prop) (K L : ℕ) (hL : 0 < L) :
    ccnt (K * L) p ≤ ccnt K (fun j => ∃ i, i < L ∧ p (j * L + i)) * L := by
  classical
  unfold ccnt
  rw [card_mul_eq _ L]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le
    (f := fun q : ℕ × ℕ => q.1 * L + q.2))
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_range] at hn
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
  refine ⟨(n / L, n % L), ⟨⟨?_, n % L, Nat.mod_lt _ hL, ?_⟩, Nat.mod_lt _ hL⟩, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul hL).2 hn.1
  · rw [Nat.div_add_mod']; exact hn.2
  · exact Nat.div_add_mod' n L

theorem comb_mix (p : ℕ → Prop) (K L : ℕ) (hL : 0 < L) :
    ccnt K (fun j => ∃ i, i < L ∧ p (j * L + i)) * L ≤
      ccnt K (fun j => ∀ i, i < L → p (j * L + i)) * L +
      ccnt ((K - 1) * L) (fun j => ¬ ∀ i, i < 2 * L → (p (j + i) ↔ p j)) + L := by
  classical
  set mix : ℕ → Prop := fun j => (∃ i, i < L ∧ p (j * L + i)) ∧ ¬ ∀ i, i < L → p (j * L + i)
    with hmix
  have s1 : ccnt K (fun j => ∃ i, i < L ∧ p (j * L + i)) ≤
      ccnt K (fun j => ∀ i, i < L → p (j * L + i)) + ccnt K mix := by
    unfold ccnt
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hj ⊢
    by_cases hall : ∀ i, i < L → p (j * L + i)
    · exact Or.inl ⟨hj.1, hall⟩
    · exact Or.inr ⟨hj.1, hj.2, hall⟩
  have s2 : ccnt K mix ≤ ccnt (K - 1) (fun c => mix (c + 1)) + 1 := by
    unfold ccnt
    refine le_trans (Finset.card_le_card (t := insert 0 (Finset.image (fun c => c + 1)
      (@Finset.filter ℕ (fun c => mix (c + 1)) (fun i => Classical.propDecidable _)
        (Finset.range (K - 1))))) ?_) ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · exact Or.inl h0
      · refine Or.inr ⟨m - 1, ⟨by omega, ?_⟩, by omega⟩
        rw [Nat.sub_add_cancel hpos]; exact hm.2
    · refine le_trans (Finset.card_insert_le _ _) ?_
      exact Nat.add_le_add_right Finset.card_image_le 1
  have s3 : ccnt (K - 1) (fun c => mix (c + 1)) * L ≤
      ccnt ((K - 1) * L) (fun j => ¬ ∀ i, i < 2 * L → (p (j + i) ↔ p j)) := by
    unfold ccnt
    rw [card_mul_eq _ L]
    refine Finset.card_le_card_of_injOn (fun q => q.1 * L + q.2) ?_ ?_
    · intro q hq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_range] at hq
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      obtain ⟨⟨hc, ⟨a, ha, hpa⟩, hnb⟩, hi⟩ := hq
      refine ⟨?_, ?_⟩
      · have : (q.1 + 1) * L ≤ (K - 1) * L := Nat.mul_le_mul_right _ hc
        nlinarith
      · intro hw
        apply hnb
        intro b hb
        have e1 : (q.1 + 1) * L = q.1 * L + L := by ring
        obtain ⟨w, hw'⟩ : ∃ w, w = q.1 * L := ⟨_, rfl⟩
        rw [e1, ← hw'] at hpa ⊢
        rw [← hw'] at hw
        have ea : w + L + a = w + q.2 + (L - q.2 + a) := by omega
        have eb : w + L + b = w + q.2 + (L - q.2 + b) := by omega
        rw [ea] at hpa
        rw [eb]
        have := (hw (L - q.2 + a) (by omega)).1 hpa
        exact (hw (L - q.2 + b) (by omega)).2 this
    · intro q hq q' hq' he
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_range] at hq hq'
      obtain ⟨h1, h2⟩ := cell_inj L q.1 q.2 q'.1 q'.2 hq.2 hq'.2 he
      exact Prod.ext h1 h2
  have := Nat.mul_le_mul_right L s1
  have := Nat.mul_le_mul_right L s2
  nlinarith

theorem final_arith (K L X u v ε lo hi S B FX F2 : ℝ) (hKr : 0 < K) (hLr : 0 < L)
    (hXr : 0 < X) (hKLr : K * L ≤ X) (hε : 0 < ε)
    (rc1 : lo * L ≤ S) (rc2 : S ≤ hi * L) (rc3 : hi * L ≤ lo * L + B + L)
    (hbad : L + B ≤ ε / 4 * K * L)
    (f0 : |v| ≤ ε / 4 * K * L) (fX : |FX - (u * X + v)| ≤ ε / 4 * K * L)
    (fXM : |FX + S - (u * (X + K * L) + v)| ≤ ε / 4 * K * L)
    (f2X : |F2 - (u * (2 * X) + v)| ≤ ε / 4 * K * L) :
    F2 / (2 * X) - ε ≤ lo / K ∧ hi / K ≤ F2 / (2 * X) + ε := by
  rw [abs_le] at f0 fX fXM f2X
  have hM : (0 : ℝ) < K * L := mul_pos hKr hLr
  have hSu1 : S ≤ u * (K * L) + 2 * (ε / 4 * K * L) := by linarith [fX.1, fXM.2]
  have hSu2 : u * (K * L) - 2 * (ε / 4 * K * L) ≤ S := by linarith [fX.2, fXM.1]
  have hF1 : F2 ≤ u * (2 * X) + 2 * (ε / 4 * K * L) := by linarith [f0.1, f2X.2]
  have hF2 : u * (2 * X) - 2 * (ε / 4 * K * L) ≤ F2 := by linarith [f0.2, f2X.1]
  have hX2 : (0 : ℝ) < 2 * X := by linarith
  have heKL : ε / 4 * K * L ≤ ε / 4 * X := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hKLr (by linarith)
  have hP1 : F2 / (2 * X) ≤ u + ε / 4 := by
    rw [div_le_iff₀ hX2]; nlinarith
  have hP2 : u - ε / 4 ≤ F2 / (2 * X) := by
    rw [le_div_iff₀ hX2]; nlinarith
  generalize F2 / (2 * X) = P at hP1 hP2 ⊢
  have hu1 : (P - ε / 4) * (K * L) ≤ u * (K * L) :=
    mul_le_mul_of_nonneg_right (by linarith) hM.le
  have hu2 : u * (K * L) ≤ (P + ε / 4) * (K * L) :=
    mul_le_mul_of_nonneg_right (by linarith) hM.le
  constructor
  · rw [le_div_iff₀ hKr]
    have key : (P - ε) * K * L ≤ lo * L := by nlinarith
    exact le_of_mul_le_mul_right key hLr
  · rw [div_le_iff₀ hKr]
    have key : hi * L ≤ (P + ε) * K * L := by nlinarith
    exact le_of_mul_le_mul_right key hLr

theorem main (Lf Kf : ℕ → ℕ)
    (H1 : ∀ t : ℕ, 0 < t → ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ X : ℕ, A ≤ X → 0 < X ∧ 0 < Lf X ∧
      0 < Kf X ∧ Kf X * Lf X ≤ X ∧ ∃ h : ℕ, t * 2 ^ h ≤ X ∧ (Lf X : ℝ) +
      (ccnt ((Kf X - 1) * Lf X) (fun j => ¬ ∀ i : ℕ, i < 2 * Lf X →
        Tnc h (X + 1 + j + i) = Tnc h (X + 1 + j)) : ℝ) ≤ ε * (Kf X : ℝ) * Lf X)
    (H2 : ∀ t : ℕ, 0 < t → ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ X : ℕ, A ≤ X → ∃ u v : ℝ,
      ∀ y : ℕ, y ≤ 2 * X → |(ccnt y (fun i => Rc (i + 1) t) : ℝ) - (u * y + v)| ≤
        ε * (Kf X : ℝ) * Lf X) :
    ∀ t : ℕ, 0 < t → ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ X : ℕ, A ≤ X → 0 < X ∧ 0 < Lf X ∧
      0 < Kf X ∧
      (ccnt (2 * X) (fun i => Rc (i + 1) t) : ℝ) / (2 * (X : ℝ)) - ε ≤
        (ccnt (Kf X) (fun j => ∀ i : ℕ, i < Lf X → Rc (X + 1 + j * Lf X + i) t) : ℝ) / Kf X ∧
      (ccnt (Kf X) (fun j => ∃ i : ℕ, i < Lf X ∧ Rc (X + 1 + j * Lf X + i) t) : ℝ) / Kf X ≤
        (ccnt (2 * X) (fun i => Rc (i + 1) t) : ℝ) / (2 * (X : ℝ)) + ε := by
  intro t ht ε hε
  obtain ⟨A1, hA1⟩ := H1 t ht (ε / 4) (by linarith)
  obtain ⟨A2, hA2⟩ := H2 t ht (ε / 4) (by linarith)
  refine ⟨max A1 A2, fun X hX => ?_⟩
  obtain ⟨hX0, hL0, hK0, hKL, h, hth, hbad⟩ := hA1 X (le_trans (le_max_left _ _) hX)
  obtain ⟨u, v, hfit⟩ := hA2 X (le_trans (le_max_right _ _) hX)
  refine ⟨hX0, hL0, hK0, ?_⟩
  have hlo : ccnt (Kf X) (fun j => ∀ i : ℕ, i < Lf X → Rc (X + 1 + j * Lf X + i) t) =
      ccnt (Kf X) (fun j => ∀ i, i < Lf X → Rc (X + 1 + (j * Lf X + i)) t) := by
    apply ccnt_congr; intro j _
    simp only [Nat.add_assoc]
  have hhi : ccnt (Kf X) (fun j => ∃ i : ℕ, i < Lf X ∧ Rc (X + 1 + j * Lf X + i) t) =
      ccnt (Kf X) (fun j => ∃ i, i < Lf X ∧ Rc (X + 1 + (j * Lf X + i)) t) := by
    apply ccnt_congr; intro j _
    simp only [Nat.add_assoc]
  have hbad' : ccnt ((Kf X - 1) * Lf X) (fun j => ¬ ∀ i, i < 2 * Lf X →
        ((fun n => Rc (X + 1 + n) t) (j + i) ↔ (fun n => Rc (X + 1 + n) t) j)) ≤
      ccnt ((Kf X - 1) * Lf X) (fun j => ¬ ∀ i : ℕ, i < 2 * Lf X →
        Tnc h (X + 1 + j + i) = Tnc h (X + 1 + j)) := by
    apply ccnt_mono
    intro j _ hj hall
    apply hj
    intro i hi
    have e := hall i hi
    show Rc (X + 1 + (j + i)) t ↔ Rc (X + 1 + j) t
    rw [← Nat.add_assoc, reach_iff h t _ ht (by omega), reach_iff h t (X + 1 + j) ht (by omega),
      e]
  have hS : ccnt (X + Kf X * Lf X) (fun i => Rc (i + 1) t) =
      ccnt X (fun i => Rc (i + 1) t) + ccnt (Kf X * Lf X) (fun n => Rc (X + 1 + n) t) := by
    rw [ccnt_add]
    congr 1
    apply ccnt_congr; intro j _
    rw [show X + j + 1 = X + 1 + j by omega]
  have c1 := comb_lo (fun n => Rc (X + 1 + n) t) (Kf X) (Lf X)
  have c2 := comb_hi (fun n => Rc (X + 1 + n) t) (Kf X) (Lf X) hL0
  have c3 := comb_mix (fun n => Rc (X + 1 + n) t) (Kf X) (Lf X) hL0
  have f0 := hfit 0 (by omega)
  have fX := hfit X (by omega)
  have fXM := hfit (X + Kf X * Lf X) (by omega)
  have f2X := hfit (2 * X) le_rfl
  rw [ccnt_zero] at f0
  rw [hS] at fXM
  have hbr : (ccnt ((Kf X - 1) * Lf X) (fun j => ¬ ∀ i, i < 2 * Lf X →
        (Rc (X + 1 + (j + i)) t ↔ Rc (X + 1 + j) t)) : ℝ) ≤
      (ccnt ((Kf X - 1) * Lf X) (fun j => ¬ ∀ i : ℕ, i < 2 * Lf X →
        Tnc h (X + 1 + j + i) = Tnc h (X + 1 + j)) : ℝ) := by exact_mod_cast hbad'
  rw [hlo, hhi]
  refine final_arith (Kf X) (Lf X) X u v ε _ _
    (ccnt (Kf X * Lf X) (fun n => Rc (X + 1 + n) t) : ℝ)
    (ccnt ((Kf X - 1) * Lf X) (fun j => ¬ ∀ i, i < 2 * Lf X →
        (Rc (X + 1 + (j + i)) t ↔ Rc (X + 1 + j) t)) : ℝ)
    (ccnt X (fun i => Rc (i + 1) t) : ℝ) _ (by exact_mod_cast hK0)
    (by exact_mod_cast hL0) (by exact_mod_cast hX0) (by exact_mod_cast hKL) hε
    (by exact_mod_cast c1) (by exact_mod_cast c2) (by exact_mod_cast c3)
    (by linarith [hbr, hbad])
    (by simpa using f0) (by simpa using fX) (by push_cast at fXM; exact fXM)
    (by push_cast at f2X; exact f2X)

end BasinCellTransferAux


theorem Conjectures.Collatz.BasinCellTransfer : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let L : ℕ → ℕ := fun X => Nat.ceil (Real.exp (Real.rpow (Real.log X) (1 / 9))); let K : ℕ → ℕ := fun X => Nat.floor ((2 * (X : ℝ)) / Real.rpow (Real.log X) (1 / 10)) / L X; let hi : ℕ → ℕ → ℕ → ℕ → ℕ := fun t X l k => cnt k (fun j => ∃ i : ℕ, i < l ∧ R (X + 1 + j * l + i) t); let lo : ℕ → ℕ → ℕ → ℕ → ℕ := fun t X l k => cnt k (fun j => ∀ i : ℕ, i < l → R (X + 1 + j * l + i) t); let bad : ℕ → ℕ → ℕ → ℕ → ℕ := fun X l k h => cnt ((k - 1) * l) (fun j => ¬ ∀ i : ℕ, i < 2 * l → Tn h (X + 1 + j + i) = Tn h (X + 1 + j)); (∀ t : ℕ, 0 < t → ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ X : ℕ, A ≤ X → 0 < X ∧ 0 < L X ∧ 0 < K X ∧ K X * L X ≤ X ∧ ∃ h : ℕ, t * 2 ^ h ≤ X ∧ (L X : ℝ) + bad X (L X) (K X) h ≤ ε * (K X : ℝ) * L X) → (∀ t : ℕ, 0 < t → ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ X : ℕ, A ≤ X → ∃ u v : ℝ, ∀ y : ℕ, y ≤ 2 * X → |F t y - (u * y + v)| ≤ ε * (K X : ℝ) * L X) → ∀ t : ℕ, 0 < t → ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ X : ℕ, A ≤ X → 0 < X ∧ 0 < L X ∧ 0 < K X ∧ F t (2 * X) / (2 * (X : ℝ)) - ε ≤ (lo t X (L X) (K X) : ℝ) / K X ∧ (hi t X (L X) (K X) : ℝ) / K X ≤ F t (2 * X) / (2 * (X : ℝ)) + ε)) := by
  intro T Tn R cnt F L K hi lo bad H1 H2
  exact BasinCellTransferAux.main L K H1 H2
