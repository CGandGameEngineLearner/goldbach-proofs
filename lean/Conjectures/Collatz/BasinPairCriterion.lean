import Mathlib

namespace BasinPairAux

def CT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def CTn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => CT y) k

lemma CTn_zero (x : ℕ) : CTn 0 x = x := rfl

lemma CTn_succ (k x : ℕ) : CTn (k + 1) x = CT (CTn k x) := rfl

lemma CTn_one (x : ℕ) : CTn 1 x = CT x := rfl

lemma CTn_add (a b x : ℕ) : CTn (a + b) x = CTn a (CTn b x) := by
  induction a with
  | zero => simp [CTn]
  | succ a ih =>
      rw [Nat.succ_add, CTn_succ, ih, CTn_succ]

lemma CT_even {x : ℕ} (h : x % 2 = 0) : CT x = x / 2 := by
  simp [CT, h]

lemma CT_odd {x : ℕ} (h : x % 2 ≠ 0) : CT x = (3 * x + 1) / 2 := by
  simp [CT, h]

lemma CT_pos {x : ℕ} (hx : 0 < x) : 0 < CT x := by
  unfold CT
  split_ifs with h
  · omega
  · omega

lemma CTn_pos (k x : ℕ) (hx : 0 < x) : 0 < CTn k x := by
  induction k with
  | zero => simpa [CTn] using hx
  | succ k ih =>
      rw [CTn_succ]
      exact CT_pos ih

lemma CT_mod3 {x : ℕ} (h : x % 3 ≠ 0) : CT x % 3 ≠ 0 := by
  unfold CT
  split_ifs with h2
  · intro h3
    omega
  · intro h3
    omega

lemma CT_mod3_of_mul3_odd {x : ℕ} (h2 : x % 2 = 1) (h3 : x % 3 = 0) :
    CT x % 3 ≠ 0 := by
  rw [CT_odd (by omega)]
  intro hc
  omega

lemma CTn_mod3 (k x : ℕ) (h : x % 3 ≠ 0) : CTn k x % 3 ≠ 0 := by
  induction k with
  | zero => simpa [CTn] using h
  | succ k ih =>
      rw [CTn_succ]
      exact CT_mod3 ih

lemma exists_odd (x : ℕ) (hx : 0 < x) :
    ∃ k t : ℕ, CTn k x = t ∧ t % 2 = 1 := by
  revert hx
  induction x using Nat.strong_induction_on with
  | _ x ih =>
      intro hx
      by_cases h2 : x % 2 = 1
      · exact ⟨0, x, rfl, h2⟩
      · have h2' : x % 2 = 0 := by omega
        have hpos : 0 < x / 2 := by omega
        have hlt : x / 2 < x := by omega
        obtain ⟨k, t, hk, ht⟩ := ih (x / 2) hlt hpos
        refine ⟨k + 1, t, ?_, ht⟩
        rw [CTn_add k 1 x, CTn_one, CT_even h2']
        exact hk

lemma good_of_odd (y : ℕ) (hy : 0 < y) (hodd : y % 2 = 1) :
    ∃ k t : ℕ, CTn k y = t ∧ 0 < t ∧ t % 2 = 1 ∧ t % 3 ≠ 0 := by
  by_cases h3 : y % 3 = 0
  · have hz3 : CT y % 3 ≠ 0 := CT_mod3_of_mul3_odd hodd h3
    obtain ⟨k, t, hk, htodd⟩ := exists_odd (CT y) (CT_pos hy)
    refine ⟨k + 1, t, ?_, ?_, htodd, ?_⟩
    · rw [CTn_add k 1 y, CTn_one]
      exact hk
    · rw [← hk]
      exact CTn_pos k (CT y) (CT_pos hy)
    · rw [← hk]
      exact CTn_mod3 k (CT y) hz3
  · exact ⟨0, y, rfl, hy, hodd, h3⟩

lemma exists_good (x : ℕ) (hx : 0 < x) :
    ∃ k t : ℕ, CTn k x = t ∧ 0 < t ∧ t % 2 = 1 ∧ t % 3 ≠ 0 := by
  obtain ⟨k1, y, hk1, hy_odd⟩ := exists_odd x hx
  have hypos : 0 < y := by rw [← hk1]; exact CTn_pos k1 x hx
  obtain ⟨k2, t, hk2, htpos, hto, ht3⟩ := good_of_odd y hypos hy_odd
  refine ⟨k2 + k1, t, ?_, htpos, hto, ht3⟩
  rw [CTn_add k2 k1 x, hk1]
  exact hk2

lemma affine_rep (k x : ℕ) :
    ∃ a c : ℕ, CTn k x * 2 ^ k = 3 ^ a * x + c ∧ a ≤ k ∧ c ≤ 2 ^ k * 3 ^ a := by
  induction k with
  | zero =>
      refine ⟨0, 0, ?_, le_refl 0, ?_⟩
      · simp [CTn]
      · simp
  | succ k ih =>
      obtain ⟨a, c, heq, ha, hc⟩ := ih
      set y := CTn k x with hydef
      have heq' : y * 2 ^ k = 3 ^ a * x + c := heq
      by_cases h2 : y % 2 = 0
      · refine ⟨a, c, ?_, by omega, ?_⟩
        · rw [CTn_succ, CT_even h2]
          have hy2 : y = 2 * (y / 2) := by omega
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          calc
            y / 2 * 2 ^ (k + 1) = y / 2 * (2 * 2 ^ k) := by rw [hpow]
            _ = (y / 2 * 2) * 2 ^ k := by rw [Nat.mul_assoc]
            _ = (2 * (y / 2)) * 2 ^ k := by rw [Nat.mul_comm (y / 2) 2]
            _ = y * 2 ^ k := by rw [← hy2]
            _ = 3 ^ a * x + c := heq'
        · have h1 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          calc c ≤ 2 ^ k * 3 ^ a := hc
            _ ≤ 2 ^ (k + 1) * 3 ^ a := Nat.mul_le_mul_right _ h1
      · refine ⟨a + 1, 3 * c + 2 ^ k, ?_, by omega, ?_⟩
        · rw [CTn_succ, CT_odd h2]
          have h3y : 3 * y + 1 = 2 * ((3 * y + 1) / 2) := by omega
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          have hleft : ((3 * y + 1) / 2) * 2 ^ (k + 1) = (3 * y + 1) * 2 ^ k := by
            calc ((3 * y + 1) / 2) * 2 ^ (k + 1) = ((3 * y + 1) / 2) * (2 * 2 ^ k) := by rw [hpow]
              _ = (((3 * y + 1) / 2) * 2) * 2 ^ k := by rw [Nat.mul_assoc]
              _ = (2 * ((3 * y + 1) / 2)) * 2 ^ k := by rw [Nat.mul_comm ((3 * y + 1) / 2) 2]
              _ = (3 * y + 1) * 2 ^ k := by rw [← h3y]
          rw [hleft]
          have hstep : (3 * y + 1) * 2 ^ k = 3 * (y * 2 ^ k) + 2 ^ k := by ring
          rw [hstep, heq', pow_succ]
          ring
        · have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          have h3 : 3 ^ (a + 1) = 3 * 3 ^ a := by ring
          have h3ge : 1 ≤ 3 ^ (a + 1) := by
            have h3pos : 0 < 3 ^ (a + 1) := by positivity
            omega
          calc 3 * c + 2 ^ k ≤ 3 * (2 ^ k * 3 ^ a) + 2 ^ k := by omega
            _ = 2 ^ k * (3 * 3 ^ a + 1) := by ring
            _ ≤ 2 ^ k * (3 ^ (a+1) + 3 ^ (a+1)) := by
                apply Nat.mul_le_mul_left
                rw [h3]; omega
            _ = 2 ^ (k + 1) * 3 ^ (a + 1) := by rw [hpow, h3]; ring

lemma three_pow_mod2 (a : ℕ) : 3 ^ a % 2 = 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [pow_succ]
      omega

lemma two_pow_mod2 (k : ℕ) (hk : 0 < k) : 2 ^ k % 2 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ]
  omega

lemma period_bound (x k : ℕ) (hx : 1 ≤ x) (hk : 0 < k) (hfix : CTn k x = x) :
    x ≤ 6 ^ k := by
  obtain ⟨a, c, heq, ha, hc⟩ := affine_rep k x
  rw [hfix] at heq
  have hle : 3 ^ a ≤ 2 ^ k := by
    have h1 : x * 3 ^ a ≤ x * 2 ^ k := by
      rw [Nat.mul_comm (3 ^ a) x] at heq
      omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hne : 3 ^ a ≠ 2 ^ k := by
    intro heq2
    have h2 : 2 ^ k % 2 = 0 := two_pow_mod2 k hk
    have h3 : 3 ^ a % 2 = 1 := three_pow_mod2 a
    omega
  have hgt : 3 ^ a < 2 ^ k := lt_of_le_of_ne hle hne
  have hsub : 1 ≤ 2 ^ k - 3 ^ a := by omega
  have hxc : x * (2 ^ k - 3 ^ a) = c := by
    have hsplit : x * (2 ^ k - 3 ^ a) + x * 3 ^ a = x * 2 ^ k := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle]
    have heq2 : x * 2 ^ k = x * 3 ^ a + c := by
      rw [heq, Nat.mul_comm (3 ^ a) x]
    have h2 : x * (2 ^ k - 3 ^ a) + x * 3 ^ a = x * 3 ^ a + c := by rw [hsplit, heq2]
    have h3 : x * 3 ^ a + x * (2 ^ k - 3 ^ a) = x * 3 ^ a + c := by
      rw [Nat.add_comm (x * 3 ^ a) (x * (2 ^ k - 3 ^ a))]
      exact h2
    exact Nat.add_left_cancel h3
  have hxle : x ≤ c := by
    calc x = x * 1 := by ring
      _ ≤ x * (2 ^ k - 3 ^ a) := Nat.mul_le_mul_left x hsub
      _ = c := hxc
  have hc3 : 3 ^ a ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) ha
  have hc6 : c ≤ 6 ^ k := by
    calc c ≤ 2 ^ k * 3 ^ a := hc
      _ ≤ 2 ^ k * 3 ^ k := Nat.mul_le_mul_left _ hc3
      _ = 6 ^ k := by rw [← Nat.mul_pow]
  linarith

lemma CTn_mul_period (x d : ℕ) (hfix : CTn d x = x) :
    ∀ q : ℕ, CTn (q * d) x = x := by
  intro q
  induction q with
  | zero => simp [CTn]
  | succ q ih =>
      have h : (q + 1) * d = q * d + d := by ring
      rw [h, CTn_add (q * d) d x, hfix, ih]

lemma CTn_reduce (x d n : ℕ) (hfix : CTn d x = x) :
    CTn (n % d) x = CTn n x := by
  have hdiv := Nat.div_add_mod n d
  rw [Nat.mul_comm d (n / d)] at hdiv
  have hdec : n = n % d + (n / d) * d := by omega
  have h2 : CTn n x = CTn (n % d) x := by
    conv_lhs => rw [hdec]
    rw [CTn_add (n % d) ((n / d) * d) x, CTn_mul_period x d hfix (n / d)]
  exact h2.symm

lemma residue_inj (x d r s : ℕ) (hfix : CTn d x = x)
    (hmin : ∀ e, 0 < e → e < d → CTn e x ≠ x)
    (hr : r < d) (hs : s < d) (heq : CTn r x = CTn s x) : r = s := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 < d - s + r := by omega
    have hlt2 : d - s + r < d := by omega
    have hx : CTn (d - s + r) x = x := by
      have h1 : CTn (d - s) (CTn r x) = CTn (d - s) (CTn s x) := by rw [heq]
      rw [← CTn_add (d - s) r x, ← CTn_add (d - s) s x] at h1
      have h2 : d - s + s = d := by omega
      rw [h2, hfix] at h1
      exact h1
    exact hmin _ hpos hlt2 hx
  · have hpos : 0 < d - r + s := by omega
    have hlt2 : d - r + s < d := by omega
    have hx : CTn (d - r + s) x = x := by
      have h1 : CTn (d - r) (CTn s x) = CTn (d - r) (CTn r x) := by rw [heq]
      rw [← CTn_add (d - r) s x, ← CTn_add (d - r) r x] at h1
      have h2 : d - r + r = d := by omega
      rw [h2, hfix] at h1
      exact h1
    exact hmin _ hpos hlt2 hx

lemma dvd_of_return (x d j a p : ℕ) (hd : 0 < d) (hfix : CTn d x = x)
    (hmin : ∀ e, 0 < e → e < d → CTn e x ≠ x)
    (hp : 0 < p) (hret : CTn (a + p) (CTn j x) = CTn a (CTn j x)) : d ≤ p := by
  have h1 : CTn (a + p + j) x = CTn (a + j) x := by
    rw [CTn_add (a + p) j x, CTn_add a j x]
    exact hret
  have hr := CTn_reduce x d (a + p + j) hfix
  have hs := CTn_reduce x d (a + j) hfix
  have hmodeq : CTn ((a + p + j) % d) x = CTn ((a + j) % d) x := by
    rw [hr, hs]
    exact h1
  have hres : (a + j) % d = (a + p + j) % d := by
    exact residue_inj x d _ _ hfix hmin (Nat.mod_lt _ hd) (Nat.mod_lt _ hd) hmodeq.symm
  have hadd : (a + j) + p = a + p + j := by omega
  have hmod : ((a + j) + p) % d = (a + j) % d := by
    rw [hadd]
    exact hres.symm
  have hmodeq2 : Nat.ModEq d (a + j) ((a + j) + p) := hmod.symm
  have hdvd : d ∣ p := by
    have h' := (Nat.modEq_iff_dvd' (Nat.le_add_right (a + j) p)).mp hmodeq2
    simpa using h'
  exact Nat.le_of_dvd hp hdvd

lemma cycle_good (x d : ℕ) (hd : 0 < d) (hx : 0 < x) (hfix : CTn d x = x)
    (_hmin : ∀ e, 0 < e → e < d → CTn e x ≠ x) :
    ∃ j, j < d ∧ 0 < CTn j x ∧ CTn j x % 2 = 1 ∧ CTn j x % 3 ≠ 0 := by
  let S : Finset ℕ := (Finset.range d).image (fun j => CTn j x)
  have hSne : S.Nonempty := by
    refine ⟨CTn 0 x, ?_⟩
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hd, rfl⟩
  obtain ⟨m, hmS, hminm⟩ := Finset.exists_min_image S (fun y : ℕ => y) hSne
  obtain ⟨j0, hj0, hj0eq⟩ := Finset.mem_image.mp hmS
  rw [Finset.mem_range] at hj0
  have hmpos : 0 < m := by
    rw [← hj0eq]
    exact CTn_pos j0 x hx
  have hper : ∀ r, CTn (r + d) x = CTn r x := by
    intro r
    rw [CTn_add r d x, hfix]
  have hcyc : CTn d m = m := by
    rw [← hj0eq]
    have h1 : CTn d (CTn j0 x) = CTn (d + j0) x := (CTn_add d j0 x).symm
    rw [h1, show d + j0 = j0 + d from by omega, CTn_add j0 d x, hfix]
  have hm_odd : m % 2 = 1 := by
    by_contra hne
    have h2 : m % 2 = 0 := by omega
    let i1 := (j0 + 1) % d
    have hi1lt : i1 < d := Nat.mod_lt _ hd
    have hstep : CTn i1 x = CT m := by
      rw [CTn_reduce x d (j0 + 1) hfix]
      rw [CTn_succ j0 x, hj0eq]
    have hm_mem : CT m ∈ S := by
      refine Finset.mem_image.mpr ⟨i1, Finset.mem_range.mpr hi1lt, ?_⟩
      exact hstep
    have hle : m ≤ CT m := hminm (CT m) hm_mem
    rw [CT_even h2] at hle
    omega
  have hm3 : m % 3 ≠ 0 := by
    intro h3
    have hCT3 : CT m % 3 ≠ 0 := CT_mod3_of_mul3_odd hm_odd h3
    have hback : CTn (d - 1) (CT m) = m := by
      have h1 : CT m = CTn 1 m := (CTn_one m).symm
      rw [h1, ← CTn_add (d - 1) 1 m, show d - 1 + 1 = d from by omega, hcyc]
    have hmod3 := CTn_mod3 (d - 1) (CT m) hCT3
    rw [hback] at hmod3
    exact hmod3 h3
  exact ⟨j0, hj0, by rw [hj0eq]; exact hmpos, by rw [hj0eq]; exact hm_odd, by rw [hj0eq]; exact hm3⟩

end BasinPairAux

theorem Conjectures.Collatz.BasinPairCriterion : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let E : ℕ → ℕ → ℝ := fun t X => ∑ i ∈ Finset.range X, (cnt X (fun j => R (i + 1) t ∧ R (j + 1) t ∧ ∃ k : ℕ, Tn k (i + 1) = Tn k (j + 1)) : ℝ); let ret : ℕ → ℕ → Prop := fun t p => 0 < p ∧ ∃ a : ℕ, Tn (a + p) t = Tn a t; let per : ℕ → ℕ → Prop := fun t p => (p = 0 ∧ ∀ d : ℕ, ¬ ret t d) ∨ (ret t p ∧ ∀ d : ℕ, d < p → ¬ ret t d); let good : ℕ → Prop := fun t => 0 < t ∧ t % 2 = 1 ∧ t % 3 ≠ 0; (∀ t p : ℕ, good t → per t p → (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X → |E t X / (F t X) ^ 2 - (if p = 0 then 0 else (1 : ℝ) / p)| ≤ ε)) → ((∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, good t → ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ t ≤ X ∧ c * (F t X) ^ 2 ≤ E t X) ↔ ((∀ x : ℕ, 0 < x → ∃ i j : ℕ, i < j ∧ Tn i x = Tn j x) ∧ (∃ M : ℕ, ∀ x k : ℕ, x ≥ 1 → k > 0 → Tn k x = x → x ≤ M))))) := by  classical
  intro T Tn cnt R F E ret per good Hlim
  have Tn_add : ∀ a b x : ℕ, Tn (a + b) x = Tn a (Tn b x) := fun a b x => BasinPairAux.CTn_add a b x
  have F_ge_one : ∀ t X : ℕ, 0 < t → t ≤ X → 1 ≤ F t X := by
    intro t X ht htX
    have hmem : t - 1 ∈ Finset.range X := by
      simp only [Finset.mem_range]; omega
    have hprop : R ((t - 1) + 1) t := by
      have hteq : (t - 1) + 1 = t := by omega
      rw [hteq]
      exact ⟨0, rfl⟩
    have hcnt : 1 ≤ cnt X (fun i => R (i + 1) t) := by
      have hpos : 0 < ((Finset.range X).filter (fun i => R (i + 1) t)).card := by
        rw [Finset.card_pos]
        refine ⟨t - 1, ?_⟩
        simp only [Finset.mem_filter]
        exact ⟨hmem, hprop⟩
      simpa [cnt] using hpos
    have hF : F t X = (cnt X (fun i => R (i + 1) t) : ℝ) := rfl
    rw [hF]
    exact_mod_cast hcnt
  constructor
  · intro hL
    obtain ⟨c, hcpos, hc⟩ := hL
    let P : ℕ := Nat.floor (1 / c)
    have hdata : ∀ t : ℕ, good t → ∃ p : ℕ, 0 < p ∧ ret t p ∧ (∀ d : ℕ, d < p → ¬ ret t d) ∧ p ≤ P := by
      intro t htgood
      have hexists : ∃ d : ℕ, ret t d := by
        by_contra hcon
        have hcon' : ∀ d : ℕ, ¬ ret t d := fun d hd => hcon ⟨d, hd⟩
        have hper0 : per t 0 := Or.inl ⟨rfl, hcon'⟩
        have hlim0 := Hlim t 0 htgood hper0
        have hε0 : (0 : ℝ) < c / 2 := by linarith
        obtain ⟨N, hN⟩ := hlim0 (c / 2) hε0
        obtain ⟨X, hXN, htX, hle⟩ := hc t htgood (max N t)
        have hXN' : N ≤ X := le_trans (le_max_left N t) hXN
        have hlimX := hN X hXN'
        have hlimX' : |E t X / (F t X) ^ 2| ≤ c / 2 := by
          simpa using hlimX
        have hF1 : 1 ≤ F t X := F_ge_one t X htgood.1 htX
        have hFpos : 0 < F t X := by linarith
        have hratio : c ≤ E t X / (F t X) ^ 2 := by
          rw [le_div_iff₀ (pow_pos hFpos 2)]
          exact hle
        have hub := (abs_le.mp hlimX').2
        linarith
      let p := Nat.find hexists
      have hp_spec : ret t p := Nat.find_spec hexists
      have hp_min : ∀ d : ℕ, d < p → ¬ ret t d := fun d hd => Nat.find_min hexists hd
      have hp_pos : 0 < p := hp_spec.1
      have hper : per t p := Or.inr ⟨hp_spec, hp_min⟩
      have hcle : c ≤ 1 / (p : ℝ) := by
        by_contra hcon
        have hlt : 1 / (p : ℝ) < c := lt_of_not_ge hcon
        have hε : (0 : ℝ) < (c - 1 / (p : ℝ)) / 2 := by linarith
        have hlim := Hlim t p htgood hper ((c - 1 / (p : ℝ)) / 2) hε
        obtain ⟨N, hN⟩ := hlim
        obtain ⟨X, hXN, htX, hle⟩ := hc t htgood (max N t)
        have hXN' : N ≤ X := le_trans (le_max_left N t) hXN
        have hlimX := hN X hXN'
        have hpne : p ≠ 0 := by omega
        have hlimX' : |E t X / (F t X) ^ 2 - 1 / (p : ℝ)| ≤ (c - 1 / (p : ℝ)) / 2 := by
          simpa [hpne] using hlimX
        have hF1 : 1 ≤ F t X := F_ge_one t X htgood.1 htX
        have hFpos : 0 < F t X := by linarith
        have hratio : c ≤ E t X / (F t X) ^ 2 := by
          rw [le_div_iff₀ (pow_pos hFpos 2)]
          exact hle
        have hub := (abs_le.mp hlimX').2
        linarith
      have hpP : p ≤ P := by
        have hpc : (p : ℝ) ≤ 1 / c := by
          have hcp : c * (p : ℝ) ≤ 1 := by
            have h1 : c * (p : ℝ) ≤ (1 / (p : ℝ)) * (p : ℝ) := by
              exact mul_le_mul_of_nonneg_right hcle (Nat.cast_nonneg p)
            have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
            have h2 : (1 / (p : ℝ)) * (p : ℝ) = 1 := by field_simp
            linarith
          rw [le_div_iff₀ hcpos]
          linarith
        exact Nat.le_floor hpc
      exact ⟨p, hp_pos, hp_spec, hp_min, hpP⟩
    have hrep : ∀ x : ℕ, 0 < x → ∃ i j : ℕ, i < j ∧ Tn i x = Tn j x := by
      intro x hx
      obtain ⟨k, t, hkt, htpos, htodd, ht3⟩ := BasinPairAux.exists_good x hx
      have hkt' : Tn k x = t := hkt
      have htgood : good t := ⟨htpos, htodd, ht3⟩
      obtain ⟨p, hp, hret, hminret, hpP⟩ := hdata t htgood
      obtain ⟨a, ha⟩ := hret.2
      refine ⟨k + a, k + a + p, by omega, ?_⟩
      have h1 : Tn (k + a) x = Tn a t := by
        rw [show k + a = a + k from by omega, Tn_add a k x, hkt']
      have h2 : Tn (k + a + p) x = Tn a t := by
        rw [show k + a + p = a + p + k from by omega, Tn_add (a + p) k x, hkt']
        exact ha
      rw [h1, h2]
    have hbdd : ∃ M : ℕ, ∀ x k : ℕ, x ≥ 1 → k > 0 → Tn k x = x → x ≤ M := by
      refine ⟨6 ^ P, ?_⟩
      intro x k hx1 hk hfix
      have hex : ∃ d : ℕ, 0 < d ∧ Tn d x = x := ⟨k, hk, hfix⟩
      let d := Nat.find hex
      have hd_spec : 0 < d ∧ Tn d x = x := Nat.find_spec hex
      have hdpos : 0 < d := hd_spec.1
      have hdfix : Tn d x = x := hd_spec.2
      have hdmin : ∀ e : ℕ, 0 < e → e < d → Tn e x ≠ x := by
        intro e he hed hTe
        exact Nat.find_min hex hed ⟨he, hTe⟩
      have hxpos : 0 < x := by omega
      obtain ⟨j, hjd, hjpos, hjodd, hj3⟩ := BasinPairAux.cycle_good x d hdpos hxpos hdfix hdmin
      have hgoodt : good (Tn j x) := ⟨hjpos, hjodd, hj3⟩
      obtain ⟨p, hp, hretp, hpmin, hpP⟩ := hdata (Tn j x) hgoodt
      have hp_le_d : p ≤ d := by
        by_contra hcon
        have hdlt : d < p := by omega
        have hretd : ret (Tn j x) d := by
          refine ⟨hdpos, 0, ?_⟩
          have hL : Tn d (Tn j x) = Tn j x := by
            have h1 : Tn d (Tn j x) = Tn (d + j) x := (BasinPairAux.CTn_add d j x).symm
            rw [h1, show d + j = j + d from by omega, Tn_add j d x, hdfix]
          have h0 : Tn 0 (Tn j x) = Tn j x := rfl
          rw [show 0 + d = d from by omega, h0]
          exact hL
        exact hpmin d hdlt hretd
      have hd_le_p : d ≤ p := by
        obtain ⟨a, ha⟩ := hretp.2
        exact BasinPairAux.dvd_of_return x d j a p hdpos hdfix hdmin hp ha
      have hdp : d = p := le_antisymm hd_le_p hp_le_d
      have hdP : d ≤ P := by rw [hdp]; exact hpP
      have hx6d : x ≤ 6 ^ d := BasinPairAux.period_bound x d (by omega) hdpos hdfix
      have hpowle : 6 ^ d ≤ 6 ^ P := Nat.pow_le_pow_right (by norm_num) hdP
      linarith
    exact ⟨hrep, hbdd⟩
  · intro hR
    obtain ⟨hrep, M, hM⟩ := hR
    have hM1 : 1 ≤ M := by
      obtain ⟨i, j, hij, heq⟩ := hrep 1 (by norm_num)
      have hdpos : 0 < j - i := by omega
      have hypos : 0 < Tn i 1 := BasinPairAux.CTn_pos i 1 (by norm_num)
      have hfixy : Tn (j - i) (Tn i 1) = Tn i 1 := by
        have h1 : Tn (j - i) (Tn i 1) = Tn ((j - i) + i) 1 := (BasinPairAux.CTn_add (j - i) i 1).symm
        rw [h1, show (j - i) + i = j from by omega]
        exact heq.symm
      have hle := hM (Tn i 1) (j - i) (by omega) hdpos hfixy
      omega
    have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    let c : ℝ := 1 / (2 * (M : ℝ))
    have hcpos : 0 < c := by
      dsimp [c]
      exact div_pos zero_lt_one (by linarith)
    refine ⟨c, hcpos, ?_⟩
    intro t htgood N
    have hexists : ∃ d : ℕ, ret t d := by
      obtain ⟨i, j, hij, heq⟩ := hrep t htgood.1
      refine ⟨j - i, by omega, i, ?_⟩
      have hsum : i + (j - i) = j := by omega
      rw [hsum]
      exact heq.symm
    let p := Nat.find hexists
    have hp_spec : ret t p := Nat.find_spec hexists
    have hp_min : ∀ d : ℕ, d < p → ¬ ret t d := fun d hd => Nat.find_min hexists hd
    have hp_pos : 0 < p := hp_spec.1
    have hper : per t p := Or.inr ⟨hp_spec, hp_min⟩
    obtain ⟨a, ha⟩ := hp_spec.2
    let y := Tn a t
    have hypos : 0 < y := BasinPairAux.CTn_pos a t htgood.1
    have hyfix : Tn p y = y := by
      have h1 : Tn p (Tn a t) = Tn (p + a) t := (BasinPairAux.CTn_add p a t).symm
      rw [h1, show p + a = a + p from by omega, ha]
    have hminy : ∀ e : ℕ, 0 < e → e < p → Tn e y ≠ y := by
      intro e he hep hTe
      have hret : ret t e := by
        refine ⟨he, a, ?_⟩
        have h1 : Tn (a + e) t = Tn e (Tn a t) := by
          rw [show a + e = e + a from by omega, Tn_add e a t]
        rw [h1, hTe]
      exact hp_min e hep hret
    have hdistinct : ∀ r s : ℕ, r < p → s < p → Tn r y = Tn s y → r = s := by
      intro r s hr hs heq
      exact BasinPairAux.residue_inj y p r s hyfix hminy hr hs heq
    have hcard_img : ((Finset.range p).image (fun r => Tn r y)).card = p := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro r hr s hs heq
        simp only [Finset.mem_coe, Finset.mem_range] at hr hs
        exact hdistinct r s hr hs heq
    have hsub : (Finset.range p).image (fun r => Tn r y) ⊆ Finset.Icc 1 M := by
      intro z hz
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
      simp only [Finset.mem_range] at hr
      have hzpos : 1 ≤ Tn r y := by
        have h0 : 0 < Tn r y := BasinPairAux.CTn_pos r y hypos
        omega
      have hzper : Tn p (Tn r y) = Tn r y := by
        have h1 : Tn p (Tn r y) = Tn (p + r) y := (BasinPairAux.CTn_add p r y).symm
        rw [h1, show p + r = r + p from by omega, Tn_add r p y, hyfix]
      have hzM := hM (Tn r y) p hzpos hp_pos hzper
      simp only [Finset.mem_Icc]
      exact ⟨hzpos, hzM⟩
    have hpM : p ≤ M := by
      have h := Finset.card_le_card hsub
      have hcI : (Finset.Icc 1 M).card = M := by
        rw [Nat.card_Icc]
        omega
      rw [hcard_img, hcI] at h
      exact h
    have hlim := Hlim t p htgood hper c hcpos
    obtain ⟨N0, hN0⟩ := hlim
    let X := max N (max N0 t)
    have hXN : N ≤ X := le_max_left _ _
    have hXN0 : N0 ≤ X := le_trans (le_max_left N0 t) (le_max_right N (max N0 t))
    have htX : t ≤ X := le_trans (le_max_right N0 t) (le_max_right N (max N0 t))
    have hlimX := hN0 X hXN0
    have hpne : p ≠ 0 := by omega
    have hlimX' : |E t X / (F t X) ^ 2 - 1 / (p : ℝ)| ≤ c := by
      simpa [hpne] using hlimX
    have hF1 : 1 ≤ F t X := F_ge_one t X htgood.1 htX
    have hFpos : 0 < F t X := by linarith
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    have hpMleR : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast hpM
    have hpinv : 1 / (M : ℝ) ≤ 1 / (p : ℝ) := one_div_le_one_div_of_le hpR hpMleR
    have h2c : 2 * c = 1 / (M : ℝ) := by
      have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMposR
      dsimp [c]
      field_simp [hMne]
    have hlow := (abs_le.mp hlimX').1
    have hratio : c ≤ E t X / (F t X) ^ 2 := by linarith
    have hfinal : c * (F t X) ^ 2 ≤ E t X := by
      rw [le_div_iff₀ (pow_pos hFpos 2)] at hratio
      exact hratio
    exact ⟨X, hXN, htX, hfinal⟩

