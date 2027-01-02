import Mathlib

/-
Exact Ewens(q) factorial moments (Ci4) and exponential generating function bound (Ci5)
for Conjectures.EdgePublic.FerroWholePartitionDensityL2.
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V07 Ch. 22,
commit 3a3bbbe4d48f4abecc5f3472c74079e1ae7591a1).
-/

noncomputable section
open Finset BigOperators Filter Topology
open scoped Classical

namespace FerroWPD

abbrev Torus (l : ℕ) : Type := Fin 3 → ZMod (l + 3)

def vol (l : ℕ) : ℕ := (l + 3) ^ 3

lemma card_torus (l : ℕ) : Fintype.card (Torus l) = vol l := by
  simp [Torus, vol, Fintype.card_pi, ZMod.card]

lemma vol_pos (l : ℕ) : 0 < vol l := by unfold vol; positivity

lemma vol_cast_pos (l : ℕ) : (0 : ℝ) < (vol l : ℝ) := by exact_mod_cast vol_pos l

/-! ### Orbit and minimal-period helpers for finite permutations -/

section PermOrbits

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma perm_pow_succ_apply (σ : Equiv.Perm X) (k : ℕ) (x : X) :
    (σ ^ (k + 1)) x = σ ((σ ^ k) x) := by
  rw [pow_succ', Equiv.Perm.mul_apply]

lemma perm_pow_minPer_apply (σ : Equiv.Perm X) (x : X) :
    (σ ^ Function.minimalPeriod σ x) x = x := by
  rw [Equiv.Perm.coe_pow]; exact Function.isPeriodicPt_minimalPeriod σ x

lemma perm_pow_minPer_mul_apply (σ : Equiv.Perm X) (x : X) (m : ℕ) :
    (σ ^ (Function.minimalPeriod σ x * m)) x = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, perm_pow_minPer_apply, ih]

lemma perm_minPer_pos (σ : Equiv.Perm X) (x : X) :
    0 < Function.minimalPeriod σ x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)

lemma perm_pow_mod_minPer (σ : Equiv.Perm X) (x : X) (m : ℕ) :
    (σ ^ (m % Function.minimalPeriod σ x)) x = (σ ^ m) x := by
  have hdiv : m = m % Function.minimalPeriod σ x + Function.minimalPeriod σ x * (m / Function.minimalPeriod σ x) := by
    have := Nat.div_add_mod m (Function.minimalPeriod σ x); omega
  conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, perm_pow_minPer_mul_apply]

lemma perm_pow_injective_lt_minPer (σ : Equiv.Perm X) (x : X)
    {a b : ℕ} (ha : a < Function.minimalPeriod σ x) (hb : b < Function.minimalPeriod σ x)
    (he : (σ ^ a) x = (σ ^ b) x) : a = b := by
  by_contra hne
  have hlt : ∀ u v : ℕ, u < v → v < Function.minimalPeriod σ x → (σ ^ u) x = (σ ^ v) x → False :=
    fun u v huv hv h => by
      have hfp : (σ ^ (v - u)) x = x := (σ ^ u).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' huv.le]; exact h.symm)
      have hpt : Function.IsPeriodicPt σ (v - u) x := by
        change (σ^[v - u]) x = x; rwa [← Equiv.Perm.coe_pow]
      have := Nat.le_of_dvd (by omega) hpt.minimalPeriod_dvd; omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt a b h hb he
  · exact hlt b a h ha he.symm

lemma perm_minPer_le_card (σ : Equiv.Perm X) (x : X) :
    Function.minimalPeriod σ x ≤ Fintype.card X := by
  have hinj : Function.Injective fun i : Fin (Function.minimalPeriod σ x) => (σ ^ i.1) x :=
    fun i j h => Fin.ext (perm_pow_injective_lt_minPer σ x i.2 j.2 h)
  exact (Fintype.card_le_of_injective _ hinj).trans_eq' (Fintype.card_fin _)

lemma perm_minPer_dvd_of_pow_eq (σ : Equiv.Perm X) {u v : X} {d : ℕ} (hd : (σ ^ d) u = v) :
    Function.minimalPeriod σ v ∣ Function.minimalPeriod σ u :=
  (show Function.IsPeriodicPt σ (Function.minimalPeriod σ u) v by
    change (σ^[Function.minimalPeriod σ u]) v = v
    rw [← Equiv.Perm.coe_pow, ← hd, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add,
      Equiv.Perm.mul_apply, perm_pow_minPer_apply]).minimalPeriod_dvd

def permOrb (σ : Equiv.Perm X) (x : X) : Finset X :=
  Finset.univ.filter fun y : X => ∃ j : ℕ, (σ ^ j) x = y

lemma mem_permOrb_self (σ : Equiv.Perm X) (x : X) : x ∈ permOrb σ x :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by simp⟩

lemma permOrb_back (σ : Equiv.Perm X) {x y : X} (hy : y ∈ permOrb σ x) :
    ∃ k : ℕ, (σ ^ k) y = x := by
  obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hy).2
  let p := Function.minimalPeriod σ x
  have hp : 0 < p := perm_minPer_pos σ x
  refine ⟨p - j % p, ?_⟩
  rw [← hj, ← perm_pow_mod_minPer σ x j, ← Equiv.Perm.mul_apply, ← pow_add,
    Nat.sub_add_cancel (Nat.mod_lt j hp).le, perm_pow_minPer_apply]

lemma permOrb_eq_of_mem (σ : Equiv.Perm X) {x y : X} (hy : y ∈ permOrb σ x) :
    permOrb σ y = permOrb σ x := by
  obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hy).2
  obtain ⟨k, hk⟩ := permOrb_back σ hy
  ext z; simp only [permOrb, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨m, hm⟩ => ⟨m + j, by rw [pow_add, Equiv.Perm.mul_apply, hj, hm]⟩,
    fun ⟨m, hm⟩ => ⟨m + k, by rw [pow_add, Equiv.Perm.mul_apply, hk, hm]⟩⟩

lemma minPer_eq_of_mem_permOrb (σ : Equiv.Perm X) {x y : X} (hy : y ∈ permOrb σ x) :
    Function.minimalPeriod σ y = Function.minimalPeriod σ x := by
  obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hy).2
  obtain ⟨k, hk⟩ := permOrb_back σ hy
  exact Nat.dvd_antisymm (perm_minPer_dvd_of_pow_eq σ hj) (perm_minPer_dvd_of_pow_eq σ hk)

lemma card_permOrb (σ : Equiv.Perm X) (x : X) :
    (permOrb σ x).card = Function.minimalPeriod σ x := by
  let p := Function.minimalPeriod σ x
  have hp : 0 < p := perm_minPer_pos σ x
  have heq : permOrb σ x = Finset.univ.image fun i : Fin p => (σ ^ i.1) x := by
    ext y; simp only [permOrb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨j, hj⟩ => ⟨⟨j % p, Nat.mod_lt j hp⟩, by rw [perm_pow_mod_minPer, hj]⟩,
      fun ⟨i, hi⟩ => ⟨i.1, hi⟩⟩
  rw [heq, Finset.card_image_of_injective _ fun i j h => Fin.ext (perm_pow_injective_lt_minPer σ x i.2 j.2 h),
    Finset.card_univ, Fintype.card_fin]

lemma minPer_conj {Y : Type*} [Fintype Y] [DecidableEq Y]
    (e : Y ≃ X) (τ : Equiv.Perm Y) (x : X) :
    Function.minimalPeriod (Equiv.permCongr e τ) x = Function.minimalPeriod τ (e.symm x) := by
  have hpow : ∀ k : ℕ, ((Equiv.permCongr e τ) ^ k) x = e ((τ ^ k) (e.symm x)) := fun k => by
    induction k with
    | zero => simp [Equiv.Perm.one_apply]
    | succ k ih => rw [perm_pow_succ_apply, ih, perm_pow_succ_apply]; simp [Equiv.permCongr_apply]
  exact Nat.dvd_antisymm
    ((show Function.IsPeriodicPt (Equiv.permCongr e τ) (Function.minimalPeriod τ (e.symm x)) x by
      change ((Equiv.permCongr e τ)^[Function.minimalPeriod τ (e.symm x)]) x = x
      rw [← Equiv.Perm.coe_pow, hpow, perm_pow_minPer_apply, e.apply_symm_apply]).minimalPeriod_dvd)
    ((show Function.IsPeriodicPt τ (Function.minimalPeriod (Equiv.permCongr e τ) x) (e.symm x) by
      change (τ^[Function.minimalPeriod (Equiv.permCongr e τ) x]) (e.symm x) = e.symm x
      rw [← Equiv.Perm.coe_pow]; apply e.injective
      rw [← hpow, perm_pow_minPer_apply, e.apply_symm_apply]).minimalPeriod_dvd)

end PermOrbits

/-! ### Cycle length, cycle count, Ewens weight, and `ewensM` -/

def cycLen {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) (x : X) : ℕ :=
  ((List.range (Fintype.card X + 1)).filter (fun j => decide (0 < j ∧ (σ ^ j) x = x))).headD 0

lemma cycLen_eq_minimalPeriod {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Equiv.Perm X) (x : X) : cycLen σ x = Function.minimalPeriod σ x := by
  have hp_pos := perm_minPer_pos σ x
  have hp_le := perm_minPer_le_card σ x
  have hmem : ∀ j : ℕ, j ∈ (List.range (Fintype.card X + 1)).filter
      (fun j => decide (0 < j ∧ (σ ^ j) x = x)) ↔
      j < Fintype.card X + 1 ∧ 0 < j ∧ (σ ^ j) x = x := fun j => by
    simp [List.mem_filter, List.mem_range]
  have hne : (List.range (Fintype.card X + 1)).filter
      (fun j => decide (0 < j ∧ (σ ^ j) x = x)) ≠ [] := fun he => by
    have hm := (hmem _).mpr ⟨by omega, hp_pos, perm_pow_minPer_apply σ x⟩
    rw [he] at hm; exact List.not_mem_nil hm
  have hpw : ((List.range (Fintype.card X + 1)).filter
      (fun j => decide (0 < j ∧ (σ ^ j) x = x))).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  cases hL : (List.range (Fintype.card X + 1)).filter
      (fun j => decide (0 < j ∧ (σ ^ j) x = x)) with
  | nil => exact absurd hL hne
  | cons a tl =>
    unfold cycLen; rw [hL, List.headD_cons]
    have ha := (hmem a).mp (hL ▸ List.mem_cons_self)
    have hpt : Function.IsPeriodicPt σ a x := by
      change (σ^[a]) x = x; rw [← Equiv.Perm.coe_pow]; exact ha.2.2
    have hle1 : Function.minimalPeriod σ x ≤ a := Nat.le_of_dvd ha.2.1 hpt.minimalPeriod_dvd
    have hp_mem : Function.minimalPeriod σ x ∈ a :: tl :=
      hL ▸ (hmem _).mpr ⟨by omega, hp_pos, perm_pow_minPer_apply σ x⟩
    rcases List.mem_cons.mp hp_mem with heq | htl
    · exact heq.symm
    · rw [hL, List.pairwise_cons] at hpw
      exact absurd (hpw.1 _ htl) (not_lt_of_ge hle1)

def cycCount {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) : ℕ :=
  (Finset.univ.image fun x : X => permOrb σ x).card

lemma cycCount_eq_sum_inv_len {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) :
    (cycCount σ : ℝ) = ∑ x : X, (1 : ℝ) / (Function.minimalPeriod σ x : ℝ) := by
  have hsum_fib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset X))
    (t := Finset.univ.image (permOrb σ)) (g := permOrb σ)
    (f := fun x => (1 : ℝ) / (Function.minimalPeriod σ x : ℝ))
    (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))
  rw [← hsum_fib]
  have hconst : ∀ O ∈ Finset.univ.image (permOrb σ),
      ∑ x ∈ Finset.univ.filter (fun y => permOrb σ y = O), (1 : ℝ) / (Function.minimalPeriod σ x : ℝ) = 1 := by
    intro O hO; obtain ⟨x0, _, rfl⟩ := Finset.mem_image.mp hO
    have hf : Finset.univ.filter (fun y => permOrb σ y = permOrb σ x0) = permOrb σ x0 := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h ▸ mem_permOrb_self σ y, fun h => permOrb_eq_of_mem σ h⟩
    rw [hf, Finset.sum_congr rfl fun y hy => by rw [minPer_eq_of_mem_permOrb σ hy],
      Finset.sum_const, card_permOrb σ x0, nsmul_eq_mul, mul_one_div]
    exact div_self (by exact_mod_cast (perm_minPer_pos σ x0).ne')
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl

def ewensWt {X : Type*} [Fintype X] [DecidableEq X] (q : ℕ) (σ : Equiv.Perm X) : ℝ :=
  ∏ x : X, (q : ℝ) ^ ((1 : ℝ) / (cycLen σ x : ℝ))

lemma ewensWt_eq_pow {X : Type*} [Fintype X] [DecidableEq X] {q : ℕ} (hq : 1 ≤ q)
    (σ : Equiv.Perm X) : ewensWt q σ = (q : ℝ) ^ cycCount σ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  unfold ewensWt
  have hrew : ∀ x : X, (q : ℝ) ^ ((1 : ℝ) / (cycLen σ x : ℝ)) =
      Real.exp (Real.log (q : ℝ) * ((1 : ℝ) / (Function.minimalPeriod σ x : ℝ))) := fun x => by
    rw [cycLen_eq_minimalPeriod, Real.rpow_def_of_pos hq_pos]
  simp_rw [hrew, ← Real.exp_sum, ← Finset.mul_sum, ← cycCount_eq_sum_inv_len,
    ← Real.rpow_def_of_pos hq_pos, Real.rpow_natCast]

def cycNum {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) (j : ℕ) : ℕ :=
  if j = 0 then 0 else (Finset.univ.filter fun x : X => Function.minimalPeriod σ x = j).card / j

def cycNumR {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) (j : ℕ) : ℝ :=
  ((Finset.univ.filter fun x : X => cycLen σ x = j).card : ℝ) / (j : ℝ)

lemma mul_cycNum_eq_card {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Equiv.Perm X) {j : ℕ} (hj : 1 ≤ j) :
    j * cycNum σ j = (Finset.univ.filter fun x : X => Function.minimalPeriod σ x = j).card := by
  unfold cycNum; rw [if_neg (by omega)]
  let S := Finset.univ.filter fun x : X => Function.minimalPeriod σ x = j
  have hdvd : j ∣ S.card := by
    have hsum := Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image (permOrb σ))
      (g := permOrb σ) (f := fun _ => (1 : ℕ)) (fun x hx => Finset.mem_image_of_mem _ hx)
    have h1 : S.card = ∑ O ∈ S.image (permOrb σ), (S.filter fun y => permOrb σ y = O).card := by
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using hsum.symm
    rw [h1]; refine Finset.dvd_sum fun O hO => ?_
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hO
    have heq : (S.filter fun y => permOrb σ y = permOrb σ x0) = permOrb σ x0 := by
      ext y; simp only [Finset.mem_filter, S, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ => h ▸ mem_permOrb_self σ y,
        fun hy => ⟨(minPer_eq_of_mem_permOrb σ hy).trans (Finset.mem_filter.mp hx0).2, permOrb_eq_of_mem σ hy⟩⟩
    rw [heq, card_permOrb σ x0, (Finset.mem_filter.mp hx0).2]
  exact Nat.mul_div_cancel' hdvd

lemma cycNumR_eq_cycNum {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Equiv.Perm X) {j : ℕ} (hj : 1 ≤ j) : cycNumR σ j = (cycNum σ j : ℝ) := by
  unfold cycNumR; simp_rw [cycLen_eq_minimalPeriod]
  rw [← mul_cycNum_eq_card σ hj, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]

/-- Ewens normalization constant `M_n(q) = C(n + q - 1, q - 1)` for `q ≥ 1`. -/
def ewensM (q n : ℕ) : ℕ := Nat.choose (n + q - 1) (q - 1)

lemma ewensM_pos {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : 0 < ewensM q n :=
  Nat.choose_pos (by omega)

lemma ewensM_zero (q : ℕ) : ewensM q 0 = 1 := by
  unfold ewensM; simp

lemma ewensM_recurrence {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (n + 1) * ewensM q (n + 1) = (n + q) * ewensM q n := by
  unfold ewensM
  have h1 : n + 1 + q - 1 = n + q := by omega
  rw [h1]
  have hs2 : (n + q).choose (q - 1) = (n + q).choose (n + 1) := by
    rw [← Nat.choose_symm (by omega : q - 1 ≤ n + q)]; congr 1; omega
  have hs3 : (n + q - 1).choose (q - 1) = (n + q - 1).choose n := by
    rw [← Nat.choose_symm (by omega : n ≤ n + q - 1)]; congr 1; omega
  rw [hs2, hs3]
  have hfact := Nat.add_one_mul_choose_eq (n + q - 1) n
  rw [show n + q - 1 + 1 = n + q by omega] at hfact
  linarith

lemma sum_pow_cycCount_eq {q : ℕ} (hq : 1 ≤ q) :
    ∀ n : ℕ, ∑ σ : Equiv.Perm (Fin n), (q : ℝ) ^ cycCount σ = (n.factorial : ℝ) * (ewensM q n : ℝ) := by
  intro n; induction n with
  | zero => rw [ewensM_zero]; simp [cycCount, Fintype.card_unique]
  | succ n ih =>
    have hsplit : ∑ σ : Equiv.Perm (Fin (n + 1)), (q : ℝ) ^ cycCount σ =
        ((q : ℝ) + (n : ℝ)) * ∑ τ : Equiv.Perm (Fin n), (q : ℝ) ^ cycCount τ := by
      let extP (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
        Equiv.ofBijective (fun x : Fin (n + 1) =>
          if hx : x.1 < n then (τ ⟨x.1, hx⟩).castSucc else Fin.last n)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => by
            by_cases ha : a.1 < n <;> by_cases hb : b.1 < n
            · simp only [dif_pos ha, dif_pos hb] at hab
              exact Fin.ext (by
                have h := congrArg Fin.val (τ.injective (Fin.castSucc_injective n hab))
                exact h)
            · simp only [dif_pos ha, dif_neg hb] at hab
              exact absurd (congrArg Fin.val hab) (by simp; omega)
            · simp only [dif_neg ha, dif_pos hb] at hab
              exact absurd (congrArg Fin.val hab) (by simp; omega)
            · exact Fin.ext (by omega), rfl⟩)
      have hext_c : ∀ τ (i : Fin n), extP τ i.castSucc = (τ i).castSucc := fun τ i => by
        change (if h : i.1 < n then (τ ⟨i.1, h⟩).castSucc else _) = _; rw [dif_pos i.2]
      have hext_l : ∀ τ, extP τ (Fin.last n) = Fin.last n := fun τ => by
        change (if h : n < n then _ else Fin.last n) = _; simp
      have hext_pow : ∀ τ (k : ℕ) (i : Fin n), ((extP τ) ^ k) i.castSucc = ((τ ^ k) i).castSucc := fun τ k i => by
        induction k with | zero => simp [Equiv.Perm.one_apply] | succ k ihk =>
          rw [perm_pow_succ_apply, ihk, hext_c, perm_pow_succ_apply]
      let emb (τ : Equiv.Perm (Fin n)) (y : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
        Equiv.swap y (Fin.last n) * extP τ
      have hext_cyc : ∀ τ : Equiv.Perm (Fin n), cycCount (emb τ (Fin.last n)) = cycCount τ + 1 := fun τ => by
        have hσ : emb τ (Fin.last n) = extP τ := by
          apply Equiv.ext; intro x; change Equiv.swap (Fin.last n) (Fin.last n) (extP τ x) = extP τ x; simp
        rw [hσ]
        have hmp_c : ∀ i : Fin n, Function.minimalPeriod (extP τ) i.castSucc = Function.minimalPeriod τ i := fun i =>
          Nat.dvd_antisymm
            ((show Function.IsPeriodicPt (extP τ) (Function.minimalPeriod τ i) i.castSucc by
              change ((extP τ)^[Function.minimalPeriod τ i]) _ = _
              rw [← Equiv.Perm.coe_pow, hext_pow, perm_pow_minPer_apply]).minimalPeriod_dvd)
            ((show Function.IsPeriodicPt τ (Function.minimalPeriod (extP τ) i.castSucc) i by
              change (τ^[Function.minimalPeriod (extP τ) i.castSucc]) _ = _
              rw [← Equiv.Perm.coe_pow]; apply Fin.castSucc_injective n
              rw [← hext_pow, perm_pow_minPer_apply]).minimalPeriod_dvd)
        have hmp_l : Function.minimalPeriod (extP τ) (Fin.last n) = 1 :=
          Nat.dvd_antisymm ((show Function.IsPeriodicPt (extP τ) 1 (Fin.last n) by
            simp [Function.IsPeriodicPt, Function.IsFixedPt, hext_l]).minimalPeriod_dvd) (one_dvd _)
        have hR : (cycCount (extP τ) : ℝ) = (cycCount τ : ℝ) + 1 := by
          rw [cycCount_eq_sum_inv_len, cycCount_eq_sum_inv_len, Fin.sum_univ_castSucc]
          simp_rw [hmp_c, hmp_l, Nat.cast_one, div_one]
        exact_mod_cast hR
      have hswap_cyc : ∀ (τ : Equiv.Perm (Fin n)) (i : Fin n),
          cycCount (emb τ i.castSucc) = cycCount τ := fun τ i => by
        let σ := emb τ i.castSucc
        let a : Fin (n + 1) := (τ.symm i).castSucc
        let b : Fin (n + 1) := Fin.last n
        have hσ_eq : ∀ x : Fin (n + 1), σ x = extP τ (Equiv.swap a b x) := fun x => by
          change Equiv.swap i.castSucc (Fin.last n) (extP τ x) = extP τ (Equiv.swap a b x)
          by_cases h1 : x = a
          · subst h1; rw [Equiv.swap_apply_left, hext_l, hext_c]
            have : τ (τ.symm i) = i := τ.apply_symm_apply i
            rw [this, Equiv.swap_apply_left]
          · by_cases h2 : x = b
            · subst h2; rw [Equiv.swap_apply_right, hext_l, hext_c]
              have : τ (τ.symm i) = i := τ.apply_symm_apply i
              rw [this, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
              have hx_lt : x.1 < n := by
                have hlt : x.1 < n + 1 := x.2
                have hne : x.1 ≠ n := fun h => h2 (Fin.ext h)
                omega
              let x' : Fin n := ⟨x.1, hx_lt⟩
              have hx_eq : x = x'.castSucc := Fin.ext rfl
              rw [hx_eq, hext_c]
              have hne1 : (τ x').castSucc ≠ i.castSucc := fun he => h1 (by
                rw [hx_eq]; dsimp [a]; congr 1
                exact τ.injective (by rw [Fin.castSucc_injective n he, τ.apply_symm_apply]))
              rw [Equiv.swap_apply_of_ne_of_ne hne1 (Fin.castSucc_ne_last _)]
        let l0 := Function.minimalPeriod τ i
        have hl0_pos : 0 < l0 := perm_minPer_pos τ i
        have hpow_b : ∀ m : ℕ, 1 ≤ m → m ≤ l0 → (σ ^ m) b = ((τ ^ (m - 1)) i).castSucc := fun m hm1 hm2 => by
          induction m with
          | zero => omega
          | succ m ihm =>
            cases m with
            | zero =>
              change σ b = i.castSucc
              rw [hσ_eq, Equiv.swap_apply_right, hext_c, τ.apply_symm_apply]
            | succ m =>
              rw [perm_pow_succ_apply, ihm (by omega) (by omega), Nat.add_sub_cancel, hσ_eq]
              have hna : ((τ ^ m) i).castSucc ≠ a := fun he => by
                have h1 : (τ ^ m) i = τ.symm i := Fin.castSucc_injective n he
                have h2 : (τ ^ (m + 1)) i = i := by rw [perm_pow_succ_apply, h1, τ.apply_symm_apply]
                have hpt : Function.IsPeriodicPt τ (m + 1) i := by
                  change (τ^[m + 1]) i = i; rwa [← Equiv.Perm.coe_pow]
                have := Nat.le_of_dvd (by omega) hpt.minimalPeriod_dvd; omega
              rw [Equiv.swap_apply_of_ne_of_ne hna (Fin.castSucc_ne_last _), hext_c,
                show m + 1 + 1 - 1 = m + 1 by omega, perm_pow_succ_apply]
        have hback_b : (σ ^ (l0 + 1)) b = b := by
          rw [perm_pow_succ_apply, hpow_b l0 hl0_pos le_rfl, hσ_eq]
          have h1 : (τ ^ (l0 - 1)) i = τ.symm i := by
            apply τ.injective; rw [τ.apply_symm_apply, ← perm_pow_succ_apply,
              Nat.sub_add_cancel hl0_pos, perm_pow_minPer_apply]
          rw [h1]; change extP τ (Equiv.swap a b a) = b; rw [Equiv.swap_apply_left, hext_l]
        have hmp_b : Function.minimalPeriod σ b = l0 + 1 := by
          have hd := (show Function.IsPeriodicPt σ (l0 + 1) b by
            change (σ^[l0 + 1]) b = b; rwa [← Equiv.Perm.coe_pow]).minimalPeriod_dvd
          have hpos := perm_minPer_pos σ b
          have hge : l0 + 1 ≤ Function.minimalPeriod σ b := by
            by_contra hlt; push Not at hlt
            have hfp := perm_pow_minPer_apply σ b
            rw [hpow_b _ hpos (by omega)] at hfp
            exact Fin.castSucc_ne_last _ hfp
          exact le_antisymm (Nat.le_of_dvd (by omega) hd) hge
        have hmp_c : ∀ j : Fin n, Function.minimalPeriod σ j.castSucc =
            if j ∈ permOrb τ i then l0 + 1 else Function.minimalPeriod τ j := fun j => by
          by_cases hj : j ∈ permOrb τ i
          · rw [if_pos hj]; obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hj).2
            let r := m % l0
            have hr : (τ ^ r) i = j := by rw [perm_pow_mod_minPer, hm]
            have hreach : (σ ^ (r + 1)) b = j.castSucc := by
              rw [hpow_b (r + 1) (by omega) (Nat.mod_lt m hl0_pos), Nat.add_sub_cancel, hr]
            have hback' : (σ ^ (l0 - r)) j.castSucc = b := by
              rw [← hreach, ← Equiv.Perm.mul_apply, ← pow_add,
                show l0 - r + (r + 1) = l0 + 1 by have := Nat.mod_lt m hl0_pos; omega, hback_b]
            exact (Nat.dvd_antisymm (perm_minPer_dvd_of_pow_eq σ hreach)
              (perm_minPer_dvd_of_pow_eq σ hback')).trans hmp_b
          · rw [if_neg hj]
            have hpow_out : ∀ k : ℕ, (σ ^ k) j.castSucc = ((τ ^ k) j).castSucc := fun k => by
              induction k with | zero => simp [Equiv.Perm.one_apply] | succ k ihk =>
                rw [perm_pow_succ_apply, ihk, hσ_eq]
                have hna : ((τ ^ k) j).castSucc ≠ a := fun he => by
                  have h1 : (τ ^ k) j = τ.symm i := Fin.castSucc_injective n he
                  have h2 : (τ ^ (k + 1)) j = i := by rw [perm_pow_succ_apply, h1, τ.apply_symm_apply]
                  have hi_orb : i ∈ permOrb τ j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + 1, h2⟩
                  obtain ⟨m, hm⟩ := permOrb_back τ hi_orb
                  exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, hm⟩)
                rw [Equiv.swap_apply_of_ne_of_ne hna (Fin.castSucc_ne_last _), hext_c, perm_pow_succ_apply]
            exact Nat.dvd_antisymm
              ((show Function.IsPeriodicPt σ (Function.minimalPeriod τ j) j.castSucc by
                change (σ^[Function.minimalPeriod τ j]) _ = _
                rw [← Equiv.Perm.coe_pow, hpow_out, perm_pow_minPer_apply]).minimalPeriod_dvd)
              ((show Function.IsPeriodicPt τ (Function.minimalPeriod σ j.castSucc) j by
                change (τ^[Function.minimalPeriod σ j.castSucc]) _ = _
                rw [← Equiv.Perm.coe_pow]; apply Fin.castSucc_injective n
                rw [← hpow_out, perm_pow_minPer_apply]).minimalPeriod_dvd)
        have hR : (cycCount σ : ℝ) = (cycCount τ : ℝ) := by
          rw [cycCount_eq_sum_inv_len, cycCount_eq_sum_inv_len, Fin.sum_univ_castSucc,
            show (Fin.last n) = b from rfl, hmp_b]
          simp_rw [hmp_c]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j ∈ permOrb τ i),
            ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j ∈ permOrb τ i)]
          have hfilt : Finset.univ.filter (fun j : Fin n => j ∈ permOrb τ i) = permOrb τ i := by ext; simp
          rw [hfilt]
          have hrest : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ permOrb τ i),
              (1 : ℝ) / ((if j ∈ permOrb τ i then l0 + 1 else Function.minimalPeriod τ j : ℕ) : ℝ) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ permOrb τ i),
              (1 : ℝ) / (Function.minimalPeriod τ j : ℝ) :=
            Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.mem_filter.mp hj).2]
          have hO1 : ∑ j ∈ permOrb τ i,
              (1 : ℝ) / ((if j ∈ permOrb τ i then l0 + 1 else Function.minimalPeriod τ j : ℕ) : ℝ) +
              (1 : ℝ) / ((l0 + 1 : ℕ) : ℝ) = 1 := by
            rw [Finset.sum_congr rfl fun j hj => by rw [if_pos hj], Finset.sum_const, card_permOrb τ i,
              nsmul_eq_mul, mul_one_div,
              show (l0 : ℝ) / ((l0 + 1 : ℕ) : ℝ) + 1 / ((l0 + 1 : ℕ) : ℝ) =
                ((l0 + 1 : ℕ) : ℝ) / ((l0 + 1 : ℕ) : ℝ) by push_cast; ring, div_self (by positivity)]
          have hO2 : ∑ j ∈ permOrb τ i, (1 : ℝ) / (Function.minimalPeriod τ j : ℝ) = 1 := by
            rw [Finset.sum_congr rfl fun j hj => by rw [minPer_eq_of_mem_permOrb τ hj],
              Finset.sum_const, card_permOrb τ i, nsmul_eq_mul, mul_one_div, div_self (by exact_mod_cast hl0_pos.ne')]
          linarith
        exact_mod_cast hR
      have hbij : ∑ σ : Equiv.Perm (Fin (n + 1)), (q : ℝ) ^ cycCount σ =
          ∑ p : Equiv.Perm (Fin n) × Fin (n + 1), (q : ℝ) ^ cycCount (emb p.1 p.2) := by
        symm; refine Finset.sum_bij (fun p _ => emb p.1 p.2) (fun _ _ => Finset.mem_univ _)
          (fun ⟨τ₁, y₁⟩ _ ⟨τ₂, y₂⟩ _ he => by
            have hy : y₁ = y₂ := by
              have h := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n)) he
              change Equiv.swap y₁ (Fin.last n) (extP τ₁ (Fin.last n)) =
                Equiv.swap y₂ (Fin.last n) (extP τ₂ (Fin.last n)) at h
              rw [hext_l, hext_l, Equiv.swap_apply_right, Equiv.swap_apply_right] at h; exact h
            subst hy
            have hτ : τ₁ = τ₂ := Equiv.ext fun i => Fin.castSucc_injective n (by
              have h := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => Equiv.swap y₁ (Fin.last n) (σ i.castSucc)) he
              change Equiv.swap y₁ (Fin.last n) (Equiv.swap y₁ (Fin.last n) (extP τ₁ i.castSucc)) =
                Equiv.swap y₁ (Fin.last n) (Equiv.swap y₁ (Fin.last n) (extP τ₂ i.castSucc)) at h
              rw [hext_c, hext_c, Equiv.swap_apply_self, Equiv.swap_apply_self] at h; exact h)
            subst hτ; rfl)
          (fun σ _ => by
            let y := σ (Fin.last n)
            let g := Equiv.swap y (Fin.last n) * σ
            have hg_l : g (Fin.last n) = Fin.last n := by
              change Equiv.swap y (Fin.last n) (σ (Fin.last n)) = Fin.last n
              exact Equiv.swap_apply_left y (Fin.last n)
            let τf (i : Fin n) : Fin n := ⟨(g i.castSucc).1, by
              have hne : g i.castSucc ≠ Fin.last n := fun h =>
                Fin.castSucc_ne_last i (g.injective (h.trans hg_l.symm))
              have hlt : (g i.castSucc).1 < n + 1 := (g i.castSucc).2
              have hne_v : (g i.castSucc).1 ≠ n := fun h => hne (Fin.ext h)
              omega⟩
            let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τf
              ((Fintype.bijective_iff_injective_and_card τf).mpr ⟨fun a b hab =>
                Fin.castSucc_injective n (g.injective (Fin.ext (by
                  have := congrArg Fin.val hab; exact this))), rfl⟩)
            refine ⟨(τ, y), Finset.mem_univ _, Equiv.ext fun x => ?_⟩
            by_cases hx : x.1 < n
            · let x' : Fin n := ⟨x.1, hx⟩
              have hx_eq : x = x'.castSucc := Fin.ext rfl
              rw [hx_eq]; change Equiv.swap y (Fin.last n) (extP τ x'.castSucc) = σ x'.castSucc
              rw [hext_c]
              have hτx : (τ x').castSucc = g x'.castSucc := Fin.ext rfl
              rw [hτx]; change Equiv.swap y (Fin.last n) (Equiv.swap y (Fin.last n) (σ x'.castSucc)) = σ x'.castSucc
              exact Equiv.swap_apply_self y (Fin.last n) _
            · have hlt : x.1 < n + 1 := x.2
              have he : x = Fin.last n := Fin.ext (by change x.1 = n; omega)
              rw [he]; change Equiv.swap y (Fin.last n) (extP τ (Fin.last n)) = σ (Fin.last n)
              rw [hext_l, Equiv.swap_apply_right])
          (fun _ _ => rfl)
      rw [hbij, Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_castSucc, hext_cyc, hswap_cyc, pow_succ, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    rw [hsplit, ih, Nat.factorial_succ]; push_cast
    have hrec := congrArg (fun m : ℕ => (m : ℝ)) (ewensM_recurrence hq n)
    push_cast at hrec
    calc ((q : ℝ) + (n : ℝ)) * ((n.factorial : ℝ) * (ewensM q n : ℝ))
        = (n.factorial : ℝ) * (((n : ℝ) + (q : ℝ)) * (ewensM q n : ℝ)) := by ring
      _ = (n.factorial : ℝ) * (((n : ℝ) + 1) * (ewensM q (n + 1) : ℝ)) := by rw [← hrec]
      _ = ((n : ℝ) + 1) * (n.factorial : ℝ) * (ewensM q (n + 1) : ℝ) := by ring

/-- Ewens(`q`) probability expectation on `Equiv.Perm X`. -/
def ewensE {X : Type*} [Fintype X] [DecidableEq X] (q : ℕ) (f : Equiv.Perm X → ℝ) : ℝ :=
  (∑ σ : Equiv.Perm X, ewensWt q σ * f σ) / (∑ σ : Equiv.Perm X, ewensWt q σ)

lemma sum_ewensWt_eq {X : Type*} [Fintype X] [DecidableEq X] {q : ℕ} (hq : 1 ≤ q) :
    ∑ σ : Equiv.Perm X, ewensWt q σ = ((Fintype.card X).factorial : ℝ) * (ewensM q (Fintype.card X) : ℝ) := by
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  have hbij : ∑ σ : Equiv.Perm X, ewensWt q σ = ∑ τ : Equiv.Perm (Fin (Fintype.card X)), (q : ℝ) ^ cycCount τ := by
    refine (Equiv.sum_comp (Equiv.permCongr e) (fun σ => ewensWt q σ)).symm.trans ?_
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [ewensWt_eq_pow hq]; congr 1
    have hR : (cycCount (Equiv.permCongr e τ) : ℝ) = (cycCount τ : ℝ) := by
      rw [cycCount_eq_sum_inv_len, cycCount_eq_sum_inv_len]
      exact Fintype.sum_equiv e.symm _ _ fun x => by rw [minPer_conj e τ x]
    exact_mod_cast hR
  rw [hbij, sum_pow_cycCount_eq hq]

lemma sum_ewensWt_realizing_fixed {X : Type*} [Fintype X] [DecidableEq X]
    {q k : ℕ} (hq : 1 ≤ q) (τ₀ : Equiv.Perm (Fin k)) :
    ∑ φ : Fin k ↪ X, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm X => ∀ i : Fin k, σ (φ i) = φ (τ₀ i)),
      ewensWt q σ =
      ((Fintype.card X).descFactorial k : ℝ) * (q : ℝ) ^ cycCount τ₀ *
        (((Fintype.card X - k).factorial : ℝ) * (ewensM q (Fintype.card X - k) : ℝ)) := by
  have hinner : ∀ φ : Fin k ↪ X,
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm X => ∀ i : Fin k, σ (φ i) = φ (τ₀ i)),
        ewensWt q σ =
        (q : ℝ) ^ cycCount τ₀ *
          (((Fintype.card X - k).factorial : ℝ) * (ewensM q (Fintype.card X - k) : ℝ)) := by
    intro φ
    let S : Finset X := Finset.univ.image φ
    have hS_card : S.card = k := by rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_fin]
    have hSc_card : Fintype.card ↥(Sᶜ) = Fintype.card X - k := by rw [Fintype.card_coe, Finset.card_compl, hS_card]
    let eC : Fin (Fintype.card X - k) ≃ ↥(Sᶜ) := (Fintype.equivFinOfCardEq hSc_card).symm
    let build (ρ : Equiv.Perm (Fin (Fintype.card X - k))) : Equiv.Perm X :=
      let g (x : X) : X :=
        if hx : x ∈ S then φ (τ₀ (Classical.choose (Finset.mem_image.mp hx)))
        else (eC (ρ (eC.symm ⟨x, Finset.mem_compl.mpr hx⟩))).1
      Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨fun x y hxy => by
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
        · dsimp only [g] at hxy; rw [dif_pos hx, dif_pos hy] at hxy
          have hi := τ₀.injective (φ.injective hxy)
          rw [← (Classical.choose_spec (Finset.mem_image.mp hx)).2,
              ← (Classical.choose_spec (Finset.mem_image.mp hy)).2, hi]
        · dsimp only [g] at hxy; rw [dif_pos hx, dif_neg hy] at hxy
          exact absurd (Finset.mem_image_of_mem φ (Finset.mem_univ _)) (hxy ▸ Finset.mem_compl.mp (eC _).2)
        · dsimp only [g] at hxy; rw [dif_neg hx, dif_pos hy] at hxy
          exact absurd (Finset.mem_image_of_mem φ (Finset.mem_univ _)) (hxy.symm ▸ Finset.mem_compl.mp (eC _).2)
        · dsimp only [g] at hxy; rw [dif_neg hx, dif_neg hy] at hxy
          exact congrArg Subtype.val (eC.symm.injective (ρ.injective (eC.injective (Subtype.ext hxy)))), rfl⟩)
    have hbuild_φ : ∀ ρ i, build ρ (φ i) = φ (τ₀ i) := fun ρ i => by
      have hm : φ i ∈ S := Finset.mem_image_of_mem φ (Finset.mem_univ i)
      change (if hx : φ i ∈ S then φ (τ₀ (Classical.choose (Finset.mem_image.mp hx))) else _) = φ (τ₀ i)
      rw [dif_pos hm, φ.injective (Classical.choose_spec (Finset.mem_image.mp hm)).2]
    have hbuild_C : ∀ ρ j, build ρ (eC j).1 = (eC (ρ j)).1 := fun ρ j => by
      have hnm : (eC j).1 ∉ S := Finset.mem_compl.mp (eC j).2
      change (if hx : (eC j).1 ∈ S then _ else (eC (ρ (eC.symm ⟨(eC j).1, _⟩))).1) = _
      rw [dif_neg hnm]; simp [eC.symm_apply_apply]
    have hbuild_cyc : ∀ ρ, cycCount (build ρ) = cycCount τ₀ + cycCount ρ := fun ρ => by
      have hpow_φ : ∀ m i, ((build ρ) ^ m) (φ i) = φ ((τ₀ ^ m) i) := fun m i => by
        induction m with | zero => simp [Equiv.Perm.one_apply] | succ m ih =>
          rw [perm_pow_succ_apply, ih, hbuild_φ, perm_pow_succ_apply]
      have hpow_C : ∀ m j, ((build ρ) ^ m) (eC j).1 = (eC ((ρ ^ m) j)).1 := fun m j => by
        induction m with | zero => simp [Equiv.Perm.one_apply] | succ m ih =>
          rw [perm_pow_succ_apply, ih, hbuild_C, perm_pow_succ_apply]
      have hmp_φ : ∀ i, Function.minimalPeriod (build ρ) (φ i) = Function.minimalPeriod τ₀ i := fun i =>
        Nat.dvd_antisymm
          ((show Function.IsPeriodicPt (build ρ) (Function.minimalPeriod τ₀ i) (φ i) by
            change ((build ρ)^[Function.minimalPeriod τ₀ i]) _ = _
            rw [← Equiv.Perm.coe_pow, hpow_φ, perm_pow_minPer_apply]).minimalPeriod_dvd)
          ((show Function.IsPeriodicPt τ₀ (Function.minimalPeriod (build ρ) (φ i)) i by
            change (τ₀^[Function.minimalPeriod (build ρ) (φ i)]) _ = _
            rw [← Equiv.Perm.coe_pow]; apply φ.injective
            rw [← hpow_φ, perm_pow_minPer_apply]).minimalPeriod_dvd)
      have hmp_C : ∀ j, Function.minimalPeriod (build ρ) (eC j).1 = Function.minimalPeriod ρ j := fun j =>
        Nat.dvd_antisymm
          ((show Function.IsPeriodicPt (build ρ) (Function.minimalPeriod ρ j) (eC j).1 by
            change ((build ρ)^[Function.minimalPeriod ρ j]) _ = _
            rw [← Equiv.Perm.coe_pow, hpow_C, perm_pow_minPer_apply]).minimalPeriod_dvd)
          ((show Function.IsPeriodicPt ρ (Function.minimalPeriod (build ρ) (eC j).1) j by
            change (ρ^[Function.minimalPeriod (build ρ) (eC j).1]) _ = _
            rw [← Equiv.Perm.coe_pow]; apply eC.injective; apply Subtype.ext
            rw [← hpow_C, perm_pow_minPer_apply]).minimalPeriod_dvd)
      have hR : (cycCount (build ρ) : ℝ) = (cycCount τ₀ : ℝ) + (cycCount ρ : ℝ) := by
        rw [cycCount_eq_sum_inv_len, cycCount_eq_sum_inv_len, cycCount_eq_sum_inv_len,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X => x ∈ S)]
        congr 1
        · refine Finset.sum_bij (fun x hx => Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hx).2))
            (fun _ _ => Finset.mem_univ _)
            (fun x hx y hy he => by
              rw [← (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hx).2)).2,
                  ← (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hy).2)).2, he])
            (fun i _ => ⟨φ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem φ (Finset.mem_univ i)⟩,
              φ.injective (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem φ (Finset.mem_univ i)))).2⟩)
            (fun x hx => by
              have hspec := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hx).2)).2
              have h1 := hmp_φ (Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hx).2))
              rw [hspec] at h1; rw [h1])
        · refine Finset.sum_bij (fun x hx => eC.symm ⟨x, Finset.mem_compl.mpr (Finset.mem_filter.mp hx).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val (eC.symm.injective h))
            (fun j _ => ⟨(eC j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp (eC j).2⟩, by simp⟩)
            (fun x hx => by
              have h2 := hmp_C (eC.symm ⟨x, Finset.mem_compl.mpr (Finset.mem_filter.mp hx).2⟩)
              have h3 : (eC (eC.symm ⟨x, Finset.mem_compl.mpr (Finset.mem_filter.mp hx).2⟩)).1 = x :=
                congrArg Subtype.val (eC.apply_symm_apply _)
              rw [h3] at h2; rw [h2])
      exact_mod_cast hR
    rw [← sum_pow_cycCount_eq hq (Fintype.card X - k), Finset.mul_sum]; symm
    refine Finset.sum_bij (fun ρ _ => build ρ)
      (fun ρ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbuild_φ ρ⟩)
      (fun ρ₁ _ ρ₂ _ he => Equiv.ext fun j => eC.injective (Subtype.ext (by
        have := congrArg (fun σ : Equiv.Perm X => σ (eC j).1) he; rwa [hbuild_C, hbuild_C] at this)))
      (fun σ hσ => by
        have hσ_φ := (Finset.mem_filter.mp hσ).2
        have hinvS : ∀ x : X, x ∈ S ↔ σ x ∈ S := fun x =>
          ⟨fun hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; rw [hσ_φ i]; exact Finset.mem_image_of_mem φ (Finset.mem_univ _),
           fun hsx => by
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hsx
            have he : x = φ (τ₀.symm i) := σ.injective (by rw [hσ_φ, τ₀.apply_symm_apply, hi])
            rw [he]; exact Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩
        let ρf (j : Fin (Fintype.card X - k)) : Fin (Fintype.card X - k) :=
          eC.symm ⟨σ (eC j).1, Finset.mem_compl.mpr fun hm => Finset.mem_compl.mp (eC j).2 ((hinvS _).mpr hm)⟩
        let ρ : Equiv.Perm (Fin (Fintype.card X - k)) := Equiv.ofBijective ρf
          ((Fintype.bijective_iff_injective_and_card ρf).mpr ⟨fun _ _ h =>
            eC.injective (Subtype.ext (σ.injective (congrArg Subtype.val (eC.symm.injective h)))), rfl⟩)
        refine ⟨ρ, Finset.mem_univ _, Equiv.ext fun x => ?_⟩
        by_cases hx : x ∈ S
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; rw [hbuild_φ, hσ_φ]
        · have hx' : (eC (eC.symm ⟨x, Finset.mem_compl.mpr hx⟩)).1 = x :=
            congrArg Subtype.val (eC.apply_symm_apply _)
          rw [← hx', hbuild_C]
          change (eC (ρf (eC.symm ⟨x, Finset.mem_compl.mpr hx⟩))).1 = σ (eC (eC.symm ⟨x, Finset.mem_compl.mpr hx⟩)).1
          dsimp [ρf]; simp [eC.apply_symm_apply])
      (fun ρ _ => by rw [ewensWt_eq_pow hq, hbuild_cyc, pow_add])
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Canonical block permutation consisting of `a i` disjoint cycles of length `i.1 + 1`. -/
def blockPerm {K : ℕ} (a : Fin K → ℕ) : Equiv.Perm (Σ i : Fin K, Fin (a i) × Fin (i.1 + 1)) where
  toFun := fun ⟨i, r, p⟩ => ⟨i, r, ⟨(p.1 + 1) % (i.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩
  invFun := fun ⟨i, r, p⟩ => ⟨i, r, ⟨(p.1 + i.1) % (i.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩
  left_inv := fun ⟨i, r, p⟩ => by
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext ?_)))
    dsimp only; have hp := p.2
    by_cases h : p.1 + 1 < i.1 + 1
    · rw [Nat.mod_eq_of_lt h, show p.1 + 1 + i.1 = p.1 + (i.1 + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
    · have hp_eq : p.1 = i.1 := by omega
      rw [hp_eq]; simp [Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
  right_inv := fun ⟨i, r, p⟩ => by
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext ?_)))
    dsimp only; have hp := p.2
    by_cases h : p.1 = 0
    · rw [h]; simp [Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
    · rw [show p.1 + i.1 = (p.1 - 1) + (i.1 + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : p.1 - 1 < i.1 + 1), show p.1 - 1 + 1 = p.1 by omega, Nat.mod_eq_of_lt hp]

private lemma blockPerm_pow {K : ℕ} (a : Fin K → ℕ) (m : ℕ) (i : Fin K) (r : Fin (a i)) (p : Fin (i.1 + 1)) :
    ((blockPerm a) ^ m) ⟨i, r, p⟩ = ⟨i, r, ⟨(p.1 + m) % (i.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ := by
  induction m with
  | zero =>
    rw [pow_zero, Equiv.Perm.one_apply]
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext ?_)))
    exact ((congrArg (· % (i.1 + 1)) (Nat.add_zero p.1)).trans (Nat.mod_eq_of_lt p.2)).symm
  | succ m ih =>
    rw [perm_pow_succ_apply, ih]
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext ?_)))
    change ((p.1 + m) % (i.1 + 1) + 1) % (i.1 + 1) = (p.1 + (m + 1)) % (i.1 + 1)
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma blockPerm_minPer {K : ℕ} (a : Fin K → ℕ) (i : Fin K) (r : Fin (a i)) (p : Fin (i.1 + 1)) :
    Function.minimalPeriod (blockPerm a) ⟨i, r, p⟩ = i.1 + 1 := by
  have hd := (show Function.IsPeriodicPt (blockPerm a) (i.1 + 1) ⟨i, r, p⟩ by
    change ((blockPerm a)^[i.1 + 1]) _ = _
    rw [← Equiv.Perm.coe_pow, blockPerm_pow]
    exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt p.2]))))).minimalPeriod_dvd
  have hpos := perm_minPer_pos (blockPerm a) ⟨i, r, p⟩
  have hge : i.1 + 1 ≤ Function.minimalPeriod (blockPerm a) ⟨i, r, p⟩ := by
    by_contra hlt; push Not at hlt
    have hfp := perm_pow_minPer_apply (blockPerm a) ⟨i, r, p⟩
    rw [blockPerm_pow] at hfp
    have hval := congrArg (fun x : Σ i : Fin K, Fin (a i) × Fin (i.1 + 1) => x.2.2.1) hfp
    dsimp only at hval; have hp := p.2
    by_cases hsum : p.1 + Function.minimalPeriod (blockPerm a) ⟨i, r, p⟩ < i.1 + 1
    · rw [Nat.mod_eq_of_lt hsum] at hval; omega
    · rw [show p.1 + Function.minimalPeriod (blockPerm a) ⟨i, r, p⟩ =
          (p.1 + Function.minimalPeriod (blockPerm a) ⟨i, r, p⟩ - (i.1 + 1)) + (i.1 + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
  exact le_antisymm (Nat.le_of_dvd (Nat.succ_pos _) hd) hge

lemma blockPerm_cycCount {K : ℕ} (a : Fin K → ℕ) :
    cycCount (blockPerm a) = ∑ i : Fin K, a i := by
  have hR : (cycCount (blockPerm a) : ℝ) = ((∑ i : Fin K, a i : ℕ) : ℝ) := by
    rw [cycCount_eq_sum_inv_len, Fintype.sum_sigma]
    have hinner : ∀ i : Fin K, ∑ p : Fin (a i) × Fin (i.1 + 1), (1 : ℝ) / (Function.minimalPeriod (blockPerm a) ⟨i, p⟩ : ℝ) = (a i : ℝ) := fun i => by
      rw [Fintype.sum_prod_type]
      simp_rw [blockPerm_minPer, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
      rw [div_self (by positivity : ((i.1 + 1 : ℕ) : ℝ) ≠ 0), mul_one]
    simp_rw [hinner]; push_cast; rfl
  exact_mod_cast hR

/-- Number of embeddings of `blockPerm a` into `σ` equals `∏ i, (i+1)^{a i} * (cycNum σ (i+1))_{a i}`. -/
theorem card_emb_realizing_blockPerm {X : Type*} [Fintype X] [DecidableEq X]
    {K : ℕ} (a : Fin K → ℕ) (σ : Equiv.Perm X) :
    ((Finset.univ.filter fun φ : (Σ i : Fin K, Fin (a i) × Fin (i.1 + 1)) ↪ X =>
        ∀ d, σ (φ d) = φ (blockPerm a d)).card : ℝ) =
      ∏ i : Fin K, (((i.1 + 1 : ℕ) : ℝ) ^ (a i) * ((cycNum σ (i.1 + 1)).descFactorial (a i) : ℝ)) := by
  let D := Σ i : Fin K, Fin (a i) × Fin (i.1 + 1)
  let Cycs (i : Fin K) : Finset (Finset X) :=
    (Finset.univ.filter fun x : X => Function.minimalPeriod σ x = i.1 + 1).image (permOrb σ)
  have hCycs_card : ∀ i : Fin K, (Cycs i).card = cycNum σ (i.1 + 1) := fun i => by
    have hsum := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun x : X => Function.minimalPeriod σ x = i.1 + 1)
      (t := Cycs i) (g := permOrb σ) (f := fun _ => (1 : ℕ)) (fun x hx => Finset.mem_image_of_mem _ hx)
    have hfib : ∀ O ∈ Cycs i, ((Finset.univ.filter fun x : X => Function.minimalPeriod σ x = i.1 + 1).filter
        fun y => permOrb σ y = O).card = i.1 + 1 := fun O hO => by
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hO
      have heq : ((Finset.univ.filter fun x : X => Function.minimalPeriod σ x = i.1 + 1).filter
          fun y => permOrb σ y = permOrb σ x0) = permOrb σ x0 := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ => h ▸ mem_permOrb_self σ y,
          fun hy => ⟨(minPer_eq_of_mem_permOrb σ hy).trans (Finset.mem_filter.mp hx0).2, permOrb_eq_of_mem σ hy⟩⟩
      rw [heq, card_permOrb σ x0, (Finset.mem_filter.mp hx0).2]
    have htot : (Finset.univ.filter fun x : X => Function.minimalPeriod σ x = i.1 + 1).card =
        (Cycs i).card * (i.1 + 1) := by
      simp_rw [Finset.sum_const, smul_eq_mul, mul_one] at hsum
      rw [← hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    have h2 := mul_cycNum_eq_card σ (Nat.succ_pos i.1)
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos i.1) (by linarith)
  let baseEmb (i : Fin K) := {x : Fin (a i) → X //
    (∀ r, Function.minimalPeriod σ (x r) = i.1 + 1) ∧ Function.Injective (fun r => permOrb σ (x r))}
  have hbase_card : ∀ i : Fin K, Fintype.card (baseEmb i) = (i.1 + 1) ^ (a i) * (cycNum σ (i.1 + 1)).descFactorial (a i) := by
    intro i
    have hbij : Fintype.card (baseEmb i) = ∑ g : Fin (a i) ↪ ↥(Cycs i), ∏ r : Fin (a i), (g r).1.card := by
      have hcard_rhs : ∑ g : Fin (a i) ↪ ↥(Cycs i), ∏ r : Fin (a i), (g r).1.card =
          Fintype.card (Σ g : Fin (a i) ↪ ↥(Cycs i), ∀ r : Fin (a i), ↥(g r).1) := by
        rw [Fintype.card_sigma]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Fintype.card_pi]; exact Finset.prod_congr rfl fun r _ => (Fintype.card_coe _).symm
      rw [hcard_rhs]
      refine Fintype.card_congr
        { toFun := fun ⟨x, hp, hinj⟩ =>
            ⟨⟨fun r => ⟨permOrb σ (x r), Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp r⟩)⟩,
              fun _ _ h => hinj (congrArg Subtype.val h)⟩,
             fun r => ⟨x r, mem_permOrb_self σ (x r)⟩⟩
          invFun := fun ⟨g, pick⟩ =>
            ⟨fun r => (pick r).1,
             fun r => by
              obtain ⟨x0, hx0, hx0e⟩ := Finset.mem_image.mp (g r).2
              have hm : (pick r).1 ∈ permOrb σ x0 := by rw [hx0e]; exact (pick r).2
              exact (minPer_eq_of_mem_permOrb σ hm).trans (Finset.mem_filter.mp hx0).2,
             fun r₁ r₂ he => g.injective (Subtype.ext (by
              have hmem : ∀ r, permOrb σ (pick r).1 = (g r).1 := fun r => by
                obtain ⟨x0, _, hx0e⟩ := Finset.mem_image.mp (g r).2
                have hm : (pick r).1 ∈ permOrb σ x0 := by rw [hx0e]; exact (pick r).2
                exact (permOrb_eq_of_mem σ hm).trans hx0e
              rw [← hmem r₁, ← hmem r₂]; exact he))⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨g, pick⟩ => by
            have hg_eq : (⟨fun r => ⟨permOrb σ (pick r).1,
                Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  obtain ⟨x0, hx0, hx0e⟩ := Finset.mem_image.mp (g r).2
                  have hm : (pick r).1 ∈ permOrb σ x0 := by rw [hx0e]; exact (pick r).2
                  exact (minPer_eq_of_mem_permOrb σ hm).trans (Finset.mem_filter.mp hx0).2⟩)⟩,
              fun r₁ r₂ h => g.injective (Subtype.ext (by
                have hmem : ∀ r, permOrb σ (pick r).1 = (g r).1 := fun r => by
                  obtain ⟨x0, _, hx0e⟩ := Finset.mem_image.mp (g r).2
                  have hm : (pick r).1 ∈ permOrb σ x0 := by rw [hx0e]; exact (pick r).2
                  exact (permOrb_eq_of_mem σ hm).trans hx0e
                have h1 : permOrb σ (pick r₁).1 = permOrb σ (pick r₂).1 := congrArg Subtype.val h
                rw [hmem r₁, hmem r₂] at h1; exact h1))⟩ : Fin (a i) ↪ ↥(Cycs i)) = g :=
              Function.Embedding.ext fun r => Subtype.ext (by
                obtain ⟨x0, _, hx0e⟩ := Finset.mem_image.mp (g r).2
                have hm : (pick r).1 ∈ permOrb σ x0 := by rw [hx0e]; exact (pick r).2
                exact (permOrb_eq_of_mem σ hm).trans hx0e)
            exact Sigma.ext hg_eq (by
              refine (Function.hfunext rfl fun r₁ r₂ hr => ?_)
              cases hr
              have hval : (g r₁).1 = (permOrb σ (pick r₁).1) :=
                (congrArg (fun h : Fin (a i) ↪ ↥(Cycs i) => (h r₁).1) hg_eq).symm
              exact (Subtype.heq_iff_coe_eq (fun x =>
                (congrArg (fun s : Finset X => x ∈ s) hval.symm).to_iff)).mpr rfl) }
    rw [hbij]
    have hcard_g : ∀ g : Fin (a i) ↪ ↥(Cycs i), ∏ r : Fin (a i), (g r).1.card = (i.1 + 1) ^ (a i) := fun g => by
      rw [Finset.prod_congr rfl fun r _ => by
        obtain ⟨x0, hx0, hx0e⟩ := Finset.mem_image.mp (g r).2
        rw [← hx0e, card_permOrb σ x0, (Finset.mem_filter.mp hx0).2]]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hcard_g, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe,
      hCycs_card i, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hnat : (Finset.univ.filter fun φ : D ↪ X => ∀ d : D, σ (φ d) = φ (blockPerm a d)).card =
      ∏ i : Fin K, Fintype.card (baseEmb i) := by
    rw [← Fintype.card_pi, ← Fintype.card_coe]
    have hpow_emb : ∀ (φ : D ↪ X) (hφ : ∀ d : D, σ (φ d) = φ (blockPerm a d))
        (i : Fin K) (r : Fin (a i)) (m : ℕ),
        (σ ^ m) (φ ⟨i, r, 0⟩) = φ ⟨i, r, ⟨m % (i.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ := by
      intro φ hφ i r m; induction m with
      | zero => simp
      | succ m ih =>
        rw [perm_pow_succ_apply, ih, hφ]; congr 1
        refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext ?_)))
        change (m % (i.1 + 1) + 1) % (i.1 + 1) = (m + 1) % (i.1 + 1); simp [Nat.add_mod]
    refine Fintype.card_congr
      { toFun := fun ⟨φ, hφ⟩ i =>
          have hφ' : ∀ d : D, σ (φ d) = φ (blockPerm a d) := (Finset.mem_filter.mp hφ).2
          ⟨fun r => φ ⟨i, r, 0⟩,
           fun r => by
             have hd := (show Function.IsPeriodicPt σ (i.1 + 1) (φ ⟨i, r, 0⟩) by
               change (σ^[i.1 + 1]) _ = _
               rw [← Equiv.Perm.coe_pow, hpow_emb φ hφ']; simp).minimalPeriod_dvd
             have hge : i.1 + 1 ≤ Function.minimalPeriod σ (φ ⟨i, r, 0⟩) := by
               by_contra hlt; push Not at hlt
               have hfp := perm_pow_minPer_apply σ (φ ⟨i, r, 0⟩)
               rw [hpow_emb φ hφ'] at hfp
               have hv := congrArg (fun d : D => d.2.2.1) (φ.injective hfp)
               dsimp only at hv; rw [Nat.mod_eq_of_lt hlt] at hv; exact (perm_minPer_pos σ _).ne' hv
             exact le_antisymm (Nat.le_of_dvd (Nat.succ_pos _) hd) hge,
           fun r₁ r₂ he => by
             have h1 : permOrb σ (φ ⟨i, r₁, 0⟩) = permOrb σ (φ ⟨i, r₂, 0⟩) := he
             have hm : φ ⟨i, r₂, 0⟩ ∈ permOrb σ (φ ⟨i, r₁, 0⟩) := h1.symm ▸ mem_permOrb_self σ _
             obtain ⟨m, hm'⟩ := (Finset.mem_filter.mp hm).2
             rw [hpow_emb φ hφ'] at hm'
             have hd : (⟨i, r₁, ⟨m % (i.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ : D) = ⟨i, r₂, 0⟩ := φ.injective hm'
             have := congrArg (fun d : D => (d.2.1 : ℕ)) hd
             exact Fin.ext this⟩
        invFun := fun f =>
          ⟨⟨fun ⟨i, r, p⟩ => (σ ^ p.1) ((f i).1 r), fun ⟨i₁, r₁, p₁⟩ ⟨i₂, r₂, p₂⟩ he => by
            dsimp only at he
            have hmp1 : Function.minimalPeriod σ ((f i₁).1 r₁) = i₁.1 + 1 := (f i₁).2.1 r₁
            have hmp2 : Function.minimalPeriod σ ((f i₂).1 r₂) = i₂.1 + 1 := (f i₂).2.1 r₂
            have hm1 : (σ ^ p₁.1) ((f i₁).1 r₁) ∈ permOrb σ ((f i₁).1 r₁) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₁.1, rfl⟩
            have hm2 : (σ ^ p₂.1) ((f i₂).1 r₂) ∈ permOrb σ ((f i₂).1 r₂) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₂.1, rfl⟩
            have h1 := minPer_eq_of_mem_permOrb σ hm1
            have h2 := minPer_eq_of_mem_permOrb σ hm2
            have hi : i₁ = i₂ := Fin.ext (by
              have heq := congrArg (Function.minimalPeriod σ) he
              have := h1.symm.trans (heq.trans h2)
              rw [hmp1, hmp2] at this; omega)
            cases hi
            have ho1 := permOrb_eq_of_mem σ hm1
            have ho2 := permOrb_eq_of_mem σ hm2
            have hr : r₁ = r₂ := (f i₁).2.2 (ho1.symm.trans ((congrArg (permOrb σ) he).trans ho2))
            cases hr
            have hp : p₁ = p₂ := Fin.ext (perm_pow_injective_lt_minPer σ ((f i₁).1 r₁)
              (by rw [hmp1]; exact p₁.2) (by rw [hmp1]; exact p₂.2) he)
            cases hp; rfl⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨i, r, p⟩ => by
             change σ ((σ ^ p.1) ((f i).1 r)) = (σ ^ ((p.1 + 1) % (i.1 + 1))) ((f i).1 r)
             rw [← perm_pow_succ_apply]
             by_cases h : p.1 + 1 < i.1 + 1
             · rw [Nat.mod_eq_of_lt h]
             · have he : p.1 + 1 = i.1 + 1 := by omega
               rw [he, Nat.mod_self, pow_zero, Equiv.Perm.one_apply]
               have hfp : (σ ^ (i.1 + 1)) ((f i).1 r) = (f i).1 r := by
                 have := perm_pow_minPer_apply σ ((f i).1 r)
                 rwa [(f i).2.1 r] at this
               exact hfp⟩⟩
        left_inv := fun ⟨φ, hφ⟩ => Subtype.ext (Function.Embedding.ext fun ⟨i, r, p⟩ => by
          have hφ' : ∀ d : D, σ (φ d) = φ (blockPerm a d) := (Finset.mem_filter.mp hφ).2
          change (σ ^ p.1) (φ ⟨i, r, 0⟩) = φ ⟨i, r, p⟩
          rw [hpow_emb φ hφ']; congr 1
          exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt p.2)))))
        right_inv := fun f => funext fun i => Subtype.ext (funext fun r => by change (σ ^ 0) ((f i).1 r) = (f i).1 r; simp) }
  rw [hnat, Nat.cast_prod]; refine Finset.prod_congr rfl fun i _ => ?_
  rw [hbase_card i]; push_cast; rfl

/-- Exact Ewens(`q`) factorial moment identity `(Ci4)`. -/
theorem ewens_factorial_moment {X : Type*} [Fintype X] [DecidableEq X]
    {q K : ℕ} (hq : 1 ≤ q) (a : Fin K → ℕ) :
    let k := ∑ i : Fin K, (i.1 + 1) * a i
    ewensE q (fun σ : Equiv.Perm X => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i) : ℝ)) =
      if k ≤ Fintype.card X then
        ((ewensM q (Fintype.card X - k) : ℝ) / (ewensM q (Fintype.card X) : ℝ)) *
          ∏ i : Fin K, ((q : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i)
      else 0 := by
  intro k
  let D := Σ i : Fin K, Fin (a i) × Fin (i.1 + 1)
  have hD_card : Fintype.card D = k := by
    simp [D, k, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, mul_comm]
  let eD : Fin k ≃ D := (Fintype.equivFinOfCardEq hD_card).symm
  let τ₀ : Equiv.Perm (Fin k) := Equiv.permCongr eD.symm (blockPerm a)
  have hτ₀_cyc : cycCount τ₀ = ∑ i : Fin K, a i := by
    rw [← blockPerm_cycCount a]
    have hR : (cycCount τ₀ : ℝ) = (cycCount (blockPerm a) : ℝ) := by
      rw [cycCount_eq_sum_inv_len, cycCount_eq_sum_inv_len]
      exact Fintype.sum_equiv eD _ _ fun j => by rw [minPer_conj eD.symm (blockPerm a) j]; simp
    exact_mod_cast hR
  have hsum_num : ∑ σ : Equiv.Perm X, ewensWt q σ * ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i) : ℝ) =
      (∏ i : Fin K, (((i.1 + 1 : ℕ) : ℝ) ^ (a i))⁻¹) *
        ∑ φ : Fin k ↪ X, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm X => ∀ j : Fin k, σ (φ j) = φ (τ₀ j)), ewensWt q σ := by
    have h1 : ∀ σ : Equiv.Perm X,
        ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i) : ℝ) =
          (∏ i : Fin K, (((i.1 + 1 : ℕ) : ℝ) ^ (a i))⁻¹) *
            ((Finset.univ.filter fun φ : Fin k ↪ X => ∀ j : Fin k, σ (φ j) = φ (τ₀ j)).card : ℝ) := fun σ => by
      have hc : (Finset.univ.filter fun φ : Fin k ↪ X => ∀ j : Fin k, σ (φ j) = φ (τ₀ j)).card =
          (Finset.univ.filter fun φ : D ↪ X => ∀ d : D, σ (φ d) = φ (blockPerm a d)).card :=
        Finset.card_bij (fun φ _ => eD.symm.toEmbedding.trans φ)
          (fun φ hφ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun d => by
            simpa [τ₀, Equiv.permCongr_apply] using (Finset.mem_filter.mp hφ).2 (eD.symm d)⟩)
          (fun φ₁ _ φ₂ _ he => Function.Embedding.ext fun j => by
            simpa using congrArg (fun f : D ↪ X => f (eD j)) he)
          (fun ψ hψ => ⟨eD.toEmbedding.trans ψ,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
              simpa [τ₀, Equiv.permCongr_apply] using (Finset.mem_filter.mp hψ).2 (eD j)⟩,
            Function.Embedding.ext fun d => by simp⟩)
      rw [hc, card_emb_realizing_blockPerm a σ, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by field_simp [show ((i.1 + 1 : ℕ) : ℝ) ^ (a i) ≠ 0 by positivity]
    simp_rw [h1, mul_left_comm (ewensWt q _), ← Finset.mul_sum]; congr 1
    simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, mul_one, Finset.sum_filter]
    rw [Finset.sum_comm]
  unfold ewensE; rw [hsum_num, sum_ewensWt_eq hq]
  by_cases hk : k ≤ Fintype.card X
  · rw [if_pos hk, sum_ewensWt_realizing_fixed hq τ₀, hτ₀_cyc]
    have hdesc : ((Fintype.card X).descFactorial k : ℝ) * ((Fintype.card X - k).factorial : ℝ) =
        ((Fintype.card X).factorial : ℝ) := by
      have h := Nat.factorial_mul_descFactorial hk
      have hR := congrArg (fun m : ℕ => (m : ℝ)) h
      push_cast at hR; linarith
    have hqpow : (q : ℝ) ^ (∑ i : Fin K, a i) = ∏ i : Fin K, (q : ℝ) ^ (a i) :=
      (Finset.prod_pow_eq_pow_sum Finset.univ a (q : ℝ)).symm
    have hfac_pos : ((Fintype.card X).factorial : ℝ) ≠ 0 := by positivity
    rw [hqpow]
    calc (∏ i : Fin K, (((i.1 + 1 : ℕ) : ℝ) ^ (a i))⁻¹) *
            (((Fintype.card X).descFactorial k : ℝ) * (∏ i : Fin K, (q : ℝ) ^ (a i)) *
              (((Fintype.card X - k).factorial : ℝ) * (ewensM q (Fintype.card X - k) : ℝ))) /
            (((Fintype.card X).factorial : ℝ) * (ewensM q (Fintype.card X) : ℝ))
        = ((((Fintype.card X).descFactorial k : ℝ) * ((Fintype.card X - k).factorial : ℝ)) / ((Fintype.card X).factorial : ℝ)) *
            ((ewensM q (Fintype.card X - k) : ℝ) / (ewensM q (Fintype.card X) : ℝ)) *
            ((∏ i : Fin K, (((i.1 + 1 : ℕ) : ℝ) ^ (a i))⁻¹) * ∏ i : Fin K, (q : ℝ) ^ (a i)) := by ring
      _ = ((ewensM q (Fintype.card X - k) : ℝ) / (ewensM q (Fintype.card X) : ℝ)) *
            ∏ i : Fin K, ((q : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i) := by
            rw [hdesc, div_self hfac_pos, one_mul, ← Finset.prod_mul_distrib]
            congr 1; exact Finset.prod_congr rfl fun i _ => by rw [div_pow, inv_mul_eq_div]
  · rw [if_neg hk]
    have h0 : ∑ φ : Fin k ↪ X, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm X => ∀ j : Fin k, σ (φ j) = φ (τ₀ j)), ewensWt q σ = 0 :=
      Finset.sum_eq_zero fun φ _ => absurd ((Fintype.card_le_of_injective φ φ.injective).trans_eq' (Fintype.card_fin k)) hk
    rw [h0, mul_zero, zero_div]

lemma ewensM_mono {q : ℕ} {m n : ℕ} (hmn : m ≤ n) : ewensM q m ≤ ewensM q n :=
  Nat.choose_le_choose (q - 1) (by omega)

lemma ewensM_ratio_le_one {q : ℕ} (hq : 1 ≤ q) (n k : ℕ) :
    (ewensM q (n - k) : ℝ) / (ewensM q n : ℝ) ≤ 1 := by
  rw [div_le_one (by exact_mod_cast ewensM_pos hq n)]
  exact_mod_cast ewensM_mono (Nat.sub_le n k)

lemma ewensM_eq_prod {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (ewensM q n : ℝ) = (∏ j ∈ Finset.range (q - 1), ((n + 1 + j : ℕ) : ℝ)) / ((q - 1).factorial : ℝ) := by
  unfold ewensM
  have hfac : ((n + q - 1).choose (q - 1) : ℝ) * ((q - 1).factorial : ℝ) = ((n + q - 1).descFactorial (q - 1) : ℝ) := by
    have h := congrArg (fun m : ℕ => (m : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose (n + q - 1) (q - 1))
    push_cast at h; linarith
  rw [eq_div_iff (by positivity : ((q - 1).factorial : ℝ) ≠ 0), hfac]
  have hgen : ∀ r a : ℕ, (a + r).descFactorial r = ∏ j ∈ Finset.range r, (a + 1 + j) := by
    intro r; induction r with
    | zero => intro a; simp
    | succ r ih =>
      intro a
      rw [show a + (r + 1) = (a + r) + 1 by omega, Nat.succ_descFactorial_succ, ih a,
        Finset.prod_range_succ, mul_comm]; congr 1; omega
  have hdesc := hgen (q - 1) n; rw [show n + (q - 1) = n + q - 1 by omega] at hdesc
  exact_mod_cast hdesc

lemma tendsto_ewensM_ratio {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    Tendsto (fun n : ℕ => (ewensM q (n - k) : ℝ) / (ewensM q n : ℝ)) atTop (nhds 1) := by
  have hfac : ((q - 1).factorial : ℝ) ≠ 0 := by positivity
  have hrew : ∀ n : ℕ, (ewensM q (n - k) : ℝ) / (ewensM q n : ℝ) =
      ∏ j ∈ Finset.range (q - 1), (((n - k + 1 + j : ℕ) : ℝ) / ((n + 1 + j : ℕ) : ℝ)) := fun n => by
    rw [ewensM_eq_prod hq (n - k), ewensM_eq_prod hq n, div_div_div_cancel_right₀ hfac, Finset.prod_div_distrib]
  simp_rw [hrew]
  have hlim : ∀ j ∈ Finset.range (q - 1),
      Tendsto (fun n : ℕ => ((n - k + 1 + j : ℕ) : ℝ) / ((n + 1 + j : ℕ) : ℝ)) atTop (nhds 1) := by
    intro j _
    have hdiff : ∀ᶠ n : ℕ in atTop,
        ((n - k + 1 + j : ℕ) : ℝ) / ((n + 1 + j : ℕ) : ℝ) = 1 - (k : ℝ) / ((n : ℝ) + 1 + j) := by
      filter_upwards [Filter.eventually_ge_atTop k] with n hn
      have hpos : (n : ℝ) + 1 + j ≠ 0 := by positivity
      have hc1 : ((n - k + 1 + j : ℕ) : ℝ) = (n : ℝ) - k + 1 + j := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hn]; push_cast; ring
      have hc2 : ((n + 1 + j : ℕ) : ℝ) = (n : ℝ) + 1 + j := by push_cast; ring
      rw [hc1, hc2]; field_simp [hpos]; ring
    refine (tendsto_congr' hdiff).mpr ?_
    have h0 : Tendsto (fun n : ℕ => (k : ℝ) / ((n : ℝ) + 1 + j)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h0
  have hprod_t : ∀ s : Finset ℕ, (∀ j ∈ s, Tendsto (fun n : ℕ => ((n - k + 1 + j : ℕ) : ℝ) / ((n + 1 + j : ℕ) : ℝ)) atTop (nhds 1)) →
      Tendsto (fun n : ℕ => ∏ j ∈ s, ((n - k + 1 + j : ℕ) : ℝ) / ((n + 1 + j : ℕ) : ℝ)) atTop (nhds 1) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs; simp_rw [Finset.prod_insert ha]
      simpa using (hs a (Finset.mem_insert_self a s)).mul (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
  exact hprod_t (Finset.range (q - 1)) hlim

lemma one_add_pow_eq_sum_descFactorial (u : ℝ) (c N : ℕ) (hc : c ≤ N) :
    (1 + u) ^ c = ∑ a ∈ Finset.range (N + 1), (u ^ a / (a.factorial : ℝ)) * (c.descFactorial a : ℝ) := by
  have h1 : (1 + u) ^ c = ∑ a ∈ Finset.range (c + 1), (u ^ a / (a.factorial : ℝ)) * (c.descFactorial a : ℝ) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [one_pow, mul_one]
    have hfac : (a.factorial : ℝ) * (c.choose a : ℝ) = (c.descFactorial a : ℝ) := by
      have h := congrArg (fun m : ℕ => (m : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose c a)
      push_cast at h; linarith
    have ha : (a.factorial : ℝ) ≠ 0 := by positivity
    calc u ^ a * (c.choose a : ℝ) = u ^ a * ((a.factorial : ℝ) * (c.choose a : ℝ)) / (a.factorial : ℝ) := by field_simp [ha]
      _ = u ^ a * (c.descFactorial a : ℝ) / (a.factorial : ℝ) := by rw [hfac]
      _ = u ^ a / (a.factorial : ℝ) * (c.descFactorial a : ℝ) := by ring
  rw [h1]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun a _ ha => ?_
  have hgt : c < a := by simp [Finset.mem_range] at ha; omega
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero, mul_zero]

lemma cycNum_le_card {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) (j : ℕ) :
    cycNum σ j ≤ Fintype.card X := by
  by_cases hj : j = 0
  · simp [cycNum, hj]
  · have h := mul_cycNum_eq_card σ (Nat.pos_of_ne_zero hj)
    have hle : (Finset.univ.filter fun x : X => Function.minimalPeriod σ x = j).card ≤ Fintype.card X :=
      Finset.card_le_univ _
    have h1 : cycNum σ j ≤ j * cycNum σ j := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj)
    omega

private lemma prod_sum_eq_sum_prod {K M : ℕ} (f : Fin K → Fin M → ℝ) :
    ∏ i : Fin K, ∑ j : Fin M, f i j = ∑ a : Fin K → Fin M, ∏ i : Fin K, f i (a i) :=
  Fintype.prod_sum f

private lemma ewens_prod_pow_term_le {X : Type*} [Fintype X] [DecidableEq X]
    {q K : ℕ} (hq : 1 ≤ q) {u : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i)
    (a : Fin K → Fin (Fintype.card X + 1)) :
    (∏ i : Fin K, (u i) ^ (a i).1 / ((a i).1.factorial : ℝ)) *
      ewensE q (fun σ : Equiv.Perm X => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i).1 : ℝ)) ≤
    ∏ i : Fin K, (((q : ℝ) * u i / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i).1 / ((a i).1.factorial : ℝ)) := by
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hcoeff_nn : 0 ≤ ∏ i : Fin K, (u i) ^ (a i).1 / ((a i).1.factorial : ℝ) :=
    Finset.prod_nonneg fun i _ => div_nonneg (pow_nonneg (hu i) _) (Nat.cast_nonneg _)
  have hprod_nn : 0 ≤ ∏ i : Fin K, ((q : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i).1 :=
    Finset.prod_nonneg fun i _ => pow_nonneg (div_nonneg hq_nn (Nat.cast_nonneg _)) _
  have hmom := ewens_factorial_moment (X := X) hq (fun i => (a i).1)
  have hle_rhs : ewensE q (fun σ : Equiv.Perm X => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i).1 : ℝ)) ≤
      ∏ i : Fin K, ((q : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i).1 := by
    rw [hmom]
    by_cases hk : (∑ i : Fin K, (i.1 + 1) * (a i).1) ≤ Fintype.card X
    · rw [if_pos hk]
      exact (mul_le_mul_of_nonneg_right (ewensM_ratio_le_one hq (Fintype.card X) _) hprod_nn).trans_eq (one_mul _)
    · rw [if_neg hk]; exact hprod_nn
  refine (mul_le_mul_of_nonneg_left hle_rhs hcoeff_nn).trans_eq ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_div_assoc, mul_pow]; ring

/-- `(Ci5)`: Exponential generating function upper bound under Ewens(`q`). -/
theorem ewens_prod_pow_le_exp {X : Type*} [Fintype X] [DecidableEq X]
    {q K : ℕ} (hq : 1 ≤ q) {u : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i) :
    ewensE q (fun σ : Equiv.Perm X => ∏ i : Fin K, (1 + u i) ^ (cycNum σ (i.1 + 1))) ≤
      Real.exp (∑ i : Fin K, (q : ℝ) * u i / ((i.1 + 1 : ℕ) : ℝ)) := by
  have hexp : ∀ σ : Equiv.Perm X,
      ∏ i : Fin K, (1 + u i) ^ (cycNum σ (i.1 + 1)) =
        ∑ a : Fin K → Fin (Fintype.card X + 1),
          (∏ i : Fin K, (u i) ^ (a i).1 / ((a i).1.factorial : ℝ)) *
            ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i).1 : ℝ) := fun σ => by
    have h1 : ∀ i : Fin K, (1 + u i) ^ (cycNum σ (i.1 + 1)) =
        ∑ j : Fin (Fintype.card X + 1),
          ((u i) ^ j.1 / (j.1.factorial : ℝ)) * ((cycNum σ (i.1 + 1)).descFactorial j.1 : ℝ) := fun i => by
      rw [one_add_pow_eq_sum_descFactorial (u i) (cycNum σ (i.1 + 1)) (Fintype.card X) (cycNum_le_card σ _)]
      exact (Fin.sum_univ_eq_sum_range
        (fun a => (u i) ^ a / (a.factorial : ℝ) * ((cycNum σ (i.1 + 1)).descFactorial a : ℝ)) (Fintype.card X + 1)).symm
    rw [Finset.prod_congr rfl fun i _ => h1 i, prod_sum_eq_sum_prod]
    exact Finset.sum_congr rfl fun a _ => Finset.prod_mul_distrib
  have hlin : ewensE q (fun σ : Equiv.Perm X => ∏ i : Fin K, (1 + u i) ^ (cycNum σ (i.1 + 1))) =
      ∑ a : Fin K → Fin (Fintype.card X + 1),
        (∏ i : Fin K, (u i) ^ (a i).1 / ((a i).1.factorial : ℝ)) *
          ewensE q (fun σ : Equiv.Perm X => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i).1 : ℝ)) := by
    unfold ewensE
    have hnum : ∑ σ : Equiv.Perm X, ewensWt q σ * ∏ i : Fin K, (1 + u i) ^ (cycNum σ (i.1 + 1)) =
        ∑ a : Fin K → Fin (Fintype.card X + 1),
          (∏ i : Fin K, (u i) ^ (a i).1 / ((a i).1.factorial : ℝ)) *
            ∑ σ : Equiv.Perm X, ewensWt q σ * ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i).1 : ℝ) := by
      have h1 : ∀ σ : Equiv.Perm X,
          ewensWt q σ * ∏ i : Fin K, (1 + u i) ^ (cycNum σ (i.1 + 1)) =
          ∑ a : Fin K → Fin (Fintype.card X + 1),
            (∏ i : Fin K, (u i) ^ (a i).1 / ((a i).1.factorial : ℝ)) *
              (ewensWt q σ * ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i).1 : ℝ)) := fun σ => by
        rw [hexp σ, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    rw [hnum, Finset.sum_div]; exact Finset.sum_congr rfl fun a _ => mul_div_assoc _ _ _
  rw [hlin]
  have h1 : ∑ a : Fin K → Fin (Fintype.card X + 1),
      (∏ i : Fin K, (u i) ^ (a i).1 / ((a i).1.factorial : ℝ)) *
        ewensE q (fun σ : Equiv.Perm X => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i).1 : ℝ)) ≤
      ∑ a : Fin K → Fin (Fintype.card X + 1),
        ∏ i : Fin K, (((q : ℝ) * u i / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i).1 / ((a i).1.factorial : ℝ)) :=
    Finset.sum_le_sum fun a _ => ewens_prod_pow_term_le hq hu a
  refine h1.trans ?_
  rw [← prod_sum_eq_sum_prod (fun i (j : Fin (Fintype.card X + 1)) =>
    ((q : ℝ) * u i / ((i.1 + 1 : ℕ) : ℝ)) ^ j.1 / (j.1.factorial : ℝ))]
  rw [Real.exp_sum]
  have hprod_mono : ∀ s : Finset (Fin K),
      ∏ i ∈ s, ∑ j : Fin (Fintype.card X + 1), (((q : ℝ) * u i / ((i.1 + 1 : ℕ) : ℝ)) ^ j.1 / (j.1.factorial : ℝ)) ≤
      ∏ i ∈ s, Real.exp ((q : ℝ) * u i / ((i.1 + 1 : ℕ) : ℝ)) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have hterm_nn : 0 ≤ ∑ j : Fin (Fintype.card X + 1), (((q : ℝ) * u i / ((i.1 + 1 : ℕ) : ℝ)) ^ j.1 / (j.1.factorial : ℝ)) :=
        Finset.sum_nonneg fun j _ => div_nonneg (pow_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg q) (hu i)) (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)
      have hterm_le : ∑ j : Fin (Fintype.card X + 1), (((q : ℝ) * u i / ((i.1 + 1 : ℕ) : ℝ)) ^ j.1 / (j.1.factorial : ℝ)) ≤
          Real.exp ((q : ℝ) * u i / ((i.1 + 1 : ℕ) : ℝ)) := by
        rw [Fin.sum_univ_eq_sum_range (fun a => ((q : ℝ) * u i / ((i.1 + 1 : ℕ) : ℝ)) ^ a / (a.factorial : ℝ))]
        exact Real.sum_le_exp_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg q) (hu i)) (Nat.cast_nonneg _)) (Fintype.card X + 1)
      exact mul_le_mul hterm_le ih (Finset.prod_nonneg fun i' _ => Finset.sum_nonneg fun j _ =>
        div_nonneg (pow_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg q) (hu i')) (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)) (Real.exp_pos _).le
  exact hprod_mono Finset.univ

end FerroWPD
