import Mathlib
import Conjectures.EdgePublic.FerroThermalPressureLimits.NeumannCoarse

namespace Conjectures.EdgePublic.FerroThermalPressureLimits

open scoped Classical BigOperators

/-! ### Part 6a: `p`-Particle Box Grid, Collision-Free Paths & Scale-Pigeonhole Bad-Set Mass Bound -/

/-- A point in the 3D discrete box `[0, L 0) × [0, L 1) × [0, L 2)`. -/
abbrev Box3 (L : Fin 3 → ℕ) := (i : Fin 3) → Fin (L i)

/-- Distance `|a - b|` on `ℕ`. -/
def natDist (a b : ℕ) : ℕ := max a b - min a b

lemma natDist_self (a : ℕ) : natDist a a = 0 := by simp [natDist]
lemma natDist_symm (a b : ℕ) : natDist a b = natDist b a := by simp [natDist, max_comm, min_comm]
lemma natDist_triangle (a b c : ℕ) : natDist a c ≤ natDist a b + natDist b c := by
  unfold natDist; omega
lemma natDist_le_iff {a b r : ℕ} : natDist a b ≤ r ↔ a ≤ b + r ∧ b ≤ a + r := by
  unfold natDist; omega

/-- `L_∞` distance between two points in `Box3 L`. -/
def distInf {L : Fin 3 → ℕ} (u v : Box3 L) : ℕ :=
  max (natDist (u 0).val (v 0).val) (max (natDist (u 1).val (v 1).val) (natDist (u 2).val (v 2).val))

lemma distInf_self {L : Fin 3 → ℕ} (u : Box3 L) : distInf u u = 0 := by
  simp [distInf, natDist_self]

lemma distInf_symm {L : Fin 3 → ℕ} (u v : Box3 L) : distInf u v = distInf v u := by
  simp [distInf, natDist_symm]

lemma distInf_triangle {L : Fin 3 → ℕ} (u v w : Box3 L) : distInf u w ≤ distInf u v + distInf v w := by
  unfold distInf
  have h0 := natDist_triangle (u 0).val (v 0).val (w 0).val
  have h1 := natDist_triangle (u 1).val (v 1).val (w 1).val
  have h2 := natDist_triangle (u 2).val (v 2).val (w 2).val
  omega

lemma distInf_le_iff {L : Fin 3 → ℕ} (u v : Box3 L) (r : ℕ) :
    distInf u v ≤ r ↔ ∀ i : Fin 3, natDist (u i).val (v i).val ≤ r := by
  constructor
  · intro h i; unfold distInf at h
    match i with
    | ⟨0, _⟩ => exact (le_max_left _ _).trans h
    | ⟨1, _⟩ => exact ((le_max_left _ _).trans (le_max_right _ _)).trans h
    | ⟨2, _⟩ => exact ((le_max_right _ _).trans (le_max_right _ _)).trans h
  · intro h; unfold distInf; exact max_le (h 0) (max_le (h 1) (h 2))

/-- Advance coordinate `d` of `u : Box3 L` by `+1` (clamped at `L d - 1`). -/
def stepDir {L : Fin 3 → ℕ} (u : Box3 L) (d : Fin 3) : Box3 L :=
  fun i => if h : i = d then (if hlt : (u d).val + 1 < L d then ⟨(u d).val + 1, hlt⟩ else u d) |> (h ▸ ·) else u i

lemma stepDir_apply_self {L : Fin 3 → ℕ} (u : Box3 L) (d : Fin 3) (hlt : (u d).val + 1 < L d) :
    stepDir u d d = ⟨(u d).val + 1, hlt⟩ := by
  simp [stepDir, hlt]

lemma stepDir_apply_ne {L : Fin 3 → ℕ} (u : Box3 L) (d i : Fin 3) (hi : i ≠ d) :
    stepDir u d i = u i := by
  simp [stepDir, hi]

/-- Replace coordinate `d` of `u : Box3 L` with `⟨t, ht⟩`. -/
def setCoord {L : Fin 3 → ℕ} (u : Box3 L) (d : Fin 3) (t : ℕ) (ht : t < L d) : Box3 L :=
  Function.update u d ⟨t, ht⟩

lemma setCoord_self {L : Fin 3 → ℕ} (u : Box3 L) (d : Fin 3) (t : ℕ) (ht : t < L d) :
    setCoord u d t ht d = ⟨t, ht⟩ := by simp [setCoord]

lemma setCoord_ne {L : Fin 3 → ℕ} (u : Box3 L) (d : Fin 3) (t : ℕ) (ht : t < L d) {i : Fin 3} (hi : i ≠ d) :
    setCoord u d t ht i = u i := by simp [setCoord, hi]

lemma setCoord_congr {L : Fin 3 → ℕ} (u : Box3 L) (d : Fin 3) {t₁ t₂ : ℕ} (ht₁ : t₁ < L d) (ht₂ : t₂ < L d)
    (heq : t₁ = t₂) : setCoord u d t₁ ht₁ = setCoord u d t₂ ht₂ := by
  subst heq; rfl

lemma setCoord_same_val {L : Fin 3 → ℕ} (u : Box3 L) (d : Fin 3) (ht : (u d).val < L d) :
    setCoord u d (u d).val ht = u := by
  funext i; by_cases hi : i = d
  · subst hi; simp [setCoord]
  · simp [setCoord, hi]

lemma stepDir_setCoord {L : Fin 3 → ℕ} (u : Box3 L) (d : Fin 3) (t : ℕ) (ht : t + 1 < L d) :
    stepDir (setCoord u d t (by omega)) d = setCoord u d (t + 1) ht := by
  funext i; by_cases hi : i = d
  · subst hi
    simp only [stepDir, ↓reduceDIte, setCoord_self]
    exact dite_eq_left (by omega : t + 1 < L i)
  · rw [stepDir_apply_ne _ _ _ hi, setCoord_ne _ _ _ _ hi, setCoord_ne _ _ _ _ hi]

/-- Single-particle forward edge squared difference `(f (update x k (stepDir (x k) d)) - f x)^2`,
guarded so both `x` and the stepped configuration are collision-free (injective) and inside the box. -/
noncomputable def edgeDiffSq {L : Fin 3 → ℕ} {p : ℕ} (f : (Fin p → Box3 L) → ℝ)
    (x : Fin p → Box3 L) (k : Fin p) (d : Fin 3) : ℝ :=
  if Function.Injective x ∧ (x k d).val + 1 < L d ∧ (∀ j, j ≠ k → x j ≠ stepDir (x k) d)
  then (f (Function.update x k (stepDir (x k) d)) - f x) ^ 2
  else 0

lemma edgeDiffSq_nonneg {L : Fin 3 → ℕ} {p : ℕ} (f : (Fin p → Box3 L) → ℝ)
    (x : Fin p → Box3 L) (k : Fin p) (d : Fin 3) : 0 ≤ edgeDiffSq f x k d := by
  unfold edgeDiffSq; split_ifs <;> positivity

/-- Raw Dirichlet energy over all particles `k : Fin p` and directions `d : Fin 3`. -/
noncomputable def rawEnergyP {L : Fin 3 → ℕ} {p : ℕ} (f : (Fin p → Box3 L) → ℝ) : ℝ :=
  ∑ k : Fin p, ∑ d : Fin 3, ∑ x : Fin p → Box3 L, edgeDiffSq f x k d

/-- Raw Dirichlet energy restricted to configurations `x ∈ S`. -/
noncomputable def rawEnergyOn {L : Fin 3 → ℕ} {p : ℕ} (f : (Fin p → Box3 L) → ℝ)
    (S : Finset (Fin p → Box3 L)) : ℝ :=
  ∑ k : Fin p, ∑ d : Fin 3, ∑ x ∈ S, edgeDiffSq f x k d

lemma rawEnergyP_nonneg {L : Fin 3 → ℕ} {p : ℕ} (f : (Fin p → Box3 L) → ℝ) : 0 ≤ rawEnergyP f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => edgeDiffSq_nonneg _ _ _ _

lemma rawEnergyOn_nonneg {L : Fin 3 → ℕ} {p : ℕ} (f : (Fin p → Box3 L) → ℝ)
    (S : Finset (Fin p → Box3 L)) : 0 ≤ rawEnergyOn f S :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => edgeDiffSq_nonneg _ _ _ _

/-- Collision-free 1D line telescoping + Cauchy–Schwarz bound: moving particle `k` along axis `d`
from `v₁` to `v₂` avoiding all other particles `x j` (`j ≠ k`). -/
lemma line_diff_sq_le_sum {L : Fin 3 → ℕ} {p : ℕ} (f : (Fin p → Box3 L) → ℝ)
    (x : Fin p → Box3 L) (k : Fin p) (d : Fin 3)
    (hother : ∀ j₁ j₂, j₁ ≠ k → j₂ ≠ k → x j₁ = x j₂ → j₁ = j₂)
    (u : Box3 L) {v₁ v₂ : ℕ} (hv₁ : v₁ < L d) (hv₂ : v₂ < L d)
    (hfree : ∀ (t : ℕ) (ht : t < L d), min v₁ v₂ ≤ t → t ≤ max v₁ v₂ →
      ∀ j, j ≠ k → x j ≠ setCoord u d t ht) :
    (f (Function.update x k (setCoord u d v₂ hv₂)) - f (Function.update x k (setCoord u d v₁ hv₁))) ^ 2 ≤
      (natDist v₁ v₂ : ℝ) *
        ∑ t : Fin (L d),
          if min v₁ v₂ ≤ t.val ∧ t.val < max v₁ v₂
          then edgeDiffSq f (Function.update x k (Function.update u d t)) k d
          else 0 := by
  have hord : ∀ {a b : ℕ} (ha : a < L d) (hb : b < L d) (_hab : a ≤ b),
      (∀ (t : ℕ) (ht : t < L d), a ≤ t → t ≤ b → ∀ j, j ≠ k → x j ≠ setCoord u d t ht) →
      (f (Function.update x k (setCoord u d b hb)) - f (Function.update x k (setCoord u d a ha))) ^ 2 ≤
        ((b - a : ℕ) : ℝ) *
          ∑ t : Fin (L d),
            if a ≤ t.val ∧ t.val < b
            then edgeDiffSq f (Function.update x k (Function.update u d t)) k d
            else 0 := by
    intro a b ha hb hab hf
    let γ : Fin (b - a + 1) → (Fin p → Box3 L) := fun m =>
      Function.update x k (setCoord u d (a + m.val) (by have := m.isLt; omega))
    have hcs := path_sq_le f γ
    have hlast : γ (Fin.last (b - a)) = Function.update x k (setCoord u d b hb) := by
      dsimp only [γ, Fin.last]; exact congr_arg (Function.update x k) (setCoord_congr u d _ _ (by omega))
    have hzero : γ 0 = Function.update x k (setCoord u d a ha) := by
      dsimp only [γ]; exact congr_arg (Function.update x k) (setCoord_congr u d _ _ (by simp))
    rw [hlast, hzero] at hcs
    have hterm : ∀ m : Fin (b - a),
        (f (γ m.succ) - f (γ m.castSucc)) ^ 2 =
          edgeDiffSq f (Function.update x k (Function.update u d ⟨a + m.val, by have := m.isLt; omega⟩)) k d := fun m => by
      have hm := m.isLt
      have hstep : stepDir (setCoord u d (a + m.val) (by omega)) d = setCoord u d (a + m.val + 1) (by omega) :=
        stepDir_setCoord u d (a + m.val) (by omega)
      have hmc_eq : setCoord u d (a + m.castSucc.val) (by dsimp; omega) = setCoord u d (a + m.val) (by omega) :=
        setCoord_congr u d _ _ rfl
      have hms_eq : setCoord u d (a + m.succ.val) (by dsimp; omega) = setCoord u d (a + m.val + 1) (by omega) :=
        setCoord_congr u d _ _ (by dsimp [Fin.succ]; omega)
      have hsucc : γ m.succ = Function.update (γ m.castSucc) k (stepDir ((γ m.castSucc) k) d) := by
        dsimp only [γ]; rw [Function.update_idem, Function.update_self, hmc_eq, hms_eq, hstep]
      have hinj : Function.Injective (γ m.castSucc) := by
        intro j₁ j₂ heq
        by_cases h1 : j₁ = k <;> by_cases h2 : j₂ = k
        · rw [h1, h2]
        · subst h1; simp only [γ, Function.update_self, Function.update_of_ne h2] at heq
          exact absurd heq.symm (hf (a + m.castSucc.val) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) j₂ h2)
        · subst h2; simp only [γ, Function.update_self, Function.update_of_ne h1] at heq
          exact absurd heq (hf (a + m.castSucc.val) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) j₁ h1)
        · simp only [γ, Function.update_of_ne h1, Function.update_of_ne h2] at heq
          exact hother j₁ j₂ h1 h2 heq
      have hlt : ((γ m.castSucc) k d).val + 1 < L d := by
        simp only [γ, Function.update_self, setCoord_self]; dsimp; omega
      have hnext_free : ∀ j, j ≠ k → (γ m.castSucc) j ≠ stepDir ((γ m.castSucc) k) d := fun j hj => by
        simp only [γ, Function.update_of_ne hj, Function.update_self, hmc_eq, hstep]
        exact hf (a + m.val + 1) (by omega) (by omega) (by omega) j hj
      unfold edgeDiffSq
      have hcond : Function.Injective (γ m.castSucc) ∧ ((γ m.castSucc) k d).val + 1 < L d ∧
          (∀ j, j ≠ k → (γ m.castSucc) j ≠ stepDir ((γ m.castSucc) k) d) := ⟨hinj, hlt, hnext_free⟩
      have heq_mc : γ m.castSucc = Function.update x k (Function.update u d ⟨a + m.val, by omega⟩) := rfl
      rw [← heq_mc, ite_eq_left hcond, hsucc]
    have hsum_eq : ∑ m : Fin (b - a),
          edgeDiffSq f (Function.update x k (Function.update u d ⟨a + m.val, by have := m.isLt; omega⟩)) k d =
        ∑ t : Fin (L d), if a ≤ t.val ∧ t.val < b
          then edgeDiffSq f (Function.update x k (Function.update u d t)) k d else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun m _ => ⟨a + m.val, by have := m.isLt; omega⟩)
        (fun m _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := m.isLt; omega, by dsimp only; have := m.isLt; omega⟩)
        (fun m₁ _ m₂ _ h => Fin.ext (by have := congr_arg Fin.val h; dsimp only at this; omega))
        (fun t ht => ⟨⟨t.val - a, by have := (Finset.mem_filter.mp ht).2; omega⟩, Finset.mem_univ _,
          Fin.ext (by have := (Finset.mem_filter.mp ht).2; dsimp only; omega)⟩)
        (fun m _ => rfl)
    refine hcs.trans_eq ?_
    congr 1; rw [Finset.sum_congr rfl fun m _ => hterm m]; exact hsum_eq
  rcases le_total v₁ v₂ with hle | hle
  · have hmin : min v₁ v₂ = v₁ := min_eq_left hle
    have hmax : max v₁ v₂ = v₂ := max_eq_right hle
    have hd : natDist v₁ v₂ = v₂ - v₁ := by unfold natDist; omega
    rw [hd, hmin, hmax]
    exact hord hv₁ hv₂ hle fun t ht h1 h2 => hfree t ht (by omega) (by omega)
  · have hmin : min v₁ v₂ = v₂ := min_eq_right hle
    have hmax : max v₁ v₂ = v₁ := max_eq_left hle
    have hd : natDist v₁ v₂ = v₁ - v₂ := by unfold natDist; omega
    rw [hd, hmin, hmax, show (f (Function.update x k (setCoord u d v₂ hv₂)) - f (Function.update x k (setCoord u d v₁ hv₁))) ^ 2 =
      (f (Function.update x k (setCoord u d v₁ hv₁)) - f (Function.update x k (setCoord u d v₂ hv₂))) ^ 2 by ring]
    exact hord hv₂ hv₁ hle fun t ht h1 h2 => hfree t ht (by omega) (by omega)

/-- Helper: count points in `Fin n` within distance `r` of `a`. -/
lemma card_fin_within (n a r : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter fun t => natDist t.val a ≤ r).card ≤ 2 * r + 1 := by
  have h1 : ((Finset.univ : Finset (Fin n)).filter fun t => natDist t.val a ≤ r).card ≤
      (Finset.Ico (a - r) (a + r + 1)).card :=
    Finset.card_le_card_of_injOn Fin.val (fun t ht => by
      have := natDist_le_iff.mp (Finset.mem_filter.mp ht).2
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h => Fin.ext h)
  exact h1.trans (by rw [Nat.card_Ico]; omega)

/-- Helper: count `Box3 L` points within `L_∞` distance `r` of `u`. -/
lemma card_box_within {L : Fin 3 → ℕ} (u : Box3 L) (r : ℕ) :
    ((Finset.univ : Finset (Box3 L)).filter fun v => distInf v u ≤ r).card ≤ (2 * r + 1) ^ 3 := by
  have hsub : ((Finset.univ : Finset (Box3 L)).filter fun v => distInf v u ≤ r) ⊆
      Fintype.piFinset fun i : Fin 3 => (Finset.univ : Finset (Fin (L i))).filter fun t => natDist t.val (u i).val ≤ r := by
    intro v hv; exact Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (distInf_le_iff v u r).mp (Finset.mem_filter.mp hv).2 i⟩
  calc ((Finset.univ : Finset (Box3 L)).filter fun v => distInf v u ≤ r).card
      ≤ (Fintype.piFinset fun i : Fin 3 => (Finset.univ : Finset (Fin (L i))).filter fun t => natDist t.val (u i).val ≤ r).card :=
          Finset.card_le_card hsub
    _ = ∏ i : Fin 3, ((Finset.univ : Finset (Fin (L i))).filter fun t => natDist t.val (u i).val ≤ r).card :=
          Fintype.card_piFinset _
    _ ≤ ∏ _i : Fin 3, (2 * r + 1) := by
          gcongr with i _; exact card_fin_within (L i) (u i).val r
    _ = (2 * r + 1) ^ 3 := by simp

/-! ### Part 6a-1: Scale-Pigeonhole Bad-Set Mass Bound -/

/-- `BadConf r x`: `x` is injective and contains two distinct particles at `L_∞` distance `≤ 2 * r`. -/
def BadConf {L : Fin 3 → ℕ} {p : ℕ} (r : ℕ) (x : Fin p → Box3 L) : Prop :=
  Function.Injective x ∧ ∃ a b : Fin p, a ≠ b ∧ distInf (x a) (x b) ≤ 2 * r

/-- Scale pigeonhole: given nondecreasing radii `r : ℕ → ℕ`, if `x ∈ BadConf (r 0)`, then there
exists a scale `ks ∈ Fin p` and a cluster `K ⊆ univ` (`|K| ≥ 2`) of diameter `≤ 2 * p * r ks`
separated by `> 2 * r (ks + 1)` from `univ \ K`. -/
lemma bad_scale_pigeonhole {L : Fin 3 → ℕ} {p : ℕ} (r : ℕ → ℕ)
    (hmono : ∀ m, r m ≤ r (m + 1)) {x : Fin p → Box3 L} (hbad : BadConf (r 0) x) :
    ∃ (ks : Fin p) (K : Finset (Fin p)),
      2 ≤ K.card ∧
      (∀ u ∈ K, ∀ v ∈ K, distInf (x u) (x v) ≤ 2 * p * r ks.val) ∧
      (∀ u ∈ K, ∀ w, w ∉ K → 2 * r (ks.val + 1) < distInf (x u) (x w)) := by
  rcases hbad with ⟨_, a, b, hab, hdist_ab⟩
  let adj (m : ℕ) (u v : Fin p) : Prop := distInf (x u) (x v) ≤ 2 * r m
  let step (m : ℕ) (S : Finset (Fin p)) : Finset (Fin p) :=
    S ∪ Finset.univ.filter fun v => ∃ u ∈ S, adj m u v
  let comp (m : ℕ) : Finset (Fin p) := (step m)^[p] {a}
  have hstep_sub : ∀ m S, S ⊆ step m S := fun _ _ => Finset.subset_union_left
  have hstep_mono : ∀ {m₁ m₂}, r m₁ ≤ r m₂ → ∀ {S₁ S₂}, S₁ ⊆ S₂ → step m₁ S₁ ⊆ step m₂ S₂ := by
    intro m₁ m₂ hm S₁ S₂ hS v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Finset.mem_union_left _ (hS hv)
    · rcases (Finset.mem_filter.mp hv).2 with ⟨u, hu, huv⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hS hu, huv.trans (by omega)⟩)
  have hiter_sub : ∀ m n, ({a} : Finset (Fin p)) ⊆ (step m)^[n] {a} := fun m n => by
    induction n with
    | zero => exact Finset.Subset.refl _
    | succ n ih => rw [Function.iterate_succ_apply' (step m) n {a}]; exact ih.trans (hstep_sub m _)
  have hiter_stab : ∀ (S₀ : Finset (Fin p)) (m n : ℕ), S₀.card + n > p →
      ∃ j ≤ n - 1, (step m)^[j + 1] S₀ = (step m)^[j] S₀ := by
    intro S₀ m n hn
    by_contra hno; push Not at hno
    have hinc : ∀ j ≤ n, S₀.card + j ≤ ((step m)^[j] S₀).card := fun j hj => by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply' (step m) j S₀]
        have hlt : (step m)^[j] S₀ ⊂ step m ((step m)^[j] S₀) :=
          lt_of_le_of_ne (hstep_sub m _) (fun he => hno j (by omega) (by rw [Function.iterate_succ_apply' (step m) j S₀]; exact he.symm))
        have hc := Finset.card_lt_card hlt
        have := ih (by omega); omega
    have hbd : ((step m)^[n] S₀).card ≤ p := by
      calc _ ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_univ _
        _ = p := by simp
    have := hinc n le_rfl; omega
  have hcomp_closed : ∀ m, step m (comp m) = comp m := fun m => by
    obtain ⟨j, hj, hjeq⟩ := hiter_stab {a} m p (by simp)
    have hfix : ∀ t, (step m)^[j + t] {a} = (step m)^[j] {a} := fun t => by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show j + (t + 1) = (j + t) + 1 by omega, Function.iterate_succ_apply' (step m) (j + t) {a},
            ih, ← Function.iterate_succ_apply' (step m) j {a}, hjeq]
    have hcp : comp m = (step m)^[j] {a} :=
      (congr_arg (fun n => (step m)^[n] {a}) (by omega : p = j + (p - j))).trans (hfix (p - j))
    rw [hcp, ← Function.iterate_succ_apply' (step m) j {a}, hjeq]
  have hcomp_mono : ∀ m, comp m ⊆ comp (m + 1) := fun m => by
    have hmono_iter : ∀ n, (step m)^[n] {a} ⊆ (step (m + 1))^[n] {a} := fun n => by
      induction n with
      | zero => exact Finset.Subset.refl _
      | succ n ih =>
        rw [Function.iterate_succ_apply' (step m) n {a},
            Function.iterate_succ_apply' (step (m + 1)) n {a}]
        exact hstep_mono (hmono m) ih
    exact hmono_iter p
  have hdiam_step : ∀ m n, ∀ u ∈ (step m)^[n] {a}, distInf (x a) (x u) ≤ 2 * n * r m := fun m n => by
    induction n with
    | zero => intro u hu; simp at hu; subst hu; simp [distInf_self]
    | succ n ih =>
      intro u hu; rw [Function.iterate_succ_apply' (step m) n {a}] at hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact (ih u hu).trans (Nat.mul_le_mul_right _ (by omega))
      · rcases (Finset.mem_filter.mp hu).2 with ⟨v, hv, hvu⟩
        have h1 := ih v hv; have h2 := distInf_triangle (x a) (x v) (x u)
        dsimp [adj] at hvu
        have h3 : 2 * (n + 1) * r m = 2 * n * r m + 2 * r m := by ring
        omega
  have hcomp0_ge2 : 2 ≤ (comp 0).card := by
    have ha0 : a ∈ comp 0 := hiter_sub 0 p (Finset.mem_singleton_self a)
    have hb0 : b ∈ comp 0 := by
      have : b ∈ step 0 (comp 0) :=
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha0, hdist_ab⟩)
      rwa [hcomp_closed 0] at this
    calc 2 = ({a, b} : Finset (Fin p)).card := (Finset.card_pair hab).symm
      _ ≤ (comp 0).card := Finset.card_le_card (Finset.insert_subset ha0 (Finset.singleton_subset_iff.mpr hb0))
  have hex_k : ∃ ks : Fin p, comp (ks.val + 1) = comp ks.val := by
    by_contra hno; push Not at hno
    have hinc : ∀ m ≤ p, 2 + m ≤ (comp m).card := fun m hm => by
      induction m with
      | zero => simpa using hcomp0_ge2
      | succ m ih =>
        have hlt : comp m ⊂ comp (m + 1) :=
          lt_of_le_of_ne (hcomp_mono m) (fun he => hno ⟨m, hm⟩ he.symm)
        have := Finset.card_lt_card hlt; have := ih (by omega); omega
    have hbd : (comp p).card ≤ p := (Finset.card_le_univ _).trans_eq (by simp)
    have := hinc p le_rfl; omega
  obtain ⟨ks, hks_eq⟩ := hex_k
  refine ⟨ks, comp ks.val, ?_, ?_, ?_⟩
  · have h0k : ∀ m, comp 0 ⊆ comp m := fun m => by
      induction m with | zero => exact Finset.Subset.refl _ | succ m ih => exact ih.trans (hcomp_mono m)
    exact hcomp0_ge2.trans (Finset.card_le_card (h0k ks.val))
  · intro u hu v hv
    let S_n (n : ℕ) : Finset (Fin p) := (step ks.val)^[n] {u}
    have hu_step : ∀ n, S_n n ⊆ comp ks.val := fun n => by
      induction n with
      | zero => exact Finset.singleton_subset_iff.mpr hu
      | succ n ih =>
        rw [show S_n (n + 1) = step ks.val (S_n n) from Function.iterate_succ_apply' _ _ _]
        exact (hstep_mono le_rfl ih).trans_eq (hcomp_closed ks.val)
    obtain ⟨j, hj, hjeq⟩ := hiter_stab {u} ks.val p (by simp)
    have hclosed_j : step ks.val (S_n j) = S_n j := by
      dsimp only [S_n]; rw [← Function.iterate_succ_apply' (step ks.val) j {u}]; exact hjeq
    have hsub_all : comp ks.val ⊆ S_n j := by
      have ha_j : a ∈ S_n j := by
        have hstep_rev : ∀ n, ∀ z ∈ (step ks.val)^[n] {a}, z ∈ S_n j ↔ a ∈ S_n j := by
          intro n; induction n with
          | zero => intro z hz; simp at hz; subst hz; rfl
          | succ n ih =>
            intro z hz; rw [Function.iterate_succ_apply' (step ks.val) n {a}] at hz
            rcases Finset.mem_union.mp hz with hz | hz
            · exact ih z hz
            · rcases (Finset.mem_filter.mp hz).2 with ⟨y, hy, hyz⟩
              have hy' := ih y hy
              constructor
              · intro hz_j; exact hy'.mp (by
                  have : y ∈ step ks.val (S_n j) := Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz_j, by dsimp [adj] at hyz ⊢; rwa [distInf_symm]⟩)
                  rwa [hclosed_j] at this)
              · intro ha_j; have := hy'.mpr ha_j
                have : z ∈ step ks.val (S_n j) := Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, this, hyz⟩)
                rwa [hclosed_j] at this
        have hu_mem_iter : ∀ n, u ∈ (step ks.val)^[n] {u} := fun n => by
          induction n with
          | zero => simp
          | succ n ih => rw [Function.iterate_succ_apply' (step ks.val) n {u}]; exact hstep_sub _ _ ih
        exact (hstep_rev p u hu).mp (hu_mem_iter j)
      have hfwd : ∀ n, (step ks.val)^[n] {a} ⊆ S_n j := fun n => by
        induction n with
        | zero => exact Finset.singleton_subset_iff.mpr ha_j
        | succ n ih =>
          rw [Function.iterate_succ_apply' (step ks.val) n {a}]
          exact (hstep_mono le_rfl ih).trans_eq hclosed_j
      exact hfwd p
    have hdiam_u : ∀ n, ∀ z ∈ S_n n, distInf (x u) (x z) ≤ 2 * n * r ks.val := fun n => by
      induction n with
      | zero => intro z hz; simp [S_n] at hz; subst hz; simp [distInf_self]
      | succ n ih =>
        intro z hz; rw [show S_n (n + 1) = step ks.val (S_n n) from Function.iterate_succ_apply' _ _ _] at hz
        rcases Finset.mem_union.mp hz with hz | hz
        · exact (ih z hz).trans (Nat.mul_le_mul_right _ (by omega))
        · rcases (Finset.mem_filter.mp hz).2 with ⟨y, hy, hyz⟩
          have h1 := ih y hy; have h2 := distInf_triangle (x u) (x y) (x z)
          dsimp [adj] at hyz
          have h3 : 2 * (n + 1) * r ks.val = 2 * n * r ks.val + 2 * r ks.val := by ring
          omega
    exact (hdiam_u j v (hsub_all hv)).trans (Nat.mul_le_mul_right _ (by omega))
  · intro u hu w hw
    by_contra hle; push Not at hle
    have hw_mem : w ∈ step (ks.val + 1) (comp (ks.val + 1)) :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, by rwa [hks_eq], hle⟩)
    rw [hcomp_closed (ks.val + 1), hks_eq] at hw_mem
    exact hw hw_mem

/-- Helper: 3-segment path bound moving particle `k` from `u` to `v` (axis 0, then 1, then 2). -/
lemma three_seg_diff_sq_le {L : Fin 3 → ℕ} {p : ℕ} (f : (Fin p → Box3 L) → ℝ)
    (x : Fin p → Box3 L) (k : Fin p)
    (hother : ∀ j₁ j₂, j₁ ≠ k → j₂ ≠ k → x j₁ = x j₂ → j₁ = j₂)
    (u v : Box3 L) (R : ℕ) (hdist : distInf u v ≤ R)
    (hfree0 : ∀ t (ht : t < L 0), min (u 0).val (v 0).val ≤ t → t ≤ max (u 0).val (v 0).val →
      ∀ j, j ≠ k → x j ≠ setCoord u 0 t ht)
    (hfree1 : ∀ t (ht : t < L 1), min (u 1).val (v 1).val ≤ t → t ≤ max (u 1).val (v 1).val →
      ∀ j, j ≠ k → x j ≠ setCoord (setCoord u 0 (v 0).val (v 0).isLt) 1 t ht)
    (hfree2 : ∀ t (ht : t < L 2), min (u 2).val (v 2).val ≤ t → t ≤ max (u 2).val (v 2).val →
      ∀ j, j ≠ k → x j ≠ setCoord (setCoord (setCoord u 0 (v 0).val (v 0).isLt) 1 (v 1).val (v 1).isLt) 2 t ht) :
    (f (Function.update x k v) - f (Function.update x k u)) ^ 2 ≤
      3 * (R : ℝ) *
        ((∑ t : Fin (L 0), if min (u 0).val (v 0).val ≤ t.val ∧ t.val < max (u 0).val (v 0).val
            then edgeDiffSq f (Function.update x k (Function.update u 0 t)) k 0 else 0) +
         (∑ t : Fin (L 1), if min (u 1).val (v 1).val ≤ t.val ∧ t.val < max (u 1).val (v 1).val
            then edgeDiffSq f (Function.update x k (Function.update (setCoord u 0 (v 0).val (v 0).isLt) 1 t)) k 1 else 0) +
         (∑ t : Fin (L 2), if min (u 2).val (v 2).val ≤ t.val ∧ t.val < max (u 2).val (v 2).val
            then edgeDiffSq f (Function.update x k (Function.update (setCoord (setCoord u 0 (v 0).val (v 0).isLt) 1 (v 1).val (v 1).isLt) 2 t)) k 2 else 0)) := by
  let u1 : Box3 L := setCoord u 0 (v 0).val (v 0).isLt
  let u2 : Box3 L := setCoord u1 1 (v 1).val (v 1).isLt
  have hu_eq : setCoord u 0 (u 0).val (u 0).isLt = u := setCoord_same_val u 0 (u 0).isLt
  have hu1_eq : setCoord u1 1 (u1 1).val (u1 1).isLt = u1 := setCoord_same_val u1 1 (u1 1).isLt
  have hu2_eq : setCoord u2 2 (u2 2).val (u2 2).isLt = u2 := setCoord_same_val u2 2 (u2 2).isLt
  have hv_eq : setCoord u2 2 (v 2).val (v 2).isLt = v := by
    funext i; fin_cases i <;> simp [u2, u1, setCoord]
  have hu1_1 : (u1 1).val = (u 1).val := by simp [u1, setCoord]
  have hu2_2 : (u2 2).val = (u 2).val := by simp [u2, u1, setCoord]
  have hs0 := line_diff_sq_le_sum f x k 0 hother u (u 0).isLt (v 0).isLt hfree0
  rw [hu_eq] at hs0
  have hs1 := line_diff_sq_le_sum f x k 1 hother u1 (u1 1).isLt (v 1).isLt (by rw [hu1_1]; exact hfree1)
  rw [hu1_eq, hu1_1] at hs1
  have hs2 := line_diff_sq_le_sum f x k 2 hother u2 (u2 2).isLt (v 2).isLt (by rw [hu2_2]; exact hfree2)
  rw [hu2_eq, hu2_2, hv_eq] at hs2
  have hd0 : (natDist (u 0).val (v 0).val : ℝ) ≤ (R : ℝ) := by exact_mod_cast (distInf_le_iff u v R).mp hdist 0
  have hd1 : (natDist (u 1).val (v 1).val : ℝ) ≤ (R : ℝ) := by exact_mod_cast (distInf_le_iff u v R).mp hdist 1
  have hd2 : (natDist (u 2).val (v 2).val : ℝ) ≤ (R : ℝ) := by exact_mod_cast (distInf_le_iff u v R).mp hdist 2
  have htri : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hsplit : f (Function.update x k v) - f (Function.update x k u) =
      (f (Function.update x k u1) - f (Function.update x k u)) +
      (f (Function.update x k u2) - f (Function.update x k u1)) +
      (f (Function.update x k v) - f (Function.update x k u2)) := by ring
  rw [hsplit]
  have hS0_nn : 0 ≤ ∑ t : Fin (L 0), if min (u 0).val (v 0).val ≤ t.val ∧ t.val < max (u 0).val (v 0).val
      then edgeDiffSq f (Function.update x k (Function.update u 0 t)) k 0 else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact edgeDiffSq_nonneg _ _ _ _; exact le_rfl]
  have hS1_nn : 0 ≤ ∑ t : Fin (L 1), if min (u 1).val (v 1).val ≤ t.val ∧ t.val < max (u 1).val (v 1).val
      then edgeDiffSq f (Function.update x k (Function.update u1 1 t)) k 1 else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact edgeDiffSq_nonneg _ _ _ _; exact le_rfl]
  have hS2_nn : 0 ≤ ∑ t : Fin (L 2), if min (u 2).val (v 2).val ≤ t.val ∧ t.val < max (u 2).val (v 2).val
      then edgeDiffSq f (Function.update x k (Function.update u2 2 t)) k 2 else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact edgeDiffSq_nonneg _ _ _ _; exact le_rfl]
  calc _ ≤ 3 * ((f (Function.update x k u1) - f (Function.update x k u)) ^ 2 +
                (f (Function.update x k u2) - f (Function.update x k u1)) ^ 2 +
                (f (Function.update x k v) - f (Function.update x k u2)) ^ 2) := htri _ _ _
    _ ≤ 3 * ((R : ℝ) * _ + (R : ℝ) * _ + (R : ℝ) * _) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add
            (hs0.trans (mul_le_mul_of_nonneg_right hd0 hS0_nn))
            (hs1.trans (mul_le_mul_of_nonneg_right hd1 hS1_nn)))
            (hs2.trans (mul_le_mul_of_nonneg_right hd2 hS2_nn))) (by norm_num)
    _ = _ := by ring

/-- Signed octant cube adjacent to `u` with side length `R` and strict sign `s 0` on axis 0. -/
def sgnCube {L : Fin 3 → ℕ} (u : Box3 L) (s : Fin 3 → Bool) (R : ℕ) : Finset (Box3 L) :=
  Finset.univ.filter fun v =>
    (if s 0 then (u 0).val < (v 0).val ∧ (v 0).val ≤ (u 0).val + R else (v 0).val < (u 0).val ∧ (u 0).val ≤ (v 0).val + R) ∧
    (if s 1 then (u 1).val ≤ (v 1).val ∧ (v 1).val < (u 1).val + R else (v 1).val ≤ (u 1).val ∧ (u 1).val < (v 1).val + R) ∧
    (if s 2 then (u 2).val ≤ (v 2).val ∧ (v 2).val < (u 2).val + R else (v 2).val ≤ (u 2).val ∧ (u 2).val < (v 2).val + R)

private lemma card_fin_ioc_le (n a R : ℕ) (b : Bool) :
    ((Finset.univ : Finset (Fin n)).filter fun t =>
      if b then a < t.val ∧ t.val ≤ a + R else t.val < a ∧ a ≤ t.val + R).card ≤ R := by
  cases b with
  | true =>
    refine (Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n)).filter _)
      (t := Finset.Ioc a (a + R)) Fin.val (fun t ht => by
      have h : a < t.val ∧ t.val ≤ a + R := by simpa using (Finset.mem_filter.mp ht).2
      exact Finset.mem_Ioc.mpr h) (fun _ _ _ _ h => Fin.ext h)).trans (by rw [Nat.card_Ioc]; omega)
  | false =>
    refine (Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n)).filter _)
      (t := Finset.Ico (a - R) a) Fin.val (fun t ht => by
      have h : t.val < a ∧ a ≤ t.val + R := by simpa using (Finset.mem_filter.mp ht).2
      exact Finset.mem_Ico.mpr ⟨by omega, h.1⟩) (fun _ _ _ _ h => Fin.ext h)).trans (by rw [Nat.card_Ico]; omega)

private lemma card_fin_ioc_eq (n a R : ℕ) (ha : a < n) (b : Bool) (hb : if b then a + R < n else R ≤ a) :
    ((Finset.univ : Finset (Fin n)).filter fun t =>
      if b then a < t.val ∧ t.val ≤ a + R else t.val < a ∧ a ≤ t.val + R).card = R := by
  cases b with
  | true =>
    simp only [↓reduceIte] at hb ⊢
    refine (Finset.card_bij (t := Finset.Ioc a (a + R)) (fun t _ => t.val)
      (fun t ht => Finset.mem_Ioc.mpr (Finset.mem_filter.mp ht).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun v hv => by
        have hv' := Finset.mem_Ioc.mp hv
        exact ⟨(⟨v, by omega⟩ : Fin n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.1, hv'.2⟩, rfl⟩)).trans (by rw [Nat.card_Ioc]; omega)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
    refine (Finset.card_bij (t := Finset.Ico (a - R) a) (fun t _ => t.val)
      (fun t ht =>
        let h := (Finset.mem_filter.mp ht).2
        Finset.mem_Ico.mpr ⟨by omega, h.1⟩)
      (fun _ _ _ _ h => Fin.ext h)
      (fun v hv => by
        have hv' := Finset.mem_Ico.mp hv
        have hlt : v < n := lt_of_lt_of_le hv'.2 ha.le
        exact ⟨(⟨v, hlt⟩ : Fin n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change v < a ∧ a ≤ v + R; omega⟩, rfl⟩)).trans (by rw [Nat.card_Ico]; omega)

private lemma card_fin_ico_le (n a R : ℕ) (b : Bool) :
    ((Finset.univ : Finset (Fin n)).filter fun t =>
      if b then a ≤ t.val ∧ t.val < a + R else t.val ≤ a ∧ a < t.val + R).card ≤ R := by
  cases b with
  | true =>
    refine (Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n)).filter _)
      (t := Finset.Ico a (a + R)) Fin.val (fun t ht => by
      have h : a ≤ t.val ∧ t.val < a + R := by simpa using (Finset.mem_filter.mp ht).2
      exact Finset.mem_Ico.mpr h) (fun _ _ _ _ h => Fin.ext h)).trans (by rw [Nat.card_Ico]; omega)
  | false =>
    refine (Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n)).filter _)
      (t := Finset.Ico (a + 1 - R) (a + 1)) Fin.val (fun t ht => by
      have h : t.val ≤ a ∧ a < t.val + R := by simpa using (Finset.mem_filter.mp ht).2
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h => Fin.ext h)).trans (by rw [Nat.card_Ico]; omega)

private lemma card_fin_ico_eq (n a R : ℕ) (ha : a < n) (b : Bool) (hb : if b then a + R ≤ n else R ≤ a + 1) :
    ((Finset.univ : Finset (Fin n)).filter fun t =>
      if b then a ≤ t.val ∧ t.val < a + R else t.val ≤ a ∧ a < t.val + R).card = R := by
  cases b with
  | true =>
    simp only [↓reduceIte] at hb ⊢
    refine (Finset.card_bij (t := Finset.Ico a (a + R)) (fun t _ => t.val)
      (fun t ht => Finset.mem_Ico.mpr (Finset.mem_filter.mp ht).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun v hv => by
        have hv' := Finset.mem_Ico.mp hv
        exact ⟨(⟨v, by omega⟩ : Fin n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.1, hv'.2⟩, rfl⟩)).trans (by rw [Nat.card_Ico]; omega)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
    refine (Finset.card_bij (t := Finset.Ico (a + 1 - R) (a + 1)) (fun t _ => t.val)
      (fun t ht => by
        have h : t.val ≤ a ∧ a < t.val + R := (Finset.mem_filter.mp ht).2
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h => Fin.ext h)
      (fun v hv => by
        have hv' := Finset.mem_Ico.mp hv
        have hlt : v < n := by omega
        exact ⟨(⟨v, hlt⟩ : Fin n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change v ≤ a ∧ a < v + R; omega⟩, rfl⟩)).trans (by rw [Nat.card_Ico]; omega)

private lemma sgnCube_eq_pi {L : Fin 3 → ℕ} (u : Box3 L) (s : Fin 3 → Bool) (R : ℕ) :
    sgnCube u s R = Fintype.piFinset fun i : Fin 3 =>
      match i with
      | ⟨0, _⟩ => (Finset.univ : Finset (Fin (L 0))).filter fun t =>
          if s 0 then (u 0).val < t.val ∧ t.val ≤ (u 0).val + R else t.val < (u 0).val ∧ (u 0).val ≤ t.val + R
      | ⟨1, _⟩ => (Finset.univ : Finset (Fin (L 1))).filter fun t =>
          if s 1 then (u 1).val ≤ t.val ∧ t.val < (u 1).val + R else t.val ≤ (u 1).val ∧ (u 1).val < t.val + R
      | ⟨2, _⟩ => (Finset.univ : Finset (Fin (L 2))).filter fun t =>
          if s 2 then (u 2).val ≤ t.val ∧ t.val < (u 2).val + R else t.val ≤ (u 2).val ∧ (u 2).val < t.val + R := by
  ext v; simp only [sgnCube, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · intro ⟨h0, h1, h2⟩ i; fin_cases i <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  · intro h
    exact ⟨(Finset.mem_filter.mp (h 0)).2, (Finset.mem_filter.mp (h 1)).2, (Finset.mem_filter.mp (h 2)).2⟩

lemma sgnCube_card {L : Fin 3 → ℕ} (u : Box3 L) (s : Fin 3 → Bool) (R : ℕ)
    (h0 : if s 0 then (u 0).val + R < L 0 else R ≤ (u 0).val)
    (h1 : if s 1 then (u 1).val + R ≤ L 1 else R ≤ (u 1).val + 1)
    (h2 : if s 2 then (u 2).val + R ≤ L 2 else R ≤ (u 2).val + 1) :
    (sgnCube u s R).card = R ^ 3 := by
  rw [sgnCube_eq_pi, Fintype.card_piFinset, Fin.prod_univ_three]
  dsimp only
  have hc0 : ((Finset.univ : Finset (Fin (L 0))).filter fun t =>
      if s 0 then (u 0).val < t.val ∧ t.val ≤ (u 0).val + R else t.val < (u 0).val ∧ (u 0).val ≤ t.val + R).card = R :=
    card_fin_ioc_eq (L 0) (u 0).val R (u 0).isLt (s 0) h0
  have hc1 : ((Finset.univ : Finset (Fin (L 1))).filter fun t =>
      if s 1 then (u 1).val ≤ t.val ∧ t.val < (u 1).val + R else t.val ≤ (u 1).val ∧ (u 1).val < t.val + R).card = R :=
    card_fin_ico_eq (L 1) (u 1).val R (u 1).isLt (s 1) h1
  have hc2 : ((Finset.univ : Finset (Fin (L 2))).filter fun t =>
      if s 2 then (u 2).val ≤ t.val ∧ t.val < (u 2).val + R else t.val ≤ (u 2).val ∧ (u 2).val < t.val + R).card = R :=
    card_fin_ico_eq (L 2) (u 2).val R (u 2).isLt (s 2) h2
  refine (congr_arg₂ (· * ·) (congr_arg₂ (· * ·) ?_ ?_) ?_).trans (by ring)
  · convert hc0
  · convert hc1
  · convert hc2

lemma sgnCube_card_le {L : Fin 3 → ℕ} (u : Box3 L) (s : Fin 3 → Bool) (R : ℕ) :
    (sgnCube u s R).card ≤ R ^ 3 := by
  rw [sgnCube_eq_pi, Fintype.card_piFinset, Fin.prod_univ_three]
  change ((Finset.univ : Finset (Fin (L 0))).filter _).card *
    ((Finset.univ : Finset (Fin (L 1))).filter _).card *
    ((Finset.univ : Finset (Fin (L 2))).filter _).card ≤ R ^ 3
  have hc0 := card_fin_ioc_le (L 0) (u 0).val R (s 0)
  have hc1 := card_fin_ico_le (L 1) (u 1).val R (s 1)
  have hc2 := card_fin_ico_le (L 2) (u 2).val R (s 2)
  calc _ ≤ R * R * R := Nat.mul_le_mul (Nat.mul_le_mul hc0 hc1) hc2
    _ = R ^ 3 := by ring

lemma sgnCube_mem_dist {L : Fin 3 → ℕ} {u v : Box3 L} {s : Fin 3 → Bool} {R : ℕ}
    (hv : v ∈ sgnCube u s R) :
    distInf u v ≤ R ∧ (if s 0 then (u 0).val < (v 0).val else (v 0).val < (u 0).val) := by
  rcases (Finset.mem_filter.mp hv).2 with ⟨h0, h1, h2⟩
  have hd0 : natDist (u 0).val (v 0).val ≤ R := by cases hs : s 0 <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h0 <;> (unfold natDist; omega)
  have hd1 : natDist (u 1).val (v 1).val ≤ R := by cases hs : s 1 <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h1 <;> (unfold natDist; omega)
  have hd2 : natDist (u 2).val (v 2).val ≤ R := by cases hs : s 2 <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h2 <;> (unfold natDist; omega)
  refine ⟨(distInf_le_iff u v R).mpr fun i => match i with
    | ⟨0, _⟩ => hd0 | ⟨1, _⟩ => hd1 | ⟨2, _⟩ => hd2,
    by cases hs : s 0 <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h0 ⊢ <;> omega⟩

/-- Segment-free witness predicate for the bad-set mass bound. -/
def BadWit {L : Fin 3 → ℕ} {p : ℕ} (r : ℕ → ℕ) (ks k j : Fin p) (s : Fin 3 → Bool)
    (x : Fin p → Box3 L) : Prop :=
  Function.Injective x ∧ j ≠ k ∧
  distInf (x k) (x j) ≤ 2 * p * r ks.val ∧
  (if s 0 then (x k 0).val + r (ks.val + 1) < L 0 else r (ks.val + 1) ≤ (x k 0).val) ∧
  (if s 1 then (x k 1).val + r (ks.val + 1) ≤ L 1 else r (ks.val + 1) ≤ (x k 1).val + 1) ∧
  (if s 2 then (x k 2).val + r (ks.val + 1) ≤ L 2 else r (ks.val + 1) ≤ (x k 2).val + 1) ∧
  (∀ v ∈ sgnCube (x k) s (r (ks.val + 1)),
    (∀ t (ht : t < L 0), min (x k 0).val (v 0).val ≤ t → t ≤ max (x k 0).val (v 0).val →
      ∀ m, m ≠ k → x m ≠ setCoord (x k) 0 t ht) ∧
    (∀ t (ht : t < L 1), min (x k 1).val (v 1).val ≤ t → t ≤ max (x k 1).val (v 1).val →
      ∀ m, m ≠ k → x m ≠ setCoord (setCoord (x k) 0 (v 0).val (v 0).isLt) 1 t ht) ∧
    (∀ t (ht : t < L 2), min (x k 2).val (v 2).val ≤ t → t ≤ max (x k 2).val (v 2).val →
      ∀ m, m ≠ k → x m ≠ setCoord (setCoord (setCoord (x k) 0 (v 0).val (v 0).isLt) 1 (v 1).val (v 1).isLt) 2 t ht))

private lemma bad_witness_dens_le {L : Fin 3 → ℕ} {p : ℕ} (r : ℕ → ℕ)
    (ks k j : Fin p) (s : Fin 3 → Bool) (f : (Fin p → Box3 L) → ℝ) :
    let W : Finset (Fin p → Box3 L) := Finset.univ.filter (BadWit r ks k j s)
    let R := r (ks.val + 1)
    ∑ x ∈ W, ∑ v ∈ sgnCube (x k) s R, f (Function.update x k v) ^ 2 ≤
      ((4 * p * r ks.val + 1 : ℕ) : ℝ) ^ 3 *
        ∑ x' : Fin p → Box3 L, if Function.Injective x' then f x' ^ 2 else 0 := by
  intro W R
  let D := 2 * p * r ks.val
  have hD_eq : 2 * D + 1 = 4 * p * r ks.val + 1 := by dsimp [D]; ring
  have hupd_inj : ∀ x ∈ W, ∀ v ∈ sgnCube (x k) s R, Function.Injective (Function.update x k v) := by
    intro x hx v hv a b hab
    have hW := (Finset.mem_filter.mp hx).2
    have hcheck : ∀ m, m ≠ k → x m ≠ v := fun m hm heq => by
      have h2 := (hW.2.2.2.2.2.2 v hv).2.2 (v 2).val (v 2).isLt (by omega) (by omega) m hm
      have hv_eq : setCoord (setCoord (setCoord (x k) 0 (v 0).val (v 0).isLt) 1 (v 1).val (v 1).isLt) 2 (v 2).val (v 2).isLt = v := by
        funext i; fin_cases i <;> simp [setCoord]
      rw [hv_eq] at h2; exact h2 heq
    by_cases ha : a = k <;> by_cases hb : b = k
    · rw [ha, hb]
    · subst ha; simp only [Function.update_self, Function.update_of_ne hb] at hab
      exact absurd hab.symm (hcheck b hb)
    · subst hb; simp only [Function.update_self, Function.update_of_ne ha] at hab
      exact absurd hab (hcheck a ha)
    · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab; exact hW.1 hab
  rw [Finset.sum_sigma' W (fun x => sgnCube (x k) s R)]
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := W.sigma fun x => sgnCube (x k) s R)
    (t := Finset.univ.filter fun x' : Fin p → Box3 L => Function.Injective x')
    (g := fun q => Function.update q.1 k q.2)
    (fun ⟨x, v⟩ hxv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hupd_inj x (Finset.mem_sigma.mp hxv).1 v (Finset.mem_sigma.mp hxv).2⟩)
    (fun q => f (Function.update q.1 k q.2) ^ 2)).symm
  rw [hfib, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun x' _ => ?_
  rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2], Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hcard_f : ((W.sigma fun x => sgnCube (x k) s R).filter fun q => Function.update q.1 k q.2 = x').card ≤
      (4 * p * r ks.val + 1) ^ 3 := by
    rw [← hD_eq]
    have hinj_q : Set.InjOn (fun q : Σ _ : Fin p → Box3 L, Box3 L => q.1 k)
        (↑((W.sigma fun x => sgnCube (x k) s R).filter fun q => Function.update q.1 k q.2 = x')) := by
      rintro ⟨x₁, v₁⟩ h1 ⟨x₂, v₂⟩ h2 hxk
      have he1 := (Finset.mem_filter.mp h1).2
      have he2 := (Finset.mem_filter.mp h2).2
      have hx_eq : x₁ = x₂ := funext fun m => by
        by_cases hm : m = k
        · subst hm; exact hxk
        · have := congr_fun (he1.trans he2.symm) m; simpa [Function.update_of_ne hm] using this
      subst hx_eq
      have hv_eq : v₁ = v₂ := by have := congr_fun (he1.trans he2.symm) k; simpa using this
      subst hv_eq; rfl
    have hsub_ball : ((W.sigma fun x => sgnCube (x k) s R).filter fun q => Function.update q.1 k q.2 = x').image (fun q => q.1 k) ⊆
        (Finset.univ : Finset (Box3 L)).filter fun u => distInf u (x' j) ≤ D := fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨⟨x, v⟩, hq, rfl⟩
      have hmem := Finset.mem_filter.mp hq
      have hW := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem.1).1).2
      have hxj : x' j = x j := by rw [← hmem.2, Function.update_of_ne hW.2.1]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hxj]; exact hW.2.2.1⟩
    calc _ = (((W.sigma fun x => sgnCube (x k) s R).filter fun q => Function.update q.1 k q.2 = x').image (fun q => q.1 k)).card :=
            (Finset.card_image_of_injOn hinj_q).symm
      _ ≤ _ := Finset.card_le_card hsub_ball
      _ ≤ (2 * D + 1) ^ 3 := card_box_within (x' j) D
  exact_mod_cast hcard_f

private lemma bad_witness_seg0_le {L : Fin 3 → ℕ} {p : ℕ} (r : ℕ → ℕ)
    (ks k j : Fin p) (s : Fin 3 → Bool) (f : (Fin p → Box3 L) → ℝ) :
    let W : Finset (Fin p → Box3 L) := Finset.univ.filter (BadWit r ks k j s)
    let R := r (ks.val + 1)
    ∑ x ∈ W, ∑ v ∈ sgnCube (x k) s R, ∑ t : Fin (L 0),
      (if min (x k 0).val (v 0).val ≤ t.val ∧ t.val < max (x k 0).val (v 0).val
       then edgeDiffSq f (Function.update x k (Function.update (x k) 0 t)) k 0 else 0) ≤
    ((4 * p * r ks.val + 1 : ℕ) : ℝ) * (R : ℝ) ^ 3 * ∑ w : Fin p → Box3 L, edgeDiffSq f w k 0 := by
  intro W R
  let D := 2 * p * r ks.val
  have hD_eq : 2 * D + 1 = 4 * p * r ks.val + 1 := by dsimp [D]; ring
  let T0 := (W.sigma fun x => sgnCube (x k) s R).sigma fun _ => (Finset.univ : Finset (Fin (L 0)))
  let T0f := T0.filter fun q => min (q.1.1 k 0).val (q.1.2 0).val ≤ q.2.val ∧ q.2.val < max (q.1.1 k 0).val (q.1.2 0).val
  have hLHS : ∑ x ∈ W, ∑ v ∈ sgnCube (x k) s R, ∑ t : Fin (L 0),
        (if min (x k 0).val (v 0).val ≤ t.val ∧ t.val < max (x k 0).val (v 0).val
         then edgeDiffSq f (Function.update x k (Function.update (x k) 0 t)) k 0 else 0) =
      ∑ q ∈ T0f, edgeDiffSq f (Function.update q.1.1 k (Function.update (q.1.1 k) 0 q.2)) k 0 := by
    rw [show ∑ q ∈ T0f, edgeDiffSq f (Function.update q.1.1 k (Function.update (q.1.1 k) 0 q.2)) k 0 =
        ∑ q ∈ T0, if min (q.1.1 k 0).val (q.1.2 0).val ≤ q.2.val ∧ q.2.val < max (q.1.1 k 0).val (q.1.2 0).val
          then edgeDiffSq f (Function.update q.1.1 k (Function.update (q.1.1 k) 0 q.2)) k 0 else 0 from Finset.sum_filter _ _,
        Finset.sum_sigma', Finset.sum_sigma']
  rw [hLHS, ← Finset.sum_fiberwise_of_maps_to (s := T0f) (t := Finset.univ)
    (g := fun q => Function.update q.1.1 k (Function.update (q.1.1 k) 0 q.2)) (fun _ _ => Finset.mem_univ _),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2], Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (edgeDiffSq_nonneg _ _ _ _)
  let S_x0 := (Finset.univ : Finset (Fin (L 0))).filter fun a => natDist a.val (w j 0).val ≤ D
  let S_v := fun a : Fin (L 0) => sgnCube (Function.update (w k) 0 a) s R
  have hfib_card : (T0f.filter fun q => Function.update q.1.1 k (Function.update (q.1.1 k) 0 q.2) = w).card ≤
      (4 * p * r ks.val + 1) * R ^ 3 := by
    have hinj : Set.InjOn (fun q : Σ _ : Σ _ : Fin p → Box3 L, Box3 L, Fin (L 0) => (q.1.1 k 0, q.1.2))
        (↑(T0f.filter fun q => Function.update q.1.1 k (Function.update (q.1.1 k) 0 q.2) = w)) := by
      rintro ⟨⟨x₁, v₁⟩, t₁⟩ h1 ⟨⟨x₂, v₂⟩, t₂⟩ h2 hpair
      have he1 := (Finset.mem_filter.mp h1).2
      have he2 := (Finset.mem_filter.mp h2).2
      have hxk0 : x₁ k 0 = x₂ k 0 := congr_arg Prod.fst hpair
      have hv_eq : v₁ = v₂ := congr_arg Prod.snd hpair
      subst hv_eq
      have hxk : x₁ k = x₂ k := funext fun i => by
        by_cases hi : i = 0
        · subst hi; exact hxk0
        · have := congr_fun (congr_fun (he1.trans he2.symm) k) i; simpa [Function.update_of_ne hi] using this
      have hx_eq : x₁ = x₂ := funext fun m => by
        by_cases hm : m = k
        · subst hm; exact hxk
        · have := congr_fun (he1.trans he2.symm) m; simpa [Function.update_of_ne hm] using this
      subst hx_eq
      have ht_eq : t₁ = t₂ := by have := congr_fun (congr_fun (he1.trans he2.symm) k) 0; simpa using this
      subst ht_eq; rfl
    have hsub : (T0f.filter fun q => Function.update q.1.1 k (Function.update (q.1.1 k) 0 q.2) = w).image
          (fun q => (q.1.1 k 0, q.1.2)) ⊆ (S_x0.sigma S_v).image (fun z => (z.1, z.2)) := by
      intro ⟨a, v⟩ hav
      rcases Finset.mem_image.mp hav with ⟨⟨⟨x, v'⟩, t⟩, hq, hpair⟩
      have ha_eq : x k 0 = a := congr_arg Prod.fst hpair
      have hv_eq : v' = v := congr_arg Prod.snd hpair
      subst ha_eq; subst hv_eq
      have hmem := Finset.mem_filter.mp hq
      have hT := Finset.mem_sigma.mp (Finset.mem_filter.mp hmem.1).1
      have hW := (Finset.mem_filter.mp (Finset.mem_sigma.mp hT.1).1).2
      have hvc := (Finset.mem_sigma.mp hT.1).2
      have hwj : w j = x j := by rw [← hmem.2, Function.update_of_ne hW.2.1]
      have hwk_eq : Function.update (w k) 0 (x k 0) = x k := funext fun i => by
        by_cases hi : i = 0
        · subst hi; simp
        · rw [Function.update_of_ne hi, ← hmem.2, Function.update_self, Function.update_of_ne hi]
      refine Finset.mem_image.mpr ⟨⟨x k 0, v'⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwj]; exact (distInf_le_iff (x k) (x j) D).mp hW.2.2.1 0⟩,
         by dsimp only [S_v]; rw [hwk_eq]; exact hvc⟩, rfl⟩
    calc _ = ((T0f.filter _).image (fun q => (q.1.1 k 0, q.1.2))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((S_x0.sigma S_v).image (fun z => (z.1, z.2))).card := Finset.card_le_card hsub
      _ ≤ (S_x0.sigma S_v).card := Finset.card_image_le
      _ = ∑ a ∈ S_x0, (S_v a).card := Finset.card_sigma S_x0 S_v
      _ ≤ ∑ _a ∈ S_x0, R ^ 3 := Finset.sum_le_sum fun a _ => sgnCube_card_le _ _ _
      _ = S_x0.card * R ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (4 * p * r ks.val + 1) * R ^ 3 := Nat.mul_le_mul_right _ (by rw [← hD_eq]; exact card_fin_within (L 0) (w j 0).val D)
  exact_mod_cast hfib_card

private lemma bad_witness_seg1_le {L : Fin 3 → ℕ} {p : ℕ} (r : ℕ → ℕ)
    (ks k j : Fin p) (s : Fin 3 → Bool) (f : (Fin p → Box3 L) → ℝ) :
    let W : Finset (Fin p → Box3 L) := Finset.univ.filter (BadWit r ks k j s)
    let R := r (ks.val + 1)
    ∑ x ∈ W, ∑ v ∈ sgnCube (x k) s R, ∑ t : Fin (L 1),
      (if min (x k 1).val (v 1).val ≤ t.val ∧ t.val < max (x k 1).val (v 1).val
       then edgeDiffSq f (Function.update x k (Function.update (setCoord (x k) 0 (v 0).val (v 0).isLt) 1 t)) k 1 else 0) ≤
    ((4 * p * r ks.val + 1 : ℕ) : ℝ) ^ 2 * (R : ℝ) ^ 2 * ∑ w : Fin p → Box3 L, edgeDiffSq f w k 1 := by
  intro W R
  let D := 2 * p * r ks.val
  have hD_eq : 2 * D + 1 = 4 * p * r ks.val + 1 := by dsimp [D]; ring
  let T1 := (W.sigma fun x => sgnCube (x k) s R).sigma fun _ => (Finset.univ : Finset (Fin (L 1)))
  let T1f := T1.filter fun q => min (q.1.1 k 1).val (q.1.2 1).val ≤ q.2.val ∧ q.2.val < max (q.1.1 k 1).val (q.1.2 1).val
  have hLHS : ∑ x ∈ W, ∑ v ∈ sgnCube (x k) s R, ∑ t : Fin (L 1),
        (if min (x k 1).val (v 1).val ≤ t.val ∧ t.val < max (x k 1).val (v 1).val
         then edgeDiffSq f (Function.update x k (Function.update (setCoord (x k) 0 (v 0).val (v 0).isLt) 1 t)) k 1 else 0) =
      ∑ q ∈ T1f, edgeDiffSq f (Function.update q.1.1 k (Function.update (setCoord (q.1.1 k) 0 (q.1.2 0).val (q.1.2 0).isLt) 1 q.2)) k 1 := by
    rw [show ∑ q ∈ T1f, edgeDiffSq f (Function.update q.1.1 k (Function.update (setCoord (q.1.1 k) 0 (q.1.2 0).val (q.1.2 0).isLt) 1 q.2)) k 1 =
        ∑ q ∈ T1, if min (q.1.1 k 1).val (q.1.2 1).val ≤ q.2.val ∧ q.2.val < max (q.1.1 k 1).val (q.1.2 1).val
          then edgeDiffSq f (Function.update q.1.1 k (Function.update (setCoord (q.1.1 k) 0 (q.1.2 0).val (q.1.2 0).isLt) 1 q.2)) k 1 else 0 from Finset.sum_filter _ _,
        Finset.sum_sigma', Finset.sum_sigma']
  rw [hLHS, ← Finset.sum_fiberwise_of_maps_to (s := T1f) (t := Finset.univ)
    (g := fun q => Function.update q.1.1 k (Function.update (setCoord (q.1.1 k) 0 (q.1.2 0).val (q.1.2 0).isLt) 1 q.2)) (fun _ _ => Finset.mem_univ _),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2], Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (edgeDiffSq_nonneg _ _ _ _)
  let S_a := ((Finset.univ : Finset (Fin (L 0))).filter fun a => natDist a.val (w j 0).val ≤ D) ×ˢ
    ((Finset.univ : Finset (Fin (L 1))).filter fun b => natDist b.val (w j 1).val ≤ D)
  let S_v12 := fun ab : Fin (L 0) × Fin (L 1) =>
    ((Finset.univ : Finset (Fin (L 1))).filter fun t =>
      if s 1 then ab.2.val ≤ t.val ∧ t.val < ab.2.val + R else t.val ≤ ab.2.val ∧ ab.2.val < t.val + R) ×ˢ
    ((Finset.univ : Finset (Fin (L 2))).filter fun t =>
      if s 2 then (w k 2).val ≤ t.val ∧ t.val < (w k 2).val + R else t.val ≤ (w k 2).val ∧ (w k 2).val < t.val + R)
  have hfib_card : (T1f.filter fun q => Function.update q.1.1 k (Function.update (setCoord (q.1.1 k) 0 (q.1.2 0).val (q.1.2 0).isLt) 1 q.2) = w).card ≤
      (4 * p * r ks.val + 1) ^ 2 * R ^ 2 := by
    have hinj : Set.InjOn (fun q : Σ _ : Σ _ : Fin p → Box3 L, Box3 L, Fin (L 1) =>
          ((q.1.1 k 0, q.1.1 k 1), (q.1.2 1, q.1.2 2)))
        (↑(T1f.filter fun q => Function.update q.1.1 k (Function.update (setCoord (q.1.1 k) 0 (q.1.2 0).val (q.1.2 0).isLt) 1 q.2) = w)) := by
      rintro ⟨⟨x₁, v₁⟩, t₁⟩ h1 ⟨⟨x₂, v₂⟩, t₂⟩ h2 hp4
      have he1 := (Finset.mem_filter.mp h1).2
      have he2 := (Finset.mem_filter.mp h2).2
      have hv0 : v₁ 0 = v₂ 0 := by
        have := congr_fun (congr_fun (he1.trans he2.symm) k) 0
        simpa [setCoord, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)] using this
      have hv_eq : v₁ = v₂ := funext fun i => by
        fin_cases i
        · exact hv0
        · exact congr_arg Prod.fst (congr_arg Prod.snd hp4)
        · exact congr_arg Prod.snd (congr_arg Prod.snd hp4)
      subst hv_eq
      have hxk_eq : x₁ k = x₂ k := funext fun i => by
        fin_cases i
        · exact congr_arg Prod.fst (congr_arg Prod.fst hp4)
        · exact congr_arg Prod.snd (congr_arg Prod.fst hp4)
        · have := congr_fun (congr_fun (he1.trans he2.symm) k) 2
          simpa [setCoord, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
            Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)] using this
      have hx_eq : x₁ = x₂ := funext fun m => by
        by_cases hm : m = k
        · subst hm; exact hxk_eq
        · have := congr_fun (he1.trans he2.symm) m; simpa [Function.update_of_ne hm] using this
      subst hx_eq
      have ht_eq : t₁ = t₂ := by have := congr_fun (congr_fun (he1.trans he2.symm) k) 1; simpa using this
      subst ht_eq; rfl
    have hsub : (T1f.filter fun q => Function.update q.1.1 k (Function.update (setCoord (q.1.1 k) 0 (q.1.2 0).val (q.1.2 0).isLt) 1 q.2) = w).image
          (fun q => ((q.1.1 k 0, q.1.1 k 1), (q.1.2 1, q.1.2 2))) ⊆
        (S_a.sigma S_v12).image (fun z => (z.1, z.2)) := by
      intro ⟨ab, v12⟩ hz
      rcases Finset.mem_image.mp hz with ⟨⟨⟨x, v⟩, t⟩, hq, hpe⟩
      have hmem := Finset.mem_filter.mp hq
      have hT := Finset.mem_sigma.mp (Finset.mem_filter.mp hmem.1).1
      have hW := (Finset.mem_filter.mp (Finset.mem_sigma.mp hT.1).1).2
      have hvc := (Finset.mem_filter.mp (Finset.mem_sigma.mp hT.1).2).2
      have hwj : w j = x j := by rw [← hmem.2, Function.update_of_ne hW.2.1]
      have hwk2 : w k 2 = x k 2 := by
        rw [← hmem.2, Function.update_self, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
        simp [setCoord]
      have hab_eq : (x k 0, x k 1) = ab := congr_arg Prod.fst hpe
      have hv12_eq : (v 1, v 2) = v12 := congr_arg Prod.snd hpe
      subst hab_eq; subst hv12_eq
      refine Finset.mem_image.mpr ⟨⟨(x k 0, x k 1), (v 1, v 2)⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwj]; exact (distInf_le_iff (x k) (x j) D).mp hW.2.2.1 0⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwj]; exact (distInf_le_iff (x k) (x j) D).mp hW.2.2.1 1⟩⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc.2.1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwk2]; exact hvc.2.2⟩⟩
    calc _ = ((T1f.filter _).image _).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((S_a.sigma S_v12).image _).card := Finset.card_le_card hsub
      _ ≤ (S_a.sigma S_v12).card := Finset.card_image_le
      _ = ∑ ab ∈ S_a, (S_v12 ab).card := Finset.card_sigma S_a S_v12
      _ ≤ ∑ _ab ∈ S_a, R ^ 2 := Finset.sum_le_sum fun ab _ => by
          rw [Finset.card_product, sq]; exact Nat.mul_le_mul (card_fin_ico_le _ _ _ _) (card_fin_ico_le _ _ _ _)
      _ = S_a.card * R ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (4 * p * r ks.val + 1) ^ 2 * R ^ 2 := by
          refine Nat.mul_le_mul_right _ ?_
          rw [Finset.card_product, ← hD_eq, sq]
          exact Nat.mul_le_mul (card_fin_within (L 0) (w j 0).val D) (card_fin_within (L 1) (w j 1).val D)
  exact_mod_cast hfib_card

private lemma bad_witness_seg2_le {L : Fin 3 → ℕ} {p : ℕ} (r : ℕ → ℕ)
    (ks k j : Fin p) (s : Fin 3 → Bool) (f : (Fin p → Box3 L) → ℝ) :
    let W : Finset (Fin p → Box3 L) := Finset.univ.filter (BadWit r ks k j s)
    let R := r (ks.val + 1)
    ∑ x ∈ W, ∑ v ∈ sgnCube (x k) s R, ∑ t : Fin (L 2),
      (if min (x k 2).val (v 2).val ≤ t.val ∧ t.val < max (x k 2).val (v 2).val
       then edgeDiffSq f (Function.update x k (Function.update (setCoord (setCoord (x k) 0 (v 0).val (v 0).isLt) 1 (v 1).val (v 1).isLt) 2 t)) k 2 else 0) ≤
    ((4 * p * r ks.val + 1 : ℕ) : ℝ) ^ 3 * (R : ℝ) * ∑ w : Fin p → Box3 L, edgeDiffSq f w k 2 := by
  intro W R
  let D := 2 * p * r ks.val
  have hD_eq : 2 * D + 1 = 4 * p * r ks.val + 1 := by dsimp [D]; ring
  let T2 := (W.sigma fun x => sgnCube (x k) s R).sigma fun _ => (Finset.univ : Finset (Fin (L 2)))
  let T2f := T2.filter fun q => min (q.1.1 k 2).val (q.1.2 2).val ≤ q.2.val ∧ q.2.val < max (q.1.1 k 2).val (q.1.2 2).val
  have hLHS : ∑ x ∈ W, ∑ v ∈ sgnCube (x k) s R, ∑ t : Fin (L 2),
        (if min (x k 2).val (v 2).val ≤ t.val ∧ t.val < max (x k 2).val (v 2).val
         then edgeDiffSq f (Function.update x k (Function.update (setCoord (setCoord (x k) 0 (v 0).val (v 0).isLt) 1 (v 1).val (v 1).isLt) 2 t)) k 2 else 0) =
      ∑ q ∈ T2f, edgeDiffSq f (Function.update q.1.1 k (Function.update (setCoord (setCoord (q.1.1 k) 0 (q.1.2 0).val (q.1.2 0).isLt) 1 (q.1.2 1).val (q.1.2 1).isLt) 2 q.2)) k 2 := by
    rw [show ∑ q ∈ T2f, edgeDiffSq f (Function.update q.1.1 k (Function.update (setCoord (setCoord (q.1.1 k) 0 (q.1.2 0).val (q.1.2 0).isLt) 1 (q.1.2 1).val (q.1.2 1).isLt) 2 q.2)) k 2 =
        ∑ q ∈ T2, if min (q.1.1 k 2).val (q.1.2 2).val ≤ q.2.val ∧ q.2.val < max (q.1.1 k 2).val (q.1.2 2).val
          then edgeDiffSq f (Function.update q.1.1 k (Function.update (setCoord (setCoord (q.1.1 k) 0 (q.1.2 0).val (q.1.2 0).isLt) 1 (q.1.2 1).val (q.1.2 1).isLt) 2 q.2)) k 2 else 0 from Finset.sum_filter _ _,
        Finset.sum_sigma', Finset.sum_sigma']
  rw [hLHS, ← Finset.sum_fiberwise_of_maps_to (s := T2f) (t := Finset.univ)
    (g := fun q => Function.update q.1.1 k (Function.update (setCoord (setCoord (q.1.1 k) 0 (q.1.2 0).val (q.1.2 0).isLt) 1 (q.1.2 1).val (q.1.2 1).isLt) 2 q.2)) (fun _ _ => Finset.mem_univ _),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2], Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (edgeDiffSq_nonneg _ _ _ _)
  let S_u := (Finset.univ : Finset (Box3 L)).filter fun u => distInf u (w j) ≤ D
  let S_v2 := fun u : Box3 L => (Finset.univ : Finset (Fin (L 2))).filter fun t =>
    if s 2 then (u 2).val ≤ t.val ∧ t.val < (u 2).val + R else t.val ≤ (u 2).val ∧ (u 2).val < t.val + R
  have hfib_card : (T2f.filter fun q => Function.update q.1.1 k (Function.update (setCoord (setCoord (q.1.1 k) 0 (q.1.2 0).val (q.1.2 0).isLt) 1 (q.1.2 1).val (q.1.2 1).isLt) 2 q.2) = w).card ≤
      (4 * p * r ks.val + 1) ^ 3 * R := by
    have hinj : Set.InjOn (fun q : Σ _ : Σ _ : Fin p → Box3 L, Box3 L, Fin (L 2) => (q.1.1 k, q.1.2 2))
        (↑(T2f.filter fun q => Function.update q.1.1 k (Function.update (setCoord (setCoord (q.1.1 k) 0 (q.1.2 0).val (q.1.2 0).isLt) 1 (q.1.2 1).val (q.1.2 1).isLt) 2 q.2) = w)) := by
      rintro ⟨⟨x₁, v₁⟩, t₁⟩ h1 ⟨⟨x₂, v₂⟩, t₂⟩ h2 hp2
      have he1 := (Finset.mem_filter.mp h1).2
      have he2 := (Finset.mem_filter.mp h2).2
      have hxk : x₁ k = x₂ k := congr_arg Prod.fst hp2
      have hx_eq : x₁ = x₂ := funext fun m => by
        by_cases hm : m = k
        · subst hm; exact hxk
        · have := congr_fun (he1.trans he2.symm) m; simpa [Function.update_of_ne hm] using this
      subst hx_eq
      have hv_eq : v₁ = v₂ := funext fun i => by
        fin_cases i
        · have := congr_fun (congr_fun (he1.trans he2.symm) k) 0
          simpa [setCoord, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
            Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)] using this
        · have := congr_fun (congr_fun (he1.trans he2.symm) k) 1
          simpa [setCoord, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)] using this
        · exact congr_arg Prod.snd hp2
      subst hv_eq
      have ht_eq : t₁ = t₂ := by have := congr_fun (congr_fun (he1.trans he2.symm) k) 2; simpa using this
      subst ht_eq; rfl
    have hsub : (T2f.filter fun q => Function.update q.1.1 k (Function.update (setCoord (setCoord (q.1.1 k) 0 (q.1.2 0).val (q.1.2 0).isLt) 1 (q.1.2 1).val (q.1.2 1).isLt) 2 q.2) = w).image
          (fun q => (q.1.1 k, q.1.2 2)) ⊆ (S_u.sigma S_v2).image (fun z => (z.1, z.2)) := by
      intro ⟨u, v2⟩ hz
      rcases Finset.mem_image.mp hz with ⟨⟨⟨x, v⟩, t⟩, hq, hpe⟩
      have hmem := Finset.mem_filter.mp hq
      have hT := Finset.mem_sigma.mp (Finset.mem_filter.mp hmem.1).1
      have hW := (Finset.mem_filter.mp (Finset.mem_sigma.mp hT.1).1).2
      have hvc := (Finset.mem_filter.mp (Finset.mem_sigma.mp hT.1).2).2
      have hwj : w j = x j := by rw [← hmem.2, Function.update_of_ne hW.2.1]
      have hu_eq : x k = u := congr_arg Prod.fst hpe
      have hv2_eq : v 2 = v2 := congr_arg Prod.snd hpe
      subst hu_eq; subst hv2_eq
      exact Finset.mem_image.mpr ⟨⟨x k, v 2⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwj]; exact hW.2.2.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc.2.2⟩⟩, rfl⟩
    calc _ = ((T2f.filter _).image _).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((S_u.sigma S_v2).image _).card := Finset.card_le_card hsub
      _ ≤ (S_u.sigma S_v2).card := Finset.card_image_le
      _ = ∑ u ∈ S_u, (S_v2 u).card := Finset.card_sigma S_u S_v2
      _ ≤ ∑ _u ∈ S_u, R := Finset.sum_le_sum fun u _ => card_fin_ico_le _ _ _ _
      _ = S_u.card * R := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (4 * p * r ks.val + 1) ^ 3 * R := Nat.mul_le_mul_right _ (by rw [← hD_eq]; exact card_box_within (w j) D)
  exact_mod_cast hfib_card

private lemma bad_witness_bound {L : Fin 3 → ℕ} {p : ℕ} (hp : 1 ≤ p)
    (r : ℕ → ℕ) (hr_pos : ∀ m, 1 ≤ r m) (hr_mono : ∀ m, r m ≤ r (m + 1))
    (ks k j : Fin p) (s : Fin 3 → Bool) (f : (Fin p → Box3 L) → ℝ) :
    ∑ x : Fin p → Box3 L, (if BadWit r ks k j s x then f x ^ 2 else 0) ≤
      2 * (5 * (p : ℝ)) ^ 3 * ((r ks.val : ℝ) / (r (ks.val + 1) : ℝ)) ^ 3 *
        (∑ x' : Fin p → Box3 L, if Function.Injective x' then f x' ^ 2 else 0) +
      6 * (5 * (p : ℝ)) ^ 3 * (r p : ℝ) ^ 2 *
        (∑ d : Fin 3, ∑ w : Fin p → Box3 L, edgeDiffSq f w k d) := by
  let R := r (ks.val + 1)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (hr_pos (ks.val + 1))
  have hR3_pos : (0 : ℝ) < (R : ℝ) ^ 3 := pow_pos hR_pos 3
  let W : Finset (Fin p → Box3 L) := Finset.univ.filter (BadWit r ks k j s)
  have hpt_avg : ∀ x ∈ W,
      f x ^ 2 ≤ ((R : ℝ) ^ 3)⁻¹ *
        ∑ v ∈ sgnCube (x k) s R,
          (2 * f (Function.update x k v) ^ 2 +
            6 * (R : ℝ) *
              ((∑ t : Fin (L 0), if min (x k 0).val (v 0).val ≤ t.val ∧ t.val < max (x k 0).val (v 0).val
                  then edgeDiffSq f (Function.update x k (Function.update (x k) 0 t)) k 0 else 0) +
               (∑ t : Fin (L 1), if min (x k 1).val (v 1).val ≤ t.val ∧ t.val < max (x k 1).val (v 1).val
                  then edgeDiffSq f (Function.update x k (Function.update (setCoord (x k) 0 (v 0).val (v 0).isLt) 1 t)) k 1 else 0) +
               (∑ t : Fin (L 2), if min (x k 2).val (v 2).val ≤ t.val ∧ t.val < max (x k 2).val (v 2).val
                  then edgeDiffSq f (Function.update x k (Function.update (setCoord (setCoord (x k) 0 (v 0).val (v 0).isLt) 1 (v 1).val (v 1).isLt) 2 t)) k 2 else 0))) := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hinj, _, _, h0, h1, h2, hfr⟩
    have hc := sgnCube_card (x k) s R h0 h1 h2
    have hterm : ∀ v ∈ sgnCube (x k) s R, f x ^ 2 ≤ 2 * f (Function.update x k v) ^ 2 +
        6 * (R : ℝ) *
          ((∑ t : Fin (L 0), if min (x k 0).val (v 0).val ≤ t.val ∧ t.val < max (x k 0).val (v 0).val
              then edgeDiffSq f (Function.update x k (Function.update (x k) 0 t)) k 0 else 0) +
           (∑ t : Fin (L 1), if min (x k 1).val (v 1).val ≤ t.val ∧ t.val < max (x k 1).val (v 1).val
              then edgeDiffSq f (Function.update x k (Function.update (setCoord (x k) 0 (v 0).val (v 0).isLt) 1 t)) k 1 else 0) +
           (∑ t : Fin (L 2), if min (x k 2).val (v 2).val ≤ t.val ∧ t.val < max (x k 2).val (v 2).val
              then edgeDiffSq f (Function.update x k (Function.update (setCoord (setCoord (x k) 0 (v 0).val (v 0).isLt) 1 (v 1).val (v 1).isLt) 2 t)) k 2 else 0)) := by
      intro v hv
      have hseg := three_seg_diff_sq_le f x k (fun j₁ j₂ _ _ h => hinj h) (x k) v R
        (sgnCube_mem_dist hv).1 (hfr v hv).1 (hfr v hv).2.1 (hfr v hv).2.2
      rw [Function.update_eq_self] at hseg
      have hsq : f x ^ 2 ≤ 2 * f (Function.update x k v) ^ 2 + 2 * (f (Function.update x k v) - f x) ^ 2 := by
        nlinarith [sq_nonneg (f (Function.update x k v) + (f (Function.update x k v) - f x))]
      linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, hc, nsmul_eq_mul, Nat.cast_pow] at hsum
    calc f x ^ 2 = ((R : ℝ) ^ 3)⁻¹ * ((R : ℝ) ^ 3 * f x ^ 2) := by field_simp [hR3_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  have hsum_split : ∑ x : Fin p → Box3 L, (if BadWit r ks k j s x then f x ^ 2 else 0) ≤
      ((R : ℝ) ^ 3)⁻¹ *
        (2 * (∑ x ∈ W, ∑ v ∈ sgnCube (x k) s R, f (Function.update x k v) ^ 2) +
         6 * (R : ℝ) *
           ((∑ x ∈ W, ∑ v ∈ sgnCube (x k) s R, ∑ t : Fin (L 0),
              if min (x k 0).val (v 0).val ≤ t.val ∧ t.val < max (x k 0).val (v 0).val
              then edgeDiffSq f (Function.update x k (Function.update (x k) 0 t)) k 0 else 0) +
            (∑ x ∈ W, ∑ v ∈ sgnCube (x k) s R, ∑ t : Fin (L 1),
              if min (x k 1).val (v 1).val ≤ t.val ∧ t.val < max (x k 1).val (v 1).val
              then edgeDiffSq f (Function.update x k (Function.update (setCoord (x k) 0 (v 0).val (v 0).isLt) 1 t)) k 1 else 0) +
            (∑ x ∈ W, ∑ v ∈ sgnCube (x k) s R, ∑ t : Fin (L 2),
              if min (x k 2).val (v 2).val ≤ t.val ∧ t.val < max (x k 2).val (v 2).val
              then edgeDiffSq f (Function.update x k (Function.update (setCoord (setCoord (x k) 0 (v 0).val (v 0).isLt) 1 (v 1).val (v 1).isLt) 2 t)) k 2 else 0))) := by
    rw [← Finset.sum_filter]
    calc _ ≤ ∑ x ∈ W, ((R : ℝ) ^ 3)⁻¹ * ∑ v ∈ sgnCube (x k) s R, _ := Finset.sum_le_sum hpt_avg
      _ = _ := by
          rw [← Finset.mul_sum]; congr 1
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; congr 1
          simp_rw [Finset.sum_add_distrib]
  have hdens := bad_witness_dens_le r ks k j s f
  have hseg0 := bad_witness_seg0_le r ks k j s f
  have hseg1 := bad_witness_seg1_le r ks k j s f
  have hseg2 := bad_witness_seg2_le r ks k j s f
  have hmono_le : ∀ a b, a ≤ b → r a ≤ r b := fun a b hab => by
    induction hab with | refl => exact le_rfl | step _ ih => exact ih.trans (hr_mono _)
  have hrk_le_R : (r ks.val : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr_mono ks.val
  have hR_le_rp : (R : ℝ) ≤ (r p : ℝ) := by exact_mod_cast hmono_le (ks.val + 1) p (by have := ks.isLt; omega)
  have hrk_le_rp : (r ks.val : ℝ) ≤ (r p : ℝ) := hrk_le_R.trans hR_le_rp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h5p1 : (1 : ℝ) ≤ 5 * (p : ℝ) := by linarith
  have h5p_pos : (0 : ℝ) ≤ 5 * (p : ℝ) := by linarith
  have hD_le_5p : ((4 * p * r ks.val + 1 : ℕ) : ℝ) ≤ 5 * (p : ℝ) * (r ks.val : ℝ) := by
    have hr1 : (1 : ℝ) ≤ (r ks.val : ℝ) := by exact_mod_cast hr_pos ks.val
    push_cast; nlinarith
  have hdens_c : ((R : ℝ) ^ 3)⁻¹ * (2 * ((4 * p * r ks.val + 1 : ℕ) : ℝ) ^ 3) ≤
      2 * (5 * (p : ℝ)) ^ 3 * ((r ks.val : ℝ) / (R : ℝ)) ^ 3 := by
    have h1 := pow_le_pow_left₀ (by positivity) hD_le_5p 3
    calc _ ≤ ((R : ℝ) ^ 3)⁻¹ * (2 * (5 * (p : ℝ) * (r ks.val : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)
      _ = _ := by rw [mul_pow, div_pow]; field_simp [hR3_pos.ne']
  have hs0_c : ((R : ℝ) ^ 3)⁻¹ * (6 * (R : ℝ) * (((4 * p * r ks.val + 1 : ℕ) : ℝ) * (R : ℝ) ^ 3)) ≤
      6 * (5 * (p : ℝ)) ^ 3 * (r p : ℝ) ^ 2 := by
    rw [show ((R : ℝ) ^ 3)⁻¹ * (6 * (R : ℝ) * (((4 * p * r ks.val + 1 : ℕ) : ℝ) * (R : ℝ) ^ 3)) =
      6 * (R : ℝ) * ((4 * p * r ks.val + 1 : ℕ) : ℝ) by field_simp [hR3_pos.ne']]
    have hp3 : 5 * (p : ℝ) ≤ (5 * (p : ℝ)) ^ 3 := by
      calc 5 * (p : ℝ) = (5 * (p : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (5 * (p : ℝ)) * (5 * (p : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ h5p1) h5p_pos
        _ = (5 * (p : ℝ)) ^ 3 := by ring
    calc 6 * (R : ℝ) * ((4 * p * r ks.val + 1 : ℕ) : ℝ)
        ≤ 6 * (r p : ℝ) * (5 * (p : ℝ) * (r p : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hR_le_rp (by norm_num))
            (hD_le_5p.trans (mul_le_mul_of_nonneg_left hrk_le_rp h5p_pos)) (by positivity) (by positivity)
      _ = 6 * (5 * (p : ℝ)) * (r p : ℝ) ^ 2 := by ring
      _ ≤ 6 * (5 * (p : ℝ)) ^ 3 * (r p : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp3 (by norm_num)) (sq_nonneg _)
  have hs1_c : ((R : ℝ) ^ 3)⁻¹ * (6 * (R : ℝ) * (((4 * p * r ks.val + 1 : ℕ) : ℝ) ^ 2 * (R : ℝ) ^ 2)) ≤
      6 * (5 * (p : ℝ)) ^ 3 * (r p : ℝ) ^ 2 := by
    rw [show ((R : ℝ) ^ 3)⁻¹ * (6 * (R : ℝ) * (((4 * p * r ks.val + 1 : ℕ) : ℝ) ^ 2 * (R : ℝ) ^ 2)) =
      6 * ((4 * p * r ks.val + 1 : ℕ) : ℝ) ^ 2 by field_simp [hR3_pos.ne']]
    have hp3 : (5 * (p : ℝ)) ^ 2 ≤ (5 * (p : ℝ)) ^ 3 := by
      calc (5 * (p : ℝ)) ^ 2 = (5 * (p : ℝ)) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (5 * (p : ℝ)) ^ 2 * (5 * (p : ℝ)) := mul_le_mul_of_nonneg_left h5p1 (sq_nonneg _)
        _ = (5 * (p : ℝ)) ^ 3 := by ring
    have hD2 : ((4 * p * r ks.val + 1 : ℕ) : ℝ) ^ 2 ≤ (5 * (p : ℝ)) ^ 2 * (r p : ℝ) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity)
        (hD_le_5p.trans (mul_le_mul_of_nonneg_left hrk_le_rp h5p_pos)) 2
    calc _ ≤ 6 * ((5 * (p : ℝ)) ^ 2 * (r p : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hD2 (by norm_num)
      _ = 6 * (5 * (p : ℝ)) ^ 2 * (r p : ℝ) ^ 2 := by ring
      _ ≤ 6 * (5 * (p : ℝ)) ^ 3 * (r p : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp3 (by norm_num)) (sq_nonneg _)
  have hs2_c : ((R : ℝ) ^ 3)⁻¹ * (6 * (R : ℝ) * (((4 * p * r ks.val + 1 : ℕ) : ℝ) ^ 3 * (R : ℝ))) ≤
      6 * (5 * (p : ℝ)) ^ 3 * (r p : ℝ) ^ 2 := by
    rw [show ((R : ℝ) ^ 3)⁻¹ * (6 * (R : ℝ) * (((4 * p * r ks.val + 1 : ℕ) : ℝ) ^ 3 * (R : ℝ))) =
      6 * ((4 * p * r ks.val + 1 : ℕ) : ℝ) ^ 3 / (R : ℝ) by field_simp [hR3_pos.ne'], div_le_iff₀ hR_pos]
    have hD3 : ((4 * p * r ks.val + 1 : ℕ) : ℝ) ^ 3 ≤ (5 * (p : ℝ)) ^ 3 * (r ks.val : ℝ) ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hD_le_5p 3
    calc _ ≤ 6 * ((5 * (p : ℝ)) ^ 3 * (r ks.val : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hD3 (by norm_num)
      _ = 6 * (5 * (p : ℝ)) ^ 3 * (r ks.val : ℝ) ^ 2 * (r ks.val : ℝ) := by ring
      _ ≤ 6 * (5 * (p : ℝ)) ^ 3 * (r p : ℝ) ^ 2 * (R : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrk_le_rp 2) (by positivity))
            hrk_le_R (by positivity) (by positivity)
  have hmass_nn : 0 ≤ ∑ x' : Fin p → Box3 L, if Function.Injective x' then f x' ^ 2 else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have he_nn : ∀ d : Fin 3, 0 ≤ ∑ w : Fin p → Box3 L, edgeDiffSq f w k d :=
    fun d => Finset.sum_nonneg fun _ _ => edgeDiffSq_nonneg _ _ _ _
  have hstep1 := hsum_split.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hdens (by norm_num))
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hseg0 hseg1) hseg2) (by positivity)))
    (by positivity))
  have hre : ((R : ℝ) ^ 3)⁻¹ *
      (2 * (((4 * p * r ks.val + 1 : ℕ) : ℝ) ^ 3 * ∑ x' : Fin p → Box3 L, if Function.Injective x' then f x' ^ 2 else 0) +
       6 * (R : ℝ) *
         (((4 * p * r ks.val + 1 : ℕ) : ℝ) * (R : ℝ) ^ 3 * ∑ w, edgeDiffSq f w k 0 +
          ((4 * p * r ks.val + 1 : ℕ) : ℝ) ^ 2 * (R : ℝ) ^ 2 * ∑ w, edgeDiffSq f w k 1 +
          ((4 * p * r ks.val + 1 : ℕ) : ℝ) ^ 3 * (R : ℝ) * ∑ w, edgeDiffSq f w k 2)) =
      (((R : ℝ) ^ 3)⁻¹ * (2 * ((4 * p * r ks.val + 1 : ℕ) : ℝ) ^ 3)) *
        (∑ x' : Fin p → Box3 L, if Function.Injective x' then f x' ^ 2 else 0) +
      ((((R : ℝ) ^ 3)⁻¹ * (6 * (R : ℝ) * (((4 * p * r ks.val + 1 : ℕ) : ℝ) * (R : ℝ) ^ 3))) * ∑ w, edgeDiffSq f w k 0 +
       (((R : ℝ) ^ 3)⁻¹ * (6 * (R : ℝ) * (((4 * p * r ks.val + 1 : ℕ) : ℝ) ^ 2 * (R : ℝ) ^ 2))) * ∑ w, edgeDiffSq f w k 1 +
       (((R : ℝ) ^ 3)⁻¹ * (6 * (R : ℝ) * (((4 * p * r ks.val + 1 : ℕ) : ℝ) ^ 3 * (R : ℝ)))) * ∑ w, edgeDiffSq f w k 2) := by
    ring
  refine hstep1.trans (hre.le.trans ?_)
  rw [Fin.sum_univ_three]
  refine add_le_add (mul_le_mul_of_nonneg_right hdens_c hmass_nn) ?_
  calc _ ≤ (6 * (5 * (p : ℝ)) ^ 3 * (r p : ℝ) ^ 2) * ∑ w, edgeDiffSq f w k 0 +
           (6 * (5 * (p : ℝ)) ^ 3 * (r p : ℝ) ^ 2) * ∑ w, edgeDiffSq f w k 1 +
           (6 * (5 * (p : ℝ)) ^ 3 * (r p : ℝ) ^ 2) * ∑ w, edgeDiffSq f w k 2 := add_le_add (add_le_add (mul_le_mul_of_nonneg_right hs0_c (he_nn 0))
          (mul_le_mul_of_nonneg_right hs1_c (he_nn 1)))
          (mul_le_mul_of_nonneg_right hs2_c (he_nn 2))
    _ = _ := by ring

/-- Bad-set mass bound: using scale pigeonhole `r 0 ≤ r 1 ≤ ... ≤ r p` with `2*(p+2)*r p ≤ L i`,
the total `f^2` mass on `BadConf (r 0)` is controlled by `∑_k (r k / r (k+1))^3` times total mass
plus `(r p)^2` times raw energy! -/
theorem bad_mass_le {L : Fin 3 → ℕ} {p : ℕ} (hp : 1 ≤ p)
    (r : ℕ → ℕ) (hr_pos : ∀ m, 1 ≤ r m) (hr_mono : ∀ m, r m ≤ r (m + 1))
    (hL_big : ∀ i : Fin 3, 2 * (p + 2) * r p ≤ L i)
    (f : (Fin p → Box3 L) → ℝ) :
    let ratioMax := ∑ ks : Fin p, ((r ks.val : ℝ) / (r (ks.val + 1) : ℝ)) ^ 3
    (∑ x : Fin p → Box3 L, if BadConf (r 0) x then f x ^ 2 else 0) ≤
      16 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * ratioMax *
        (∑ x : Fin p → Box3 L, if Function.Injective x then f x ^ 2 else 0) +
      48 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * (r p : ℝ) ^ 2 * rawEnergyP f := by
  intro ratioMax
  have hcover : ∀ x : Fin p → Box3 L, BadConf (r 0) x →
      ∃ (ks : Fin p) (k j : Fin p) (s : Fin 3 → Bool), BadWit r ks k j s x := by
    intro x hbad
    obtain ⟨ks, K, hK2, hKdiam, hKsep⟩ := bad_scale_pigeonhole r hr_mono hbad
    have hK_ne : K.Nonempty := Finset.card_pos.mp (by omega)
    let R := r (ks.val + 1)
    have hmono_le : ∀ a b, a ≤ b → r a ≤ r b := fun a b hab => by
      induction hab with | refl => exact le_rfl | step _ ih => exact ih.trans (hr_mono _)
    have hR_le_rp : R ≤ r p := hmono_le (ks.val + 1) p (by have := ks.isLt; omega)
    obtain ⟨kmax, hkmax, hmax_prop⟩ := Finset.exists_max_image K (fun m => (x m 0).val) hK_ne
    obtain ⟨kmin, hkmin, hmin_prop⟩ := Finset.exists_min_image K (fun m => (x m 0).val) hK_ne
    have hks_R : (x kmax 0).val + R < L 0 ∨ R ≤ (x kmin 0).val := by
      by_contra h; push Not at h
      have h0d := (natDist_le_iff.mp ((distInf_le_iff (x kmax) (x kmin) (2 * p * r ks.val)).mp (hKdiam kmax hkmax kmin hkmin) 0)).1
      have h1 : 2 * p * r ks.val ≤ 2 * p * R := Nat.mul_le_mul_left _ (hr_mono ks.val)
      have h2 : 2 * (p + 2) * R ≤ 2 * (p + 2) * r p := Nat.mul_le_mul_left _ hR_le_rp
      have h3 : 2 * p * R + 2 * R = 2 * (p + 1) * R := by ring
      have h4 : 2 * (p + 1) * R ≤ 2 * (p + 2) * R := Nat.mul_le_mul_right _ (by omega)
      have hL0 := hL_big 0
      omega
    obtain ⟨k, s0, hk_mem, hs0_bd, hs0_ext⟩ : ∃ (k : Fin p) (s0 : Bool), k ∈ K ∧
        (if s0 then (x k 0).val + R < L 0 else R ≤ (x k 0).val) ∧
        (∀ m ∈ K, if s0 then (x m 0).val ≤ (x k 0).val else (x k 0).val ≤ (x m 0).val) := by
      rcases hks_R with h | h
      · exact ⟨kmax, true, hkmax, by simpa using h, fun m hm => by simpa using hmax_prop m hm⟩
      · exact ⟨kmin, false, hkmin, by simpa using h, fun m hm => by simpa using hmin_prop m hm⟩
    have hj_ex : ∃ j ∈ K, j ≠ k := by
      rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hk_mem]; omega : 0 < (K.erase k).card) with ⟨j, hj⟩
      exact ⟨j, (Finset.mem_erase.mp hj).2, (Finset.mem_erase.mp hj).1⟩
    rcases hj_ex with ⟨j, hj_mem, hjk⟩
    let s : Fin 3 → Bool := fun i => if i = 0 then s0 else decide ((x k i).val + R ≤ L i)
    have hfit : ∀ i : Fin 3, i ≠ 0 →
        (if s i then (x k i).val + R ≤ L i else R ≤ (x k i).val + 1) := fun i hi => by
      simp only [s, hi, ↓reduceIte]
      by_cases h : (x k i).val + R ≤ L i
      · simp [h]
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
        have hLi := hL_big i
        have : 2 * R ≤ 2 * (p + 2) * r p := by nlinarith
        omega
    refine ⟨ks, k, j, s, hbad.1, hjk, hKdiam k hk_mem j hj_mem,
      by simpa [s] using hs0_bd, by simpa using hfit 1 (by decide), by simpa using hfit 2 (by decide), ?_⟩
    intro v hv
    obtain ⟨hv_dist, hv0_s⟩ := sgnCube_mem_dist hv
    have hv_d := (distInf_le_iff (x k) v R).mp hv_dist
    have hv0_strict : if s0 then (x k 0).val < (v 0).val else (v 0).val < (x k 0).val := by
      simpa [s] using hv0_s
    have hcheck_w : ∀ (w : Box3 L),
        (∀ i : Fin 3, natDist (w i).val (x k i).val ≤ R) →
        (if s0 then (x k 0).val < (w 0).val else (w 0).val < (x k 0).val) →
        ∀ m, m ≠ k → x m ≠ w := fun w hw hstrict m hmk hm_eq => by
      by_cases hmK : m ∈ K
      · have hext := hs0_ext m hmK
        have hw0 : (x m 0).val = (w 0).val := congr_arg Fin.val (congr_fun hm_eq 0)
        cases s0 <;> simp only [↓reduceIte, Bool.false_eq_true] at hext hstrict <;> omega
      · have hsep := hKsep k hk_mem m hmK
        have hdw : distInf w (x k) ≤ R := (distInf_le_iff w (x k) R).mpr hw
        rw [← hm_eq, distInf_symm] at hdw; omega
    refine ⟨?_, ?_, ?_⟩
    · intro t ht ht1 ht2 m hmk hm_eq
      by_cases ht_eq : t = (x k 0).val
      · subst ht_eq; rw [setCoord_same_val (x k) 0 ht] at hm_eq
        exact hmk (hbad.1 hm_eq)
      · exact hcheck_w (setCoord (x k) 0 t ht) (fun i => match i with
          | ⟨0, _⟩ => by change natDist (setCoord (x k) 0 t ht 0).val (x k 0).val ≤ R; rw [setCoord_self]; dsimp only; have := hv_d 0; unfold natDist at this ⊢; omega
          | ⟨1, _⟩ => by change natDist (setCoord (x k) 0 t ht 1).val (x k 1).val ≤ R; simp [setCoord, natDist_self]
          | ⟨2, _⟩ => by change natDist (setCoord (x k) 0 t ht 2).val (x k 2).val ≤ R; simp [setCoord, natDist_self])
          (by rw [setCoord_self]; dsimp only; cases s0 <;> simp only [↓reduceIte, Bool.false_eq_true] at hv0_strict ⊢ <;> omega) m hmk hm_eq
    · intro t ht ht1 ht2 m hmk
      exact hcheck_w _ (fun i => match i with
        | ⟨0, _⟩ => by change natDist (setCoord (setCoord (x k) 0 (v 0).val (v 0).isLt) 1 t ht 0).val (x k 0).val ≤ R; simp [setCoord]; rw [natDist_symm]; exact hv_d 0
        | ⟨1, _⟩ => by change natDist (setCoord (setCoord (x k) 0 (v 0).val (v 0).isLt) 1 t ht 1).val (x k 1).val ≤ R; simp [setCoord]; have := hv_d 1; unfold natDist at this ⊢; omega
        | ⟨2, _⟩ => by change natDist (setCoord (setCoord (x k) 0 (v 0).val (v 0).isLt) 1 t ht 2).val (x k 2).val ≤ R; simp [setCoord, natDist_self])
        (by simp [setCoord]; exact hv0_strict) m hmk
    · intro t ht ht1 ht2 m hmk
      exact hcheck_w _ (fun i => match i with
        | ⟨0, _⟩ => by change natDist (setCoord (setCoord (setCoord (x k) 0 (v 0).val (v 0).isLt) 1 (v 1).val (v 1).isLt) 2 t ht 0).val (x k 0).val ≤ R; simp [setCoord]; rw [natDist_symm]; exact hv_d 0
        | ⟨1, _⟩ => by change natDist (setCoord (setCoord (setCoord (x k) 0 (v 0).val (v 0).isLt) 1 (v 1).val (v 1).isLt) 2 t ht 1).val (x k 1).val ≤ R; simp [setCoord]; rw [natDist_symm]; exact hv_d 1
        | ⟨2, _⟩ => by change natDist (setCoord (setCoord (setCoord (x k) 0 (v 0).val (v 0).isLt) 1 (v 1).val (v 1).isLt) 2 t ht 2).val (x k 2).val ≤ R; simp [setCoord]; have := hv_d 2; unfold natDist at this ⊢; omega)
        (by simp [setCoord]; exact hv0_strict) m hmk
  have hsum_cov : ∑ x : Fin p → Box3 L, (if BadConf (r 0) x then f x ^ 2 else 0) ≤
      ∑ ks : Fin p, ∑ k : Fin p, ∑ j : Fin p, ∑ s : Fin 3 → Bool,
        ∑ x : Fin p → Box3 L, if BadWit r ks k j s x then f x ^ 2 else 0 := by
    calc _ ≤ ∑ x : Fin p → Box3 L, ∑ ks : Fin p, ∑ k : Fin p, ∑ j : Fin p, ∑ s : Fin 3 → Bool,
            if BadWit r ks k j s x then f x ^ 2 else 0 := Finset.sum_le_sum fun x _ => by
          by_cases hb : BadConf (r 0) x
          · rw [ite_eq_left hb]
            rcases hcover x hb with ⟨ks, k, j, s, hw⟩
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ ks))
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ k))
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ j))
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ s))
            rw [ite_eq_left hw]
          · rw [ite_eq_right hb]
            exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ks _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  refine hsum_cov.trans ?_
  calc _ ≤ ∑ ks : Fin p, ∑ k : Fin p, ∑ _j : Fin p, ∑ _s : Fin 3 → Bool,
          (2 * (5 * (p : ℝ)) ^ 3 * ((r ks.val : ℝ) / (r (ks.val + 1) : ℝ)) ^ 3 *
            (∑ x' : Fin p → Box3 L, if Function.Injective x' then f x' ^ 2 else 0) +
           6 * (5 * (p : ℝ)) ^ 3 * (r p : ℝ) ^ 2 *
            (∑ d : Fin 3, ∑ w : Fin p → Box3 L, edgeDiffSq f w k d)) :=
        Finset.sum_le_sum fun ks _ => Finset.sum_le_sum fun k _ =>
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun s _ => bad_witness_bound hp r hr_pos hr_mono ks k j s f
    _ = 16 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * ratioMax *
          (∑ x' : Fin p → Box3 L, if Function.Injective x' then f x' ^ 2 else 0) +
        48 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * (r p : ℝ) ^ 2 * rawEnergyP f := by
        have hcs : Fintype.card (Fin 3 → Bool) = 8 := by simp
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcs]
        simp_rw [Nat.cast_ofNat, mul_add, Finset.sum_add_distrib]
        congr 1
        · simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [ratioMax]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [rawEnergyP]; simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Conjectures.EdgePublic.FerroThermalPressureLimits
