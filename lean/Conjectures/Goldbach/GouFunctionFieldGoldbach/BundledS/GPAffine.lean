import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPTheta

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPLattice
section
-- Adapted from DswStepPerturbedSawinSum/Lattice by @xiao-qiu-qiu 10423e4295.


/- WordWalk -/
section
open Equiv GammaDwork
open scoped Classical
noncomputable section
namespace GpFruit.Word

variable {D S K : Type} {p n : ℕ} [Fact p.Prime]

def Walk (R : ℕ → D → S → S → Prop) {n : ℕ} (k : Fin n → D) (y x : S) : Prop :=
  ∃ L : ℕ → S, L 0 = x ∧ L n = y ∧ ∀ t : Fin n, R t.val (k t) (L (t.val + 1)) (L t.val)

def Forward (R : ℕ → D → S → S → Prop) : Prop :=
  ∀ t d y y' x, R t d y x → R t d y' x → y = y'

variable {R : ℕ → D → S → S → Prop}

lemma walk_nil (k : Fin 0 → D) (y x : S) : Walk R k y x ↔ y = x := by
  refine ⟨fun ⟨_, hx, hy, _⟩ => hy.symm.trans hx, ?_⟩
  intro he
  exact ⟨fun _ => x, rfl, he.symm, fun t => Fin.elim0 t⟩

lemma Walk.unique (hr : Forward R) {k : Fin n → D} {x y z : S}
    (hy : Walk R k y x) (hz : Walk R k z x) : y = z := by
  obtain ⟨L, hL, eL, wL⟩ := hy
  obtain ⟨M, hM, eM, wM⟩ := hz
  have he (i : ℕ) (hi : i ≤ n) : L i = M i := by
    induction i with
    | zero => exact hL.trans hM.symm
    | succ i ih =>
      have hm := wM ⟨i, hi⟩
      change R i (k ⟨i, hi⟩) (M (i+1)) (M i) at hm
      rw [← ih (Nat.le_of_succ_le hi)] at hm
      exact hr _ _ _ _ _ (wL ⟨i, hi⟩) hm
  exact eL.symm.trans ((he n le_rfl).trans eM)

lemma walk_succ (k : Fin (n + 1) → D) (y x : S) :
    Walk R k y x ↔ ∃ z, R n (k (Fin.last n)) y z ∧ Walk R (fun t : Fin n => k t.castSucc) z x := by
  constructor
  · rintro ⟨L, hx, hy, H⟩
    refine ⟨L n, ?_, L, hx, rfl, fun t => H t.castSucc⟩
    rw [← hy]
    exact H (Fin.last n)
  · rintro ⟨z, hz, L, hx, he, H⟩
    let M (i : ℕ) := if i ≤ n then L i else y
    refine ⟨M, by simp [M, hx], by simp [M], ?_⟩
    intro t
    refine Fin.lastCases ?_ (fun i => ?_) t
    · simpa [M, he] using hz
    · simpa only [Fin.val_castSucc, M, Nat.succ_le_of_lt i.isLt, i.isLt.le, ite_true]
        using H i

def pathWeight (F : ℕ → D → ℂ_[p]) {n : ℕ} (k : Fin n → D) :=
  ∏ t : Fin n, F t.val (k t)

lemma pathWeight_snoc (F : ℕ → D → ℂ_[p]) (d : D) (k : Fin n → D) :
    pathWeight F (Fin.snoc k d : Fin (n + 1) → D) = F n d * pathWeight F k := by
  rw [pathWeight, Fin.prod_univ_castSucc, mul_comm]
  simp only [Fin.snoc_last, Fin.val_last, Fin.snoc_castSucc, Fin.val_castSucc, pathWeight]

lemma sum_partition [Nonempty S] (P : S → K → Prop)
    (hu : ∀ s t k, P s k → P t k → s = t)
    (W : K → ℂ_[p]) (hw : Summable W) (v : S → ℂ_[p])
    (hv : ∀ s, HasSum (fun k => if P s k then W k else 0) (v s)) :
    HasSum (fun k => if ∃ s, P s k then W k else 0) (∑' s, v s) := by
  let f (k : K) := if e : ∃ s, P s k then e.choose else Classical.arbitrary S
  let g (k : K) := if ∃ s, P s k then W k else 0
  have hg : Summable g := hw.indicator {k | ∃ s, P s k}
  have he (s : S) : (∑' k : f ⁻¹' {s}, g k) = v s := by
    rw [tsum_subtype, ← (hv s).tsum_eq]
    refine tsum_congr fun k => ?_
    by_cases h : ∃ s, P s k
    · have hs : P s k ↔ h.choose = s :=
        ⟨fun e => hu _ _ _ h.choose_spec e, fun e => e ▸ h.choose_spec⟩
      simp [Set.indicator, f, g, h, hs]
    · have hn : ¬ P s k := fun e => h ⟨s, e⟩
      simp [Set.indicator, g, h, hn]
  have ht := hg.hasSum.tsum_fiberwise f
  simp_rw [he] at ht
  rw [ht.tsum_eq]
  exact hg.hasSum

abbrev Op (p : ℕ) [Fact p.Prime] (S : Type) :=
  Raw.Space p S →L[ℂ_[p]] Raw.Space p S

def compose (U : ℕ → Op p S) : ℕ → Op p S
  | 0 => ContinuousLinearMap.id ℂ_[p] (Raw.Space p S)
  | n + 1 => (U n).comp (compose U n)

def relabel (p : ℕ) [Fact p.Prime] (π : Perm S) : Op p S :=
  WeightedC0.mkCLM (fun i => WeightedC0.single (π.symm i) 1) 1 zero_le_one
    (fun i => by simp only [WeightedC0.norm_single, norm_one, one_mul, le_refl])

lemma relabel_entry (π : Perm S) (U : Op p S) (y x : S) :
    matrixEntry ((relabel p π).comp U) y x = matrixEntry U (π y) x := by
  rw [matrixEntry_comp, tsum_eq_single (π y)]
  · rw [matrixEntry_def, relabel, WeightedC0.mkCLM_single, one_smul, Equiv.symm_apply_apply,
      WeightedC0.single_apply_same, one_mul]
  · intro i hi
    have he : y ≠ π.symm i := fun h => hi ((π.eq_symm_apply.mp h).symm)
    rw [matrixEntry_def, relabel, WeightedC0.mkCLM_single, one_smul,
      WeightedC0.single_apply_ne he, zero_mul]

def scale (r : ℂ_[p]) (γ : S → ℂ_[p]) (n : ℕ) (y x : S) :=
  r ^ n * (γ x / γ y)

lemma scale_succ (r : ℂ_[p]) (γ : S → ℂ_[p]) (hγ : ∀ x, γ x ≠ 0)
    (n : ℕ) (y z x : S) : scale r γ 1 y z * scale r γ n z x = scale r γ (n + 1) y x := by
  simp only [scale, pow_succ]
  field_simp [hγ]

variable {U : ℕ → Op p S} {F : ℕ → D → ℂ_[p]} {r : ℂ_[p]} {γ : S → ℂ_[p]}

def Expanded (U : ℕ → Op p S) (R : ℕ → D → S → S → Prop)
    (F : ℕ → D → ℂ_[p]) (r : ℂ_[p]) (γ : S → ℂ_[p]) (n : ℕ) : Prop :=
  ∀ t, t < n → ∀ y x, HasSum (fun d => if R t d y x then
    scale r γ 1 y x * F t d else 0) (matrixEntry (U t) y x)

private def Via (R : ℕ → D → S → S → Prop) (k : Fin (n+1) → D) (y z x : S) :=
  R n (k (Fin.last n)) y z ∧ Walk R (fun t : Fin n => k t.castSucc) z x

set_option maxHeartbeats 1000000 in
private lemma multiply_step (hγ : ∀ x, γ x ≠ 0)
    (hs : Summable (fun k : Fin (n+1) → D => pathWeight F k))
    (y z x : S) (hU : HasSum (fun d => if R n d y z then
      scale r γ 1 y z * F n d else 0) (matrixEntry (U n) y z))
    (hV : HasSum (fun k : Fin n → D => if Walk R k z x then
      scale r γ n z x * pathWeight F k else 0) (matrixEntry (compose U n) z x)) :
    HasSum (fun k : Fin (n+1) → D =>
      if Via R k y z x then
        scale r γ (n+1) y x * pathWeight F k else 0)
      (matrixEntry (U n) y z * matrixEntry (compose U n) z x) := by
  let e := Fin.snocEquiv (fun _ : Fin (n+1) => D)
  let g (k : Fin (n+1) → D) :=
    if Via R k y z x then
      scale r γ (n+1) y x * pathWeight F k else 0
  have hg : Summable g := (hs.mul_left (scale r γ (n+1) y x)).indicator
    {k | Via R k y z x}
  have he (u : D × (Fin n → D)) :
      (if R n u.1 y z then scale r γ 1 y z * F n u.1 else 0) *
        (if Walk R u.2 z x then scale r γ n z x * pathWeight F u.2 else 0) =
      g (e u) := by
    obtain ⟨d, k⟩ := u
    simp only [g, Via, e, Fin.snocEquiv_apply, Fin.snoc_last, Fin.snoc_castSucc, pathWeight_snoc]
    by_cases hd : R n d y z
    · by_cases hk : Walk R k z x
      · simp only [hd, hk, ite_true, and_self]
        rw [mul_mul_mul_comm, scale_succ _ _ hγ]
      · simp [hk]
    · simp [hd]
  apply e.hasSum_iff.mp
  refine (hU.mul hV ?_).congr_fun (fun u => (he u).symm)
  exact (e.summable_iff.mpr hg).congr fun u => (he u).symm

set_option maxHeartbeats 1000000 in
theorem compose_entry [Nonempty S] (hr : Forward R) (hγ : ∀ x, γ x ≠ 0)
    (hw : ∀ m, m ≤ n → Summable (fun k : Fin m → D => pathWeight F k))
    (hu : Expanded U R F r γ n) (y x : S) :
    HasSum (fun k : Fin n → D => if Walk R k y x then
      scale r γ n y x * pathWeight F k else 0) (matrixEntry (compose U n) y x) := by
  induction n generalizing y with
  | zero =>
    rw [compose, matrixEntry_def]
    change HasSum _ ((WeightedC0.single (w := fun _ => PosReal.one) x (1 : ℂ_[p])) y)
    rw [WeightedC0.single_apply]
    convert hasSum_fintype (fun k : Fin 0 → D => if Walk R k y x then
      scale r γ 0 y x * pathWeight F k else 0) using 1
    by_cases he : y = x
    · subst y
      simp [walk_nil, scale, hγ, pathWeight]
    · simp [walk_nil, he]
  | succ n ih =>
    rw [compose, matrixEntry_comp]
    have hw' := hw (n+1) le_rfl
    let P (z : S) (k : Fin (n+1) → D) :=
      Via R k y z x
    have ht (z : S) := multiply_step hγ hw' y z x (hu n (Nat.lt_succ_self _) y z)
      (ih (fun m hm => hw m (Nat.le_succ_of_le hm))
        (fun t h => hu t (Nat.lt_succ_of_lt h)) z)
    refine (sum_partition P (fun _ _ _ h g => h.2.unique hr g.2)
      (fun k => scale r γ (n+1) y x * pathWeight F k) (hw'.mul_left _)
      (fun z => matrixEntry (U n) y z * matrixEntry (compose U n) z x) ht).congr_fun fun k => ?_
    have he : Walk R k y x ↔ ∃ z, P z k := walk_succ k y x
    by_cases h : Walk R k y x
    · rw [ite_eq_left h, ite_eq_left (he.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]

theorem trace_walk [Nonempty S] (π : Perm S) (hr : Forward R) (hγ : ∀ x, γ x ≠ 0)
    (hπ : ∀ x, γ (π x) = γ x)
    (hw : ∀ m, m ≤ n → Summable (fun k : Fin m → D => pathWeight F k))
    (hu : Expanded U R F r γ n)
    (uniq : ∀ (x y : S) (k : Fin n → D), Walk R k (π x) x → Walk R k (π y) y → x = y) :
    HasSum (fun k : Fin n → D => if ∃ x, Walk R k (π x) x then r ^ n * pathWeight F k else 0)
      (nuclearTrace ((relabel p π).comp (compose U n))) := by
  rw [nuclearTrace_def]
  refine sum_partition (fun x k => Walk R k (π x) x) uniq _ ((hw n le_rfl).mul_left _) _ ?_
  intro x
  rw [relabel_entry]
  refine (compose_entry hr hγ hw hu (π x) x).congr_fun fun k => ?_
  rw [scale, hπ, div_self (hγ x), mul_one]

end GpFruit.Word
end
end

/- WordLattice -/
section
open Finset Equiv
open scoped Classical
noncomputable section
namespace GpFruit.Word

section Diagonal

variable {A J B I : Type} {Q : ℕ}

def ColZero (x : A → J → ℕ) : Prop := ∀ j, ∃ i, x i j = 0

def RowBound [Fintype J] [Fintype B] (x : A → J → ℕ) (y : A → B → ℕ) : Prop :=
  ∀ i, (∑ j, x i j) ≤ ∑ b, y i b

structure Cartier (Q : ℕ) (wT : A → J → ℕ) (wY : A → B → ℕ)
    (x : A → J → ℕ) (y : A → B → ℕ) (z : A → J → ℕ) (v : A → B → ℕ)
    (h : J → ℕ) : Prop where
  normal : ColZero z
  torus : ∀ i j, wT i j + x i j = Q * z i j + h j
  affine : ∀ i b, wY i b + y i b = Q * v i b

structure Closed (Q : ℕ) (σ : Perm A) (τ : Perm J) (wT : A → J → ℕ) (wY : A → B → ℕ)
    (x : A → J → ℕ) (y : A → B → ℕ) (h : J → ℕ) : Prop where
  normal : ColZero x
  torus : ∀ i j, wT i j + x i j = Q * x (σ i) (τ j) + h j
  affine : ∀ i b, wY i b + y i b = Q * y (σ i) b

variable {σ : Perm A} {τ : Perm J} {wT x z : A → J → ℕ} {wY y v : A → B → ℕ}
variable {h c : J → ℕ}

lemma closed_iff_cartier : Closed Q σ τ wT wY x y h ↔
    Cartier Q wT wY x y (fun i j => x (σ i) (τ j)) (fun i => y (σ i)) h := by
  constructor
  · intro H
    refine ⟨fun j => ?_, H.torus, H.affine⟩
    obtain ⟨i, hi⟩ := H.normal (τ j)
    exact ⟨σ.symm i, by simpa only [Equiv.apply_symm_apply] using hi⟩
  · intro H
    refine ⟨fun j => ?_, H.torus, H.affine⟩
    obtain ⟨i, hi⟩ := H.normal (τ.symm j)
    exact ⟨σ i, by simpa only [Equiv.apply_symm_apply] using hi⟩

private lemma contraction [Fintype I] (hQ : 1 < Q) (π : Perm I) (d : I → ℤ)
    (hd : ∀ i, (Q : ℤ) * d (π i) ≤ d i) (i : I) : d i ≤ 0 := by
  obtain ⟨k, _, hk⟩ := exists_max_image univ d ⟨i, mem_univ i⟩
  refine (hk i (mem_univ i)).trans ?_
  have hm := (hd (π.symm k)).trans (hk _ (mem_univ _))
  rw [Equiv.apply_symm_apply] at hm
  by_contra! h
  exact (lt_mul_of_one_lt_left h (show (1 : ℤ) < Q by exact_mod_cast hQ)).not_ge hm

private lemma rigid [Fintype I] (hQ : 1 < Q) (π : Perm I) (d : I → ℤ)
    (hd : ∀ i, (Q : ℤ) * d (π i) = d i) (i : I) : d i = 0 := by
  have hi := contraction hQ π d (fun j => (hd j).le) i
  have hn : -d i ≤ 0 := contraction hQ π (fun j => -d j) (fun j => by
    rw [mul_neg, hd]) i
  omega

variable [Fintype A] [Fintype J] [Fintype B]

lemma Closed.rowBound (hQ : 1 < Q) (hw : RowBound wT wY)
    (H : Closed Q σ τ wT wY x y h) : RowBound x y := by
  let D (i : A) : ℤ := ((∑ j, x i j : ℕ) : ℤ) - ((∑ b, y i b : ℕ) : ℤ)
  have hd (i : A) : (Q : ℤ) * D (σ i) ≤ D i := by
    have ht : (∑ j, Q * x (σ i) (τ j)) ≤ ∑ j, (wT i j + x i j) :=
      sum_le_sum fun j _ => (Nat.le_add_right _ _).trans_eq (H.torus i j).symm
    have hy : (∑ b, (wY i b + y i b)) = ∑ b, Q * y (σ i) b :=
      sum_congr rfl fun b _ => H.affine i b
    rw [← mul_sum, Equiv.sum_comp τ (x (σ i)), sum_add_distrib] at ht
    rw [sum_add_distrib, ← mul_sum] at hy
    have hi := hw i
    have he : Q * (∑ j, x (σ i) j) + (∑ b, y i b) ≤
        (∑ j, x i j) + Q * (∑ b, y (σ i) b) := by omega
    dsimp only [D]
    rw [mul_sub, sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le]
    exact_mod_cast he
  intro i
  have hi := contraction hQ σ D hd i
  exact_mod_cast (sub_nonpos.mp hi)

lemma Closed.unique (hQ : 1 < Q) (H : Closed Q σ τ wT wY x y h)
    (G : Closed Q σ τ wT wY z v c) : x = z ∧ y = v ∧ h = c := by
  let D (u : A × A × J) : ℤ :=
    ((x u.1 u.2.2 : ℤ) - z u.1 u.2.2) - ((x u.2.1 u.2.2 : ℤ) - z u.2.1 u.2.2)
  let π := Equiv.prodCongr σ (Equiv.prodCongr σ τ)
  have hd (u : A × A × J) : (Q : ℤ) * D (π u) = D u := by
    obtain ⟨i, k, j⟩ := u
    have hi := H.torus i j
    have hk := H.torus k j
    have gi := G.torus i j
    have gk := G.torus k j
    zify at hi hk gi gk
    change (Q : ℤ) * D (σ i, σ k, τ j) = D (i, k, j)
    dsimp only [D]
    linarith only [hi, hk, gi, gk]
  have hx : x = z := by
    funext i j
    obtain ⟨k, hk⟩ := H.normal j
    obtain ⟨l, hl⟩ := G.normal j
    have hik := rigid hQ π D hd (i, k, j)
    have hil := rigid hQ π D hd (i, l, j)
    dsimp only [D] at hik hil
    omega
  have hy : y = v := by
    let E (u : A × B) : ℤ := (y u.1 u.2 : ℤ) - v u.1 u.2
    let ρ := Equiv.prodCongr σ (Equiv.refl B)
    have he (u : A × B) : (Q : ℤ) * E (ρ u) = E u := by
      obtain ⟨i, b⟩ := u
      have hi := H.affine i b
      have gi := G.affine i b
      zify at hi gi
      change (Q : ℤ) * E (σ i, b) = E (i, b)
      dsimp only [E]
      linarith only [hi, gi]
    funext i b
    have hi := rigid hQ ρ E he (i, b)
    dsimp only [E] at hi
    omega
  refine ⟨hx, hy, ?_⟩
  subst z
  funext j
  obtain ⟨i, _⟩ := H.normal j
  exact Nat.add_left_cancel ((H.torus i j).symm.trans (G.torus i j))

theorem normalize [Nonempty A] (hQ : 1 < Q) (σ : Perm A) (τ : Perm J)
    (hw : RowBound wT wY) {X : A → J → ℤ} {H : J → ℤ}
    (hx : ∀ i j, (wT i j : ℤ) + X i j = (Q : ℤ) * X (σ i) (τ j) + H j)
    (hy : ∀ i b, wY i b + y i b = Q * y (σ i) b) :
    ∃ (x : A → J → ℕ) (h : J → ℕ) (t : J → ℤ),
      Closed Q σ τ wT wY x y h ∧ RowBound x y ∧
      (∀ i j, (x i j : ℤ) + t j = X i j) ∧
      (∀ j, (h j : ℤ) - H j = (Q : ℤ) * t (τ j) - t j) := by
  have hm (j : J) : ∃ k, ∀ i, X k j ≤ X i j := by
    obtain ⟨k, _, hk⟩ := exists_min_image univ (fun i => X i j) univ_nonempty
    exact ⟨k, fun i => hk i (mem_univ i)⟩
  choose k hk using hm
  let t (j : J) := X (k j) j
  let x (i : A) (j : J) := (X i j - t j).toNat
  let a (j : J) : ℤ := H j + (Q : ℤ) * t (τ j) - t j
  have he (i : A) (j : J) : (x i j : ℤ) + t j = X i j := by
    rw [show (x i j : ℤ) = X i j - t j from Int.toNat_of_nonneg (sub_nonneg.mpr (hk j i)),
      sub_add_cancel]
  have hn : ColZero x := fun j => ⟨k j, by simp [x, t]⟩
  have ht (i : A) (j : J) :
      (wT i j : ℤ) + x i j = (Q : ℤ) * x (σ i) (τ j) + a j := by
    have e := hx i j
    rw [← he i j, ← he (σ i) (τ j)] at e
    unfold a
    linarith only [e]
  have ha (j : J) : 0 ≤ a j := by
    obtain ⟨i, hi⟩ := hn (τ j)
    have e := ht (σ.symm i) j
    rw [Equiv.apply_symm_apply, hi, Nat.cast_zero, mul_zero, zero_add] at e
    rw [← e]
    positivity
  have hc : Closed Q σ τ wT wY x y (fun j => (a j).toNat) := by
    refine ⟨hn, fun i j => ?_, hy⟩
    have e := ht i j
    rw [← Int.toNat_of_nonneg (ha j)] at e
    exact_mod_cast e
  refine ⟨x, _, t, hc, hc.rowBound hQ hw, he, fun j => ?_⟩
  rw [Int.toNat_of_nonneg (ha j)]
  unfold a
  ring

end Diagonal

section Division

variable {A J B R : Type} {p q : ℕ}
variable {wT uT x z X : A → J → ℕ} {wY uY y v Y : A → B → ℕ}
variable {a b h : J → ℕ}

def Divisible (p : ℕ) (T : A → J → ℕ) (U : A → B → ℕ) : Prop :=
  (∀ i k j, T i j % p = T k j % p) ∧ (∀ i l, p ∣ U i l)

lemma Cartier.digits (H : Cartier p wT wY x y z v h) (hp : 0 < p) (i : A) (j : J) :
    (wT i j + x i j) % p = h j % p ∧
    (wT i j + x i j) / p = z i j + h j / p := by
  rw [H.torus, add_comm (p * z i j), Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ hp, add_comm (h j / p)]
  exact ⟨rfl, rfl⟩

lemma Cartier.divisible (H : Cartier p wT wY x y z v h) :
    Divisible p (wT + x) (wY + y) := by
  constructor
  · intro i k j
    simp only [Pi.add_apply, H.torus, add_comm (p * _) (h j), Nat.add_mul_mod_self_left]
  · exact fun i l => ⟨v i l, H.affine i l⟩

theorem cartier_iff [Fintype A] [Nonempty A] :
    (∃ z v h, Cartier p wT wY x y z v h) ↔ Divisible p (wT + x) (wY + y) := by
  refine ⟨fun ⟨_, _, _, H⟩ => H.divisible, fun hd => ?_⟩
  let T := wT + x
  let U := wY + y
  have hm (j : J) : ∃ k, ∀ i, T k j / p ≤ T i j / p := by
    obtain ⟨k, _, hk⟩ := exists_min_image univ (fun i => T i j / p) univ_nonempty
    exact ⟨k, fun i => hk i (mem_univ i)⟩
  choose k hk using hm
  let z (i : A) (j : J) := T i j / p - T (k j) j / p
  refine ⟨z, fun i l => U i l / p, fun j => T (k j) j, ?_⟩
  refine ⟨fun j => ⟨k j, Nat.sub_self _⟩, fun i j => ?_, fun i l => ?_⟩
  · change T i j = p * z i j + T (k j) j
    have hr : T i j % p = T (k j) j % p := hd.1 i (k j) j
    have hx : z i j + T (k j) j / p = T i j / p := Nat.sub_add_cancel (hk j i)
    calc
      _ = T i j % p + p * (T i j / p) := (Nat.mod_add_div _ _).symm
      _ = p * z i j + (T (k j) j % p + p * (T (k j) j / p)) := by
        rw [hr, ← hx, mul_add]
        ac_rfl
      _ = _ := by rw [Nat.mod_add_div]
  · exact (Nat.mul_div_cancel' (hd.2 i l)).symm

lemma Cartier.unique (hp : 0 < p) (H : Cartier p wT wY x y z v a)
    (G : Cartier p wT wY x y X Y b) : z = X ∧ v = Y ∧ a = b := by
  have hab : a = b := by
    funext j
    obtain ⟨i, hi⟩ := H.normal j
    obtain ⟨k, hk⟩ := G.normal j
    have ei := (H.torus i j).symm.trans (G.torus i j)
    have ek := (H.torus k j).symm.trans (G.torus k j)
    rw [hi, mul_zero, zero_add] at ei
    rw [hk, mul_zero, zero_add] at ek
    omega
  subst b
  refine ⟨?_, ?_, rfl⟩
  · funext i j
    exact Nat.mul_left_cancel hp (Nat.add_right_cancel ((H.torus i j).symm.trans (G.torus i j)))
  · funext i l
    exact Nat.mul_left_cancel hp ((H.affine i l).symm.trans (G.affine i l))

lemma Cartier.rowBound [Fintype J] [Fintype B] (H : Cartier p wT wY x y z v h)
    (hp : 0 < p) (hw : RowBound wT wY) (hx : RowBound x y) : RowBound z v := by
  intro i
  have he : (∑ j, p * z i j) ≤ ∑ j, (wT i j + x i j) :=
    sum_le_sum fun j _ => (Nat.le_add_right _ _).trans_eq (H.torus i j).symm
  rw [← mul_sum, sum_add_distrib] at he
  apply Nat.le_of_mul_le_mul_left _ hp
  refine (he.trans (Nat.add_le_add (hw i) (hx i))).trans_eq ?_
  rw [← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun l _ => H.affine i l

def combine {D : Type} (p : ℕ) (u w : A → D → ℕ) (i : A) (j : D) : ℕ :=
  u i j + p * w i j

lemma Cartier.comp (H : Cartier p wT wY x y z v a) (G : Cartier q uT uY z v X Y b) :
    Cartier (p * q) (combine p wT uT) (combine p wY uY) x y X Y
      (fun j => a j + p * b j) := by
  refine ⟨G.normal, fun i j => ?_, fun i l => ?_⟩
  · unfold combine
    calc
      _ = wT i j + x i j + p * uT i j := by ac_rfl
      _ = a j + p * (uT i j + z i j) := by rw [H.torus, mul_add]; ac_rfl
      _ = _ := by rw [G.torus]; ring
  · unfold combine
    rw [add_right_comm, H.affine, ← mul_add, add_comm (v i l), G.affine, mul_assoc]

theorem cartier_comp_iff [Fintype A] [Nonempty A] (hp : 0 < p) :
    Cartier (p * q) (combine p wT uT) (combine p wY uY) x y X Y h ↔
      ∃ z v a b, Cartier p wT wY x y z v a ∧ Cartier q uT uY z v X Y b ∧
        ∀ j, h j = a j + p * b j := by
  constructor
  · intro H
    have et (i : A) (j : J) : wT i j + x i j + p * uT i j = h j + p * (q * X i j) := by
      rw [add_right_comm, ← combine, H.torus, mul_assoc, add_comm]
    have ey (i : A) (l : B) : wY i l + y i l + p * uY i l = p * (q * Y i l) := by
      rw [add_right_comm, ← combine, H.affine, mul_assoc]
    have ht (i : A) (j : J) : (wT i j + x i j) % p = h j % p := by
      simpa only [Nat.add_mul_mod_self_left] using congrArg (fun n => n % p) (et i j)
    have hd : Divisible p (wT + x) (wY + y) := by
      refine ⟨fun i k j => (ht i j).trans (ht k j).symm, fun i l => ?_⟩
      apply (Nat.dvd_add_left (Nat.dvd_mul_right p (uY i l))).mp
      exact ⟨q * Y i l, ey i l⟩
    obtain ⟨z, v, a, H₁⟩ := cartier_iff.mpr hd
    have ht' (i : A) (j : J) : a j + p * (uT i j + z i j) = h j + p * (q * X i j) := by
      rw [← et, H₁.torus, mul_add]
      ac_rfl
    choose k hk using H.normal
    let b (j : J) := uT (k j) j + z (k j) j
    have carry (j : J) : h j = a j + p * b j := by
      simpa only [hk, mul_zero, add_zero, b] using (ht' (k j) j).symm
    refine ⟨z, v, a, b, H₁, ⟨H.normal, fun i j => ?_, fun i l => ?_⟩, carry⟩
    · have e := ht' i j
      rw [carry, add_assoc, ← mul_add] at e
      exact (Nat.mul_left_cancel hp (Nat.add_left_cancel e)).trans (add_comm _ _)
    · have e := ey i l
      rw [H₁.affine, ← mul_add, add_comm (v i l)] at e
      exact Nat.mul_left_cancel hp e
  · rintro ⟨z, v, a, b, H₁, H₂, carry⟩
    rw [funext carry]
    exact H₁.comp H₂

variable [Fintype J] [CommMonoid R]

def betaWeight (β : J → R) (h : J → ℕ) : R := ∏ j, β j ^ h j

lemma betaWeight_add (β : J → R) (a b : J → ℕ) (p : ℕ) :
    betaWeight β (fun j => a j + p * b j) =
      betaWeight β a * betaWeight (fun j => β j ^ p) b := by
  simp only [betaWeight, pow_add, pow_mul, prod_mul_distrib]

lemma betaWeight_div (β : J → R) (h : J → ℕ) (p : ℕ) :
    betaWeight β h = betaWeight β (fun j => h j % p) *
      betaWeight (fun j => β j ^ p) (fun j => h j / p) := by
  rw [← betaWeight_add]
  exact congrArg (betaWeight β) (funext fun j => (Nat.mod_add_div _ _).symm)

end Division

end GpFruit.Word
end
end

/- WordLatticeLoop -/
section
open Finset Equiv
open scoped Classical
noncomputable section
namespace GpFruit.Word

section Iteration

variable {A J B R : Type} {p f : ℕ}

def expansion (p f : ℕ) (w : ℕ → A → J → ℕ) (i : A) (j : J) : ℕ :=
  ∑ u ∈ range f, p ^ u * w u i j

def carrySum (p f : ℕ) (c : ℕ → J → ℕ) (j : J) : ℕ :=
  ∑ u ∈ range f, p ^ u * c u j

lemma expansion_succ (p f : ℕ) (w : ℕ → A → J → ℕ) :
    expansion p (f + 1) w = combine (p ^ f) (expansion p f w) (w f) := by
  funext i j
  exact sum_range_succ _ f

lemma carrySum_succ (p f : ℕ) (c : ℕ → J → ℕ) :
    carrySum p (f + 1) c = fun j => carrySum p f c j + p ^ f * c f j := by
  funext j
  exact sum_range_succ _ f

def Steps (p f : ℕ) (wT : ℕ → A → J → ℕ) (wY : ℕ → A → B → ℕ)
    (T : ℕ → A → J → ℕ) (U : ℕ → A → B → ℕ) (c : ℕ → J → ℕ) : Prop :=
  ∀ u, u < f → Cartier p (wT u) (wY u) (T u) (U u) (T (u + 1)) (U (u + 1)) (c u)

variable {wT T T' : ℕ → A → J → ℕ} {wY U U' : ℕ → A → B → ℕ}
variable {c c' : ℕ → J → ℕ} {x z : A → J → ℕ} {y v : A → B → ℕ} {h : J → ℕ}

private lemma cartier_zero (p : ℕ) (wT : ℕ → A → J → ℕ) (wY : ℕ → A → B → ℕ)
    (hx : ColZero x) (y : A → B → ℕ) :
    Cartier (p ^ 0) (expansion p 0 wT) (expansion p 0 wY) x y x y (fun _ => 0) :=
  ⟨hx, fun _ _ => by simp [expansion], fun _ _ => by simp [expansion]⟩

lemma Steps.compose (hx : ColZero (T 0)) (S : Steps p f wT wY T U c) :
    Cartier (p ^ f) (expansion p f wT) (expansion p f wY)
      (T 0) (U 0) (T f) (U f) (carrySum p f c) := by
  induction f with
  | zero =>
    rw [show carrySum p 0 c = fun _ => 0 by funext j; simp [carrySum]]
    exact cartier_zero p wT wY hx _
  | succ f ih =>
    rw [pow_succ, expansion_succ, expansion_succ, carrySum_succ]
    exact (ih (fun k hk => S k (Nat.lt_succ_of_lt hk))).comp (S f (Nat.lt_succ_self f))

theorem iterate_iff [Fintype A] [Nonempty A] (hp : 0 < p) (hx : ColZero x) :
    Cartier (p ^ f) (expansion p f wT) (expansion p f wY) x y z v h ↔
      ∃ T U c, T 0 = x ∧ U 0 = y ∧ T f = z ∧ U f = v ∧ Steps p f wT wY T U c ∧
        h = carrySum p f c := by
  constructor
  · intro H
    induction f generalizing z v h with
    | zero =>
      obtain ⟨hz, hv, hh⟩ := H.unique (pow_pos hp 0) (cartier_zero p wT wY hx y)
      subst z v h
      refine ⟨fun _ => x, fun _ => y, fun _ _ => 0, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · exact fun u hu => (Nat.not_lt_zero u hu).elim
      · funext j
        simp [carrySum]
    | succ f ih =>
      rw [pow_succ, expansion_succ, expansion_succ, cartier_comp_iff (pow_pos hp f)] at H
      obtain ⟨X, Y, a, b, H₁, H₂, he⟩ := H
      obtain ⟨T, U, c, ht, hu, ht', hu', S, ha⟩ := ih H₁
      let T₁ (k : ℕ) := if k ≤ f then T k else z
      let U₁ (k : ℕ) := if k ≤ f then U k else v
      let c₁ (k : ℕ) := if k < f then c k else b
      refine ⟨T₁, U₁, c₁, by simp [T₁, ht], by simp [U₁, hu],
        by simp [T₁], by simp [U₁], ?_, ?_⟩
      · intro k hk
        rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hlt
        · simpa only [T₁, U₁, c₁, le_refl, ite_true, Nat.not_succ_le_self, ite_false,
            lt_self_iff_false, ht', hu'] using H₂
        · simpa only [T₁, U₁, c₁, hlt, hlt.le, Nat.succ_le_of_lt hlt, ite_true] using S k hlt
      · have heq : carrySum p f c₁ = carrySum p f c := by
          funext j
          refine sum_congr rfl fun k hk => ?_
          simp only [c₁, mem_range.mp hk, ite_true]
        rw [carrySum_succ, heq, ← ha]
        funext j
        simpa [c₁] using he j
  · rintro ⟨T, U, c, rfl, rfl, rfl, rfl, S, rfl⟩
    exact S.compose hx

theorem Steps.unique (hp : 0 < p) (S : Steps p f wT wY T U c)
    (S' : Steps p f wT wY T' U' c') (ht : T 0 = T' 0) (hu : U 0 = U' 0) :
    (∀ k, k ≤ f → T k = T' k ∧ U k = U' k) ∧ ∀ k, k < f → c k = c' k := by
  have hs (k : ℕ) (hk : k < f) (ht : T k = T' k) (hu : U k = U' k) :
      T (k + 1) = T' (k + 1) ∧ U (k + 1) = U' (k + 1) ∧ c k = c' k := by
    have e := S k hk
    rw [ht, hu] at e
    exact e.unique hp (S' k hk)
  have he (k : ℕ) (hk : k ≤ f) : T k = T' k ∧ U k = U' k := by
    induction k with
    | zero => exact ⟨ht, hu⟩
    | succ k ih =>
      obtain ⟨a, b⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨t, u, _⟩ := hs k hk a b
      exact ⟨t, u⟩
  refine ⟨he, fun k hk => ?_⟩
  exact (hs k hk (he k hk.le).1 (he k hk.le).2).2.2

lemma Steps.rowBound [Fintype J] [Fintype B] (hp : 0 < p) (S : Steps p f wT wY T U c)
    (hw : ∀ k, k < f → RowBound (wT k) (wY k)) (hx : RowBound (T 0) (U 0))
    (k : ℕ) (hk : k ≤ f) : RowBound (T k) (U k) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    exact (S k hk).rowBound hp (hw k hk) (ih (Nat.le_of_succ_le hk))

lemma betaWeight_sum [Fintype J] [CommMonoid R] (β : J → R) (c : ℕ → J → ℕ) (p f : ℕ) :
    betaWeight β (carrySum p f c) =
      ∏ u ∈ range f, betaWeight (fun j => β j ^ (p ^ u)) (c u) := by
  simp only [betaWeight, carrySum, ← prod_pow_eq_pow_sum, pow_mul]
  exact prod_comm

end Iteration

section Twisted

variable {A J B R : Type} {Q p f : ℕ} {σ : Perm A} {τ : Perm J}
variable {x : A → J → ℕ} {y : A → B → ℕ} {h : J → ℕ}
variable {wT T T' : ℕ → A → J → ℕ} {wY U U' : ℕ → A → B → ℕ}
variable {c c' : ℕ → J → ℕ}

structure Loop (p f : ℕ) (σ : Perm A) (τ : Perm J) (wT : ℕ → A → J → ℕ)
    (wY : ℕ → A → B → ℕ) (T : ℕ → A → J → ℕ) (U : ℕ → A → B → ℕ)
    (c : ℕ → J → ℕ) : Prop where
  normal : ColZero (T 0)
  steps : Steps p f wT wY T U c
  endT : T f = fun i j => T 0 (σ i) (τ j)
  endY : U f = fun i => U 0 (σ i)

lemma Loop.closed (L : Loop p f σ τ wT wY T U c) :
    Closed (p ^ f) σ τ (expansion p f wT) (expansion p f wY) (T 0) (U 0) (carrySum p f c) := by
  have e := L.steps.compose L.normal
  rw [L.endT, L.endY] at e
  exact closed_iff_cartier.mpr e

lemma Loop.normalAt (L : Loop p f σ τ wT wY T U c) (k : ℕ) (hk : k ≤ f) :
    ColZero (T k) := by
  cases k with
  | zero => exact L.normal
  | succ k => exact (L.steps k hk).normal

theorem closed_iff_loop [Fintype A] [Nonempty A] (hp : 0 < p) :
    Closed (p ^ f) σ τ (expansion p f wT) (expansion p f wY) x y h ↔
      ∃ T U c, Loop p f σ τ wT wY T U c ∧ T 0 = x ∧ U 0 = y ∧ carrySum p f c = h := by
  constructor
  · intro H
    obtain ⟨T, U, c, ht, hu, ht', hu', hs, he⟩ :=
      (iterate_iff hp H.normal).mp (closed_iff_cartier.mp H)
    refine ⟨T, U, c, ⟨?_, hs, ?_, ?_⟩, ht, hu, he.symm⟩
    · rw [ht]
      exact H.normal
    · rw [ht]
      exact ht'
    · rw [hu]
      exact hu'
  · rintro ⟨T, U, c, L, rfl, rfl, rfl⟩
    exact L.closed

private lemma base_pos (hQ : 1 < p ^ f) : 0 < p := by
  have hf : f ≠ 0 := by
    intro e
    rw [e, pow_zero] at hQ
    exact lt_irrefl _ hQ
  exact Nat.zero_lt_one.trans ((one_lt_pow_iff_of_nonneg (Nat.zero_le p) hf).mp hQ)

lemma Loop.unique [Fintype A] [Fintype J] [Fintype B] (hQ : 1 < p ^ f)
    (L : Loop p f σ τ wT wY T U c) (L' : Loop p f σ τ wT wY T' U' c') :
    (∀ k, k ≤ f → T k = T' k ∧ U k = U' k) ∧ ∀ k, k < f → c k = c' k := by
  obtain ⟨ht, hu, _⟩ := L.closed.unique hQ L'.closed
  exact L.steps.unique (base_pos hQ) L'.steps ht hu

lemma expansion_rowBound [Fintype J] [Fintype B] (p : ℕ)
    (hw : ∀ k, k < f → RowBound (wT k) (wY k)) :
    RowBound (expansion p f wT) (expansion p f wY) := by
  intro i
  unfold expansion
  rw [sum_comm, sum_comm (s := (univ : Finset B))]
  refine sum_le_sum fun k hk => ?_
  rw [← mul_sum, ← mul_sum]
  exact Nat.mul_le_mul_left _ (hw k (mem_range.mp hk) i)

lemma Loop.rowBound [Fintype A] [Fintype J] [Fintype B] (hQ : 1 < p ^ f)
    (L : Loop p f σ τ wT wY T U c) (hw : ∀ k, k < f → RowBound (wT k) (wY k))
    (k : ℕ) (hk : k ≤ f) : RowBound (T k) (U k) :=
  L.steps.rowBound (base_pos hQ) hw (L.closed.rowBound hQ (expansion_rowBound p hw)) k hk

lemma betaWeight_shift [Fintype J] [CommGroup R] (β : J → R)
    (hβ : ∀ j, β (τ j) = β j ^ Q) {t H : J → ℤ}
    (he : ∀ j, (h j : ℤ) - H j = (Q : ℤ) * t (τ j) - t j) :
    betaWeight β h = ∏ j, β j ^ H j := by
  have e (j : J) : β j ^ h j * β j ^ t j = β j ^ H j * β (τ j) ^ t (τ j) := by
    rw [← zpow_natCast, ← zpow_add, hβ, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    exact congrArg (fun z : ℤ => β j ^ z) (by linarith only [he j])
  have hprod : (∏ j, β j ^ h j * β j ^ t j) = ∏ j, β j ^ H j * β (τ j) ^ t (τ j) :=
    prod_congr rfl fun j _ => e j
  rw [prod_mul_distrib, prod_mul_distrib, Equiv.prod_comp τ (fun j => β j ^ t j)] at hprod
  exact mul_right_cancel hprod

theorem loopWeight [Fintype J] [CommGroup R] (β : J → R)
    (hβ : ∀ j, β (τ j) = β j ^ (p ^ f)) {t H : J → ℤ}
    (he : ∀ j, (carrySum p f c j : ℤ) - H j = (p ^ f : ℕ) * t (τ j) - t j) :
    (∏ j, β j ^ H j) =
      ∏ u ∈ range f, betaWeight (fun j => β j ^ (p ^ u)) (c u) :=
  (betaWeight_shift β hβ he).symm.trans (betaWeight_sum β c p f)

variable [Fintype A] [Nonempty A] [Fintype J] [Fintype B]

theorem normalize_unique (hQ : 1 < Q) (σ : Perm A) (τ : Perm J)
    {w : A → J → ℕ} {u : A → B → ℕ} (hw : RowBound w u)
    {X : A → J → ℤ} {H : J → ℤ}
    (hx : ∀ i j, (w i j : ℤ) + X i j = (Q : ℤ) * X (σ i) (τ j) + H j)
    (hy : ∀ i l, u i l + y i l = Q * y (σ i) l) :
    ∃! d : (A → J → ℕ) × (J → ℕ) × (J → ℤ),
      Closed Q σ τ w u d.1 y d.2.1 ∧ RowBound d.1 y ∧
      (∀ i j, (d.1 i j : ℤ) + d.2.2 j = X i j) ∧
      (∀ j, (d.2.1 j : ℤ) - H j = (Q : ℤ) * d.2.2 (τ j) - d.2.2 j) := by
  obtain ⟨a, b, t, hc, hb, he, hh⟩ := normalize hQ σ τ hw hx hy
  refine ⟨(a, b, t), ⟨hc, hb, he, hh⟩, ?_⟩
  rintro ⟨a', b', t'⟩ ⟨hc', _, he', _⟩
  change Closed Q σ τ w u a' y b' at hc'
  obtain ⟨rfl, _, rfl⟩ := hc'.unique hQ hc
  have ht : t' = t := by
    funext j
    obtain ⟨i⟩ := ‹Nonempty A›
    exact add_left_cancel ((he' i j).trans (he i j).symm)
  rw [ht]

theorem normalize_loop (hQ : 1 < p ^ f) (σ : Perm A) (τ : Perm J)
    (hw : RowBound (expansion p f wT) (expansion p f wY))
    {X : A → J → ℤ} {H : J → ℤ}
    (hx : ∀ i j, (expansion p f wT i j : ℤ) + X i j =
      (p ^ f : ℕ) * X (σ i) (τ j) + H j)
    (hy : ∀ i l, expansion p f wY i l + y i l = p ^ f * y (σ i) l) :
    ∃ T U c, ∃ t : J → ℤ, Loop p f σ τ wT wY T U c ∧ U 0 = y ∧ RowBound (T 0) y ∧
      (∀ i j, (T 0 i j : ℤ) + t j = X i j) ∧
      (∀ j, (carrySum p f c j : ℤ) - H j = (p ^ f : ℕ) * t (τ j) - t j) := by
  obtain ⟨a, b, t, hc, hb, he, hh⟩ := normalize hQ σ τ hw hx hy
  obtain ⟨T, U, c, L, ht, hu, hsum⟩ := (closed_iff_loop (base_pos hQ)).mp hc
  refine ⟨T, U, c, t, L, hu, ?_, ?_, ?_⟩
  · rwa [ht]
  · rwa [ht]
  · rwa [hsum]

end Twisted

end GpFruit.Word
end
end

/- WordLatticeCarry -/
section
open Finset Equiv
open scoped Classical
noncomputable section
namespace GpFruit.Word

section Maximum

variable {J A B R : Type} {Q : ℕ} {τ : Perm J} {h c a d b : J → ℕ}

def NoFull (Q : ℕ) (τ : Perm J) (a : J → ℕ) : Prop :=
  ∀ j, ∃ k, τ.SameCycle j k ∧ a k ≠ Q - 1

def carryUpdate (Q : ℕ) (τ : Perm J) (h c : J → ℕ) (j : J) : ℕ :=
  (h (τ.symm j) + c (τ.symm j)) / Q

structure Carry (Q : ℕ) (τ : Perm J) (h c a : J → ℕ) : Prop where
  digit : ∀ j, a j < Q
  eqn : ∀ j, h j + c j = Q * c (τ j) + a j

def CarryLower (Q : ℕ) (τ : Perm J) (h c : J → ℕ) : Prop :=
  ∀ j, Q * c (τ j) ≤ h j + c j

lemma Carry.lower (C : Carry Q τ h c a) : CarryLower Q τ h c := fun j =>
  (Nat.le_add_right _ _).trans_eq (C.eqn j).symm

lemma Carry.fixed (hQ : 1 < Q) (C : Carry Q τ h c a) : carryUpdate Q τ h c = c := by
  funext j
  rw [carryUpdate, C.eqn, Equiv.apply_symm_apply, add_comm (Q * c j),
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (C.digit _), zero_add]

lemma lower_iff (hQ : 1 < Q) : CarryLower Q τ h c ↔ c ≤ carryUpdate Q τ h c := by
  constructor
  · intro H j
    rw [carryUpdate, Nat.le_div_iff_mul_le (by omega), mul_comm]
    simpa only [Equiv.apply_symm_apply] using H (τ.symm j)
  · intro H j
    have e := H (τ j)
    rw [carryUpdate, Equiv.symm_apply_apply, Nat.le_div_iff_mul_le (by omega), mul_comm] at e
    exact e

lemma carryUpdate_mono (Q : ℕ) (τ : Perm J) (h : J → ℕ) :
    Monotone (carryUpdate Q τ h) := by
  intro u v huv j
  exact Nat.div_le_div_right (Nat.add_le_add_left (huv _) _)

lemma CarryLower.bound [Fintype J] (hQ : 1 < Q) (H : CarryLower Q τ h c) (j : J) :
    c j ≤ ∑ k, h k := by
  obtain ⟨k, _, hk⟩ := exists_max_image univ c ⟨j, mem_univ j⟩
  have e := H (τ.symm k)
  rw [Equiv.apply_symm_apply] at e
  have ht : 2 * c k ≤ Q * c k := Nat.mul_le_mul_right _ hQ
  have hs : h (τ.symm k) ≤ ∑ i, h i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hc := hk (τ.symm k) (mem_univ _)
  exact (hk j (mem_univ j)).trans (by omega)

theorem greatest_lower [Fintype J] (hQ : 1 < Q) (τ : Perm J) (h : J → ℕ) :
    ∃ c, IsGreatest {d | CarryLower Q τ h d} c := by
  let P (j : J) (n : ℕ) := ∃ d, CarryLower Q τ h d ∧ d j = n
  let c (j : J) := Nat.findGreatest (P j) (∑ i, h i)
  have hm (d : J → ℕ) (hd : CarryLower Q τ h d) : d ≤ c :=
    fun j => Nat.le_findGreatest (P := P j) (hd.bound hQ j) ⟨d, hd, rfl⟩
  have hz (j : J) : P j 0 := ⟨fun _ => 0, fun _ => by simp, rfl⟩
  refine ⟨c, ?_, fun d hd => hm d hd⟩
  intro j
  have hc : P (τ j) (c (τ j)) := Nat.findGreatest_spec (Nat.zero_le _) (hz (τ j))
  obtain ⟨d, hd, he⟩ := hc
  rw [← he]
  exact (hd j).trans (Nat.add_le_add_left (hm d hd j) _)

lemma Carry.noFull (hQ : 1 < Q) (C : Carry Q τ h c a)
    (hm : IsGreatest {d | CarryLower Q τ h d} c) : NoFull Q τ a := by
  intro j
  by_contra! ha
  let d (k : J) := if τ.SameCycle j k then c k + 1 else c k
  have hd : CarryLower Q τ h d := by
    intro k
    by_cases hk : τ.SameCycle j k
    · simp only [d, Perm.sameCycle_apply_right, hk, ite_true, mul_add, mul_one]
      have e := C.eqn k
      rw [ha k hk] at e
      omega
    · simpa only [d, Perm.sameCycle_apply_right, hk, ite_false] using C.lower k
  have e := hm.2 hd j
  simp [d, Perm.SameCycle.refl] at e

theorem maxCarry [Fintype J] (hQ : 1 < Q) (τ : Perm J) (h : J → ℕ) :
    ∃ c a, Carry Q τ h c a ∧ NoFull Q τ a ∧
      IsGreatest {d | carryUpdate Q τ h d = d} c := by
  obtain ⟨c, hm⟩ := greatest_lower hQ τ h
  have hc : c ≤ carryUpdate Q τ h c := (lower_iff hQ).mp hm.1
  have hf : carryUpdate Q τ h c = c :=
    le_antisymm (hm.2 ((lower_iff hQ).mpr (carryUpdate_mono Q τ h hc))) hc
  let a (j : J) := (h j + c j) % Q
  have C : Carry Q τ h c a := by
    refine ⟨fun j => Nat.mod_lt _ (by omega), fun j => ?_⟩
    have e := congrFun hf (τ j)
    rw [carryUpdate, Equiv.symm_apply_apply] at e
    rw [← e, add_comm (Q * _)]
    exact (Nat.mod_add_div _ _).symm
  refine ⟨c, a, C, C.noFull hQ hm, hf, ?_⟩
  intro d hd
  exact hm.2 ((lower_iff hQ).mpr (le_of_eq (show carryUpdate Q τ h d = d from hd).symm))

lemma Carry.greatest [Fintype J] (hQ : 1 < Q) (C : Carry Q τ h c a)
    (hs : NoFull Q τ a) (D : CarryLower Q τ h d) : d ≤ c := by
  intro i
  change d i ≤ c i
  refine le_of_not_gt fun hi => ?_
  let δ (k : J) : ℤ := (d k : ℤ) - c k
  obtain ⟨j, _, hmax⟩ := exists_max_image univ δ ⟨i, mem_univ i⟩
  have hi' : 0 < δ i := sub_pos.mpr (by exact_mod_cast hi)
  have hpos : 1 ≤ δ j := by
    have e := hi'.trans_le (hmax i (mem_univ i))
    omega
  have hback (k : J) (hk : δ (τ k) = δ j) : δ k = δ j ∧ a k = Q - 1 := by
    have he : (Q : ℤ) * δ (τ k) ≤ δ k + a k := by
      have e := C.eqn k
      have l := D k
      zify at e l
      dsimp only [δ]
      linarith only [e, l]
    rw [hk] at he
    have hm : δ j + ((Q : ℤ) - 1) ≤ (Q : ℤ) * δ j := by
      nlinarith only [mul_nonneg (show 0 ≤ (Q : ℤ) - 1 by omega) (sub_nonneg.mpr hpos)]
    have hle := hmax k (mem_univ k)
    have hlt := C.digit k
    omega
  have heq (k : J) (hk : τ.SameCycle j k) : δ k = δ j := by
    obtain ⟨n, hn⟩ := hk.symm.exists_nat_pow_eq
    have aux (m : ℕ) : δ ((τ ^ m) k) = δ j → δ k = δ j := by
      induction m with
      | zero => exact fun e => e
      | succ m ih =>
        intro e
        rw [pow_succ', Perm.mul_apply] at e
        exact ih (hback _ e).1
    exact aux n (by rw [hn])
  obtain ⟨k, hk, hne⟩ := hs j
  exact hne (hback k (heq _ hk.apply_right)).2

lemma Carry.unique [Fintype J] (hQ : 1 < Q) (C : Carry Q τ h c a) (D : Carry Q τ h d b)
    (ha : NoFull Q τ a) (hb : NoFull Q τ b) : c = d ∧ a = b := by
  have he := le_antisymm (D.greatest hQ hb C.lower) (C.greatest hQ ha D.lower)
  subst d
  exact ⟨rfl, funext fun j => Nat.add_left_cancel ((C.eqn j).symm.trans (D.eqn j))⟩

lemma Carry.betaWeight_eq [Fintype J] [CommGroup R] (C : Carry Q τ h c a)
    (β : J → R) (hβ : ∀ j, β (τ j) = β j ^ Q) : betaWeight β a = betaWeight β h := by
  have he (j : J) : (a j : ℤ) - h j =
      (Q : ℤ) * (-(c (τ j) : ℤ)) - (-(c j : ℤ)) := by
    have e := C.eqn j
    zify at e
    linarith only [e]
  have e := betaWeight_shift (h := a) (H := fun j => (h j : ℤ))
    (t := fun j => -(c j : ℤ)) β hβ he
  simpa only [zpow_natCast, betaWeight] using e

end Maximum

section Branches

variable {A J B R : Type} {p q Q : ℕ} {σ : Perm A} {τ : Perm J}
variable {wT uT x z X : A → J → ℕ} {wY uY y v Y : A → B → ℕ}
variable {a b h c : J → ℕ}

structure RawStep (Q : ℕ) (wT : A → J → ℕ) (wY : A → B → ℕ)
    (x : A → J → ℕ) (y : A → B → ℕ) (z : A → J → ℕ) (v : A → B → ℕ)
    (a : J → ℕ) : Prop where
  digit : ∀ j, a j < Q
  torus : ∀ i j, wT i j + x i j = Q * z i j + a j
  affine : ∀ i l, wY i l + y i l = Q * v i l

abbrev Branch (Q : ℕ) (σ : Perm A) (τ : Perm J) (wT : A → J → ℕ) (wY : A → B → ℕ)
    (x : A → J → ℕ) (y : A → B → ℕ) (a : J → ℕ) :=
  RawStep Q wT wY x y (fun i j => x (σ i) (τ j)) (fun i => y (σ i)) a

lemma Closed.lift (H : Closed Q σ τ wT wY x y h) (C : Carry Q τ h c a) :
    Branch Q σ τ wT wY (fun i j => x i j + c j) y a := by
  refine ⟨C.digit, fun i j => ?_, H.affine⟩
  rw [← add_assoc, H.torus, add_assoc, C.eqn, mul_add, add_assoc]

lemma Closed.survivor [Fintype J] (hQ : 1 < Q) (H : Closed Q σ τ wT wY x y h) :
    ∃ c a, Carry Q τ h c a ∧ Branch Q σ τ wT wY (fun i j => x i j + c j) y a ∧
      NoFull Q τ a ∧ IsGreatest {d | carryUpdate Q τ h d = d} c := by
  obtain ⟨c, a, C, hs, hm⟩ := maxCarry hQ τ h
  exact ⟨c, a, C, H.lift C, hs, hm⟩

lemma Branch.reduce [Fintype A] [Nonempty A] [Fintype J] [Fintype B]
    (hQ : 1 < Q) (hw : RowBound wT wY) (H : Branch Q σ τ wT wY x y a) :
    ∃ z h c, Closed Q σ τ wT wY z y h ∧ Carry Q τ h c a ∧
      (∀ i j, z i j + c j = x i j) ∧ RowBound z y := by
  have hx (i : A) (j : J) : (wT i j : ℤ) + x i j = (Q : ℤ) * x (σ i) (τ j) + a j := by
    exact_mod_cast H.torus i j
  obtain ⟨z, h, t, G, hr, he, hh⟩ :=
    normalize hQ σ τ hw (X := fun i j => (x i j : ℤ)) (H := fun j => (a j : ℤ)) hx H.affine
  have ht (j : J) : 0 ≤ t j := by
    obtain ⟨i, hi⟩ := G.normal j
    have e := he i j
    rw [hi, Nat.cast_zero, zero_add] at e
    exact e.symm ▸ Int.natCast_nonneg _
  refine ⟨z, h, fun j => (t j).toNat, G, ⟨H.digit, fun j => ?_⟩, fun i j => ?_, hr⟩
  · apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg (ht j), Int.toNat_of_nonneg (ht (τ j))]
    linarith only [hh j]
  · apply Int.ofNat_inj.mp
    rw [Nat.cast_add, Int.toNat_of_nonneg (ht j)]
    exact he i j

theorem survivor_unique [Fintype A] [Nonempty A] [Fintype J] [Fintype B]
    (hQ : 1 < Q) (hw : RowBound wT wY)
    (H : Branch Q σ τ wT wY x y a) (G : Branch Q σ τ wT wY z v b)
    (ha : NoFull Q τ a) (hb : NoFull Q τ b) : x = z ∧ y = v ∧ a = b := by
  obtain ⟨s, h, c, S, C, ex, _⟩ := H.reduce hQ hw
  obtain ⟨t, g, d, T, D, ez, _⟩ := G.reduce hQ hw
  obtain ⟨hst, hyv, hhg⟩ := S.unique hQ T
  subst t g
  obtain ⟨hcd, hab⟩ := C.unique hQ D ha hb
  subst d
  exact ⟨funext fun i => funext fun j => (ex i j).symm.trans (ez i j), hyv, hab⟩

theorem survivor_iff [Fintype A] [Nonempty A] [Fintype J] [Fintype B]
    (hQ : 1 < Q) (σ : Perm A) (τ : Perm J) (hw : RowBound wT wY) :
    (∃ x y h, Closed Q σ τ wT wY x y h) ↔
    ∃! d : (A → J → ℕ) × (A → B → ℕ) × (J → ℕ),
      Branch Q σ τ wT wY d.1 d.2.1 d.2.2 ∧ NoFull Q τ d.2.2 := by
  constructor
  · rintro ⟨x, y, h, H⟩
    obtain ⟨c, a, _, G, ha, _⟩ := H.survivor hQ
    refine ⟨((fun i j => x i j + c j), y, a), ⟨G, ha⟩, ?_⟩
    rintro ⟨z, v, b⟩ ⟨L, hb⟩
    obtain ⟨he, hv, he'⟩ := survivor_unique hQ hw L G hb ha
    exact Prod.ext he (Prod.ext hv he')
  · rintro ⟨⟨x, y, a⟩, ⟨G, _⟩, _⟩
    obtain ⟨z, h, _, H, _⟩ := G.reduce hQ hw
    exact ⟨z, y, h, H⟩

variable [Fintype J] [Fintype B] {I : Finset J}

def Layer (Q : ℕ) (I : Finset J) (a : J → ℕ) : Prop := ∀ j ∈ I, a j = Q - 1

def Fits (I : Finset J) (x : A → J → ℕ) (y : A → B → ℕ) : Prop :=
  ∀ i, (∑ j, x i j) + I.card ≤ ∑ l, y i l

lemma Layer.bound (H : Layer Q I a) : (Q - 1) * I.card ≤ ∑ j, a j := by
  calc
    _ = ∑ _j ∈ I, (Q - 1) := by rw [sum_const, smul_eq_mul, mul_comm]
    _ = ∑ j ∈ I, a j := sum_congr rfl fun j hj => (H j hj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

lemma RawStep.balance (hp : 0 < p) (H : RawStep p wT wY x y z v a)
    (hw : RowBound wT wY) (hi : Layer p I a) (i : A) :
    p * ((∑ j, z i j) + I.card) + (∑ l, y i l) ≤
      (∑ j, x i j) + I.card + p * (∑ l, v i l) := by
  have ht : (∑ j, (wT i j + x i j)) = ∑ j, (p * z i j + a j) :=
    sum_congr rfl fun j _ => H.torus i j
  have hy : (∑ l, (wY i l + y i l)) = ∑ l, p * v i l :=
    sum_congr rfl fun l _ => H.affine i l
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at ht
  rw [sum_add_distrib, ← mul_sum] at hy
  have hc : (p - 1) * I.card + I.card = p * I.card := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
  have hh := hi.bound
  have hb := hw i
  rw [mul_add]
  omega

lemma RawStep.fits (hp : 0 < p) (H : RawStep p wT wY x y z v a)
    (hw : RowBound wT wY) (hi : Layer p I a) (hx : Fits I x y) : Fits I z v := by
  intro i
  apply Nat.le_of_mul_le_mul_left _ hp
  have e := H.balance hp hw hi i
  have hi' := hx i
  omega

lemma Branch.fits [Fintype A] (hQ : 1 < Q) (H : Branch Q σ τ wT wY x y a)
    (hw : RowBound wT wY) (hi : Layer Q I a) : Fits I x y := by
  let D (i : A) := (∑ j, x i j) + I.card - ∑ l, y i l
  intro i
  obtain ⟨k, _, hk⟩ := exists_max_image univ D ⟨i, mem_univ i⟩
  have e := H.balance (by omega) hw hi (σ.symm k)
  rw [Equiv.apply_symm_apply, Equiv.sum_comp τ (x k)] at e
  have hm := hk (σ.symm k) (mem_univ _)
  have he := hk i (mem_univ i)
  have hmul : Q * D k = Q * ((∑ j, x k j) + I.card) - Q * (∑ l, y k l) :=
    Nat.mul_sub _ _ _
  have ht : 2 * D k ≤ Q * D k := Nat.mul_le_mul_right _ hQ
  dsimp only [D] at hm he hmul ht
  omega

end Branches

end GpFruit.Word
end
end

/- WordLatticeDirect -/
section
open Finset Equiv
open scoped Classical
noncomputable section
namespace GpFruit.Word

variable {A J B R : Type} {p q f Q : ℕ} {σ : Perm A} {τ : Perm J}

section Raw

variable {wT uT x z X : A → J → ℕ} {wY uY y v Y : A → B → ℕ}
variable {a b h : J → ℕ}

lemma RawStep.divide (hp : 0 < p) (H : RawStep p wT wY x y z v a) (i : A) (j : J) :
    (wT i j + x i j) % p = a j ∧ (wT i j + x i j) / p = z i j := by
  rw [H.torus, add_comm (p * z i j), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (H.digit j), Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt (H.digit j), zero_add]
  exact ⟨rfl, rfl⟩

lemma RawStep.unique [Nonempty A] (hp : 0 < p) (H : RawStep p wT wY x y z v a)
    (G : RawStep p wT wY x y X Y b) : z = X ∧ v = Y ∧ a = b := by
  refine ⟨?_, ?_, ?_⟩
  · funext i j
    exact (H.divide hp i j).2.symm.trans (G.divide hp i j).2
  · funext i l
    exact Nat.mul_left_cancel hp ((H.affine i l).symm.trans (G.affine i l))
  · obtain ⟨i⟩ := ‹Nonempty A›
    exact funext fun j => (H.divide hp i j).1.symm.trans (G.divide hp i j).1

private lemma digit_lt {a b : ℕ} (ha : a < p) (hb : b < q) : a + p * b < p * q := by
  have he := Nat.mul_le_mul_left p (show b + 1 ≤ q from hb)
  rw [mul_add, mul_one] at he
  omega

lemma RawStep.comp (H : RawStep p wT wY x y z v a) (G : RawStep q uT uY z v X Y b) :
    RawStep (p * q) (combine p wT uT) (combine p wY uY) x y X Y
      (fun j => a j + p * b j) := by
  refine ⟨fun j => digit_lt (H.digit j) (G.digit j), fun i j => ?_, fun i l => ?_⟩
  · unfold combine
    rw [add_right_comm, H.torus, add_comm (p * z i j), add_assoc,
      ← mul_add, add_comm (z i j), G.torus]
    ring
  · unfold combine
    rw [add_right_comm, H.affine, ← mul_add, add_comm (v i l), G.affine, mul_assoc]

lemma RawStep.split (hp : 0 < p)
    (H : RawStep (p * q) (combine p wT uT) (combine p wY uY) x y X Y h) :
    ∃ z v a b, RawStep p wT wY x y z v a ∧ RawStep q uT uY z v X Y b ∧
      ∀ j, h j = a j + p * b j := by
  let z (i : A) (j : J) := (wT i j + x i j) / p
  let v (i : A) (l : B) := (wY i l + y i l) / p
  have et (i : A) (j : J) : wT i j + x i j + p * uT i j = h j + p * (q * X i j) := by
    rw [add_right_comm, ← combine, H.torus, mul_assoc, add_comm]
  have ey (i : A) (l : B) : wY i l + y i l + p * uY i l = 0 + p * (q * Y i l) := by
    rw [add_right_comm, ← combine, H.affine, mul_assoc, zero_add]
  refine ⟨z, v, fun j => h j % p, fun j => h j / p,
    ⟨fun _ => Nat.mod_lt _ hp, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun _ => (Nat.mod_add_div _ _).symm⟩
  · intro i j
    have he : (wT i j + x i j) % p = h j % p := by
      simpa only [Nat.add_mul_mod_self_left] using congrArg (fun n => n % p) (et i j)
    rw [← he, add_comm (p * z i j)]
    exact (Nat.mod_add_div _ _).symm
  · intro i l
    have he : p ∣ wY i l + y i l := by
      apply (Nat.dvd_add_left (Nat.dvd_mul_right p (uY i l))).mp
      rw [ey, zero_add]
      exact Nat.dvd_mul_right _ _
    exact (Nat.mul_div_cancel' he).symm
  · intro j
    rw [Nat.div_lt_iff_lt_mul hp, mul_comm]
    exact H.digit j
  · intro i j
    have he := congrArg (fun n : ℕ => n / p) (et i j)
    simp only [Nat.add_mul_div_left _ _ hp] at he
    rw [add_comm, add_comm (q * X i j)]
    exact he
  · intro i l
    have he := congrArg (fun n : ℕ => n / p) (ey i l)
    simp only [Nat.add_mul_div_left _ _ hp, zero_add, Nat.mul_div_cancel_left _ hp] at he
    rw [add_comm]
    exact he

end Raw

section Path

variable {wT T T' : ℕ → A → J → ℕ} {wY U U' : ℕ → A → B → ℕ}
variable {d d' : ℕ → J → ℕ} {x z : A → J → ℕ} {y v : A → B → ℕ} {a h c : J → ℕ}

def RawSteps (p f : ℕ) (wT : ℕ → A → J → ℕ) (wY : ℕ → A → B → ℕ)
    (T : ℕ → A → J → ℕ) (U : ℕ → A → B → ℕ) (d : ℕ → J → ℕ) : Prop :=
  ∀ u, u < f → RawStep p (wT u) (wY u) (T u) (U u) (T (u + 1)) (U (u + 1)) (d u)

private lemma raw_zero (p : ℕ) (wT : ℕ → A → J → ℕ) (wY : ℕ → A → B → ℕ)
    (x : A → J → ℕ) (y : A → B → ℕ) :
    RawStep (p ^ 0) (expansion p 0 wT) (expansion p 0 wY) x y x y (fun _ => 0) :=
  ⟨fun _ => by simp, fun _ _ => by simp [expansion], fun _ _ => by simp [expansion]⟩

lemma RawSteps.compose (S : RawSteps p f wT wY T U d) :
    RawStep (p ^ f) (expansion p f wT) (expansion p f wY)
      (T 0) (U 0) (T f) (U f) (carrySum p f d) := by
  induction f with
  | zero =>
    rw [show carrySum p 0 d = fun _ => 0 by funext j; simp [carrySum]]
    exact raw_zero p wT wY _ _
  | succ f ih =>
    rw [pow_succ, expansion_succ, expansion_succ, carrySum_succ]
    exact (ih (fun k hk => S k (Nat.lt_succ_of_lt hk))).comp (S f (Nat.lt_succ_self f))

theorem raw_iterate_iff [Nonempty A] (hp : 0 < p) :
    RawStep (p ^ f) (expansion p f wT) (expansion p f wY) x y z v a ↔
      ∃ T U d, T 0 = x ∧ U 0 = y ∧ T f = z ∧ U f = v ∧ RawSteps p f wT wY T U d ∧
        a = carrySum p f d := by
  constructor
  · intro H
    induction f generalizing z v a with
    | zero =>
      obtain ⟨hz, hv, ha⟩ := H.unique (pow_pos hp 0) (raw_zero p wT wY x y)
      subst z v a
      refine ⟨fun _ => x, fun _ => y, fun _ _ => 0, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · exact fun u hu => (Nat.not_lt_zero u hu).elim
      · funext j
        simp [carrySum]
    | succ f ih =>
      rw [pow_succ, expansion_succ, expansion_succ] at H
      obtain ⟨X, Y, b, e, H₁, H₂, he⟩ := H.split (pow_pos hp f)
      obtain ⟨T, U, d, ht, hu, ht', hu', S, hb⟩ := ih H₁
      let T₁ (k : ℕ) := if k ≤ f then T k else z
      let U₁ (k : ℕ) := if k ≤ f then U k else v
      let d₁ (k : ℕ) := if k < f then d k else e
      refine ⟨T₁, U₁, d₁, by simp [T₁, ht], by simp [U₁, hu],
        by simp [T₁], by simp [U₁], ?_, ?_⟩
      · intro k hk
        rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hlt
        · simpa only [T₁, U₁, d₁, le_refl, ite_true, Nat.not_succ_le_self, ite_false,
            lt_self_iff_false, ht', hu'] using H₂
        · simpa only [T₁, U₁, d₁, hlt, hlt.le, Nat.succ_le_of_lt hlt, ite_true] using S k hlt
      · have heq : carrySum p f d₁ = carrySum p f d := by
          funext j
          refine sum_congr rfl fun k hk => ?_
          simp only [d₁, mem_range.mp hk, ite_true]
        rw [carrySum_succ, heq, ← hb]
        funext j
        simpa [d₁] using he j
  · rintro ⟨T, U, d, rfl, rfl, rfl, rfl, S, rfl⟩
    exact S.compose

lemma RawSteps.unique [Nonempty A] (hp : 0 < p) (S : RawSteps p f wT wY T U d)
    (S' : RawSteps p f wT wY T' U' d') (ht : T 0 = T' 0) (hu : U 0 = U' 0) :
    (∀ k, k ≤ f → T k = T' k ∧ U k = U' k) ∧ ∀ k, k < f → d k = d' k := by
  have he (k : ℕ) (hk : k ≤ f) : T k = T' k ∧ U k = U' k := by
    have F : RawSteps p k wT wY T U d := fun u h => S u (h.trans_le hk)
    have G : RawSteps p k wT wY T' U' d' := fun u h => S' u (h.trans_le hk)
    have e := F.compose
    rw [ht, hu] at e
    obtain ⟨et, eu, _⟩ := e.unique (pow_pos hp k) G.compose
    exact ⟨et, eu⟩
  refine ⟨he, fun k hk => ?_⟩
  have e := S k hk
  rw [(he k hk.le).1, (he k hk.le).2] at e
  exact (e.unique hp (S' k hk)).2.2

lemma RawSteps.top_iff (hp : 0 < p) (S : RawSteps p f wT wY T U d) (j : J) :
    carrySum p f d j = p ^ f - 1 ↔ ∀ k, k < f → d k j = p - 1 := by
  induction f with
  | zero => simp [carrySum]
  | succ f ih =>
    have P : RawSteps p f wT wY T U d := fun k hk => S k (Nat.lt_succ_of_lt hk)
    have hl := P.compose.digit j
    have hd := (S f (Nat.lt_succ_self f)).digit j
    have hm := Nat.mul_le_mul_left (p ^ f) (show d f j ≤ p - 1 by omega)
    have he : p ^ f * (p - 1) + p ^ f = p ^ f * p := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
    have emax : p ^ f * p - 1 = (p ^ f - 1) + p ^ f * (p - 1) := by
      rw [← he, Nat.add_sub_assoc (show 1 ≤ p ^ f from pow_pos hp _), add_comm]
    have hlow : carrySum p f d j ≤ p ^ f - 1 := by omega
    rw [carrySum_succ, pow_succ, emax]
    change carrySum p f d j + p ^ f * d f j = (p ^ f - 1) + p ^ f * (p - 1) ↔ _
    constructor
    · intro e
      have hlo : carrySum p f d j = p ^ f - 1 := by omega
      have hhi : p ^ f * d f j = p ^ f * (p - 1) := by omega
      intro k hk
      rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hlt
      · exact Nat.mul_left_cancel (pow_pos hp _) hhi
      · exact (ih P).mp hlo k hlt
    · intro e
      have hlo := (ih P).mpr (fun k hk => e k (Nat.lt_succ_of_lt hk))
      rw [e f (Nat.lt_succ_self f), hlo]

end Path

section Period

variable {wT T T' : ℕ → A → J → ℕ} {wY U U' : ℕ → A → B → ℕ}
variable {d d' : ℕ → J → ℕ} {x : A → J → ℕ} {y : A → B → ℕ} {a h c : J → ℕ}
variable {I : Finset J}

structure RawLoop (p f : ℕ) (σ : Perm A) (τ : Perm J)
    (wT : ℕ → A → J → ℕ) (wY : ℕ → A → B → ℕ)
    (T : ℕ → A → J → ℕ) (U : ℕ → A → B → ℕ) (d : ℕ → J → ℕ) : Prop where
  steps : RawSteps p f wT wY T U d
  endT : T f = fun i j => T 0 (σ i) (τ j)
  endY : U f = fun i => U 0 (σ i)

lemma RawLoop.branch (L : RawLoop p f σ τ wT wY T U d) :
    Branch (p ^ f) σ τ (expansion p f wT) (expansion p f wY) (T 0) (U 0) (carrySum p f d) := by
  have H := L.steps.compose
  rw [L.endT, L.endY] at H
  exact H

theorem branch_iff_raw [Nonempty A] (hp : 0 < p) :
    Branch (p ^ f) σ τ (expansion p f wT) (expansion p f wY) x y a ↔
      ∃ T U d, RawLoop p f σ τ wT wY T U d ∧ T 0 = x ∧ U 0 = y ∧ carrySum p f d = a := by
  constructor
  · intro H
    obtain ⟨T, U, d, ht, hu, ht', hu', S, he⟩ := (raw_iterate_iff hp).mp H
    refine ⟨T, U, d, ⟨S, ?_, ?_⟩, ht, hu, he.symm⟩
    · rw [ht]
      exact ht'
    · rw [hu]
      exact hu'
  · rintro ⟨T, U, d, L, rfl, rfl, rfl⟩
    exact L.branch

lemma RawLoop.layer_iff (hp : 0 < p) (L : RawLoop p f σ τ wT wY T U d) :
    Layer (p ^ f) I (carrySum p f d) ↔ ∀ k, k < f → Layer p I (d k) := by
  exact ⟨fun h k hk j hj => (L.steps.top_iff hp j).mp (h j hj) k hk,
    fun h j hj => (L.steps.top_iff hp j).mpr fun k hk => h k hk j hj⟩

lemma RawLoop.fits [Fintype A] [Fintype J] [Fintype B] (hp : 0 < p) (hQ : 1 < p ^ f)
    (L : RawLoop p f σ τ wT wY T U d) (hw : ∀ k, k < f → RowBound (wT k) (wY k))
    (hi : Layer (p ^ f) I (carrySum p f d)) (k : ℕ) (hk : k ≤ f) : Fits I (T k) (U k) := by
  induction k with
  | zero => exact Branch.fits hQ L.branch (expansion_rowBound p hw) hi
  | succ k ih =>
    exact (L.steps k hk).fits hp (hw k hk) ((L.layer_iff hp).mp hi k hk)
      (ih (Nat.le_of_succ_le hk))

variable [Fintype J]

theorem Closed.direct [Nonempty A] (hp : 0 < p) (hQ : 1 < p ^ f)
    (H : Closed (p ^ f) σ τ (expansion p f wT) (expansion p f wY) x y h) :
    ∃ T U d c, RawLoop p f σ τ wT wY T U d ∧
      T 0 = (fun i j => x i j + c j) ∧ U 0 = y ∧
      Carry (p ^ f) τ h c (carrySum p f d) ∧ NoFull (p ^ f) τ (carrySum p f d) := by
  obtain ⟨c, a, C, G, hs, _⟩ := H.survivor hQ
  obtain ⟨T, U, d, L, ht, hu, he⟩ := (branch_iff_raw hp).mp G
  exact ⟨T, U, d, c, L, ht, hu, he.symm ▸ C, he.symm ▸ hs⟩

lemma RawLoop.unique [Fintype A] [Nonempty A] [Fintype B] (hp : 0 < p) (hQ : 1 < p ^ f)
    (hw : RowBound (expansion p f wT) (expansion p f wY))
    (L : RawLoop p f σ τ wT wY T U d) (L' : RawLoop p f σ τ wT wY T' U' d')
    (hs : NoFull (p ^ f) τ (carrySum p f d)) (hs' : NoFull (p ^ f) τ (carrySum p f d')) :
    (∀ k, k ≤ f → T k = T' k ∧ U k = U' k) ∧ ∀ k, k < f → d k = d' k := by
  obtain ⟨ht, hu, _⟩ := survivor_unique hQ hw L.branch L'.branch hs hs'
  exact L.steps.unique hp L'.steps ht hu

lemma NoFull.layer_empty (S : NoFull Q τ a) (hi : Layer Q I a)
    (hI : ∀ j, τ j ∈ I ↔ j ∈ I) : I = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨k, hk, hn⟩ := S j
  obtain ⟨n, he⟩ := hk.exists_nat_pow_eq
  have hp (m : ℕ) : (τ ^ m) j ∈ I := by
    induction m with
    | zero => exact hj
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply, hI]
      exact ih
  exact hn (hi k (he ▸ hp n))

lemma Carry.betaWeight_field [CommGroupWithZero R] (C : Carry Q τ h c a)
    (β : J → R) (hn : ∀ j, β j ≠ 0) (hβ : ∀ j, β (τ j) = β j ^ Q) :
    betaWeight β a = betaWeight β h := by
  let γ (j : J) := Units.mk0 (β j) (hn j)
  have e (j : J) : γ (τ j) = γ j ^ Q := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hβ j
  have u := congrArg (fun r : Rˣ => (r : R)) (C.betaWeight_eq γ e)
  simp only [betaWeight, Units.coe_prod, Units.val_pow_eq_pow_val] at u
  exact u

variable [CommGroup R]

theorem Carry.stepWeight (C : Carry (p ^ f) τ h c (carrySum p f d))
    (β : J → R) (hβ : ∀ j, β (τ j) = β j ^ (p ^ f)) :
    betaWeight β h = ∏ k ∈ range f, betaWeight (fun j => β j ^ (p ^ k)) (d k) :=
  (C.betaWeight_eq β hβ).symm.trans (betaWeight_sum β d p f)

lemma Layer.weight_compl [DecidableEq J] (hQ : 0 < Q) (hi : Layer Q I a)
    (hI : ∀ j, τ j ∈ I ↔ j ∈ I) (β : J → R) (hβ : ∀ j, β (τ j) = β j ^ Q) :
    (∏ j ∈ Iᶜ, β j ^ a j) = betaWeight β a := by
  have he : (∏ j ∈ I, β (τ j)) = ∏ j ∈ I, β j := by
    refine prod_nbij τ (fun j hj => (hI j).mpr hj) τ.injective.injOn ?_ (fun _ _ => rfl)
    intro j hj
    exact ⟨τ.symm j, (hI _).mp (by simpa using hj), τ.apply_symm_apply j⟩
  have hu : (∏ j ∈ I, β j ^ a j) = 1 := by
    have hm : (∏ j ∈ I, β j ^ a j) * (∏ j ∈ I, β j) = 1 * (∏ j ∈ I, β j) := by
      rw [one_mul, ← prod_mul_distrib]
      refine Eq.trans ?_ he
      refine prod_congr rfl fun j hj => ?_
      rw [← pow_succ, hi j hj, Nat.sub_add_cancel hQ, hβ]
    exact mul_right_cancel hm
  rw [betaWeight, ← prod_mul_prod_compl I, hu, one_mul]

lemma Layer.stepWeight_compl [DecidableEq J] (hQ : 0 < p ^ f)
    (hi : Layer (p ^ f) I (carrySum p f d))
    (hI : ∀ j, τ j ∈ I ↔ j ∈ I) (β : J → R) (hβ : ∀ j, β (τ j) = β j ^ (p ^ f)) :
    (∏ k ∈ range f, ∏ j ∈ Iᶜ, (β j ^ (p ^ k)) ^ d k j) = betaWeight β (carrySum p f d) := by
  rw [prod_comm]
  refine Eq.trans ?_ (hi.weight_compl hQ hI β hβ)
  refine prod_congr rfl fun j _ => ?_
  simp only [carrySum, ← pow_mul, prod_pow_eq_pow_sum]

theorem RawLoop.standard [Fintype A] [Nonempty A] [Fintype B]
    (hQ : 1 < p ^ f) (hw : RowBound (expansion p f wT) (expansion p f wY))
    (L : RawLoop p f σ τ wT wY T U d) (β : J → R) (hβ : ∀ j, β (τ j) = β j ^ (p ^ f)) :
    ∃ x h c, Closed (p ^ f) σ τ (expansion p f wT) (expansion p f wY) x (U 0) h ∧
      Carry (p ^ f) τ h c (carrySum p f d) ∧ (∀ i j, x i j + c j = T 0 i j) ∧
      betaWeight β h = ∏ k ∈ range f, betaWeight (fun j => β j ^ (p ^ k)) (d k) := by
  obtain ⟨z, a, b, H, C, he, _⟩ := Branch.reduce hQ hw L.branch
  exact ⟨z, a, b, H, C, he, C.stepWeight β hβ⟩

end Period

end GpFruit.Word
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPAffine
section
-- Adapted from DswStepPerturbedSawinSum/Affine by @xiao-qiu-qiu 10423e4295.


/- FiberAffineCycle -/
section
noncomputable section
namespace GpFruit.Fiber

open Finset GammaProg.RH GammaProg.RH.Toric GammaDwork
open Descent GpFruit.Silent
open scoped Classical BigOperators

variable {I : Type} [Fintype I] (π : Equiv.Perm I) {Q : ℕ} {w e : I → ℕ}

/-- Exponent of the parameter at i on a single Frobenius cycle. -/
def orbitExponent (Q : ℕ) (w : I → ℕ) (i : I) : ℕ :=
  ∑ n ∈ range (Fintype.card I), Q ^ n * w ((π ^ n) i)

lemma orbitExponent_eq (hc : reaches π) (he : ∀ i, w i + e i = Q * e (π i)) (i : I) :
    orbitExponent π Q w i = (Q ^ Fintype.card I - 1) * e i := by
  have h (s : ℕ) : (∑ n ∈ range s, Q ^ n * w ((π ^ n) i)) + e i =
      Q ^ s * e ((π ^ s) i) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [sum_range_succ,add_right_comm,ih,← mul_add,add_comm (e _),he,
        pow_succ Q,pow_succ' π,Equiv.Perm.mul_apply,mul_assoc]
  have ht := h (Fintype.card I)
  rw [cycle_return π hc] at ht
  rw [Nat.sub_mul,one_mul,← ht,Nat.add_sub_cancel]
  rfl

lemma cycle_solution_iff (hc : reaches π) (hQ : 1 < Q) :
    (∃ e : I → ℕ, ∀ i, w i + e i = Q * e (π i)) ↔
      ∀ i, Q ^ Fintype.card I - 1 ∣ orbitExponent π Q w i := by
  constructor
  · rintro ⟨e,he⟩ i
    exact ⟨e i,orbitExponent_eq π hc he i⟩
  intro h
  choose e he using h
  refine ⟨e,fun i => ?_⟩
  have hn := one_lt_pow₀ hQ (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  have hs : Q * orbitExponent π Q w (π i) + w i =
      orbitExponent π Q w i + Q ^ Fintype.card I * w i := by
    have ht := sum_range_succ (fun n => Q ^ n * w ((π ^ n) i)) (Fintype.card I)
    rw [sum_range_succ'] at ht
    simp only [pow_zero,one_mul,Equiv.Perm.one_apply,cycle_return π hc,
      pow_succ π,Equiv.Perm.mul_apply,pow_succ' Q,mul_assoc] at ht
    rw [orbitExponent,mul_sum]
    exact ht
  have hmul : (Q ^ Fintype.card I - 1) * w i + w i = Q ^ Fintype.card I * w i := by
    rw [← add_one_mul,Nat.sub_add_cancel hn.le]
  rw [he,he,← hmul,← add_assoc,← mul_add,add_comm (e i),mul_left_comm Q] at hs
  exact (Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hn) (Nat.add_right_cancel hs)).symm

omit [Fintype I] in
lemma zero_on_cycle (hc : reaches π) (he : ∀ i, w i + e i = Q * e (π i))
    {i : I} (hi : e i = 0) (j : I) : e j = 0 := by
  have h (n : ℕ) : e ((π ^ n) j) = 0 → e j = 0 := by
    induction n with
    | zero => exact id
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      intro hz
      have ha := he ((π ^ n) j)
      rw [hz,mul_zero] at ha
      exact ih (Nat.add_eq_zero_iff.mp ha).2
  obtain ⟨n,hn⟩ := hc j i
  exact h n (hn.symm ▸ hi)

variable {p d : ℕ} [Fact p.Prime] [NeZero d]

section

variable {K : Type} [Field K] [Fintype K] (f : K →+* Bar p)

/-- Translation by a generator tests divisibility without division in the residue field. -/
lemma teich_sum_zero {a : ℕ} (ha : ¬ Fintype.card K - 1 ∣ a) :
    (∑ x : K, teichLift p (f x) ^ a) = 0 := by
  obtain ⟨u,hu⟩ := IsCyclic.exists_generator (α := Kˣ)
  have ho : orderOf u = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu,Nat.card_eq_fintype_card,Fintype.card_units]
  have hn : teichLift p (f u.val) ^ a ≠ 1 := by
    intro h
    apply ha
    rw [← ho,orderOf_dvd_iff_pow_eq_one]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    apply f.injective
    apply teichLift_injective (p := p)
    rwa [map_pow,map_one,teichLift_pow,teichLift_one]
  by_contra hsum
  apply hn
  apply mul_right_cancel₀ hsum
  rw [one_mul,Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ u.val u.ne_zero) _ _ fun x => ?_
  rw [Equiv.mulLeft₀_apply,map_mul,teichLift_mul,mul_pow]

lemma teich_sum_multiple {b : ℕ} (hb : b ≠ 0) :
    (∑ x : K, teichLift p (f x) ^ ((Fintype.card K - 1) * b)) =
      (Fintype.card K : ℂ_[p]) - 1 := by
  have hn : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have h (x : K) : teichLift p (f x) ^ ((Fintype.card K - 1) * b) =
      1 - (if x = 0 then 1 else 0) := by
    by_cases hx : x = 0
    · rw [hx,map_zero,teichLift_zero,zero_pow (mul_ne_zero hn.ne' hb)]
      simp
    · rw [pow_mul,← teichLift_pow,← map_pow,FiniteField.pow_card_sub_one_eq_one x hx,
        map_one,teichLift_one,one_pow,ite_eq_right hx,sub_zero]
  simp_rw [h]
  simp [sum_sub_distrib]

end

/-- Parametrize the full affine cycle by a single finite field, including zero. -/
lemma affine_cycle_param [Nonempty I] (hc : reaches π) (o : I) (w : I → ℕ) :
    (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i) =
      ∑ y : Ext p (d * Fintype.card I) 1, teichLift p y.val ^ orbitExponent π (p^d) w o := by
  have hu : roundSet π o = univ := by
    refine eq_univ_of_forall fun i => ?_
    obtain ⟨n,rfl⟩ := hc o i
    induction n with
    | zero => exact round_start π o
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact round_stable π o _ ih
  have hlen := congrArg Finset.card hu
  rw [roundSet,card_image_of_injOn (round_inj π o),card_range,card_univ] at hlen
  refine Fintype.sum_equiv (atRow π hc o) _ _ fun x => ?_
  change (∏ i, teichLift p (x.val i) ^ w i) = teichLift p (x.val o) ^ _
  rw [← hu,roundSet,prod_image (round_inj π o),orbitExponent,← hlen,← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun n _ => ?_
  rw [← Equiv.Perm.coe_pow,step_pow π x.property,teichLift_pow,pow_mul p,pow_mul]

theorem affine_cycle_zero (hc : reaches π)
    (h : ¬ ∃ e : I → ℕ, ∀ i, w i + e i = p^d * e (π i)) :
    (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i) = 0 := by
  have hq := one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne d)
  rw [cycle_solution_iff π hc hq] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  let _ : Nonempty I := ⟨i⟩
  rw [affine_cycle_param π hc i]
  apply teich_sum_zero (FqSubfield p (d * Fintype.card I) 1).subtype
  rwa [std_card p (NeZero.pos (d * Fintype.card I)),pow_mul]

theorem affine_cycle_sum [Nonempty I] (hc : reaches π)
    (he : ∀ i, w i + e i = p^d * e (π i)) :
    (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i) =
      if ∀ i, e i = 0 then ((p^d : ℕ) : ℂ_[p]) ^ Fintype.card I
      else ((p^d : ℕ) : ℂ_[p]) ^ Fintype.card I - 1 := by
  split
  · rename_i hz
    have hw (i : I) : w i = 0 := by simpa only [hz,add_zero,mul_zero] using he i
    simp [hw,card_V]
  · rename_i hn
    obtain ⟨i,hi⟩ := not_forall.mp hn
    rw [affine_cycle_param π hc i,orbitExponent_eq π hc he]
    have h := teich_sum_multiple (FqSubfield p (d * Fintype.card I) 1).subtype hi
    rw [std_card p (NeZero.pos (d * Fintype.card I)),pow_mul,Nat.cast_pow] at h
    exact h

end GpFruit.Fiber
end
end

/- FiberAffineSign -/
section
noncomputable section
namespace GpFruit.Fiber

open Finset GpFruit.Silent Equiv.Perm
open scoped Classical BigOperators

variable {I : Type} [Fintype I] (π : Equiv.Perm I)

def cycleUnion (S : Finset (Cycles π)) : Finset I :=
  univ.filter fun i => cycleId π i ∈ S

lemma mem_cycleUnion (S : Finset (Cycles π)) (i : I) :
    i ∈ cycleUnion π S ↔ cycleId π i ∈ S := by
  simp [cycleUnion]

lemma cycleUnion_stable (S : Finset (Cycles π)) (i : I) :
    π i ∈ cycleUnion π S ↔ i ∈ cycleUnion π S := by
  rw [mem_cycleUnion,mem_cycleUnion,cycleId_step]

lemma cycleUnion_image (B : Finset I) (hb : ∀ i, π i ∈ B ↔ i ∈ B) :
    cycleUnion π (B.image (cycleId π)) = B := by
  ext i
  rw [mem_cycleUnion]
  refine ⟨fun h => ?_,fun h => mem_image_of_mem _ h⟩
  obtain ⟨j,hj,he⟩ := mem_image.mp h
  obtain ⟨n,rfl⟩ := (Quotient.exact he : π.SameCycle j i).exists_nat_pow_eq
  clear h he
  induction n with
  | zero => exact hj
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,hb]
    exact ih

lemma image_cycleUnion (S : Finset (Cycles π)) :
    (cycleUnion π S).image (cycleId π) = S := by
  ext z
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_cycleUnion π S i).mp hi
  · intro h
    obtain ⟨⟨i,hi⟩⟩ := cycle_nonempty π z
    exact mem_image.mpr ⟨i,(mem_cycleUnion π S i).mpr (hi.symm ▸ h),hi⟩

lemma card_cycleUnion (S : Finset (Cycles π)) :
    (cycleUnion π S).card = ∑ z ∈ S, Fintype.card (Rows π z) := by
  rw [cycleUnion,← sum_card_fiberwise_eq_card_filter]
  exact sum_congr rfl fun z _ => (Fintype.card_subtype (fun i => cycleId π i = z)).symm

variable [DecidableEq I]

/-- Extend the restriction to selected cycles by the identity on the other cycles. -/
def cycleMask (S : Finset (Cycles π)) : Equiv.Perm I :=
  ofSubtype (π.subtypePerm (p := fun i => i ∈ cycleUnion π S) (cycleUnion_stable π S))

lemma cycleMask_apply (S : Finset (Cycles π)) (i : I) :
    cycleMask π S i = if cycleId π i ∈ S then π i else i := by
  split
  · rename_i h
    exact ofSubtype_subtypePerm_of_mem (cycleUnion_stable π S) ((mem_cycleUnion π S i).mpr h)
  · rename_i h
    exact ofSubtype_subtypePerm_of_not_mem (cycleUnion_stable π S)
      (mt (mem_cycleUnion π S i).mp h)

lemma cycleMask_insert (S : Finset (Cycles π)) {i : I} (hi : cycleId π i ∉ S) :
    cycleMask π (insert (cycleId π i) S) = π.cycleOf i * cycleMask π S := by
  apply Equiv.ext
  intro j
  rw [cycleMask_apply,Equiv.Perm.mul_apply,cycleMask_apply]
  by_cases h : cycleId π j = cycleId π i
  · have hs : cycleId π j ∉ S := h.symm ▸ hi
    rw [ite_eq_left (mem_insert.mpr (Or.inl h)),ite_eq_right hs]
    exact (Quotient.exact h.symm : π.SameCycle i j).cycleOf_apply.symm
  · have hn : ¬ π.SameCycle i j := fun he => h (Quotient.sound he.symm)
    simp only [mem_insert,h,false_or]
    by_cases hs : cycleId π j ∈ S
    · rw [ite_eq_left hs,cycleOf_apply_of_not_sameCycle (mt sameCycle_apply_right.mp hn)]
    · rw [ite_eq_right hs,cycleOf_apply_of_not_sameCycle hn]

/-- The sign formula includes the singleton case where the support is empty. -/
lemma sign_one_cycle (i : I) :
    (sign (π.cycleOf i) : ℤ) = -(-1 : ℤ) ^ Fintype.card (Rows π (cycleId π i)) := by
  by_cases hi : π i = i
  · have hc : Fintype.card (Rows π (cycleId π i)) = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨i,rfl⟩,fun j => Subtype.ext ?_⟩
      exact (Quotient.exact j.property : π.SameCycle j.val i).eq_of_right hi
    rw [hc,(cycleOf_eq_one_iff π).mpr hi,Equiv.Perm.sign_one,Units.val_one,pow_one,neg_neg]
  have hc : (π.cycleOf i).support.card = Fintype.card (Rows π (cycleId π i)) := by
    rw [Fintype.card_subtype (fun j => cycleId π j = cycleId π i)]
    congr 1
    ext j
    rw [mem_support_cycleOf_iff' hi,mem_filter,and_iff_right (mem_univ _)]
    exact ⟨fun h => Quotient.sound h.symm,fun h => (Quotient.exact h : π.SameCycle j i).symm⟩
  rw [(isCycle_cycleOf π hi).sign,hc,Units.val_neg,Units.val_pow_eq_pow_val,
    Units.val_neg,Units.val_one]

lemma sign_cycleMask (S : Finset (Cycles π)) :
    (sign (cycleMask π S) : ℤ) = ∏ z ∈ S, -(-1 : ℤ) ^ Fintype.card (Rows π z) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : cycleMask π ∅ = 1 := Equiv.ext fun i => by simp [cycleMask_apply]
    rw [h,Equiv.Perm.sign_one,Units.val_one,prod_empty]
  | @insert z S hz ih =>
    obtain ⟨⟨i,rfl⟩⟩ := cycle_nonempty π z
    rw [cycleMask_insert π S hz,map_mul,Units.val_mul,sign_one_cycle,ih,prod_insert hz]

variable {R : Type*} [CommRing R]

lemma cycleMask_weight (q : R) (S : Finset (Cycles π)) :
    (-q) ^ (cycleUnion π S).card * ((sign (cycleMask π S) : ℤ) : R) =
      ∏ z ∈ S, -(q ^ Fintype.card (Rows π z)) := by
  rw [card_cycleUnion,sign_cycleMask,← prod_pow_eq_pow_sum,Int.cast_prod,← prod_mul_distrib]
  refine prod_congr rfl fun z _ => ?_
  rw [Int.cast_neg,Int.cast_pow,Int.cast_neg,Int.cast_one,mul_neg,← mul_pow,neg_mul_neg,mul_one]

lemma restriction_weight (q : R) (S : Finset (Cycles π)) :
    (-q) ^ (cycleUnion π S).card *
      ((sign (π.subtypePerm (p := fun i => i ∈ cycleUnion π S)
        (cycleUnion_stable π S)) : ℤ) : R) =
      ∏ z ∈ S, -(q ^ Fintype.card (Rows π z)) := by
  have h := cycleMask_weight π q S
  rwa [cycleMask,sign_ofSubtype] at h

lemma affine_global_sign :
    (-1 : R) ^ Fintype.card I * ((sign π : ℤ) : R) = ∏ _ : Cycles π, (-1 : R) := by
  have h : cycleMask π univ = π := Equiv.ext fun i => by simp [cycleMask_apply]
  have hu : cycleUnion π univ = univ := by ext i; simp [mem_cycleUnion]
  simpa only [h,hu,card_univ,one_pow] using cycleMask_weight π (1 : R) univ

end GpFruit.Fiber
end
end

/- FiberAffine -/
section
noncomputable section
namespace GpFruit.Fiber

open Finset GammaProg.RH GammaProg.RH.Toric GammaDwork
open Descent GpFruit.Silent
open scoped Classical BigOperators

variable {I : Type} [Fintype I] (π : Equiv.Perm I) {Q : ℕ} {w e : I → ℕ}
variable {p d : ℕ} [Fact p.Prime] [NeZero d]

def affineCycles : V π p d ≃ (∀ z : Cycles π, V (cyclePerm π z) p d) where
  toFun x z := ⟨fun i => x.val i.val,fun i => move π x i.val⟩
  invFun y := by
    let u (z : Cycles π) := (y z).val
    refine ⟨glue π u,fun i => ?_⟩
    let z := cycleId π i
    let j : Rows π z := ⟨i,rfl⟩
    exact (glue_on π u z (cyclePerm π z j)).trans (move _ (y z) j)
  left_inv x := rfl
  right_inv y := funext fun z => Subtype.ext (funext (glue_on π (fun t => (y t).val) z))

lemma affine_product (w : I → ℕ) :
    (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i) =
      ∏ z : Cycles π, ∑ x : V (cyclePerm π z) p d,
        ∏ i : Rows π z, teichLift p (x.val i) ^ w i.val := by
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (affineCycles π) _ _ fun x => ?_
  exact (Fintype.prod_fiberwise (cycleId π) (fun i => teichLift p (x.val i) ^ w i)).symm

omit [Fintype I] in
lemma solution_iff_cycles :
    (∃ e : I → ℕ, ∀ i, w i + e i = Q * e (π i)) ↔
      ∀ z : Cycles π, ∃ a : Rows π z → ℕ,
        ∀ i, w i.val + a i = Q * a (cyclePerm π z i) := by
  constructor
  · rintro ⟨e,he⟩ z
    exact ⟨fun i => e i.val,fun i => he i.val⟩
  intro h
  choose a ha using h
  refine ⟨glue π a,fun i => ?_⟩
  let z := cycleId π i
  let j : Rows π z := ⟨i,rfl⟩
  exact (ha z j).trans (congrArg (Q * ·) (glue_on π a z (cyclePerm π z j)).symm)

lemma affine_solution_unique (hQ : 1 < Q) {a : I → ℕ}
    (he : ∀ i, w i + e i = Q * e (π i)) (ha : ∀ i, w i + a i = Q * a (π i)) : e = a := by
  funext i
  let z := cycleId π i
  let j : Rows π z := ⟨i,rfl⟩
  have hn := one_lt_pow₀ hQ (Fintype.card_pos_iff.mpr (cycle_nonempty π z)).ne'
  have hs (b : I → ℕ) (hb : ∀ i, w i + b i = Q * b (π i)) :
      orbitExponent (cyclePerm π z) Q (fun k => w k.val) j =
        (Q ^ Fintype.card (Rows π z) - 1) * b i :=
    orbitExponent_eq (cyclePerm π z) (w := fun k => w k.val) (e := fun k => b k.val)
      (cycle_reaches π z) (fun k => hb k.val) j
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hn) ((hs e he).symm.trans (hs a ha))

/-- No diagonal input means that at least one cycle has zero character sum. -/
theorem affine_sum_zero (h : ¬ ∃ e : I → ℕ, ∀ i, w i + e i = p^d * e (π i)) :
    (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i) = 0 := by
  rw [affine_product]
  rw [solution_iff_cycles π] at h
  obtain ⟨z,hz⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ z) (affine_cycle_zero (cyclePerm π z)
    (w := fun i => w i.val) (cycle_reaches π z) hz)

/-- Exact affine sum, with the full field for each cycle on which the input vanishes. -/
theorem affine_sum (he : ∀ i, w i + e i = p^d * e (π i)) :
    (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i) =
      ∏ z : Cycles π, if ∀ i : Rows π z, e i.val = 0
        then ((p^d : ℕ) : ℂ_[p]) ^ Fintype.card (Rows π z)
        else ((p^d : ℕ) : ℂ_[p]) ^ Fintype.card (Rows π z) - 1 := by
  rw [affine_product]
  refine prod_congr rfl fun z _ => ?_
  let _ := cycle_nonempty π z
  exact affine_cycle_sum (cyclePerm π z) (w := fun i => w i.val) (e := fun i => e i.val)
    (cycle_reaches π z) (fun i => he i.val)

/-- The missing directions are stable and contain every zero of the input. -/
abbrev Missing (e : I → ℕ) :=
  {B : Finset I // (∀ i, π i ∈ B ↔ i ∈ B) ∧ ∀ i, e i = 0 → i ∈ B}

abbrev MissingCycles (e : I → ℕ) :=
  {S : Finset (Cycles π) // ∀ z, (∀ i : Rows π z, e i.val = 0) → z ∈ S}

def missingEquiv (he : ∀ i, w i + e i = Q * e (π i)) :
    MissingCycles π e ≃ Missing π e where
  toFun S := ⟨cycleUnion π S.val,cycleUnion_stable π S.val,by
    intro i hi
    apply (mem_cycleUnion π S.val i).mpr
    apply S.property
    let z := cycleId π i
    exact zero_on_cycle (cyclePerm π z) (w := fun j => w j.val) (e := fun j => e j.val)
      (cycle_reaches π z) (fun j => he j.val) (i := ⟨i,rfl⟩) hi⟩
  invFun B := ⟨B.val.image (cycleId π),by
    intro z hz
    obtain ⟨j⟩ := cycle_nonempty π z
    exact mem_image.mpr ⟨j.val,B.property.2 j.val (hz j),j.property⟩⟩
  left_inv S := Subtype.ext (image_cycleUnion π S.val)
  right_inv B := Subtype.ext (cycleUnion_image π B.val B.property.1)

variable {R : Type*} [CommRing R]

private lemma sum_required {J : Type} [Fintype J] [DecidableEq J]
    (Z : J → Prop) [DecidablePred Z] (f : J → R) :
    (∑ S : {S : Finset J // ∀ j, Z j → j ∈ S}, ∏ j ∈ S.val, f j) =
      ∏ j, (f j + if Z j then 0 else 1) := by
  let P (S : Finset J) := ∀ j, Z j → j ∈ S
  have h : (∑ S ∈ univ.filter P, ∏ j ∈ S, f j) =
      ∑ S : {S : Finset J // ∀ j, Z j → j ∈ S}, ∏ j ∈ S.val, f j :=
    Finset.sum_subtype (univ.filter P) (p := P) (by simp) (fun S => ∏ j ∈ S, f j)
  rw [Fintype.prod_add,← h,Finset.sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases hs : P S
  · have hp : (∏ j ∈ Sᶜ, if Z j then (0 : R) else 1) = 1 :=
      prod_eq_one fun j hj => ite_eq_right (fun hz => mem_compl.mp hj (hs j hz))
    rw [ite_eq_left hs,hp,mul_one]
  · obtain ⟨j,hj⟩ := not_forall.mp hs
    obtain ⟨hz,hn⟩ := not_imp.mp hj
    have hp : (∏ j ∈ Sᶜ, if Z j then (0 : R) else 1) = 0 :=
      prod_eq_zero (mem_compl.mpr hn) (ite_eq_left hz)
    rw [ite_eq_right hs,hp,mul_zero]

variable [DecidableEq I]

omit [Fintype I] in
lemma stable_iff_image (B : Finset I) :
    (∀ i, π i ∈ B ↔ i ∈ B) ↔ B.image π = B := by
  constructor
  · intro h
    exact eq_of_subset_of_card_le (image_subset_iff.mpr fun i hi => (h i).mpr hi)
      (card_image_of_injective _ π.injective).ge
  intro h
  exact forward_set π (image_subset_iff.mp h.le)

set_option maxHeartbeats 1200000 in
/-- Cycle expansion of the exterior sign, valid over any commutative ring. -/
theorem alternating_product (q : R) (he : ∀ i, w i + e i = Q * e (π i)) :
    (∑ B : Missing π e, (-q) ^ B.val.card *
      ((Equiv.Perm.sign (π.subtypePerm (p := fun i => i ∈ B.val) B.property.1) : ℤ) : R)) =
      (-1 : R) ^ Fintype.card I * ((Equiv.Perm.sign π : ℤ) : R) *
        ∏ z : Cycles π, if ∀ i : Rows π z, e i.val = 0
          then q ^ Fintype.card (Rows π z) else q ^ Fintype.card (Rows π z) - 1 := by
  let f (z : Cycles π) := -(q ^ Fintype.card (Rows π z))
  let Z (z : Cycles π) := ∀ i : Rows π z, e i.val = 0
  calc
    _ = ∑ S : MissingCycles π e, ∏ z ∈ S.val, f z := by
      symm
      refine Fintype.sum_equiv (missingEquiv π he) _ _ fun S => ?_
      exact (restriction_weight π q S.val).symm
    _ = ∏ z, (f z + if Z z then 0 else 1) := sum_required Z f
    _ = _ := by
      rw [affine_global_sign,← prod_mul_distrib]
      refine prod_congr rfl fun z _ => ?_
      dsimp only [f,Z]
      split_ifs
      · rw [add_zero,neg_one_mul]
      · rw [neg_one_mul,neg_sub,sub_eq_add_neg,add_comm]

/-- The alternating trace of missing directions is the signed affine fixed point sum. -/
theorem affine_alternating (he : ∀ i, w i + e i = p^d * e (π i)) :
    (∑ B : Missing π e, (-((p^d : ℕ) : ℂ_[p])) ^ B.val.card *
      ((Equiv.Perm.sign (π.subtypePerm (p := fun i => i ∈ B.val) B.property.1) : ℤ) : ℂ_[p])) =
      (-1 : ℂ_[p]) ^ Fintype.card I * ((Equiv.Perm.sign π : ℤ) : ℂ_[p]) *
        (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i) := by
  rw [affine_sum π he]
  exact alternating_product π _ he

end GpFruit.Fiber
end
end

/- FiberAffineColumns -/
section
noncomputable section
namespace GpFruit.Fiber

open Finset GpFruit.Silent
open scoped Classical BigOperators

variable {J : Type} [Fintype J] (τ : Equiv.Perm J) {Q : ℕ} {a : J → ℕ}

/-- A column layer can only select complete cycles of maximal digits. -/
abbrev ColumnLayer (Q : ℕ) (a : J → ℕ) :=
  {I : Finset J // (∀ j, τ j ∈ I ↔ j ∈ I) ∧ ∀ j ∈ I, a j = Q - 1}

def fullCycles (Q : ℕ) (a : J → ℕ) : Finset (Cycles τ) :=
  univ.filter fun z => ∀ j : Rows τ z, a j.val = Q - 1

def NoFull (Q : ℕ) (a : J → ℕ) : Prop :=
  ¬ ∃ z : Cycles τ, ∀ j : Rows τ z, a j.val = Q - 1

lemma noFull_iff_empty : NoFull τ Q a ↔ fullCycles τ Q a = ∅ := by
  simp only [NoFull,fullCycles,← not_nonempty_iff_eq_empty,Finset.Nonempty,
    mem_filter,mem_univ,true_and]

lemma noFull_iff_iterate :
    NoFull τ Q a ↔ ∀ j, ∃ n : ℕ, a ((τ ^ n) j) ≠ Q - 1 := by
  constructor
  · intro h j
    by_contra! hn
    refine h ⟨cycleId τ j,fun i => ?_⟩
    obtain ⟨n,he⟩ := (Quotient.exact i.property.symm : τ.SameCycle j i.val).exists_nat_pow_eq
    rw [← he,hn]
  · rintro h ⟨z,hz⟩
    obtain ⟨i⟩ := cycle_nonempty τ z
    obtain ⟨n,hn⟩ := h i.val
    have he : cycleId τ ((τ ^ n) i.val) = cycleId τ i.val :=
      Quotient.sound (Equiv.Perm.SameCycle.refl τ i.val).pow_left
    exact hn (hz ⟨_,he.trans i.property⟩)

def columnEquiv (Q : ℕ) (a : J → ℕ) :
    {S : Finset (Cycles τ) // S ⊆ fullCycles τ Q a} ≃ ColumnLayer τ Q a where
  toFun S := ⟨cycleUnion τ S.val,cycleUnion_stable τ S.val,by
    intro j hj
    have hz := S.property ((mem_cycleUnion τ S.val j).mp hj)
    exact (mem_filter.mp hz).2 ⟨j,rfl⟩⟩
  invFun I := ⟨I.val.image (cycleId τ),by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _,fun j => I.property.2 j.val ?_⟩
    rw [← cycleUnion_image τ I.val I.property.1,mem_cycleUnion,j.property]
    exact hz⟩
  left_inv S := Subtype.ext (image_cycleUnion τ S.val)
  right_inv I := Subtype.ext (cycleUnion_image τ I.val I.property.1)

variable {R : Type} [CommRing R] [DecidableEq J]

set_option maxHeartbeats 1200000 in
theorem column_cancel (Q : ℕ) (a : J → ℕ) :
    (∑ I : ColumnLayer τ Q a, (-1 : R) ^ I.val.card *
      ((Equiv.Perm.sign (τ.subtypePerm (p := fun j => j ∈ I.val) I.property.1) : ℤ) : R)) =
      if NoFull τ Q a then (1 : R) else 0 := by
  calc
    _ = ∑ S : {S : Finset (Cycles τ) // S ⊆ fullCycles τ Q a},
        ∏ _ ∈ S.val, (-1 : R) := by
      symm
      refine Fintype.sum_equiv (columnEquiv τ Q a) _ _ fun S => ?_
      have h := (restriction_weight τ (1 : R) S.val).symm
      simp only [one_pow] at h
      exact h
    _ = ∑ S ∈ (fullCycles τ Q a).powerset, ∏ _ ∈ S, (-1 : R) :=
      (Finset.sum_subtype (fullCycles τ Q a).powerset (p := fun S => S ⊆ fullCycles τ Q a)
        (F := inferInstance) (fun _ => mem_powerset) (fun S => ∏ _ ∈ S, (-1 : R))).symm
    _ = ∏ _ ∈ fullCycles τ Q a, (1 + (-1 : R)) :=
      (Finset.prod_one_add (f := fun _ => (-1 : R)) _).symm
    _ = _ := by
      split
      · rename_i h
        rw [(noFull_iff_empty τ).mp h,prod_empty]
      · rename_i h
        obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr (mt (noFull_iff_empty τ).mpr h)
        exact prod_eq_zero hz (add_neg_cancel _)

def columnWeight (β : J → R) (I : ColumnLayer τ Q a) : R :=
  (-1 : R) ^ I.val.card *
    ((Equiv.Perm.sign (τ.subtypePerm (p := fun j => j ∈ I.val) I.property.1) : ℤ) : R) *
    ∏ j ∈ I.valᶜ, β j ^ a j

variable [IsDomain R] {β : J → R}

omit [Fintype J] in
/-- The product over selected columns is trivial, even for nontrivial Frobenius cycles. -/
theorem beta_selected (hQ : 1 ≤ Q) (hβ : ∀ j, β (τ j) = β j ^ Q) (hb : ∀ j, β j ≠ 0)
    (I : ColumnLayer τ Q a) : (∏ j ∈ I.val, β j ^ a j) = 1 := by
  have hn : (∏ j ∈ I.val, β j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hb j
  apply mul_right_cancel₀ hn
  rw [one_mul,← prod_mul_distrib]
  calc
    _ = ∏ j ∈ I.val, β (τ j) := by
      refine prod_congr rfl fun j hj => ?_
      rw [I.property.2 j hj,← pow_succ,Nat.sub_add_cancel hQ,hβ]
    _ = ∏ j ∈ I.val, β j := by
      rw [← prod_image (f := β) (s := I.val) τ.injective.injOn,
        (stable_iff_image τ I.val).mp I.property.1]

theorem beta_complement (hQ : 1 ≤ Q) (hβ : ∀ j, β (τ j) = β j ^ Q) (hb : ∀ j, β j ≠ 0)
    (I : ColumnLayer τ Q a) : (∏ j ∈ I.valᶜ, β j ^ a j) = Word.betaWeight β a := by
  have h := prod_mul_prod_compl I.val (fun j => β j ^ a j)
  rw [beta_selected τ hQ hβ hb I,one_mul] at h
  exact h

omit [DecidableEq J] in
theorem beta_carry (hβ : ∀ j, β (τ j) = β j ^ Q) (hb : ∀ j, β j ≠ 0)
    {h c : J → ℕ} (hc : ∀ j, h j + c j = Q * c (τ j) + a j) :
    Word.betaWeight β a = Word.betaWeight β h := by
  have hn : (∏ j, β j ^ c j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hb j)
  have hp : (∏ j, β j ^ h j * β j ^ c j) = ∏ j, β j ^ a j * β (τ j) ^ c (τ j) := by
    refine prod_congr rfl fun j _ => ?_
    rw [← pow_add,hc,add_comm,pow_add,hβ,pow_mul]
  rw [prod_mul_distrib,prod_mul_distrib,Equiv.prod_comp τ (fun j => β j ^ c j)] at hp
  exact (mul_right_cancel₀ hn hp).symm

theorem weighted_column_cancel (a : J → ℕ) (hQ : 1 ≤ Q)
    (hβ : ∀ j, β (τ j) = β j ^ Q) (hb : ∀ j, β j ≠ 0) :
    (∑ I : ColumnLayer τ Q a, columnWeight τ β I) =
      if NoFull τ Q a then Word.betaWeight β a else 0 := by
  simp_rw [columnWeight,beta_complement τ hQ hβ hb]
  rw [← sum_mul,column_cancel]
  split
  · exact one_mul _
  · exact zero_mul _

open GammaProg.RH GammaProg.RH.Toric GammaDwork Descent

variable {Y : Type} [Fintype Y] [DecidableEq Y] (π : Equiv.Perm Y) {w e : Y → ℕ}
variable {p d : ℕ} [Fact p.Prime] [NeZero d]

def missingWeight (q : R) (M : Missing π e) : R :=
  (-q) ^ M.val.card *
    ((Equiv.Perm.sign (π.subtypePerm (p := fun i => i ∈ M.val) M.property.1) : ℤ) : R)

/-- Column layers and affine missing directions for one diagonal input. -/
theorem unified_missing_trace (a : J → ℕ) {b : J → ℂ_[p]}
    (hβ : ∀ j, b (τ j) = b j ^ (p^d)) (hb : ∀ j, b j ≠ 0)
    (he : ∀ i, w i + e i = p^d * e (π i)) :
    (∑ I : ColumnLayer τ (p^d) a, ∑ M : Missing π e,
      columnWeight τ b I * missingWeight π ((p^d : ℕ) : ℂ_[p]) M) =
      if NoFull τ (p^d) a then Word.betaWeight b a *
        ((-1 : ℂ_[p]) ^ Fintype.card Y * ((Equiv.Perm.sign π : ℤ) : ℂ_[p]) *
          (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i))
      else 0 := by
  have hq : 1 ≤ p^d := pow_pos (Fact.out : p.Prime).pos _
  rw [← Fintype.sum_mul_sum,weighted_column_cancel τ a hq hβ hb]
  unfold missingWeight
  rw [affine_alternating π he]
  split
  · rfl
  · exact zero_mul _

/-- Sum the layer and exterior weights if the monomial has a diagonal input. -/
def directTrace (d : ℕ) (a : J → ℕ) (b : J → ℂ_[p]) (w : Y → ℕ) : ℂ_[p] :=
  if h : ∃ e : Y → ℕ, ∀ i, w i + e i = p^d * e (π i) then
    ∑ I : ColumnLayer τ (p^d) a, ∑ M : Missing π h.choose,
      columnWeight τ b I * missingWeight π ((p^d : ℕ) : ℂ_[p]) M
  else 0

theorem direct_trace (a : J → ℕ) (w : Y → ℕ) {b : J → ℂ_[p]}
    (hβ : ∀ j, b (τ j) = b j ^ (p^d)) (hb : ∀ j, b j ≠ 0) :
    directTrace τ π d a b w =
      if NoFull τ (p^d) a then Word.betaWeight b a *
        ((-1 : ℂ_[p]) ^ Fintype.card Y * ((Equiv.Perm.sign π : ℤ) : ℂ_[p]) *
          (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i))
      else 0 := by
  rw [directTrace]
  split
  · rename_i h
    exact unified_missing_trace τ π a hβ hb h.choose_spec
  · rename_i h
    simp [affine_sum_zero π h]

theorem direct_trace_teich (a : J → ℕ) (w : Y → ℕ) {b : J → Bar p}
    (hβ : invariant τ (p^d) b) (hb : ∀ j, b j ≠ 0) :
    directTrace τ π d a (fun j => teichLift p (b j)) w =
      if NoFull τ (p^d) a then teichLift p (Word.betaWeight b a) *
        ((-1 : ℂ_[p]) ^ Fintype.card Y * ((Equiv.Perm.sign π : ℤ) : ℂ_[p]) *
          (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i))
      else 0 := by
  have ht (j : J) : teichLift p (b (τ j)) = teichLift p (b j) ^ (p^d) := by
    rw [hβ j,teichLift_pow]
  have hn (j : J) : teichLift p (b j) ≠ 0 := fun h => hb j (teichLift_eq_zero_iff.mp h)
  rw [direct_trace τ π a w (b := fun j => teichLift p (b j)) ht hn]
  simp only [Word.betaWeight,teichLift_prod,teichLift_pow]

end GpFruit.Fiber
end
end

/- SilentMonomialLattice -/
section
noncomputable section
namespace GpFruit.Silent

open Finset GammaProg.RH GammaProg.RH.Toric
open GammaDwork Descent Fibre
open scoped Classical BigOperators

variable {p d : ℕ} [Fact p.Prime]

namespace Monomial

variable {I J : Type} (π : Equiv.Perm I) (col : I → J) (q : ℕ)

/- The inverse permutation of basis vectors pulls an exponent back along π.
   The second summand consists of whole columns. -/
def relation : ((I → ℤ) × (J → ℤ)) →ₗ[ℤ] (I → ℤ) where
  toFun v i := (q : ℤ) * v.1 (π i) - v.1 i + v.2 (col i)
  map_add' v u := by
    funext i
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring
  map_smul' a v := by
    funext i
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

abbrev Classes := (I → ℤ) ⧸ (relation π col q).range

abbrev project : (I → ℤ) →ₗ[ℤ] Classes π col q := (relation π col q).range.mkQ

theorem project_zero (m : I → ℤ) :
    project π col q m = 0 ↔ ∃ (e : I → ℤ) (h : J → ℤ),
      ∀ i, m i = (q : ℤ) * e (π i) - e i + h (col i) := by
  have he : project π col q m = 0 ↔ ∃ v, relation π col q v = m :=
    Submodule.Quotient.mk_eq_zero _
  rw [he]
  constructor
  · rintro ⟨⟨e,h⟩,rfl⟩
    exact ⟨e,h,fun _ => rfl⟩
  rintro ⟨e,h,hm⟩
  exact ⟨(e,h),(funext hm).symm⟩

theorem project_column (h : J → ℤ) : project π col q (h ∘ col) = 0 :=
  (project_zero π col q _).mpr ⟨0,h,fun i => by simp⟩

theorem project_shift (m : I → ℤ) :
    q • project π col q (m ∘ π) = project π col q m := by
  rw [← sub_eq_zero,← map_nsmul,← map_sub]
  refine (project_zero π col q _).mpr ⟨m,0,fun i => ?_⟩
  simp [nsmul_eq_mul]

theorem project_iterate (m : I → ℤ) (n : ℕ) :
    q^n • project π col q (fun i => m ((π ^ n) i)) = project π col q m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ π,mul_smul]
    exact (congrArg (fun x : Classes π col q => q^n • x)
      (project_shift π col q (fun i => m ((π ^ n) i)))).trans ih

variable [Fintype I]

omit [Fact p.Prime] [Fintype I] in
theorem project_period (u : Classes π col (p^d)) :
    p^(d * orderOf π) • u = u := by
  obtain ⟨m,rfl⟩ := (show Function.Surjective (project π col (p^d)) from
    Submodule.Quotient.mk_surjective _) u
  have he := project_iterate π col (p^d) m (orderOf π)
  rw [pow_orderOf_eq_one] at he
  rw [pow_mul]
  exact he

theorem finite_classes (hd : 1 ≤ d) : Finite (Classes π col (p^d)) := by
  apply Module.finite_of_fg_torsion
  apply isAddTorsion_iff_isTorsion_int.mp
  intro u
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  have hk : 0 < d * orderOf π := Nat.mul_pos hd (orderOf_pos _)
  have hq := one_lt_pow₀ (Fact.out : p.Prime).one_lt hk.ne'
  refine ⟨p^(d * orderOf π) - 1,Nat.sub_pos_of_lt hq,?_⟩
  suffices he : (p^(d * orderOf π) - 1) • u + u = 0 + u from add_right_cancel he
  rw [← succ_nsmul,Nat.sub_add_cancel hq.le,project_period,zero_add]

/- A nonzero class gives a scalar on every coordinate. The relations force
   these scalars to be twisted and their product in each column to be one. -/
theorem separating_character (hd : 1 ≤ d) (m : I → ℤ)
    (hm : project π col (p^d) m ≠ 0) :
    ∃ z : AddChar (I → ℤ) (Bar p),
      (∀ i, z (singleZ (π i)) = z (singleZ i) ^ (p^d)) ∧
      (∀ h : J → ℤ, z (h ∘ col) = 1) ∧ teichLift p (z m) ≠ 1 := by
  let _ := finite_classes (p := p) π col hd
  obtain ⟨ψ,hψ⟩ := AddChar.exists_apply_ne_zero.mpr hm
  obtain ⟨ι⟩ := PhasePath.cp_equiv p
  obtain ⟨χ,rfl⟩ := charComplex_surj ι (Nat.mul_pos hd (orderOf_pos π))
    (project_period (p := p) π col) ψ
  let P := project π col (p^d)
  let z := χ.compAddMonoidHom P.toAddMonoidHom
  refine ⟨z,?_,?_,?_⟩
  · intro i
    have he : singleZ (π i) ∘ π = singleZ i := by
      funext k
      simp [singleZ,Pi.single_apply,π.injective.eq_iff]
    have hu := project_shift π col (p^d) (singleZ (π i))
    rw [he] at hu
    change χ (P (singleZ (π i))) = χ (P (singleZ i)) ^ (p^d)
    rw [← AddChar.map_nsmul_eq_pow]
    exact congrArg χ hu.symm
  · intro h
    change χ (project π col (p^d) (h ∘ col)) = 1
    rw [project_column,AddChar.map_zero_eq_one]
  intro he
  apply hψ
  change ι (teichLift p (z m)) = 1
  rw [he,map_one]

end Monomial

variable {A J : Type} [Fintype A] [Fintype J]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J)

def MonomialCloses (q : ℕ) (w : A → J → ℕ) : Prop :=
  ∃ (e : A → J → ℤ) (h : J → ℤ),
    ∀ i j, (w i j : ℤ) = (q : ℤ) * e (σ i) (τ j) - e i j + h j

omit [Fintype A] [Fintype J] in
theorem monomial_closes_iff (q : ℕ) (w : A → J → ℕ) :
    MonomialCloses σ τ q w ↔
      Monomial.project (Equiv.prodCongr σ τ) Prod.snd q
        (fun ij => (w ij.1 ij.2 : ℤ)) = 0 := by
  rw [Monomial.project_zero]
  constructor
  · rintro ⟨e,h,he⟩
    exact ⟨fun ij => e ij.1 ij.2,h,fun ij => he ij.1 ij.2⟩
  rintro ⟨e,h,he⟩
  exact ⟨fun i j => e (i,j),h,fun i j => he (i,j)⟩

theorem monomial_separator (hd : 1 ≤ d) (w : A → J → ℕ)
    (hn : ¬ MonomialCloses σ τ (p^d) w) :
    ∃ t : Pts σ τ d (fun _ => (1 : Bar p)),
      (∏ i, ∏ j, teichLift p (t.val i j) ^ w i j) ≠ 1 := by
  let m (ij : A × J) : ℤ := w ij.1 ij.2
  obtain ⟨z,hz,hcol,hm⟩ := Monomial.separating_character (p := p) (Equiv.prodCongr σ τ)
    Prod.snd hd m (mt (monomial_closes_iff σ τ (p^d) w).mpr hn)
  let t (i : A) (j : J) := z (singleZ (i,j))
  have ht (j : J) : (∏ i, t i j) = 1 := by
    have he : (∑ i : A, singleZ (i,j)) = (singleZ j) ∘ (Prod.snd : A × J → J) := by
      funext ij
      rcases ij with ⟨k,l⟩
      simp [singleZ,Pi.single_apply,Finset.sum_apply,ite_and]
    unfold t
    rw [← basis_sum,he,hcol]
  refine ⟨⟨t,⟨fun i j => hz (i,j),ht⟩⟩,?_⟩
  change (∏ i, ∏ j, teichLift p (z (singleZ (i,j))) ^ w i j) ≠ 1
  rw [char_expansion z m,Fintype.prod_prod_type] at hm
  simpa only [m,zpow_natCast,teichLift_prod,teichLift_pow] using hm

end GpFruit.Silent
end
end

/- SilentMonomial -/
section
noncomputable section
namespace GpFruit.Silent

open Finset GammaProg.RH GammaProg.RH.Toric
open GammaDwork Descent Fibre
open scoped Classical BigOperators

variable {p d : ℕ} [Fact p.Prime]

variable {A J : Type} [Fintype A] [Fintype J]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J)
variable {β : J → Bar p}

/- Multiplication by a point of the unit fibre preserves every fibre. -/
def monomialTranslation [NeZero d] (β : J → Bar p)
    (t : Pts σ τ d (fun _ => (1 : Bar p))) : Equiv.Perm (Pts σ τ d β) := by
  let f (x : Pts σ τ d β) : Pts σ τ d β :=
    ⟨fun i j => x.val i j * t.val i j,by
      constructor
      · intro i j
        dsimp only
        rw [x.property.move,t.property.move,mul_pow]
      intro j
      rw [prod_mul_distrib,x.property.prod,t.property.prod,mul_one]⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,rfl⟩)
  intro x y he
  apply Subtype.ext
  funext i j
  exact mul_right_cancel₀ (t.property.nz σ τ (fun _ => one_ne_zero) i j)
    (congrFun (congrFun (congrArg Subtype.val he) i) j)

/- Closed exponents telescope on each point. The twist on the right hand
   side of the closing equation uses the successor indices in both slots. -/
theorem monomial_at (hb : ∀ j, β j ≠ 0)
    (w : A → J → ℕ) (e : A → J → ℤ) (h : J → ℤ)
    (hw : ∀ i j, (w i j : ℤ) = ((p^d : ℕ) : ℤ) * e (σ i) (τ j) - e i j + h j)
    (x : Pts σ τ d β) :
    (∏ i, ∏ j, teichLift p (x.val i j) ^ w i j) =
      ∏ j, teichLift p (β j) ^ h j := by
  let u (i : A) (j : J) := teichLift p (x.val i j)
  let f (i : A) (j : J) := u i j ^ e i j
  have hu (i j) : u i j ≠ 0 := mt teichLift_eq_zero_iff.mp (x.property.nz σ τ hb i j)
  have hturn (i j) : u (σ i) (τ j) = u i j ^ (p^d) := by
    unfold u
    rw [x.property.move,teichLift_pow]
  have hterm (i j) :
      u i j ^ w i j = f (σ i) (τ j) / f i j * u i j ^ h j := by
    unfold f
    rw [← zpow_natCast,hw i j,zpow_add₀ (hu i j),zpow_sub₀ (hu i j),
      zpow_mul,zpow_natCast,hturn]
  have hperm : (∏ i, ∏ j, f (σ i) (τ j)) = ∏ i, ∏ j, f i j := by
    rw [← Equiv.prod_comp σ (fun i => ∏ j, f i j)]
    exact prod_congr rfl fun i _ => Equiv.prod_comp τ (f (σ i))
  have hn : (∏ i, ∏ j, f i j) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ =>
      zpow_ne_zero _ (hu i j)
  change (∏ i, ∏ j, u i j ^ w i j) = _
  simp only [hterm,prod_mul_distrib,prod_div_distrib,hperm,div_self hn,one_mul]
  rw [prod_comm]
  refine prod_congr rfl fun j _ => ?_
  unfold u
  rw [prod_zpow,← teichLift_prod,x.property.prod]

variable [NeZero d]

theorem sum_monomial_of_closure (hb : ∀ j, β j ≠ 0)
    (w : A → J → ℕ) (e : A → J → ℤ) (h : J → ℤ)
    (hw : ∀ i j, (w i j : ℤ) = ((p^d : ℕ) : ℤ) * e (σ i) (τ j) - e i j + h j) :
    (∑ x : Pts σ τ d β, ∏ i, ∏ j, teichLift p (x.val i j) ^ w i j) =
      (Fintype.card (Pts σ τ d β) : ℂ_[p]) * ∏ j, teichLift p (β j) ^ h j := by
  simp only [monomial_at σ τ hb w e h hw,sum_const,card_univ,nsmul_eq_mul]

theorem sum_monomial_of_no_closure (β : J → Bar p) (w : A → J → ℕ)
    (hn : ¬ ∃ (e : A → J → ℤ) (h : J → ℤ),
      ∀ i j, (w i j : ℤ) = ((p^d : ℕ) : ℤ) * e (σ i) (τ j) - e i j + h j) :
    (∑ x : Pts σ τ d β, ∏ i, ∏ j, teichLift p (x.val i j) ^ w i j) = 0 := by
  obtain ⟨t,ht⟩ := monomial_separator (p := p) σ τ (NeZero.pos d) w hn
  let T := monomialTranslation σ τ β t
  let F (x : Pts σ τ d β) := ∏ i, ∏ j, teichLift p (x.val i j) ^ w i j
  let a := ∏ i, ∏ j, teichLift p (t.val i j) ^ w i j
  have hs : (∑ x, F x) = (∑ x, F x) * a := by
    rw [sum_mul]
    refine (Equiv.sum_comp T F).symm.trans (sum_congr rfl fun x _ => ?_)
    change (∏ i, ∏ j, teichLift p (x.val i j * t.val i j) ^ w i j) = F x * a
    simp only [teichLift_mul,mul_pow,prod_mul_distrib,F,a]
  have he : (∑ x, F x) * (a - 1) = 0 := by rw [mul_sub,mul_one,← hs,sub_self]
  exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr ht)

/- A single formula for use when a diagonal representative has not yet
   been chosen. Any specified closing pair can be used in the first branch. -/
theorem sum_monomial (hb : ∀ j, β j ≠ 0) (w : A → J → ℕ) :
    (∑ x : Pts σ τ d β, ∏ i, ∏ j, teichLift p (x.val i j) ^ w i j) =
      if hw : MonomialCloses σ τ (p^d) w then
        (Fintype.card (Pts σ τ d β) : ℂ_[p]) *
          ∏ j, teichLift p (β j) ^ hw.choose_spec.choose j
      else 0 := by
  split
  · next hw =>
      exact sum_monomial_of_closure σ τ hb w hw.choose hw.choose_spec.choose
        hw.choose_spec.choose_spec
  next hn => exact sum_monomial_of_no_closure σ τ β w hn

theorem sum_monomial_ne_zero_iff [Nonempty A] (hβ : invariant τ (p^d) β)
    (hb : ∀ j, β j ≠ 0) (w : A → J → ℕ) :
    (∑ x : Pts σ τ d β, ∏ i, ∏ j, teichLift p (x.val i j) ^ w i j) ≠ 0 ↔
      MonomialCloses σ τ (p^d) w := by
  constructor
  · intro hn
    by_contra hw
    exact hn (sum_monomial_of_no_closure σ τ β w hw)
  rintro ⟨e,h,hw⟩
  rw [sum_monomial_of_closure σ τ hb w e h hw]
  have hp := points_ex σ τ (Classical.arbitrary A) (NeZero.pos d) hβ hb
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hp).ne')
    (prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (mt teichLift_eq_zero_iff.mp (hb j)))

theorem column_factor_unique [Nonempty A] (hβ : invariant τ (p^d) β)
    (hb : ∀ j, β j ≠ 0) (w : A → J → ℕ)
    (e e' : A → J → ℤ) (h h' : J → ℤ)
    (hw : ∀ i j, (w i j : ℤ) = ((p^d : ℕ) : ℤ) * e (σ i) (τ j) - e i j + h j)
    (hw' : ∀ i j, (w i j : ℤ) = ((p^d : ℕ) : ℤ) * e' (σ i) (τ j) - e' i j + h' j) :
    (∏ j, teichLift p (β j) ^ h j) = ∏ j, teichLift p (β j) ^ h' j := by
  obtain ⟨x⟩ := points_ex σ τ (Classical.arbitrary A) (NeZero.pos d) hβ hb
  exact (monomial_at σ τ hb w e h hw x).symm.trans (monomial_at σ τ hb w e' h' hw' x)

omit [Fintype A] [Fintype J] in
theorem closure_cast (q : ℕ) (w e : A → J → ℕ) (h : J → ℕ)
    (hw : ∀ i j, w i j + e i j = q * e (σ i) (τ j) + h j) (i : A) (j : J) :
    (w i j : ℤ) = (q : ℤ) * e (σ i) (τ j) - e i j + h j := by
  have he := congrArg (fun n : ℕ => (n : ℤ)) (hw i j)
  simp only [Nat.cast_add,Nat.cast_mul] at he
  omega

/- Subtract each column minimum. The minimum in the successor column
   is attained, so the new common exponent is nonnegative as well. -/
omit [Fintype J] in
theorem monomial_closes_nat_iff [Nonempty A] (q : ℕ) (w : A → J → ℕ) :
    MonomialCloses σ τ q w ↔ ∃ (e : A → J → ℕ) (h : J → ℕ),
      (∀ j, ∃ i, e i j = 0) ∧ ∀ i j, w i j + e i j = q * e (σ i) (τ j) + h j := by
  constructor
  · rintro ⟨e,h,hw⟩
    have hmin (j : J) : ∃ i, ∀ k, e i j ≤ e k j := by
      obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => e i j) univ_nonempty
      exact ⟨i,fun k => hi k (mem_univ _)⟩
    choose b hb using hmin
    let E (i : A) (j : J) := e i j - e (b j) j
    let H (j : J) := h j + (q : ℤ) * e (b (τ j)) (τ j) - e (b j) j
    have hE (i j) : 0 ≤ E i j := sub_nonneg.mpr (hb j i)
    have hz (j) : E (b j) j = 0 := sub_self _
    have he (i j) : (w i j : ℤ) + E i j = (q : ℤ) * E (σ i) (τ j) + H j := by
      unfold E H
      rw [hw]
      ring
    have hH (j) : 0 ≤ H j := by
      have hu := he (σ.symm (b (τ j))) j
      rw [Equiv.apply_symm_apply,hz,mul_zero,zero_add] at hu
      rw [← hu]
      exact add_nonneg (Nat.cast_nonneg _) (hE _ _)
    refine ⟨fun i j => (E i j).toNat,fun j => (H j).toNat,?_,?_⟩
    · exact fun j => ⟨b j,by simp [hz]⟩
    intro i j
    apply Nat.cast_injective (R := ℤ)
    simp only [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg (hE _ _),
      Int.toNat_of_nonneg (hH _)]
    exact he i j
  rintro ⟨e,h,_,hw⟩
  exact ⟨fun i j => e i j,fun j => h j,closure_cast σ τ q w e h hw⟩

theorem sum_monomial_of_nat_closure (hb : ∀ j, β j ≠ 0)
    (w e : A → J → ℕ) (h : J → ℕ)
    (hw : ∀ i j, w i j + e i j = p^d * e (σ i) (τ j) + h j) :
    (∑ x : Pts σ τ d β, ∏ i, ∏ j, teichLift p (x.val i j) ^ w i j) =
      (Fintype.card (Pts σ τ d β) : ℂ_[p]) * ∏ j, teichLift p (β j) ^ h j := by
  simpa only [zpow_natCast] using sum_monomial_of_closure σ τ hb w
    (fun i j => e i j) (fun j => h j) (closure_cast σ τ (p^d) w e h hw)

end GpFruit.Silent
end
end

/- SilentMonomialDet -/
section
noncomputable section
namespace GpFruit.Silent

open Finset Equiv GammaProg.RH GammaProg.RH.Toric
open Descent Fibre
open scoped Classical BigOperators

variable {A J R : Type} [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J)

section
variable [CommRing R]

/- The matrix acts by v i ↦ v (σ i). Its two possible entries in row i
   occur in columns i and σ i. -/
omit [Fintype A] in
theorem binomial_entry (a b : R) (i j : A) :
    (a • (1 : Matrix A A R) - b • σ.permMatrix R) i j =
      (if i = j then a else 0) - (if σ i = j then b else 0) := by
  simp [Matrix.one_apply,Equiv.Perm.permMatrix,Equiv.toPEquiv_apply,smul_eq_mul,mul_ite]

omit [Fintype A] [DecidableEq A] in
theorem cycle_moved [Nontrivial A] (hs : reaches σ) (i : A) : σ i ≠ i := by
  intro he
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨k,rfl⟩ := hs i j
  apply hj
  clear hj
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,Perm.mul_apply,he,ih]

/- A nonzero Leibniz term on a cycle must use all successor entries
   as soon as it uses one of them. -/
omit [Fintype A] [DecidableEq A] in
theorem cycle_choices [Nontrivial A] (hs : reaches σ) (ρ : Perm A)
    (hρ : ∀ i, ρ i = i ∨ ρ i = σ i) : ρ = 1 ∨ ρ = σ := by
  by_cases hid : ∀ i, ρ i = i
  · exact Or.inl (Equiv.ext hid)
  obtain ⟨i,hi⟩ := not_forall.mp hid
  have hu (n : ℕ) : ρ ((σ^n) i) = σ ((σ^n) i) := by
    induction n with
    | zero => exact (hρ i).resolve_left hi
    | succ n ih =>
      rw [pow_succ',Perm.mul_apply]
      refine (hρ _).resolve_left fun he => cycle_moved σ hs ((σ^n) i) ?_
      exact ρ.injective (he.trans ih.symm)
  right
  apply Equiv.ext
  intro j
  obtain ⟨n,rfl⟩ := hs i j
  exact hu n

theorem cycle_sign [Nontrivial A] (hs : reaches σ) :
    ((Perm.sign σ : ℤ) : R) = -(-1 : R)^Fintype.card A := by
  let o := Classical.arbitrary A
  have hc : σ.IsCycle := by
    refine ⟨o,cycle_moved σ hs o,?_⟩
    intro j _
    obtain ⟨n,hn⟩ := hs o j
    exact ⟨n,by rw [zpow_natCast,hn]⟩
  have hu : σ.support = univ := eq_univ_of_forall fun i =>
    Perm.mem_support.mpr (cycle_moved σ hs i)
  rw [hc.sign,hu,card_univ]
  simp

theorem det_one_cycle [Nonempty A] (hs : reaches σ) (a b : R) :
    (a • (1 : Matrix A A R) - b • σ.permMatrix R).det =
      a ^ Fintype.card A - b ^ Fintype.card A := by
  cases subsingleton_or_nontrivial A with
  | inl h =>
    let _ : Unique A := uniqueOfSubsingleton (Classical.arbitrary A)
    rw [Matrix.det_unique,binomial_entry]
    simp [Subsingleton.elim (σ default) default]
  | inr h =>
    let M := a • (1 : Matrix A A R) - b • σ.permMatrix R
    have hn : σ ≠ 1 := fun he => cycle_moved σ hs (Classical.arbitrary A)
      (congrArg (fun ρ : Perm A => ρ (Classical.arbitrary A)) he)
    have hz (ρ : Perm A) (hρ : ρ ∉ ({1,σ} : Finset (Perm A))) :
        ((Perm.sign ρ : ℤ) : R) * (∏ i, M i (ρ i)) = 0 := by
      have he : ¬ ∀ i, ρ i = i ∨ ρ i = σ i := fun hh =>
        hρ (by simpa only [mem_insert,mem_singleton] using cycle_choices σ hs ρ hh)
      obtain ⟨i,hi⟩ := not_forall.mp he
      obtain ⟨hi,hj⟩ := not_or.mp hi
      have hi0 : M i (ρ i) = 0 := by
        unfold M
        rw [binomial_entry,ite_eq_right (Ne.symm hi),
          ite_eq_right (Ne.symm hj),sub_zero]
      rw [prod_eq_zero (mem_univ i) hi0,mul_zero]
    change M.det = _
    rw [← Matrix.det_transpose,Matrix.det_apply']
    simp only [Matrix.transpose_apply]
    rw [← sum_subset (subset_univ ({1,σ} : Finset (Perm A))) (fun ρ _ hρ => hz ρ hρ),
      sum_pair hn.symm]
    have hdiag (i) : M i i = a := by
      unfold M
      rw [binomial_entry,ite_eq_left rfl,ite_eq_right (cycle_moved σ hs i),sub_zero]
    have hsucc (i) : M i (σ i) = -b := by
      unfold M
      rw [binomial_entry,ite_eq_right (cycle_moved σ hs i).symm,ite_eq_left rfl,zero_sub]
    simp only [Perm.one_apply,hdiag,hsucc,prod_const,card_univ,map_one,Units.val_one,
      Int.cast_one,one_mul,cycle_sign σ hs]
    rw [neg_mul,← mul_pow,neg_mul_neg,one_mul,sub_eq_add_neg]

theorem det_by_cycles (a b : R) :
    (a • (1 : Matrix A A R) - b • σ.permMatrix R).det =
      ∏ z : Cycles σ, (a ^ Fintype.card (Rows σ z) - b ^ Fintype.card (Rows σ z)) := by
  let M := a • (1 : Matrix A A R) - b • σ.permMatrix R
  let _ : LinearOrder (Cycles σ) := LinearOrder.lift' (Fintype.equivFin (Cycles σ))
    (Fintype.equivFin (Cycles σ)).injective
  have ht : M.BlockTriangular (cycleId σ) := by
    intro i j hij
    have hi : i ≠ j := fun he => hij.ne (congrArg (cycleId σ) he.symm)
    have hj : σ i ≠ j := fun he => hij.ne
      ((congrArg (cycleId σ) he.symm).trans (cycleId_step σ i))
    unfold M
    rw [binomial_entry,ite_eq_right hi,ite_eq_right hj,sub_zero]
  refine ht.det_fintype.trans (prod_congr rfl fun z _ => ?_)
  have hm : M.toSquareBlock (cycleId σ) z =
      a • (1 : Matrix (Rows σ z) (Rows σ z) R) - b • (cyclePerm σ z).permMatrix R := by
    ext i j
    change M i.val j.val = _
    unfold M
    simp only [binomial_entry,Subtype.ext_iff,cyclePerm,Perm.subtypePerm_apply]
  have hn := cycle_nonempty σ z
  rw [hm,det_one_cycle _ (cycle_reaches σ z)]

theorem det_one_sub_perm (b : R) :
    (1 - b • σ.permMatrix R).det =
      ∏ z : Cycles σ, (1 - b ^ Fintype.card (Rows σ z)) := by
  simpa only [one_smul,one_pow] using det_by_cycles σ (1 : R) b

theorem sign_cycles :
    (-1 : R) ^ Fintype.card A * ((Perm.sign σ : ℤ) : R) =
      ∏ _z : Cycles σ, (-1 : R) := by
  have he := det_by_cycles σ (0 : R) 1
  rw [zero_smul,one_smul,zero_sub,Matrix.det_neg,Matrix.det_permutation] at he
  refine he.trans (prod_congr rfl fun z _ => ?_)
  have hn := (Fintype.card_pos_iff.mpr (cycle_nonempty σ z)).ne'
  rw [zero_pow hn,one_pow,zero_sub]

theorem det_unitProduct {q : ℕ} (hq : 1 ≤ q) :
    (1 - (q : R) • σ.permMatrix R).det =
      (-1 : R) ^ Fintype.card A * ((Perm.sign σ : ℤ) : R) * (unitProduct σ q : ℕ) := by
  rw [det_one_sub_perm,sign_cycles,unitProduct,Nat.cast_prod,← prod_mul_distrib]
  refine prod_congr rfl fun z _ => ?_
  have hp : 1 ≤ q ^ Fintype.card (Rows σ z) := Nat.one_le_pow _ _ hq
  rw [Nat.cast_sub hp,Nat.cast_pow,Nat.cast_one,neg_one_mul,neg_sub]

end

theorem sign_prod :
    Perm.sign (Equiv.prodCongr σ τ) =
      Perm.sign σ ^ Fintype.card J * Perm.sign τ ^ Fintype.card A := by
  have he : Equiv.prodCongr σ τ =
      Equiv.prodCongrLeft (fun _ : J => σ) * Equiv.prodCongrRight (fun _ : A => τ) := by
    exact Equiv.ext fun _ => rfl
  rw [he,map_mul,Perm.sign_prodCongrLeft,Perm.sign_prodCongrRight,
    prod_const,prod_const,card_univ,card_univ]

section
variable {p d : ℕ} [Fact p.Prime] [NeZero d] {β : J → Bar p}

/- For nonempty rows every unit column vector occurs and all fibres
   have the same size. Reindexing by the columns counts each matrix once. -/
omit [DecidableEq A] [DecidableEq J] in
theorem unitProduct_fibres [Nonempty A] (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0) :
    unitProduct (Equiv.prodCongr σ τ) (p^d) =
      Fintype.card (Pts σ τ d β) * unitProduct τ (p^d) := by
  let o := Classical.arbitrary A
  obtain ⟨x⟩ := points_ex σ τ o (NeZero.pos d) hβ hb
  have he (b : UnitsV τ p d) :
      Fintype.card (Pts σ τ d b.val.val) = Fintype.card (Pts σ τ d β) := by
    obtain ⟨y⟩ := points_ex σ τ o (NeZero.pos d) (b := b.val.val) b.val.property b.property
    exact Fintype.card_congr (fibreEquiv σ τ y x b.property hb)
  have hu := Fintype.card_congr (allFibres σ τ (p := p) (d := d))
  rw [Fintype.card_sigma] at hu
  simp_rw [he] at hu
  rw [sum_const,card_univ,smul_eq_mul,card_units,mul_comm] at hu
  exact (card_units (Equiv.prodCongr σ τ) (p := p) (d := d)).symm.trans hu.symm

def orientation (R : Type) [CommRing R] : R :=
  (-1 : R)^((Fintype.card A - 1) * Fintype.card J) *
    ((Perm.sign σ : ℤ) : R)^Fintype.card J * ((Perm.sign τ : ℤ) : R)^(Fintype.card A - 1)

theorem orientation_mul [CommRing R] [Nonempty A] :
    (-1 : R)^Fintype.card (A × J) * ((Perm.sign (Equiv.prodCongr σ τ) : ℤ) : R) =
      orientation σ τ R * ((-1 : R)^Fintype.card J * ((Perm.sign τ : ℤ) : R)) := by
  have hr : Fintype.card A - 1 + 1 = Fintype.card A := Nat.sub_add_cancel Fintype.card_pos
  rw [orientation,Fintype.card_prod,sign_prod,Units.val_mul,Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val,Int.cast_mul,Int.cast_pow,Int.cast_pow]
  conv_lhs => rw [← hr,Nat.add_mul,one_mul,pow_add,pow_succ]
  ring

theorem det_times_fibre [CommRing R] [Nonempty A]
    (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0) :
    (1 - ((p^d : ℕ) : R) • Equiv.Perm.permMatrix R (Equiv.prodCongr σ τ)).det =
      orientation σ τ R * (Fintype.card (Pts σ τ d β) : R) *
        (1 - ((p^d : ℕ) : R) • τ.permMatrix R).det := by
  have hq : 1 ≤ p^d := pow_pos (Fact.out : p.Prime).pos _
  rw [det_unitProduct _ hq,det_unitProduct _ hq,unitProduct_fibres σ τ hβ hb,
    Nat.cast_mul,orientation_mul]
  ring

theorem det_perm_ne_zero [Field R] [CharZero R] {q : ℕ} (hq : 1 < q) :
    (1 - (q : R) • σ.permMatrix R).det ≠ 0 := by
  rw [det_one_sub_perm]
  refine prod_ne_zero_iff.mpr fun z _ => sub_ne_zero.mpr ?_
  have hl := (Fintype.card_pos_iff.mpr (cycle_nonempty σ z)).ne'
  exact_mod_cast (one_lt_pow₀ hq hl).ne

theorem det_ratio [Field R] [CharZero R] [Nonempty A]
    (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0) :
    (1 - ((p^d : ℕ) : R) • Equiv.Perm.permMatrix R (Equiv.prodCongr σ τ)).det /
        (1 - ((p^d : ℕ) : R) • τ.permMatrix R).det =
      (-1 : R)^((Fintype.card A - 1) * Fintype.card J) *
        ((Perm.sign σ : ℤ) : R)^Fintype.card J *
        ((Perm.sign τ : ℤ) : R)^(Fintype.card A - 1) *
        Fintype.card (Pts σ τ d β) := by
  have hq : 1 < p^d := one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne d)
  exact (div_eq_iff (det_perm_ne_zero τ hq)).mpr (det_times_fibre σ τ hβ hb)

end

section
variable {K : Type} [NormedField K] [CompleteSpace K]

omit [CompleteSpace K] in
theorem prod_at (i : A) (f : A → K) :
    (∏ j, f j) = f i * ∏ j : {j // j ≠ i}, f j.val := by
  rw [← mul_prod_erase univ f (mem_univ i)]
  exact congrArg (f i * ·) (prod_subtype (p := fun j => j ≠ i) _ (by simp) f)

theorem geometric_family {I : Type} [Fintype I] (u : I → K) (hu : ∀ i, ‖u i‖ < 1) :
    HasSum (fun n : I → ℕ => ∏ i, u i ^ n i) (∏ i, (1 - u i)⁻¹) ∧
      Summable (fun n : I → ℕ => ‖∏ i, u i ^ n i‖) := by
  suffices aux : ∀ N : ℕ, ∀ (T : Type) [Fintype T], Fintype.card T ≤ N →
      ∀ v : T → K, (∀ i, ‖v i‖ < 1) →
        HasSum (fun n : T → ℕ => ∏ i, v i ^ n i) (∏ i, (1 - v i)⁻¹) ∧
          Summable (fun n : T → ℕ => ‖∏ i, v i ^ n i‖) from
    aux _ I le_rfl u hu
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro T inst hN v hv
    cases isEmpty_or_nonempty T with
    | inl h =>
      refine ⟨?_,(hasSum_fintype _).summable⟩
      simp
    | inr h =>
      let i := Classical.arbitrary T
      let U := {j : T // j ≠ i}
      have hU : Fintype.card U < N :=
        (Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (by simp)).trans_le hN
      obtain ⟨hs,hn⟩ := ih _ hU U le_rfl (fun j => v j.val) (fun j => hv j.val)
      let E := Equiv.funSplitAt i ℕ
      have ha := hasSum_geometric_of_norm_lt_one (hv i)
      have hb := (summable_norm_geometric_of_norm_lt_one (hv i)).mul_norm hn
      have he (n : T → ℕ) : (∏ j, v j ^ n j) =
          v i ^ (E n).1 * ∏ j : U, v j.val ^ (E n).2 j :=
        prod_at i (fun k => v k ^ n k)
      rw [prod_at i (fun j => (1 - v j)⁻¹)]
      refine ⟨(E.hasSum_iff.mpr (ha.mul hs hb.of_norm)).congr_fun he,?_⟩
      exact (E.summable_iff.mpr hb).congr (fun n => congrArg norm (he n).symm)

/- Only exponents fixed by the permutation contribute on the diagonal. -/
def seriesTerm (z : K) (m : A → ℕ) : K :=
  if ∀ i, m (σ i) = m i then z ^ (∑ i, m i) else 0

def repeatCycles (n : Cycles σ → ℕ) (i : A) := n (cycleId σ i)

omit [Fintype A] [DecidableEq A] in
theorem repeat_injective : Function.Injective (repeatCycles σ) := by
  intro n k he
  funext z
  obtain ⟨i,rfl⟩ := Quotient.exists_rep z
  exact congrFun he i

omit [DecidableEq A] in
theorem repeat_range (m : A → ℕ) (hm : ∀ i, m (σ i) = m i) :
    m ∈ Set.range (repeatCycles σ) := by
  let r (z : Cycles σ) := Classical.choice (cycle_nonempty σ z)
  refine ⟨fun z => m (r z).val,funext fun i => ?_⟩
  have hu : σ.SameCycle i (r (cycleId σ i)).val :=
    Quotient.exact (r (cycleId σ i)).property.symm
  obtain ⟨k,hk⟩ := hu.exists_nat_pow_eq
  change m (r (cycleId σ i)).val = m i
  rw [← hk]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',Perm.mul_apply,hm,ih]

omit [CompleteSpace K] [DecidableEq A] in
theorem series_repeat (z : K) (n : Cycles σ → ℕ) :
    seriesTerm σ z (repeatCycles σ n) =
      ∏ c : Cycles σ, (z ^ Fintype.card (Rows σ c)) ^ n c := by
  have hf (i) : repeatCycles σ n (σ i) = repeatCycles σ n i := by
    simp [repeatCycles,cycleId_step]
  rw [seriesTerm,ite_eq_left hf]
  have he : (∑ i, repeatCycles σ n i) = ∑ c : Cycles σ, Fintype.card (Rows σ c) * n c := by
    have hfib := (Fintype.sum_fiberwise' (cycleId σ) n).symm
    simp only [sum_const,card_univ,smul_eq_mul] at hfib
    exact hfib
  rw [he,← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun c _ => pow_mul _ _ _

theorem series_hasSum (z : K) (hz : ‖z‖ < 1) :
    HasSum (seriesTerm σ z) (1 - z • σ.permMatrix K).det⁻¹ := by
  let u (c : Cycles σ) := z ^ Fintype.card (Rows σ c)
  have hu (c : Cycles σ) : ‖u c‖ < 1 := by
    unfold u
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz
      (Fintype.card_pos_iff.mpr (cycle_nonempty σ c)).ne'
  have hz0 (m) (hm : m ∉ Set.range (repeatCycles σ)) : seriesTerm σ z m = 0 :=
    ite_eq_right (mt (repeat_range σ m) hm)
  rw [det_one_sub_perm,← prod_inv_distrib]
  exact ((repeat_injective σ).hasSum_iff hz0).mp
    ((geometric_family u hu).1.congr_fun (series_repeat σ z))

theorem series_finsupp (z : K) (hz : ‖z‖ < 1) :
    HasSum (fun m : A →₀ ℕ =>
      if ∀ i, m (σ i) = m i then z ^ (∑ i ∈ m.support, m i) else 0)
      (1 - z • σ.permMatrix K).det⁻¹ := by
  have hs := Finsupp.equivFunOnFinite.hasSum_iff.mpr (series_hasSum σ z hz)
  refine hs.congr_fun fun m => ?_
  have he : (∑ i ∈ m.support, m i) = ∑ i, m i :=
    Fintype.sum_subset (f := fun i => m i) fun i hi => Finsupp.mem_support_iff.mpr hi
  rw [he]
  rfl

end

variable {p d : ℕ} [Fact p.Prime] [NeZero d] {β : J → Bar p}

theorem series_cp (p d : ℕ) [Fact p.Prime] [NeZero d] :
    HasSum (seriesTerm σ ((p^d : ℕ) : ℂ_[p]))
      (1 - ((p^d : ℕ) : ℂ_[p]) • σ.permMatrix ℂ_[p]).det⁻¹ := by
  apply series_hasSum
  rw [Nat.cast_pow]
  exact norm_p_power (NeZero.pos d)

theorem series_comparison [Nonempty A] (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0) :
    (∑' m, seriesTerm τ ((p^d : ℕ) : ℂ_[p]) m) =
      orientation σ τ ℂ_[p] * (Fintype.card (Pts σ τ d β) : ℂ_[p]) *
        ∑' m, seriesTerm (Equiv.prodCongr σ τ) ((p^d : ℕ) : ℂ_[p]) m := by
  have hq : 1 < p^d := one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne d)
  have hdet := det_perm_ne_zero (R := ℂ_[p]) (Equiv.prodCongr σ τ) hq
  rw [(series_cp τ p d).tsum_eq,(series_cp (Equiv.prodCongr σ τ) p d).tsum_eq]
  have he := det_ratio (R := ℂ_[p]) σ τ hβ hb
  rw [orientation,← he,
    div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hdet,one_mul]

/- The full period equation in natural exponents is the torus component
   of a branch. Multiplying its column weight by the determinant ratio
   recovers the finite-field sum with the orientation sign. -/
theorem det_ratio_monomial [Nonempty A] (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0)
    (w e : A → J → ℕ) (h : J → ℕ)
    (hw : ∀ i j, w i j + e i j = p^d * e (σ i) (τ j) + h j) :
    (1 - ((p^d : ℕ) : ℂ_[p]) • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det /
        (1 - ((p^d : ℕ) : ℂ_[p]) • τ.permMatrix ℂ_[p]).det *
        (∏ j, GammaDwork.teichLift p (β j) ^ h j) =
      orientation σ τ ℂ_[p] *
        ∑ x : Pts σ τ d β, ∏ i, ∏ j, GammaDwork.teichLift p (x.val i j) ^ w i j := by
  rw [det_ratio σ τ hβ hb,sum_monomial_of_nat_closure σ τ hb w e h hw,orientation]
  exact mul_assoc _ _ _

/- After translating a branch to the fixed point, the monomial with
   exponent m is sent to the exponent permuted by σ. A multiple of this
   monomial can return to m only if the permuted exponent equals m. -/
omit [DecidableEq A] in
theorem shifted_exponent_le (m : A →₀ ℕ) :
    Finsupp.equivMapDomain σ m ≤ m ↔ ∀ i, m (σ i) = m i := by
  constructor
  · intro h i
    have hl (k) : m (σ.symm k) ≤ m k := h k
    have he := (Finset.sum_eq_sum_iff_of_le (s := univ)
      (f := fun k => m (σ.symm k)) (g := fun k => m k) (fun k _ => hl k)).mp
        (Equiv.sum_comp σ.symm (fun k => m k)) (σ i) (mem_univ _)
    simpa only [Equiv.symm_apply_apply] using he.symm
  intro h i
  change m (σ.symm i) ≤ m i
  simpa only [Equiv.apply_symm_apply] using (h (σ.symm i)).symm.le

theorem series_weighted {K : Type} [NormedField K] [CompleteSpace K]
    (z : K) (hz : ‖z‖ < 1) (F : MvPowerSeries A K) :
    HasSum (fun m : A →₀ ℕ => MvPowerSeries.coeff m
      (F * MvPowerSeries.monomial (Finsupp.equivMapDomain σ m)
        (z ^ (∑ i ∈ m.support, m i))))
      (MvPowerSeries.constantCoeff F / (1 - z • σ.permMatrix K).det) := by
  rw [div_eq_mul_inv]
  refine ((series_finsupp σ z hz).mul_left (MvPowerSeries.constantCoeff F)).congr_fun
    (fun m => ?_)
  rw [MvPowerSeries.coeff_mul_monomial]
  by_cases hm : ∀ i, m (σ i) = m i
  · have he : Finsupp.equivMapDomain σ m = m := by
      ext i
      simpa only [Finsupp.equivMapDomain_apply,Equiv.apply_symm_apply] using
        (hm (σ.symm i)).symm
    rw [ite_eq_left ((shifted_exponent_le σ m).mpr hm),ite_eq_left hm,he,
      tsub_self,MvPowerSeries.coeff_zero_eq_constantCoeff]
  rw [ite_eq_right (mt (shifted_exponent_le σ m).mp hm),ite_eq_right hm,mul_zero]

end GpFruit.Silent
end
end

/- NodeTrace -/
section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Grid
open Descent Fibre

variable {p b Q : ℕ} [Fact p.Prime] {A B J : Type} [Fintype J] [Fintype B] [Fintype A]
variable {σ : Perm A} {τ : Perm J} {w : A → J → ℕ} {a a' : J → Fin Q}

def diagonal (σ : Perm A) (τ : Perm J) (w : A → J → ℕ) (a : J → Fin Q) :=
  ∃ x : A → J → ℕ, ∀ i j, w i j + x i j = Q*x (σ i) (τ j) + (a j).val

def digits (a : J → Fin Q) := fun j => (a j).val

lemma full_iff {u : J → ℕ} : Fiber.NoFull τ Q u ↔ Word.NoFull Q τ u := by
  rw [Fiber.noFull_iff_iterate]
  constructor
  · intro h j
    obtain ⟨n,hn⟩ := h j
    exact ⟨_,(Perm.SameCycle.refl τ j).pow_right,hn⟩
  intro h j
  obtain ⟨k,hk,he⟩ := h j
  obtain ⟨n,hn⟩ := hk.exists_nat_pow_eq
  exact ⟨n,by rw [hn]; exact he⟩

lemma unique_digit [Nonempty A] (hQ : 1 < Q)
    (ha : diagonal σ τ w a) (hb : diagonal σ τ w a')
    (hx : Word.NoFull Q τ (digits a)) (hy : Word.NoFull Q τ (digits a')) : a = a' := by
  obtain ⟨x,hx'⟩ := ha
  obtain ⟨y,hy'⟩ := hb
  let H (j : J) := ∑ i, w i j
  let v (i : A) (j : J) := (Q-1)*H j
  let u (i : A) (j : J) := H j
  have hv : Word.RowBound w v := by
    intro i
    refine sum_le_sum fun j _ => ?_
    exact (single_le_sum (f:=fun i => w i j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have he (i : A) (j : J) : v i j + u i j = Q*u (σ i) j := by
    unfold v u
    rw [← Nat.succ_mul,show (Q-1).succ = Q by omega]
  have hx'' : Word.Branch Q σ τ w v x u (digits a) := ⟨fun j => (a j).isLt,hx',he⟩
  have hy'' : Word.Branch Q σ τ w v y u (digits a') := ⟨fun j => (a' j).isLt,hy',he⟩
  have hh := (Word.survivor_unique hQ hv hx'' hy'' hx hy).2.2
  exact funext fun j => Fin.ext (congrFun hh j)

lemma exists_digit [Nonempty A] (hQ : 1 < Q) :
    Silent.MonomialCloses σ τ Q w ↔
      ∃ a : J → Fin Q, diagonal σ τ w a ∧ Word.NoFull Q τ (digits a) := by
  constructor
  · intro h
    obtain ⟨x,v,_,he⟩ := (Silent.monomial_closes_nat_iff σ τ Q w).mp h
    obtain ⟨c,d,hd,hs,_⟩ := Word.maxCarry hQ τ v
    refine ⟨fun j => ⟨d j,hd.digit j⟩,⟨fun i j => x i j + c j,?_⟩,hs⟩
    intro i j
    rw [← add_assoc,he,add_assoc,hd.eqn,mul_add,add_assoc]
  rintro ⟨a,⟨x,hx⟩,_⟩
  exact ⟨fun i j => (x i j:ℤ),fun j => ((a j).val:ℤ),Silent.closure_cast σ τ Q w x (digits a) hx⟩

variable (σ τ) [DecidableEq J]

def columnTrace (Q : ℕ) (β : J → ℂ_[p]) (w : A → J → ℕ) :=
  ∑ a : J → Fin Q, if diagonal σ τ w a then
    ∑ I : Fiber.ColumnLayer τ Q (digits a), Fiber.columnWeight τ β I else 0

lemma columnTrace_eq (hQ : 1 < Q) {β : J → ℂ_[p]}
    (ht : ∀ j, β (τ j) = β j ^ Q) (hβ : ∀ j, β j ≠ 0) :
    columnTrace σ τ Q β w = ∑ a : J → Fin Q,
      if diagonal σ τ w a ∧ Word.NoFull Q τ (digits a) then Word.betaWeight β (digits a) else 0 := by
  unfold columnTrace
  refine sum_congr rfl fun a _ => ?_
  rw [Fiber.weighted_column_cancel τ _ (by omega) ht hβ,full_iff]
  by_cases h : diagonal σ τ w a <;> simp [h]

theorem column_sum [Nonempty A] [NeZero b] {β : J → Bar p}
    (ht : invariant τ (p^b) β) (hβ : ∀ j, β j ≠ 0) (w : A → J → ℕ) :
    (Fintype.card (Pts σ τ b β) : ℂ_[p]) *
      columnTrace σ τ (p^b) (fun j => teichLift p (β j)) w =
      ∑ x : Pts σ τ b β, ∏ i, ∏ j, teichLift p (x.val i j) ^ w i j := by
  have hQ : 1 < p^b := one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne b)
  have hx (j) : teichLift p (β (τ j)) = teichLift p (β j) ^ (p^b) := by
    rw [ht j,teichLift_pow]
  have hn (j) : teichLift p (β j) ≠ 0 := mt teichLift_eq_zero_iff.mp (hβ j)
  rw [columnTrace_eq σ τ hQ hx hn]
  by_cases hh : Silent.MonomialCloses σ τ (p^b) w
  · obtain ⟨a,ha,he⟩ := (exists_digit hQ).mp hh
    rw [sum_eq_single_of_mem a (mem_univ _),ite_eq_left ⟨ha,he⟩]
    · obtain ⟨x,hy⟩ := ha
      exact (Silent.sum_monomial_of_nat_closure σ τ hβ w x (digits a) hy).symm
    intro z _ hz
    exact ite_eq_right (fun hm => hz (unique_digit hQ hm.1 ha hm.2 he))
  rw [Silent.sum_monomial_of_no_closure σ τ β w hh,sum_eq_zero,mul_zero]
  exact fun a _ => ite_eq_right (fun h => hh ((exists_digit hQ).mpr ⟨a,h⟩))

variable [DecidableEq A] [NeZero b]

def rowTrace (p b : ℕ) [Fact p.Prime] (w : A → ℕ) : ℂ_[p] :=
  if h : ∃ e : A → ℕ, ∀ i, w i + e i = p^b * e (σ i) then
    ∑ M : Fiber.Missing σ h.choose,
      Fiber.missingWeight σ ((p^b:ℕ) : ℂ_[p]) M
  else 0

theorem row_sum (w : A → ℕ) :
    rowTrace σ p b w =
      (-1:ℂ_[p]) ^ Fintype.card A * (Perm.sign σ:ℤ) *
      (∑ y : V σ p b, ∏ i, teichLift p (y.val i) ^ w i) := by
  rw [rowTrace]
  split
  · rename_i h
    exact Fiber.affine_alternating σ h.choose_spec
  rename_i h
  rw [Fiber.affine_sum_zero σ h,mul_zero]

theorem all_rows (w : A → B → ℕ) :
    (∏ l, rowTrace σ p b (fun i => w i l)) =
      ((-1:ℂ_[p]) ^ Fintype.card A * (Perm.sign σ:ℤ)) ^ Fintype.card B *
      (∏ l, ∑ y : V σ p b, ∏ i, teichLift p (y.val i) ^ w i l) := by
  simp only [row_sum,prod_mul_distrib,prod_const,card_univ,mul_pow]

end GpFruit.Grid
end
end

end
