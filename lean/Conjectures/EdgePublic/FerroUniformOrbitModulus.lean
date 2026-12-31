import Mathlib

open MeasureTheory

theorem FerroAux.traj {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (π : Ω → Equiv.Perm (Fin 3 → ℤ))
    (hπ : ∀ x y, MeasurableSet {ω | π ω x = y})
    (hinv : ∀ (L : ℕ) (z : ℕ → (Fin 3 → ℤ)) (c : Fin 3 → ℤ),
      μ {ω | ∀ i < L, π ω (z i) = z (i+1)} = μ {ω | ∀ i < L, π ω (z i + c) = z (i+1) + c})
    (s N : ℕ) (P : (Fin 3 → ℤ) → Prop) :
    μ {ω | ∃ d ≤ N, P ((π ω^(s+d)) 0 - (π ω^s) 0)} ≤ μ {ω | ∃ d ≤ N, P ((π ω^d) 0)} := by
  classical
  set L := s + N with hL
  let ι := Fin (L+1) → (Fin 3 → ℤ)
  let zt : ι → ℕ → (Fin 3 → ℤ) := fun t i => if h : i < L+1 then t ⟨i, h⟩ else 0
  let G : Set ι := {t | t 0 = 0 ∧ ∃ d ≤ N, P (zt t (s+d) - zt t s)}
  let A : G → Set Ω := fun t => {ω | ∀ i < L, π ω (zt t i) = zt t (i+1)}
  let B : G → Set Ω := fun t =>
    {ω | ∀ i < L, π ω (zt t i + (- zt t s)) = zt t (i+1) + (- zt t s)}
  have hzt : ∀ (t : ι) (i : ℕ) (h : i < L+1), zt t i = t ⟨i, h⟩ := by
    intro t i h
    show (if h : i < L+1 then t ⟨i, h⟩ else 0) = _
    rw [dif_pos h]
  have hAB : ∀ t, μ (A t) = μ (B t) := fun t => hinv L (zt t.1) _
  have hBm : ∀ t, MeasurableSet (B t) := by
    intro t
    have : B t = ⋂ i ∈ Finset.range L,
        {ω | π ω (zt t i + (- zt t s)) = zt t (i+1) + (- zt t s)} := by
      ext ω; simp [B]
    rw [this]
    exact Finset.measurableSet_biInter _ (fun i _ => hπ _ _)
  have hz0 : ∀ t : G, zt t 0 = 0 := by
    intro t
    have h := t.2.1
    simpa [zt] using h
  have hBtraj : ∀ (t : G) ω, ω ∈ B t → ∀ i ≤ L, (π ω^i) (- zt t s) = zt t i - zt t s := by
    intro t ω hω i
    induction i with
    | zero => intro _; simp [hz0 t]
    | succ i ih =>
      intro hi
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      have := hω i (by omega)
      rw [sub_eq_add_neg, this, sub_eq_add_neg]
  have hcover : {ω | ∃ d ≤ N, P ((π ω^(s+d)) 0 - (π ω^s) 0)} ⊆ ⋃ t, A t := by
    rintro ω ⟨d, hd, hP⟩
    let t0 : ι := fun i => (π ω^(i:ℕ)) 0
    have hz : ∀ i, i ≤ L → zt t0 i = (π ω^i) 0 := by
      intro i hi
      rw [hzt t0 i (by omega)]
    have hG : t0 ∈ G := by
      refine ⟨by simp [t0], d, hd, ?_⟩
      rw [hz _ (by omega), hz _ (by omega)]
      exact hP
    refine Set.mem_iUnion.2 ⟨⟨t0, hG⟩, ?_⟩
    intro i hi
    show π ω (zt t0 i) = zt t0 (i+1)
    rw [hz _ (by omega), hz _ (by omega), pow_succ', Equiv.Perm.mul_apply]
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro t t' hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne
    have e1 := hBtraj t ω h1 s (by omega)
    have e2 := hBtraj t' ω h2 s (by omega)
    rw [sub_self] at e1 e2
    have hs : zt t s = zt t' s := by
      have := (π ω^s).injective (e1.trans e2.symm)
      exact neg_injective this
    apply Subtype.ext
    funext i
    have f1 := hBtraj t ω h1 i (by omega)
    have f2 := hBtraj t' ω h2 i (by omega)
    rw [hs] at f1
    have : zt t i = zt t' i := by
      have := f1.symm.trans f2
      exact sub_left_injective this
    rw [hzt _ i.1 i.2, hzt _ i.1 i.2] at this
    exact this
  have hsub : (⋃ t, B t) ⊆ {ω | ∃ d ≤ N, P ((π ω^d) 0)} := by
    intro ω hω
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hω
    obtain ⟨d, hd, hP⟩ := t.2.2
    refine ⟨d, hd, ?_⟩
    have e := hBtraj t ω ht (s+d) (by omega)
    have e0 := hBtraj t ω ht s (by omega)
    rw [sub_self] at e0
    have : (π ω^d) 0 = zt t (s+d) - zt t s := by
      rw [← e, add_comm s d, pow_add, Equiv.Perm.mul_apply, e0]
    rw [this]; exact hP
  calc μ {ω | ∃ d ≤ N, P ((π ω^(s+d)) 0 - (π ω^s) 0)} ≤ μ (⋃ t, A t) := measure_mono hcover
    _ ≤ ∑' t, μ (A t) := measure_iUnion_le _
    _ = ∑' t, μ (B t) := tsum_congr hAB
    _ = μ (⋃ t, B t) := (measure_iUnion hdisj hBm).symm
    _ ≤ _ := measure_mono hsub

theorem FerroAux.rad_sub (u v : Fin 3 → ℤ) :
    Real.sqrt (∑ i, ((u - v) i:ℝ)^2) ≤ Real.sqrt (∑ i, (u i:ℝ)^2) + Real.sqrt (∑ i, (v i:ℝ)^2) := by
  have := norm_sub_le (WithLp.toLp 2 (fun i => (u i:ℝ)) : EuclideanSpace ℝ (Fin 3))
    (WithLp.toLp 2 (fun i => (v i:ℝ)))
  simpa [EuclideanSpace.norm_eq] using this

theorem FerroAux.arith (p C a : ℝ) (T n k : ℕ) (hp : 2 < p) (hC : 0 < C) (ha : 0 < a)
    (hT : 1 ≤ T) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((T*n/k+1 : ℕ):ℝ) * (C*((2*k:ℕ):ℝ)^(p/2)/(a*Real.sqrt n/2)^p) ≤
      (2*2^(p/2)*2^p*C)*T*a^(-p)*((k:ℝ)/n)^(p/2-1) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hn0 : (0:ℝ) < n := by exact_mod_cast hk.trans hkn
  have hT0 : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have h1 : ((T*n/k+1 : ℕ):ℝ) ≤ 2*(T*n/k) := by
    have hc : ((T*n/k : ℕ):ℝ) ≤ ((T*n : ℕ):ℝ)/k := Nat.cast_div_le
    have h1' : (1:ℝ) ≤ T*n/k := by
      rw [one_le_div hk0]; nlinarith
    push_cast at hc ⊢
    linarith
  have h2 : ((2*k:ℕ):ℝ)^(p/2) = 2^(p/2) * (k:ℝ)^(p/2) := by
    push_cast; rw [Real.mul_rpow (by norm_num) hk0.le]
  have h3 : (a*Real.sqrt n/2)^p = a^p * (n:ℝ)^(p/2) / 2^p := by
    rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow ha.le (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]
    congr 3; ring
  have h4 : a^(-p) = (a^p)⁻¹ := Real.rpow_neg ha.le p
  have h5 : ((k:ℝ)/n)^(p/2-1) = ((k:ℝ)^(p/2)/(n:ℝ)^(p/2))/((k:ℝ)/n) := by
    rw [Real.rpow_sub_one (by positivity), Real.div_rpow hk0.le hn0.le]
  rw [h2, h3, h4, h5]
  have hA : 0 < a^p := Real.rpow_pos_of_pos ha p
  have hu : 0 < (k:ℝ)^(p/2) := Real.rpow_pos_of_pos hk0 _
  have hv : 0 < (n:ℝ)^(p/2) := Real.rpow_pos_of_pos hn0 _
  have hw : 0 < (2:ℝ)^(p/2) := Real.rpow_pos_of_pos (by norm_num) _
  have he : 0 < (2:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
  generalize a^p = A at *
  generalize (k:ℝ)^(p/2) = u at *
  generalize (n:ℝ)^(p/2) = v at *
  generalize (2:ℝ)^(p/2) = w at *
  generalize (2:ℝ)^p = e at *
  calc _ ≤ 2*(T*n/k) * (C*(w*u)/(A*v/e)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by field_simp

theorem FerroAux.modulus {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (π : Ω → Equiv.Perm (Fin 3 → ℤ))
    (hπ : ∀ x y, MeasurableSet {ω | π ω x = y})
    (hinv : ∀ (L : ℕ) (z : ℕ → (Fin 3 → ℤ)) (c : Fin 3 → ℤ),
      μ {ω | ∀ i < L, π ω (z i) = z (i+1)} = μ {ω | ∀ i < L, π ω (z i + c) = z (i+1) + c})
    (p C : ℝ) (hp : 2 < p) (hC : 0 < C)
    (hM : ∀ n : ℕ, 1 ≤ n →
      MeasureTheory.Integrable (fun ω =>
        (sSup {r : ℝ | ∃ j ≤ n, Real.sqrt (∑ i, (((π ω^j) 0) i:ℝ)^2) = r})^p) μ ∧
      (∫ ω, (sSup {r : ℝ | ∃ j ≤ n, Real.sqrt (∑ i, (((π ω^j) 0) i:ℝ)^2) = r})^p ∂μ)
        ≤ C*(n:ℝ)^(p/2))
    (T n k : ℕ) (hT : 1 ≤ T) (hk : 1 ≤ k) (hkn : k ≤ n) (a : ℝ) (ha : 0 < a) :
    (μ {ω | ∃ i j : ℕ, i ≤ j ∧ j ≤ T*n ∧ j-i ≤ k ∧
      a*Real.sqrt n < Real.sqrt (∑ b, (((π ω^j) 0 - (π ω^i) 0) b:ℝ)^2)}).toReal ≤
      (2*2^(p/2)*2^p*C)*T*a^(-p)*((k:ℝ)/n)^(p/2-1) := by
  classical
  have hn : 1 ≤ n := hk.trans hkn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set r : ℝ := a*Real.sqrt n/2 with hr
  have hr0 : 0 < r := by positivity
  let rad : (Fin 3 → ℤ) → ℝ := fun x => Real.sqrt (∑ i, (x i:ℝ)^2)
  let D : ℕ → Set Ω := fun s => {ω | ∃ d ≤ 2*k, r < rad ((π ω^(s+d)) 0 - (π ω^s) 0)}
  let D0 : Set Ω := {ω | ∃ d ≤ 2*k, r < rad ((π ω^d) 0)}
  have hD : ∀ s, μ (D s) ≤ μ D0 := fun s =>
    FerroAux.traj μ π hπ hinv s (2*k) (fun x => r < rad x)
  have hcov : {ω | ∃ i j : ℕ, i ≤ j ∧ j ≤ T*n ∧ j-i ≤ k ∧
      a*Real.sqrt n < Real.sqrt (∑ b, (((π ω^j) 0 - (π ω^i) 0) b:ℝ)^2)} ⊆
      ⋃ b ∈ Finset.range (T*n/k+1), D (b*k) := by
    rintro ω ⟨i, j, hij, hj, hjk, hlt⟩
    have hk0 : 0 < k := hk
    obtain ⟨q, hq⟩ : ∃ q, q = i / k := ⟨_, rfl⟩
    have h1 : q * k ≤ i := by rw [hq]; exact Nat.div_mul_le_self i k
    have h2 : i < q * k + k := by
      have := Nat.lt_mul_div_succ i hk0
      rw [Nat.mul_succ, ← hq, Nat.mul_comm] at this
      exact this
    have hqm : q ∈ Finset.range (T*n/k+1) := by
      rw [Finset.mem_range, hq]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (hij.trans hj))
    have htri := FerroAux.rad_sub ((π ω^j) 0 - (π ω^(q*k)) 0) ((π ω^i) 0 - (π ω^(q*k)) 0)
    rw [sub_sub_sub_cancel_right] at htri
    refine Set.mem_iUnion₂.2 ⟨q, hqm, ?_⟩
    by_cases hc : r < rad ((π ω^j) 0 - (π ω^(q*k)) 0)
    · refine ⟨j - q*k, by omega, ?_⟩
      rw [Nat.add_sub_cancel' (by omega)]
      exact hc
    · refine ⟨i - q*k, by omega, ?_⟩
      rw [Nat.add_sub_cancel' h1]
      have hc' : rad ((π ω^j) 0 - (π ω^(q*k)) 0) ≤ r := not_lt.1 hc
      by_contra hc2
      have hc2' : rad ((π ω^i) 0 - (π ω^(q*k)) 0) ≤ r := not_lt.1 hc2
      have : a*Real.sqrt n < r + r := lt_of_lt_of_le hlt (htri.trans (add_le_add hc' hc2'))
      rw [hr] at this
      linarith
  have hMk := hM (2*k) (by omega)
  set f : Ω → ℝ := fun ω =>
    (sSup {r : ℝ | ∃ j ≤ 2*k, Real.sqrt (∑ i, (((π ω^j) 0) i:ℝ)^2) = r})^p with hf
  have hle : ∀ ω, ∀ d ≤ 2*k, rad ((π ω^d) 0) ≤
      sSup {r : ℝ | ∃ j ≤ 2*k, Real.sqrt (∑ i, (((π ω^j) 0) i:ℝ)^2) = r} := by
    intro ω d hd
    refine le_csSup ?_ ⟨d, hd, rfl⟩
    have : {r : ℝ | ∃ j ≤ 2*k, Real.sqrt (∑ i, (((π ω^j) 0) i:ℝ)^2) = r} =
        (fun j => Real.sqrt (∑ i, (((π ω^j) 0) i:ℝ)^2)) '' {j | j ≤ 2*k} := by
      ext x; simp
    rw [this]
    exact ((Set.finite_le_nat _).image _).bddAbove
  have hS0 : ∀ ω, 0 ≤ sSup {r : ℝ | ∃ j ≤ 2*k, Real.sqrt (∑ i, (((π ω^j) 0) i:ℝ)^2) = r} :=
    fun ω => (Real.sqrt_nonneg _).trans (hle ω 0 (Nat.zero_le _))
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => Real.rpow_nonneg (hS0 ω) _
  have hD0 : D0 ⊆ {ω | r^p ≤ f ω} := by
    rintro ω ⟨d, hd, hlt⟩
    exact Real.rpow_le_rpow hr0.le (hlt.le.trans (hle ω d hd)) (by linarith)
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Filter.Eventually.of_forall hf0)
    hMk.1 (r^p)
  have hrp : 0 < r^p := Real.rpow_pos_of_pos hr0 p
  have hD0r : μ.real D0 ≤ C*((2*k:ℕ):ℝ)^(p/2)/r^p := by
    rw [le_div_iff₀ hrp, mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hD0 (measure_ne_top _ _)) hrp.le).trans (hmark.trans hMk.2)
  have hDr : ∀ s, μ.real (D s) ≤ μ.real D0 := fun s =>
    ENNReal.toReal_mono (measure_ne_top _ _) (hD s)
  calc (μ {ω | ∃ i j : ℕ, i ≤ j ∧ j ≤ T*n ∧ j-i ≤ k ∧
      a*Real.sqrt n < Real.sqrt (∑ b, (((π ω^j) 0 - (π ω^i) 0) b:ℝ)^2)}).toReal
      ≤ μ.real (⋃ b ∈ Finset.range (T*n/k+1), D (b*k)) := measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ ∑ b ∈ Finset.range (T*n/k+1), μ.real (D (b*k)) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _b ∈ Finset.range (T*n/k+1), C*((2*k:ℕ):ℝ)^(p/2)/r^p :=
      Finset.sum_le_sum fun b _ => (hDr _).trans hD0r
    _ = ((T*n/k+1 : ℕ):ℝ) * (C*((2*k:ℕ):ℝ)^(p/2)/r^p) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := FerroAux.arith p C a T n k hp hC ha hT hk hkn

theorem FerroAux.shiftInv_foldl {α ι γ : Type*} [DecidableEq α] (τ : Equiv.Perm α)
    (p q : γ → α) (s : γ → γ) (hp : ∀ b, p (s b) = τ.symm (p b)) (hq : ∀ b, q (s b) = τ.symm (q b))
    (e : ι → γ) (L : List ι) (a : Equiv.Perm α) :
    L.foldl (fun (a : Equiv.Perm α) i => a.trans (Equiv.swap (p (s (e i))) (q (s (e i)))))
        (τ.trans (a.trans τ.symm))
      = τ.trans ((L.foldl (fun (a : Equiv.Perm α) i => a.trans (Equiv.swap (p (e i)) (q (e i)))) a).trans
          τ.symm) := by
  induction L generalizing a with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldl_cons]
    rw [← ih]
    congr 1
    rw [hp, hq, ← Equiv.symm_trans_swap_trans]
    ext x
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_symm]

theorem FerroAux.shiftInv_pow {α : Type*} (τ σ : Equiv.Perm α) (j : ℕ) (x : α) :
    ((τ.trans (σ.trans τ.symm))^j) x = τ.symm ((σ^j) (τ x)) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply]
    simp

theorem FerroAux.shiftInv_len {α : Type*} [DecidableEq α] (τ σ : Equiv.Perm α) (N : ℕ) (x : α) :
    ((List.range N).filter (fun j => decide (0<j ∧ ((τ.trans (σ.trans τ.symm))^j) x = x))).headD 0
    = ((List.range N).filter (fun j => decide (0<j ∧ (σ^j) (τ x) = τ x))).headD 0 := by
  simp only [FerroAux.shiftInv_pow, Equiv.symm_apply_eq]


theorem Conjectures.EdgePublic.FerroUniformOrbitModulus : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)

let press := fun β h : ℝ => fun l : ℕ =>
 Real.log (tot l β (wt h))/(V l:ℝ)-3*β/2
let mag := fun β m : ℝ => ∃ P : ℝ → ℝ,
 (∀ h, Filter.Tendsto (press β h) Filter.atTop (nhds (P h))) ∧
 (∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d → |(P h-P 0)/h-m| < ε)

∀ β m : ℝ, 0 < β → mag β m →
0 < m →

let Z := Fin 3 → ℤ
let modL := fun (l : ℕ) (x : Z) (i : Fin 3) => (x i : ZMod (l+3))
let same := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x y : X l) => ∃ j : ℕ, (σ^j) x = y
let rad := fun x : Z => Real.sqrt (∑ i, (x i:ℝ)^2)

∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
 (π : Ω → Equiv.Perm Z), (∀ x y, MeasurableSet {ω | π ω x = y}) →
 (∀ (B : Finset Z) (f : Z → Z), Filter.Tendsto (fun l => av l β 0
  (fun σ => if ∀ x ∈ B, σ (modL l x) = modL l (f x) then 1 else 0))
  Filter.atTop (nhds (μ {ω | ∀ x ∈ B, π ω x = f x}).toReal)) →
let H := {ω | ∀ j : ℕ, 0 < j → (π ω^j) 0 ≠ 0}
let Xn := fun (ω : Ω) (j : ℕ) => (π ω^j) 0

0 < (μ H).toReal →
let prob := fun A : Set Ω => (μ (H ∩ A)).toReal/(μ H).toReal

∀ p : ℝ, 2 < p →
let M := fun ω (n : ℕ) => sSup {r : ℝ | ∃ j ≤ n, rad (Xn ω j) = r}
(∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
 MeasureTheory.Integrable (fun ω => M ω n^p) μ ∧ (∫ ω, M ω n^p ∂μ) ≤ C*(n:ℝ)^(p/2)) →
∃ C : ℝ, 0 < C ∧ ∀ T n k : ℕ, 1 ≤ T → 1 ≤ k → k ≤ n → ∀ a : ℝ, 0 < a →
 prob {ω | ∃ i j : ℕ, i ≤ j ∧ j ≤ T*n ∧ j-i ≤ k ∧
 a*Real.sqrt n < rad (Xn ω j-Xn ω i)} ≤ C*T*a^(-p)*((k:ℝ)/n)^(p/2-1))) := by
  classical
  intro X E V tip net len wt tot av press mag β m hβ hmag hm Z modL same rad Ω inst μ prob π hπ hav H Xn hH prb p hp M
  rintro ⟨C, hC, hM⟩
  have hshift : ∀ (l : ℕ) (β : ℝ) (c : X l) (F : Equiv.Perm (X l) → ℝ),
      av l β 0 (fun σ => F ((Equiv.addRight c).trans (σ.trans (Equiv.addRight c).symm))) =
        av l β 0 F := by
    intro l β c F
    have hlen : ∀ (σ : Equiv.Perm (X l)) (x : X l),
        len ((Equiv.addRight c).trans (σ.trans (Equiv.addRight c).symm)) x
          = len σ (Equiv.addRight c x) :=
      fun σ x => FerroAux.shiftInv_len (Equiv.addRight c) σ (V l + 1) x
    have hwt : ∀ σ : Equiv.Perm (X l),
        wt 0 ((Equiv.addRight c).trans (σ.trans (Equiv.addRight c).symm)) = wt 0 σ := by
      intro σ
      simp only [wt, hlen]
      exact Equiv.prod_comp (Equiv.addRight c)
        (fun x => (2*Real.cosh ((0:ℝ)*(len σ x:ℝ)/2))^((1:ℝ)/len σ x))
    have htip : ∀ b : E l,
        tip (((Equiv.addRight c).symm b.1, b.2) : E l) = (Equiv.addRight c).symm (tip b) := by
      intro b
      funext i
      simp only [tip, Equiv.addRight_symm, Equiv.coe_addRight]
      show (b.1 i + -c i + if i = b.2 then 1 else 0) = (b.1 i + if i = b.2 then 1 else 0) + -c i
      ring
    have hnet : ∀ (n : ℕ) (e : Fin n → E l),
        net (fun i => (((Equiv.addRight c).symm (e i).1, (e i).2) : E l))
          = (Equiv.addRight c).trans ((net e).trans (Equiv.addRight c).symm) := by
      intro n e
      have := FerroAux.shiftInv_foldl (α := X l) (Equiv.addRight c) (fun b : E l => b.1)
        (fun b : E l => tip b)
        (fun b : E l => (((Equiv.addRight c).symm b.1, b.2) : E l)) (fun b => rfl) htip e
        (List.finRange n) 1
      have h1 : (Equiv.addRight c).trans ((1 : Equiv.Perm (X l)).trans (Equiv.addRight c).symm) = 1 := by
        ext x; simp
      rw [h1] at this
      exact this
    show tot l β (fun σ => wt 0 σ * F ((Equiv.addRight c).trans (σ.trans (Equiv.addRight c).symm)))
          / tot l β (wt 0)
       = tot l β (fun σ => wt 0 σ * F σ) / tot l β (wt 0)
    congr 1
    show (∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l,
            (wt 0 (net e) * F ((Equiv.addRight c).trans ((net e).trans (Equiv.addRight c).symm)))))
       = ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, (wt 0 (net e) * F (net e)))
    congr 1
    funext n
    congr 1
    have hsum : ∀ g : Equiv.Perm (X l) → ℝ,
        ∑ e : Fin n → E l, g ((Equiv.addRight c).trans ((net e).trans (Equiv.addRight c).symm))
          = ∑ e : Fin n → E l, g (net e) := by
      intro g
      simp only [← hnet]
      exact Equiv.sum_comp (Equiv.piCongrRight (fun _ : Fin n =>
        (Equiv.prodCongr (Equiv.addRight c).symm (Equiv.refl (Fin 3))))) (fun e => g (net e))
    rw [← hsum (fun σ => wt 0 σ * F σ)]
    simp only [hwt]
  have hmodadd : ∀ (l : ℕ) (x c : Z), modL l (x + c) = modL l x + modL l c := by
    intro l x c
    funext i
    show (((x + c) i : ℤ) : ZMod (l+3)) = ((x i : ℤ) : ZMod (l+3)) + ((c i : ℤ) : ZMod (l+3))
    rw [Pi.add_apply, Int.cast_add]
  have key : ∀ (L : ℕ) (z : ℕ → Z), (∀ i < L, ∀ j < L, z i = z j → z (i+1) = z (j+1)) →
      Filter.Tendsto (fun l => av l β 0
        (fun σ => if ∀ i < L, σ (modL l (z i)) = modL l (z (i+1)) then 1 else 0))
        Filter.atTop (nhds (μ {ω | ∀ i < L, π ω (z i) = z (i+1)}).toReal) := by
    intro L z hcons
    let B0 : Finset Z := (Finset.range L).image z
    let f0 : Z → Z := fun x => if h : ∃ i, i < L ∧ z i = x then z (h.choose + 1) else 0
    have hf0 : ∀ i < L, f0 (z i) = z (i+1) := by
      intro i hi
      have h : ∃ j, j < L ∧ z j = z i := ⟨i, hi, rfl⟩
      show (if h : ∃ j, j < L ∧ z j = z i then z (h.choose + 1) else 0) = _
      rw [dif_pos h]
      exact hcons _ h.choose_spec.1 _ hi h.choose_spec.2
    have hiff : ∀ (R : Z → Z → Prop), (∀ x ∈ B0, R x (f0 x)) ↔ ∀ i < L, R (z i) (z (i+1)) := by
      intro R
      constructor
      · intro h i hi
        have := h (z i) (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩)
        rwa [hf0 i hi] at this
      · intro h x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        rw [hf0 i (Finset.mem_range.1 hi)]
        exact h i (Finset.mem_range.1 hi)
    have h0 := hav B0 f0
    have e1 : {ω | ∀ x ∈ B0, π ω x = f0 x} = {ω | ∀ i < L, π ω (z i) = z (i+1)} := by
      ext ω
      exact hiff (fun x y => π ω x = y)
    have e2 : ∀ l : ℕ, (fun σ : Equiv.Perm (X l) =>
        if ∀ x ∈ B0, σ (modL l x) = modL l (f0 x) then (1:ℝ) else 0) =
        (fun σ => if ∀ i < L, σ (modL l (z i)) = modL l (z (i+1)) then 1 else 0) := by
      intro l
      funext σ
      exact if_congr (hiff (fun x y => σ (modL l x) = modL l y)) rfl rfl
    rw [e1] at h0
    simp only [e2] at h0
    exact h0
  have hinv : ∀ (L : ℕ) (z : ℕ → (Fin 3 → ℤ)) (c : Fin 3 → ℤ),
      μ {ω | ∀ i < L, π ω (z i) = z (i+1)} = μ {ω | ∀ i < L, π ω (z i + c) = z (i+1) + c} := by
    intro L z c
    by_cases hcons : ∀ i < L, ∀ j < L, z i = z j → z (i+1) = z (j+1)
    · have hcons' : ∀ i < L, ∀ j < L, z i + c = z j + c → z (i+1) + c = z (j+1) + c := by
        intro i hi j hj h
        rw [hcons i hi j hj (add_right_cancel h)]
      have k1 := key L z hcons
      have k2 := key L (fun i => z i + c) hcons'
      have e : ∀ l : ℕ, av l β 0
          (fun σ => if ∀ i < L, σ (modL l (z i + c)) = modL l (z (i+1) + c) then 1 else 0) =
          av l β 0 (fun σ => if ∀ i < L, σ (modL l (z i)) = modL l (z (i+1)) then 1 else 0) := by
        intro l
        let G : Equiv.Perm (X l) → ℝ := fun τ =>
          if ∀ i < L, τ (modL l (z i)) = modL l (z (i+1)) then (1:ℝ) else 0
        let G' : Equiv.Perm (X l) → ℝ := fun σ =>
          if ∀ i < L, σ (modL l (z i + c)) = modL l (z (i+1) + c) then (1:ℝ) else 0
        have hfun : G' = fun σ => G ((Equiv.addRight (modL l c)).trans
            (σ.trans (Equiv.addRight (modL l c)).symm)) := by
          funext σ
          refine if_congr (forall_congr' fun i => forall_congr' fun _ => ?_) rfl rfl
          rw [hmodadd, hmodadd]
          simp only [Equiv.trans_apply, Equiv.symm_apply_eq, Equiv.coe_addRight]
        show av l β 0 G' = av l β 0 G
        rw [hfun]
        exact hshift l β (modL l c) G
      have k2' := Filter.Tendsto.congr e k2
      have := tendsto_nhds_unique k1 k2'
      exact (ENNReal.toReal_eq_toReal_iff' (MeasureTheory.measure_ne_top _ _)
        (MeasureTheory.measure_ne_top _ _)).1 this
    · push Not at hcons
      obtain ⟨i, hi, j, hj, hij, hne⟩ := hcons
      have a1 : {ω | ∀ i < L, π ω (z i) = z (i+1)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hne ((h i hi).symm.trans (hij ▸ h j hj))
      have a2 : {ω | ∀ i < L, π ω (z i + c) = z (i+1) + c} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hne (add_right_cancel ((h i hi).symm.trans (hij ▸ h j hj)))
      rw [a1, a2]
  refine ⟨(2*2^(p/2)*2^p*C)/(μ H).toReal, by positivity, ?_⟩
  intro T n k hT hk hkn a ha
  have hmod := FerroAux.modulus μ π hπ hinv p C hp hC (fun n hn => hM n hn) T n k hT hk hkn a ha
  show (μ (H ∩ {ω | ∃ i j : ℕ, i ≤ j ∧ j ≤ T*n ∧ j-i ≤ k ∧
    a*Real.sqrt n < rad (Xn ω j-Xn ω i)})).toReal/(μ H).toReal ≤ _
  rw [div_le_iff₀ hH]
  calc _ ≤ (μ {ω | ∃ i j : ℕ, i ≤ j ∧ j ≤ T*n ∧ j-i ≤ k ∧
        a*Real.sqrt n < rad (Xn ω j-Xn ω i)}).toReal :=
        ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _)
          (MeasureTheory.measure_mono Set.inter_subset_right)
    _ ≤ _ := hmod
    _ = _ := by field_simp
