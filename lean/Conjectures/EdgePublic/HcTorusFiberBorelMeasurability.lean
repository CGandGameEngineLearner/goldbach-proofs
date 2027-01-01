import Mathlib
open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace Fiber486

theorem coord : ∀ (r d : ℕ) (V : Submodule ℚ (Fin r → ℚ)), Module.finrank ℚ V ≤ d →
      ∃ J : Finset (Fin r), J.card ≤ d ∧
        ∀ x ∈ V, ∀ y ∈ V, (∀ j ∈ J, x j=y j) → x=y := by
  classical
  intro r d
  induction d with
  | zero =>
    intro V hd
    have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    refine ⟨∅, le_rfl, ?_⟩
    intro x hx y hy _
    exact ((V.eq_bot_iff.mp hbot) x hx).trans ((V.eq_bot_iff.mp hbot) y hy).symm
  | succ d ih =>
    intro V hd
    by_cases hbot : V = ⊥
    · refine ⟨∅, Nat.zero_le _, ?_⟩
      intro x hx y hy _
      exact ((V.eq_bot_iff.mp hbot) x hx).trans ((V.eq_bot_iff.mp hbot) y hy).symm
    obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    let p : (Fin r → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj i
    let W := V ⊓ p.ker
    have hlt : W < V := by
      refine lt_of_le_not_ge inf_le_left (fun h => ?_)
      exact hi (LinearMap.mem_ker.mp (h hv).2)
    have hr := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨J, hJ, hs⟩ := ih W (by omega)
    refine ⟨insert i J, (Finset.card_insert_le i J).trans (Nat.succ_le_succ hJ), ?_⟩
    intro x hx y hy he
    have hxy : x-y ∈ W := ⟨V.sub_mem hx hy,
      LinearMap.mem_ker.mpr (sub_eq_zero.mpr (he i (Finset.mem_insert_self _ _)))⟩
    exact sub_eq_zero.mp (hs _ hxy 0 W.zero_mem
      (fun j hj => sub_eq_zero.mpr (he j (Finset.mem_insert_of_mem hj))))

theorem count : ∀ (T G : Type) [CommGroup T] [Group G] [TopologicalSpace T]
      [IsTopologicalGroup T] [MeasurableSpace T] [BorelSpace T]
      (μ : MeasureTheory.Measure T) [μ.IsHaarMeasure]
      (K Λ : Subgroup T) (i : T →* G) (h : G) (A : Set G)
      (r d L : ℕ) (root : Λ → Fin r → ℤ)
      (V : Submodule ℚ (Fin r → ℚ)),
      let E := {s:T | i s*h ∈ A}
      let S := {c:Λ | ∃ k ∈ K, c.val⁻¹*k ∈ E}
      μ (K:Set T)=1 → Function.Injective root → Module.finrank ℚ V ≤ d →
      (∀ c, (fun j => (root c j:ℚ)) ∈ V) →
      (∀ k ∈ K, ∃ c:Λ, i c.val*(i k*h) ∈ A) →
      (∀ c b:Λ, ∀ k ∈ K, ∀ l ∈ K, ∀ u ∈ A, ∀ v ∈ A,
        i (c.val⁻¹*b.val*k*l⁻¹)=u*v⁻¹ → ∀ j, |root c j-root b j| ≤ (L:ℤ)) →
      (K:Set T) ⊆ ⋃ c ∈ S, (fun e => c.val*e) '' E ∧
      S.Finite ∧ S.ncard ≤ (2*L+1)^d ∧
      1 ≤ (((2*L+1)^d:ℕ):ENNReal)*μ E := by
  classical
  intro T G _ _ _ _ _ _ μ _ K Λ i h A r d L root V E S hK hrank hd hV hA hb
  have hpoint (k : T) (hk : k ∈ K) : ∃ c ∈ S, c.val⁻¹ * k ∈ E := by
    obtain ⟨c, hc⟩ := hA k hk
    have he : (c⁻¹ : Λ).val⁻¹ * k ∈ E := by
      change i (c.val⁻¹⁻¹ * k) * h ∈ A
      rwa [inv_inv, map_mul, mul_assoc]
    exact ⟨c⁻¹, ⟨k, hk, he⟩, he⟩
  have hcover : (K:Set T) ⊆ ⋃ c ∈ S, (fun e => c.val*e) '' E := by
    intro k hk
    obtain ⟨c, hc, he⟩ := hpoint k hk
    exact Set.mem_iUnion₂.mpr ⟨c, hc, _, he, mul_inv_cancel_left _ _⟩
  have hbound (c b : Λ) (hc : c ∈ S) (hb' : b ∈ S) (j : Fin r) :
      |root c j - root b j| ≤ (L : ℤ) := by
    obtain ⟨k, hk, hu⟩ := hc
    obtain ⟨l, hl, hv⟩ := hb'
    refine hb c b k hk l hl (i (c.val⁻¹ * k) * h) hu (i (b.val⁻¹ * l) * h) hv ?_ j
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right, ← map_inv, ← map_mul]
    congr 1
    rw [mul_inv_rev, inv_inv]
    ac_rfl
  obtain ⟨c₀, hc₀, _⟩ := hpoint 1 K.one_mem
  obtain ⟨J, hJ, hcoord⟩ := coord r d V hd
  let code : S → ↥J → Fin (2 * L + 1) := fun c j =>
    ⟨(root c.val j.val - root c₀ j.val + (L : ℤ)).toNat, by
      have he := (abs_le.mp (hbound _ _ c.property hc₀ j.val)).2
      omega⟩
  have hinj : Function.Injective code := by
    intro c b he
    apply Subtype.ext
    apply hrank
    have heq := hcoord _ (hV c.val) _ (hV b.val) (by
      intro j hj
      have hh := congrArg Fin.val (congrFun he ⟨j,hj⟩)
      have hc := (abs_le.mp (hbound _ _ c.property hc₀ j)).1
      have hb'' := (abs_le.mp (hbound _ _ b.property hc₀ j)).1
      dsimp only [code] at hh
      exact congrArg (fun z : ℤ => (z : ℚ)) (show root c.val j = root b.val j by omega))
    funext j
    exact_mod_cast congrFun heq j
  have hfin : S.Finite := Set.finite_coe_iff.mp (Finite.of_injective code hinj)
  have hcard : S.ncard ≤ (2*L+1)^d := by
    have hcode := Nat.card_le_card_of_injective code hinj
    rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hcode
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hcode
    exact hcode.trans (Nat.pow_le_pow_right (by omega) hJ)
  refine ⟨hcover, hfin, hcard, ?_⟩
  let _ := hfin.fintype
  let F : S → Set T := fun c => (fun k => c.val.val⁻¹ * k) ⁻¹' E
  have hsub : (K : Set T) ⊆ ⋃ c : S, F c := by
    intro k hk
    obtain ⟨c, hc, he⟩ := hpoint k hk
    exact Set.mem_iUnion.mpr ⟨⟨c,hc⟩, he⟩
  calc
    1 = μ (K : Set T) := hK.symm
    _ ≤ μ (⋃ c : S, F c) := measure_mono hsub
    _ ≤ ∑ c : S, μ (F c) := measure_iUnion_fintype_le μ F
    _ = (S.ncard : ENNReal) * μ E := by
      simp only [F, measure_preimage_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Nat.card_coe_set_eq S, Nat.card_eq_fintype_card]
    _ ≤ _ := mul_le_mul_left (by exact_mod_cast hcard) _




def shellSeq (q a c : ℝ) (n : ℕ) := (1+(n:ℝ))^a*q^(-c*(n:ℝ))

theorem shellPos {q : ℝ} (hq : 1 < q) (a c : ℝ) (n : ℕ) :
    0 ≤ shellSeq q a c n := by
  have h : 0 < q := by linarith
  unfold shellSeq
  positivity

theorem shellSum {q a c : ℝ} (hq : 1 < q) (hc : 0 < c) :
    Summable (shellSeq q a c) := by
  have hq0 : 0 < q := by linarith
  let r := q ^ (-c)
  have hr : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr.le]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  let F : ℕ → ℝ := fun n => (n:ℝ) ^ ⌈a⌉₊ * r ^ n
  have h0 : Summable F := summable_pow_mul_geometric_of_norm_lt_one ⌈a⌉₊ hr1
  have h1 : Summable (fun n : ℕ => F (n+1) * r⁻¹) :=
    ((summable_nat_add_iff (f := F) 1).mpr h0).mul_right _
  refine Summable.of_nonneg_of_le (shellPos hq a c) ?_ h1
  intro n
  have h2 : F (n+1) * r⁻¹ = (1+(n:ℝ))^⌈a⌉₊ * r^n := by
    dsimp only [F]
    rw [Nat.cast_add, Nat.cast_one, add_comm (n:ℝ), pow_succ r, mul_assoc,
      mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
  rw [h2, shellSeq, Real.rpow_mul hq0.le, Real.rpow_natCast]
  have h3 : (1+(n:ℝ))^a ≤ (1+(n:ℝ))^⌈a⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by simp) (Nat.le_ceil a)
  exact mul_le_mul_of_nonneg_right h3 (pow_nonneg hr.le n)

theorem shellStep {q a c : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (n j : ℕ) :
    shellSeq q a c (n+j) ≤ shellSeq q a c n * shellSeq q a c j := by
  have hq0 : 0 < q := by linarith
  unfold shellSeq
  rw [Nat.cast_add, mul_add, Real.rpow_add hq0, mul_mul_mul_comm
    ((1+(n:ℝ))^a) _ ((1+(j:ℝ))^a), ← Real.mul_rpow (by positivity) (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Real.rpow_le_rpow (by positivity) (by nlinarith [show 0 ≤ (n:ℝ) * j by positivity]) ha

theorem shellBound {X : Type} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} {f g : X → ℝ} (hs : MeasurableSet S) (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (hg : Integrable g μ) (A : ℝ) (h : ∀ x ∈ S, f x ≤ A * g x) :
    IntegrableOn f S μ ∧ (∫ x in S, f x ∂μ) ≤ A * ∫ x in S, g x ∂μ := by
  have hh : IntegrableOn (fun x => A * g x) S μ := (hg.const_mul A).integrableOn
  have hi : IntegrableOn f S μ := by
    refine Integrable.mono' hh hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_of_nonneg (h0 x)]
    exact h x hx
  refine ⟨hi, ?_⟩
  rw [← integral_const_mul]
  exact setIntegral_mono_on hi hh hs h

theorem shellTail {X : Type} [MeasurableSpace X] {μ : Measure X}
    {v : X → ℤ} (hv : Measurable v) {W : X → ℝ} (hw : ∀ x, 0 ≤ W x)
    {q a c M : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hc : 0 < c) (hM : 0 ≤ M)
    (he : ∀ k : ℕ, IntegrableOn W {x | v x = (k:ℤ)} μ ∧
      (∫ x in {x | v x = (k:ℤ)}, W x ∂μ) ≤ M * shellSeq q a c k)
    (n : ℕ) :
    IntegrableOn W {x | (n:ℤ) ≤ v x} μ ∧
      (∫ x in {x | (n:ℤ) ≤ v x}, W x ∂μ) ≤
        (M * ∑' j, shellSeq q a c j) * shellSeq q a c n := by
  let T := fun j : ℕ => {x | v x = ((n+j:ℕ):ℤ)}
  have ht : {x | (n:ℤ) ≤ v x} = ⋃ j, T j := by
    ext x
    simp only [T, mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      exact ⟨(v x - n).toNat, by omega⟩
    · rintro ⟨j,hj⟩
      omega
  have hm (j : ℕ) : MeasurableSet (T j) := hv (measurableSet_singleton _)
  have hd : Pairwise (Function.onFun Disjoint T) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    change v x = ((n+i:ℕ):ℤ) at hi
    change v x = ((n+j:ℕ):ℤ) at hj
    omega
  have hle (j : ℕ) : (∫ x in T j, W x ∂μ) ≤
      M * shellSeq q a c n * shellSeq q a c j := by
    refine (he (n+j)).2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (shellStep hq ha n j) hM
  have hsum := (shellSum (a := a) hq hc).mul_left (M * shellSeq q a c n)
  have hsi : Summable (fun j => ∫ x in T j, W x ∂μ) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg hw) hle hsum
  have hu : IntegrableOn W (⋃ j, T j) μ := by
    refine integrableOn_iUnion_of_summable_integral_norm (fun j => (he (n+j)).1) ?_
    simpa only [fun x => Real.norm_of_nonneg (hw x)] using hsi
  rw [ht]
  refine ⟨hu, ?_⟩
  rw [integral_iUnion hm hd hu, mul_right_comm M, ← tsum_mul_left]
  exact hsi.tsum_le_tsum hle hsum

theorem shellAlg {A q : ℝ} (hA : 0 < A) (hq : 0 < q) (κ σ δ ε t : ℝ) :
    A * (A^2 * q^(σ*t))^ε * q^(δ*t) * (A * q^(-κ*t)) =
      (A^2)^(1+ε) * q^(-(κ-δ-σ*ε)*t) := by
  have ht : -(κ-δ-σ*ε)*t = σ*t*ε+δ*t+(-κ*t) := by ring
  rw [ht, Real.rpow_add hq, Real.rpow_add hq, Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_mul hq.le (σ*t) ε, Real.rpow_add (show 0 < A^2 by positivity),
    Real.rpow_one]
  ring

theorem shellAlg2 {B t : ℝ} (hB : 0 < B) (ht : 0 < t) (d : ℕ) (ε : ℝ) :
    ((B*t^d)^2)^(1+ε) = (B^2)^(1+ε) * t^(2*(d:ℝ)*(1+ε)) := by
  rw [mul_pow, Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_mul ht.le (2*(d:ℝ)), mul_comm (2:ℝ) (d:ℝ), Real.rpow_mul ht.le,
    Real.rpow_two, Real.rpow_natCast]

theorem shellWeigh {A q y g σ δ ε t z : ℝ} (hA : 0 < A) (hq : 1 < q)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) (ht : z ≤ t)
    (hy : 0 ≤ y) (hg : g ≤ A*q^(σ*t)) (hy' : y ≤ A*g) :
    y^(1+ε)*q^(δ*z) ≤ (A*(A^2*q^(σ*t))^ε*q^(δ*t))*g := by
  have hq0 : 0 < q := by linarith
  have hle : y ≤ A^2*q^(σ*t) := by
    rw [sq, mul_assoc]
    exact hy'.trans (mul_le_mul_of_nonneg_left hg hA.le)
  rw [Real.rpow_one_add' hy (by positivity)]
  calc
    _ ≤ (A*g) * (A^2*q^(σ*t))^ε * q^(δ*t) := by
      refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hq.le
        (mul_le_mul_of_nonneg_left ht hd)) (by positivity) ?_
      · exact mul_le_mul hy' (Real.rpow_le_rpow hy hle he) (by positivity) (hy.trans hy')
      · exact mul_nonneg (hy.trans hy') (by positivity)
    _ = _ := by ring
theorem shells : (∀ (X : Type) [MeasurableSpace X] (μ : MeasureTheory.Measure X)
      [MeasureTheory.IsFiniteMeasure μ] (v:X → ℤ) (d:ℕ) (F : X → ℂ) (g:X → ℝ)
      (q B κ σ δ ε : ℝ),
      let S := fun k:ℕ => {x | v x = (k:ℤ)}
      1<q → 0<B → 0<κ → 0≤σ → 0≤δ → 0≤ε → δ+σ*ε<κ →
      Measurable v → Measurable F → MeasureTheory.Integrable g μ →
      (∀ x, 0 ≤ g x) →
      (∀ n:ℕ, (∫ x in S n, g x ∂μ) ≤ B*(1+(n:ℝ))^d*q^(-κ*(n:ℝ))) →
      (∀ n:ℕ, ∀ x, v x ≤ (n:ℤ) → g x ≤ B*(1+(n:ℝ))^d*q^(σ*n) ∧
        ‖F x‖ ≤ B*(1+(n:ℝ))^d*g x) →
      let W := fun x => ‖F x‖^(1+ε)*q^(δ*v x)
      MeasureTheory.Integrable W μ ∧ ∃ C:ℝ, 0<C ∧ ∀ n:ℕ,
        (∫ x in S n, ‖F x‖ ∂μ) ≤ C*(1+(n:ℝ))^(2*d)*q^(-κ*(n:ℝ)) ∧
        (∫ x in {x | (n:ℤ) ≤ v x}, W x ∂μ) ≤
          C*(1+(n:ℝ))^(2*(d:ℝ)*(1+ε))*q^(-(κ-δ-σ*ε)*(n:ℝ))) := by
  intro X _ μ _ v d F g q B κ σ δ ε S hq hB hκ hσ hδ hε hgap hv hF hg hg0 hmass hb W
  have hq0 : 0 < q := by linarith
  let A := fun n : ℕ => B * (1+(n:ℝ))^d
  let H := fun n : ℕ => A n * ((A n)^2 * q^(σ*n))^ε * q^(δ*n)
  let a := 2*(d:ℝ)*(1+ε)
  let c := κ-δ-σ*ε
  let M := (B^2)^(1+ε)
  have ha : 0 ≤ a := by unfold a; positivity
  have hc : 0 < c := by unfold c; linarith
  have hM : 0 ≤ M := by unfold M; positivity
  have hA (n : ℕ) : 0 < A n := by unfold A; positivity
  have hH (n : ℕ) : 0 ≤ H n := by
    have := hA n
    unfold H
    positivity
  have hvR : Measurable fun x => (v x : ℝ) :=
    (measurable_of_countable (fun z : ℤ => (z:ℝ))).comp hv
  have hW : Measurable W :=
    (hF.norm.pow_const _).mul (measurable_const.pow (measurable_const.mul hvR))
  have hW0 (x : X) : 0 ≤ W x := by unfold W; positivity
  have hS (n : ℕ) : MeasurableSet (S n) := hv (measurableSet_singleton (n:ℤ))
  have hlocal (n : ℕ) (x : X) (hx : v x ≤ (n:ℤ)) : W x ≤ H n * g x :=
    shellWeigh (hA n) hq hδ hε (show (v x:ℝ) ≤ (n:ℝ) by exact_mod_cast hx)
      (norm_nonneg _) (hb n x hx).1 (hb n x hx).2
  have he (n : ℕ) : IntegrableOn W (S n) μ ∧
      (∫ x in S n, W x ∂μ) ≤ M * shellSeq q a c n := by
    have hh := shellBound (hS n) hW hW0 hg (H n)
      (fun x hx => hlocal n x (le_of_eq hx))
    refine ⟨hh.1, hh.2.trans ((mul_le_mul_of_nonneg_left (hmass n) (hH n)).trans ?_)⟩
    change H n * (A n * q^(-κ*(n:ℝ))) ≤ _
    unfold H
    rw [shellAlg (hA n) hq0]
    unfold A
    rw [shellAlg2 hB (by positivity)]
    unfold shellSeq
    rw [mul_assoc]
  have ht := shellTail hv hW0 hq ha hc hM he
  have hi : Integrable W μ := by
    have hn := (shellBound (measurableSet_le hv (measurable_const (a := ((0:ℕ):ℤ))))
      hW hW0 hg (H 0) (fun x h => hlocal 0 x h)).1
    have hu := hn.union (ht 0).1
    rw [show {x | v x ≤ ((0:ℕ):ℤ)} ∪ {x | ((0:ℕ):ℤ) ≤ v x} = Set.univ by
      ext x; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _,
      integrableOn_univ] at hu
    exact hu
  let C := max (B^2) (M * ∑' j, shellSeq q a c j)
  refine ⟨hi, C, lt_of_lt_of_le (by positivity : 0 < B^2) (le_max_left _ _), ?_⟩
  intro n
  constructor
  · have hh := shellBound (hS n) hF.norm (fun x => norm_nonneg (F x)) hg (A n)
      (fun x hx => (hb n x (le_of_eq hx)).2)
    refine hh.2.trans ((mul_le_mul_of_nonneg_left (hmass n) (hA n).le).trans ?_)
    change A n * (A n * q^(-κ*(n:ℝ))) ≤ _
    rw [← mul_assoc, ← sq]
    unfold A
    rw [mul_pow, mul_comm 2 d, pow_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  · refine (ht n).2.trans ?_
    change _ ≤ C * (1+(n:ℝ))^a * q^(-c*(n:ℝ))
    rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (shellPos hq a c n)



theorem bound : (∀ (Q G : Type) [MeasurableSpace Q] [MeasurableSpace G]
      (ν : MeasureTheory.Measure Q) (μ : MeasureTheory.Measure G)
      (f : Q → ℂ) (F : G → ℂ) (A : Set G) (vol : Q → ℝ) (C : ℝ),
      0 < C → MeasureTheory.IntegrableOn (fun g => ‖F g‖) A μ →
      MeasureTheory.AEStronglyMeasurable f ν →
      MeasureTheory.Integrable (fun y => vol y*‖f y‖) ν →
      (∀ y, f y ≠ 0 → 1 ≤ C*vol y) →
      (∫ g in A, ‖F g‖ ∂μ)=(∫ y, vol y*‖f y‖ ∂ν) →
      MeasureTheory.Integrable f ν ∧ ‖∫ y, f y ∂ν‖ ≤ C*(∫ g in A, ‖F g‖ ∂μ)) := by
  intro Q G _ _ ν μ f F A vol C _ _ hf hi hv he
  have hC := hi.const_mul C
  have hle : ∀ᵐ y ∂ν, ‖f y‖ ≤ C * (vol y * ‖f y‖) := by
    apply Filter.Eventually.of_forall
    intro y
    by_cases hy : f y = 0
    · simp [hy]
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) (hv y hy)
  refine ⟨hC.mono' hf hle, ?_⟩
  rw [he, ← integral_const_mul]
  exact norm_integral_le_of_norm_le hC hle

theorem torus : (∀ (G T Q : Type) [TopologicalSpace G] [TopologicalSpace T] [TopologicalSpace Q]
      [MeasurableSpace Q] [BorelSpace Q] (ν : MeasureTheory.Measure Q)
      (π : G × T → G) (g : G) (x : T) (K : Set Q) (V : Set T)
      (Ω : G → ℂ) (f : T × Q → ℂ),
      IsOpen V → x ∈ V → IsCompact K → ν K ≠ ⊤ →
      (∀ U:Set T, IsOpen U → x ∈ U → ∃ O:Set G, IsOpen O ∧ π (g,x) ∈ O ∧
        O ⊆ π '' (Set.univ ×ˢ U)) →
      (∀ y ∈ V, ∀ h, Ω (π (h,y)) = ∫ z in K, f (y,z) ∂ν) →
      (∀ z ∈ K, ∃ U:Set (T × Q), IsOpen U ∧ (x,z) ∈ U ∧ ∀ u ∈ U, f u=f (x,z)) →
      ∃ O:Set G, IsOpen O ∧ π (g,x) ∈ O ∧ ∀ p ∈ O, Ω p=Ω (π (g,x))) := by
  intro G T Q _ _ _ _ _ ν π g x K V Ω f hV hx hK _ hopen hΩ hf
  let E : Set (T × Q) := {u | f u = f (x,u.2)}
  have hsub : ({x} : Set T) ×ˢ K ⊆ interior E := by
    rintro ⟨y,z⟩ ⟨hy,hz⟩
    change y = x at hy
    subst y
    obtain ⟨W,hW,hxz,hconst⟩ := hf z hz
    let q : T × Q → T × Q := fun u => (x,u.2)
    have hq : Continuous q := continuous_const.prodMk continuous_snd
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset ((hW.inter (hW.preimage hq)).mem_nhds
      (show (x,z) ∈ W ∩ q ⁻¹' W from ⟨hxz,hxz⟩)) ?_)
    rintro u ⟨hu,hu'⟩
    exact (hconst u hu).trans (hconst (q u) hu').symm
  obtain ⟨U,W,hU,hW,hxU,hKW,hUW⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior hsub
  obtain ⟨O,hO,hg,hπ⟩ := hopen (U ∩ V) (hU.inter hV) ⟨hxU rfl,hx⟩
  refine ⟨O,hO,hg,?_⟩
  intro p hp
  obtain ⟨⟨h,y⟩,⟨_,hy⟩,rfl⟩ := hπ hp
  rw [hΩ y hy.2 h, hΩ x hx g]
  apply integral_congr_ae
  have hmem : ∀ᵐ z ∂ν.restrict K, z ∈ W :=
    ae_restrict_of_ae_restrict_of_subset hKW (ae_restrict_mem hW.measurableSet)
  exact hmem.mono fun z hz => interior_subset (hUW (show (y,z) ∈ U ×ˢ W from ⟨hy.1,hz⟩))

theorem last : (∀ (Y Z : Type) [MeasurableSpace Y] [MeasurableSpace Z]
      (μ : MeasureTheory.Measure Y) (ν : MeasureTheory.Measure Z)
      (r : ℕ) (s : Fin r → Z → Y) (f:Y → ℂ) (g:Z → ℂ),
      0<r → (∀ i z, f (s i z) = g z) →
      (∫ y, f y ∂μ)=(∫ z, ∑ i, f (s i z) ∂ν) →
      (∫ z, g z ∂ν)=(∫ y, f y ∂μ)/(r:ℂ) ∧
      ‖∫ z, g z ∂ν‖ ≤ ‖∫ y, f y ∂μ‖ ∧
      (r=1 → (∫ z, g z ∂ν)=(∫ y, f y ∂μ))) := by
  intro Y Z _ _ μ ν r s f g hr hfg he
  have hsum (z : Z) : (∑ i, f (s i z)) = (r:ℂ)*g z := by
    simp [hfg, nsmul_eq_mul]
  simp_rw [hsum] at he
  rw [integral_const_mul] at he
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [he]
  refine ⟨(mul_div_cancel_left₀ _ hr').symm, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hr)
  · intro h
    simp [h]


end Fiber486

theorem Conjectures.EdgePublic.HcTorusFiberBorelMeasurability : (by
  classical
  exact ((∀ (r d : ℕ) (V : Submodule ℚ (Fin r → ℚ)), Module.finrank ℚ V ≤ d →
      ∃ J : Finset (Fin r), J.card ≤ d ∧
        ∀ x ∈ V, ∀ y ∈ V, (∀ j ∈ J, x j=y j) → x=y) ∧
    (∀ (T G : Type) [CommGroup T] [Group G] [TopologicalSpace T]
      [IsTopologicalGroup T] [MeasurableSpace T] [BorelSpace T]
      (μ : MeasureTheory.Measure T) [μ.IsHaarMeasure]
      (K Λ : Subgroup T) (i : T →* G) (h : G) (A : Set G)
      (r d L : ℕ) (root : Λ → Fin r → ℤ)
      (V : Submodule ℚ (Fin r → ℚ)),
      let E := {s:T | i s*h ∈ A}
      let S := {c:Λ | ∃ k ∈ K, c.val⁻¹*k ∈ E}
      μ (K:Set T)=1 → Function.Injective root → Module.finrank ℚ V ≤ d →
      (∀ c, (fun j => (root c j:ℚ)) ∈ V) →
      (∀ k ∈ K, ∃ c:Λ, i c.val*(i k*h) ∈ A) →
      (∀ c b:Λ, ∀ k ∈ K, ∀ l ∈ K, ∀ u ∈ A, ∀ v ∈ A,
        i (c.val⁻¹*b.val*k*l⁻¹)=u*v⁻¹ → ∀ j, |root c j-root b j| ≤ (L:ℤ)) →
      (K:Set T) ⊆ ⋃ c ∈ S, (fun e => c.val*e) '' E ∧
      S.Finite ∧ S.ncard ≤ (2*L+1)^d ∧
      1 ≤ (((2*L+1)^d:ℕ):ENNReal)*μ E) ∧
    (∀ (Q G : Type) [MeasurableSpace Q] [MeasurableSpace G]
      (ν : MeasureTheory.Measure Q) (μ : MeasureTheory.Measure G)
      (f : Q → ℂ) (F : G → ℂ) (A : Set G) (vol : Q → ℝ) (C : ℝ),
      0 < C → MeasureTheory.IntegrableOn (fun g => ‖F g‖) A μ →
      MeasureTheory.AEStronglyMeasurable f ν →
      MeasureTheory.Integrable (fun y => vol y*‖f y‖) ν →
      (∀ y, f y ≠ 0 → 1 ≤ C*vol y) →
      (∫ g in A, ‖F g‖ ∂μ)=(∫ y, vol y*‖f y‖ ∂ν) →
      MeasureTheory.Integrable f ν ∧ ‖∫ y, f y ∂ν‖ ≤ C*(∫ g in A, ‖F g‖ ∂μ)) ∧
    (∀ (X : Type) [MeasurableSpace X] (μ : MeasureTheory.Measure X)
      [MeasureTheory.IsFiniteMeasure μ] (v:X → ℤ) (d:ℕ) (F : X → ℂ) (g:X → ℝ)
      (q B κ σ δ ε : ℝ),
      let S := fun k:ℕ => {x | v x = (k:ℤ)}
      1<q → 0<B → 0<κ → 0≤σ → 0≤δ → 0≤ε → δ+σ*ε<κ →
      Measurable v → Measurable F → MeasureTheory.Integrable g μ →
      (∀ x, 0 ≤ g x) →
      (∀ n:ℕ, (∫ x in S n, g x ∂μ) ≤ B*(1+(n:ℝ))^d*q^(-κ*(n:ℝ))) →
      (∀ n:ℕ, ∀ x, v x ≤ (n:ℤ) → g x ≤ B*(1+(n:ℝ))^d*q^(σ*n) ∧
        ‖F x‖ ≤ B*(1+(n:ℝ))^d*g x) →
      let W := fun x => ‖F x‖^(1+ε)*q^(δ*v x)
      MeasureTheory.Integrable W μ ∧ ∃ C:ℝ, 0<C ∧ ∀ n:ℕ,
        (∫ x in S n, ‖F x‖ ∂μ) ≤ C*(1+(n:ℝ))^(2*d)*q^(-κ*(n:ℝ)) ∧
        (∫ x in {x | (n:ℤ) ≤ v x}, W x ∂μ) ≤
          C*(1+(n:ℝ))^(2*(d:ℝ)*(1+ε))*q^(-(κ-δ-σ*ε)*(n:ℝ))) ∧
    (∀ (G T Q : Type) [TopologicalSpace G] [TopologicalSpace T] [TopologicalSpace Q]
      [MeasurableSpace Q] [BorelSpace Q] (ν : MeasureTheory.Measure Q)
      (π : G × T → G) (g : G) (x : T) (K : Set Q) (V : Set T)
      (Ω : G → ℂ) (f : T × Q → ℂ),
      IsOpen V → x ∈ V → IsCompact K → ν K ≠ ⊤ →
      (∀ U:Set T, IsOpen U → x ∈ U → ∃ O:Set G, IsOpen O ∧ π (g,x) ∈ O ∧
        O ⊆ π '' (Set.univ ×ˢ U)) →
      (∀ y ∈ V, ∀ h, Ω (π (h,y)) = ∫ z in K, f (y,z) ∂ν) →
      (∀ z ∈ K, ∃ U:Set (T × Q), IsOpen U ∧ (x,z) ∈ U ∧ ∀ u ∈ U, f u=f (x,z)) →
      ∃ O:Set G, IsOpen O ∧ π (g,x) ∈ O ∧ ∀ p ∈ O, Ω p=Ω (π (g,x))) ∧
    ∀ (Y Z : Type) [MeasurableSpace Y] [MeasurableSpace Z]
      (μ : MeasureTheory.Measure Y) (ν : MeasureTheory.Measure Z)
      (r : ℕ) (s : Fin r → Z → Y) (f:Y → ℂ) (g:Z → ℂ),
      0<r → (∀ i z, f (s i z) = g z) →
      (∫ y, f y ∂μ)=(∫ z, ∑ i, f (s i z) ∂ν) →
      (∫ z, g z ∂ν)=(∫ y, f y ∂μ)/(r:ℂ) ∧
      ‖∫ z, g z ∂ν‖ ≤ ‖∫ y, f y ∂μ‖ ∧
      (r=1 → (∫ z, g z ∂ν)=(∫ y, f y ∂μ)))) := by
  classical
  exact ⟨Fiber486.coord, Fiber486.count, Fiber486.bound, Fiber486.shells, Fiber486.torus, Fiber486.last⟩
