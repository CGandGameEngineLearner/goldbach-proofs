import Conjectures.EdgePublic.GeoAnnularReconstruction.KernelLimits
import Conjectures.EdgePublic.GeoAnnularReconstruction.AnalyticRigidity

noncomputable section
open scoped Topology BigOperators
open Filter

namespace GeoAnnular

/-! ### 1. Inner Field and Truncated Matching Distance -/

def innerField (s R : ℝ) (P : Finset ℂ) (z : ℂ) : ℂ :=
  ∑ u ∈ P, pairGrad s R (lift R u) z

def matchDist (P Q : Finset ℂ) : ℝ :=
  if _ : P.card = Q.card then
    min 1 (sInf {d : ℝ | 0 ≤ d ∧ ∃ e : {u // u ∈ P} ≃ {v // v ∈ Q}, ∀ u, ‖u.val - (e u).val‖ ≤ d})
  else 1

lemma matchDist_nonneg (P Q : Finset ℂ) : 0 ≤ matchDist P Q := by
  unfold matchDist
  split_ifs with h
  · refine le_min zero_le_one (Real.sInf_nonneg fun d hd => hd.1)
  · exact zero_le_one

lemma matchDist_le_one (P Q : Finset ℂ) : matchDist P Q ≤ 1 := by
  unfold matchDist
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

lemma matchDist_le_of_equiv {P Q : Finset ℂ} (e : {u // u ∈ P} ≃ {v // v ∈ Q})
    {d : ℝ} (hd : 0 ≤ d) (hbound : ∀ u : {u // u ∈ P}, ‖u.val - (e u).val‖ ≤ d) :
    matchDist P Q ≤ min 1 d := by
  have hcard : P.card = Q.card := by
    have h1 := Fintype.card_congr e
    simpa only [Fintype.card_coe] using h1
  unfold matchDist
  split_ifs
  exact min_le_min le_rfl (csInf_le ⟨0, fun x hx => hx.1⟩ ⟨hd, e, hbound⟩)

lemma exists_equiv_of_matchDist_lt_one {P Q : Finset ℂ} (hlt : matchDist P Q < 1) :
    P.card = Q.card ∧
      ∃ e : {u // u ∈ P} ≃ {v // v ∈ Q}, ∀ u : {u // u ∈ P}, ‖u.val - (e u).val‖ ≤ matchDist P Q := by
  have hcard : P.card = Q.card := by
    by_contra hne
    unfold matchDist at hlt
    split_ifs at hlt
    linarith
  refine ⟨hcard, ?_⟩
  by_cases hP : P.Nonempty
  · unfold matchDist at hlt ⊢
    split_ifs at hlt ⊢
    set S : Set ℝ := {d : ℝ | 0 ≤ d ∧ ∃ e : {u // u ∈ P} ≃ {v // v ∈ Q}, ∀ u, ‖u.val - (e u).val‖ ≤ d}
    have hlt_inf : sInf S < 1 := by
      rcases min_cases (1 : ℝ) (sInf S) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin] at hlt; linarith
      · rwa [hmin] at hlt
    rw [min_eq_right hlt_inf.le]
    let maxDisp (e : {u // u ∈ P} ≃ {v // v ∈ Q}) : ℝ :=
      (Finset.univ.image fun u : {u // u ∈ P} => ‖u.val - (e u).val‖).max'
        (by
          obtain ⟨u₀, hu₀⟩ := hP
          exact ⟨‖u₀ - (e ⟨u₀, hu₀⟩).val‖, Finset.mem_image.mpr ⟨⟨u₀, hu₀⟩, Finset.mem_univ _, rfl⟩⟩)
    have hle_max : ∀ (e : {u // u ∈ P} ≃ {v // v ∈ Q}) (u : {u // u ∈ P}), ‖u.val - (e u).val‖ ≤ maxDisp e :=
      fun e u => Finset.le_max' (Finset.univ.image fun w : {u // u ∈ P} => ‖w.val - (e w).val‖)
        ‖u.val - (e u).val‖ (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
    have hne_eq : (Finset.univ : Finset ({u // u ∈ P} ≃ {v // v ∈ Q})).Nonempty := by
      have hfeq : Fintype.card {u // u ∈ P} = Fintype.card {v // v ∈ Q} := by simpa using hcard
      exact ⟨Fintype.equivOfCardEq hfeq, Finset.mem_univ _⟩
    obtain ⟨e₀, _, he₀_min⟩ := Finset.exists_min_image Finset.univ maxDisp hne_eq
    have hmem_S : maxDisp e₀ ∈ S := by
      refine ⟨?_, e₀, fun u => hle_max e₀ u⟩
      obtain ⟨u₀, hu₀⟩ := hP
      exact (norm_nonneg _).trans (hle_max e₀ ⟨u₀, hu₀⟩)
    have hle_inf : maxDisp e₀ ≤ sInf S := by
      refine le_csInf ⟨maxDisp e₀, hmem_S⟩ fun d hd => ?_
      obtain ⟨_, e, he⟩ := hd
      refine (he₀_min e (Finset.mem_univ e)).trans ?_
      dsimp only [maxDisp]
      rw [Finset.max'_le_iff]
      intro r hr
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hr
      exact he u
    exact ⟨e₀, fun u => (hle_max e₀ u).trans hle_inf⟩
  · have hP0 : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
    have hQ0 : Q = ∅ := Finset.card_eq_zero.mp (by rw [← hcard, hP0]; simp)
    subst hP0; subst hQ0
    exact ⟨Equiv.refl _, fun u => absurd u.property (Finset.notMem_empty _)⟩

private lemma tendsto_sum_finset {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {l : Filter α} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hadd := h1.add h2
    simp only [Finset.sum_insert hi]
    exact hadd

/-! ### 2. Cantor Diagonal Subsequence Extraction -/

/-- Diagonal subsequence extraction: given `x : ℕ → ℕ → ℂ` such that each coordinate `i : ℕ` is
bounded along `k`, extract a strictly increasing `φ : ℕ → ℕ` such that `k ↦ x (φ k) i` converges
for every `i : ℕ`. -/
private lemma exists_subseq_tendsto_nat (x : ℕ → ℕ → ℂ)
    (hbdd : ∀ i : ℕ, ∃ R : ℝ, ∀ k : ℕ, ‖x k i‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (lim : ℕ → ℂ), StrictMono φ ∧ ∀ i : ℕ, Tendsto (fun k => x (φ k) i) atTop (𝓝 (lim i)) := by
  -- Step-by-step refine a sequence of subsequences `ψ : ℕ → ℕ → ℕ`, where `ψ 0 = id`,
  -- `ψ (m + 1) = ψ m ∘ σ_m` (`σ_m` strictly mono) so `k ↦ x (ψ (m + 1) k) m` converges!
  have hstep : ∀ (ψ : ℕ → ℕ) (m : ℕ), StrictMono ψ →
      ∃ (σ : ℕ → ℕ) (L : ℂ), StrictMono σ ∧ Tendsto (fun k => x (ψ (σ k)) m) atTop (𝓝 L) := by
    intro ψ m _
    obtain ⟨R, hR⟩ := hbdd m
    have hcomp : IsCompact (Metric.closedBall (0 : ℂ) (max R 0)) := isCompact_closedBall _ _
    have hmem : ∀ k : ℕ, x (ψ k) m ∈ Metric.closedBall (0 : ℂ) (max R 0) := fun k => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR (ψ k)).trans (le_max_left _ _)
    obtain ⟨L, _, σ, hσ, hlim⟩ := hcomp.tendsto_subseq hmem
    exact ⟨σ, L, hσ, hlim⟩
  let build : ℕ → {p : (ℕ → ℕ) // StrictMono p} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev =>
      let σ := Classical.choose (hstep prev.val m prev.property)
      let hσ := (Classical.choose_spec (Classical.choose_spec (hstep prev.val m prev.property))).1
      ⟨prev.val ∘ σ, prev.property.comp hσ⟩
  have hlim_step : ∀ m : ℕ, ∃ L : ℂ, Tendsto (fun k => x ((build (m + 1)).val k) m) atTop (𝓝 L) := by
    intro m
    let prev := build m
    let hspec := Classical.choose_spec (hstep prev.val m prev.property)
    let L := Classical.choose hspec
    exact ⟨L, (Classical.choose_spec hspec).2⟩
  choose lim hlim using hlim_step
  have hsub : ∀ i j : ℕ, i ≤ j → ∃ τ : ℕ → ℕ, StrictMono τ ∧ (build j).val = (build i).val ∘ τ := by
    intro i j hij
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; exact ⟨id, strictMono_id, rfl⟩
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact ⟨id, strictMono_id, rfl⟩
      · obtain ⟨τ, hτ, hEq⟩ := ih (by omega)
        let σ := Classical.choose (hstep (build j).val j (build j).property)
        let hσ := (Classical.choose_spec (Classical.choose_spec (hstep (build j).val j (build j).property))).1
        refine ⟨τ ∘ σ, hτ.comp hσ, ?_⟩
        change (build j).val ∘ σ = (build i).val ∘ (τ ∘ σ)
        rw [hEq]; rfl
  let φ : ℕ → ℕ := fun k => (build k).val k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    let σ := Classical.choose (hstep (build k).val k (build k).property)
    let hσ := (Classical.choose_spec (Classical.choose_spec (hstep (build k).val k (build k).property))).1
    have h1 : k < σ (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self k) (hσ.id_le (k + 1))
    change (build k).val k < (build k).val (σ (k + 1))
    exact (build k).property h1
  refine ⟨φ, lim, hφ_mono, fun i => ?_⟩
  -- For `k ≥ i + 1`, `φ k = (build (i + 1)).val (τ_k k)` where `τ_k k ≥ k`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim i) ε hε
  refine ⟨max N (i + 1), fun k hk => ?_⟩
  have hki : i + 1 ≤ k := (le_max_right _ _).trans hk
  have hkN : N ≤ k := (le_max_left _ _).trans hk
  obtain ⟨τ, hτ, hEq⟩ := hsub (i + 1) k hki
  have hφk : φ k = (build (i + 1)).val (τ k) := by
    change (build k).val k = (build (i + 1)).val (τ k)
    rw [hEq]; rfl
  rw [hφk]
  exact hN (τ k) (hkN.trans (hτ.id_le k))

/-! ### 3. Boundedness of `pairGrad` Outside `B̄_b` and Planar Packing -/

private lemma planar_finset_card_le {b δ : ℝ} (_hb : 0 < b) (hδ : 0 < δ)
    {P : Finset ℂ} (hPb : ∀ u ∈ P, ‖u‖ ≤ b) (hPsep : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → δ ≤ ‖u - v‖) :
    P.card ≤ (Nat.floor (4 * b / δ) + 1) ^ 2 := by
  let step := δ / 2
  have hstep : 0 < step := by positivity
  let K := Nat.floor (2 * b / step) + 1
  let box : ℂ → ℕ × ℕ := fun z => (Nat.floor ((z.re + b) / step), Nat.floor ((z.im + b) / step))
  have hinj : Set.InjOn box (P : Set ℂ) := by
    intro u hu v hv hEq
    by_contra hne
    have h1 : Nat.floor ((u.re + b) / step) = Nat.floor ((v.re + b) / step) := congrArg Prod.fst hEq
    have h2 : Nat.floor ((u.im + b) / step) = Nat.floor ((v.im + b) / step) := congrArg Prod.snd hEq
    have hu_re : |u.re| ≤ b := (Complex.abs_re_le_norm u).trans (hPb u hu)
    have hv_re : |v.re| ≤ b := (Complex.abs_re_le_norm v).trans (hPb v hv)
    have hu_im : |u.im| ≤ b := (Complex.abs_im_le_norm u).trans (hPb u hu)
    have hv_im : |v.im| ≤ b := (Complex.abs_im_le_norm v).trans (hPb v hv)
    have hd_re : |u.re - v.re| < step := by
      have hu_nn : 0 ≤ (u.re + b) / step := div_nonneg (by linarith [(abs_le.mp hu_re).1]) hstep.le
      have hv_nn : 0 ≤ (v.re + b) / step := div_nonneg (by linarith [(abs_le.mp hv_re).1]) hstep.le
      have hlo1 := Nat.floor_le hu_nn
      have hhi1 := Nat.lt_floor_add_one ((u.re + b) / step)
      have hlo2 := Nat.floor_le hv_nn
      have hhi2 := Nat.lt_floor_add_one ((v.re + b) / step)
      rw [h1] at hlo1 hhi1
      have hdiv : |(u.re - v.re) / step| < 1 := by
        rw [abs_lt]
        have : (u.re - v.re) / step = (u.re + b) / step - (v.re + b) / step := by ring
        rw [this]; constructor <;> linarith
      rwa [abs_div, abs_of_pos hstep, div_lt_one hstep] at hdiv
    have hd_im : |u.im - v.im| < step := by
      have hu_nn : 0 ≤ (u.im + b) / step := div_nonneg (by linarith [(abs_le.mp hu_im).1]) hstep.le
      have hv_nn : 0 ≤ (v.im + b) / step := div_nonneg (by linarith [(abs_le.mp hv_im).1]) hstep.le
      have hlo1 := Nat.floor_le hu_nn
      have hhi1 := Nat.lt_floor_add_one ((u.im + b) / step)
      have hlo2 := Nat.floor_le hv_nn
      have hhi2 := Nat.lt_floor_add_one ((v.im + b) / step)
      rw [h2] at hlo1 hhi1
      have hdiv : |(u.im - v.im) / step| < 1 := by
        rw [abs_lt]
        have : (u.im - v.im) / step = (u.im + b) / step - (v.im + b) / step := by ring
        rw [this]; constructor <;> linarith
      rwa [abs_div, abs_of_pos hstep, div_lt_one hstep] at hdiv
    have hsep := hPsep u hu v hv hne
    have hsq : ‖u - v‖ ^ 2 = (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have h1sq : (u.re - v.re) ^ 2 < step ^ 2 := by
      nlinarith [sq_abs (u.re - v.re), abs_nonneg (u.re - v.re)]
    have h2sq : (u.im - v.im) ^ 2 < step ^ 2 := by
      nlinarith [sq_abs (u.im - v.im), abs_nonneg (u.im - v.im)]
    dsimp [step] at h1sq h2sq
    nlinarith
  have hmaps : Set.MapsTo box (P : Set ℂ) ((Finset.range K ×ˢ Finset.range K : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro u hu
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, box]
    have hu_re : u.re ≤ b := (abs_le.mp ((Complex.abs_re_le_norm u).trans (hPb u hu))).2
    have hu_im : u.im ≤ b := (abs_le.mp ((Complex.abs_im_le_norm u).trans (hPb u hu))).2
    exact ⟨Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hstep.le)),
      Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hstep.le))⟩
  have hcard := Finset.card_le_card_of_injOn box hmaps hinj
  rw [Finset.card_product, Finset.card_range, ← sq] at hcard
  have hKeq : 2 * b / step = 4 * b / δ := by dsimp [step]; ring
  simpa [K, hKeq] using hcard

private lemma exists_const_subseq_fin {N : ℕ} (f : ℕ → ℕ) (hf : ∀ k, f k ≤ N) :
    ∃ (c : ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, f (φ k) = c := by
  let g : ℕ → Fin (N + 1) := fun k => ⟨f k, Nat.lt_succ_of_le (hf k)⟩
  obtain ⟨c, hc_inf⟩ := Finite.exists_infinite_fiber g
  have hS_inf : {k : ℕ | f k = c.val}.Infinite :=
    (Set.infinite_coe_iff.mp hc_inf).mono fun k hk => congrArg Fin.val hk
  refine ⟨c.val, Nat.nth (fun k => f k = c.val), Nat.nth_strictMono hS_inf, fun k => ?_⟩
  exact Nat.nth_mem_of_infinite hS_inf k

private lemma finset_enum_bij (P : Finset ℂ) :
    ∃ p : Fin P.card → ℂ, Function.Injective p ∧ P = Finset.univ.image p := by
  let e := P.equivFin.symm
  refine ⟨fun i => (e i).val, fun i j h => e.injective (Subtype.ext h), ?_⟩
  ext u
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hu; exact ⟨P.equivFin ⟨u, hu⟩, by simp [e]⟩
  · rintro ⟨i, rfl⟩; exact (e i).property

private def gridPt (n : ℕ) : ℂ :=
  match Encodable.decode (α := ℤ × ℤ) n with
  | some (a, c) => ⟨(a : ℝ), (c : ℝ)⟩
  | none => 0

private lemma exists_gridPt_close (z : ℂ) : ∃ n : ℕ, ‖gridPt n - z‖ ≤ 1 := by
  let a : ℤ := Int.floor (z.re + 1 / 2)
  let c : ℤ := Int.floor (z.im + 1 / 2)
  refine ⟨Encodable.encode (a, c), ?_⟩
  have hpt : gridPt (Encodable.encode (a, c)) = ⟨(a : ℝ), (c : ℝ)⟩ := by
    unfold gridPt; rw [Encodable.encodek]
  rw [hpt]
  have ha1 : (a : ℝ) ≤ z.re + 1 / 2 := Int.floor_le _
  have ha2 : z.re + 1 / 2 < (a : ℝ) + 1 := Int.lt_floor_add_one _
  have hc1 : (c : ℝ) ≤ z.im + 1 / 2 := Int.floor_le _
  have hc2 : z.im + 1 / 2 < (c : ℝ) + 1 := Int.lt_floor_add_one _
  have hsq : ‖(⟨(a : ℝ), (c : ℝ)⟩ : ℂ) - z‖ ^ 2 = ((a : ℝ) - z.re) ^ 2 + ((c : ℝ) - z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have h1 : ((a : ℝ) - z.re) ^ 2 ≤ 1 / 4 := by nlinarith
  have h2 : ((c : ℝ) - z.im) ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith [norm_nonneg ((⟨(a : ℝ), (c : ℝ)⟩ : ℂ) - z)]

private lemma pairGrad_uniform_bound (s : ℝ) {b B : ℝ} (hb : 0 < b) (hB : 2 * b + 2 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 10 * B ≤ R → ∀ {y u : ℂ},
      2 * b + 2 ≤ ‖y‖ → ‖y‖ ≤ B → ‖u‖ ≤ b → ‖pairGrad s R (lift R u) y‖ ≤ K := by
  obtain ⟨C0, hC0, hbd0⟩ := norm_iteratedFDeriv_pairGrad_le s 0
  refine ⟨C0 * max ((b + 2) ^ (-s - 1)) ((4 * B) ^ (-s - 1)) + 1, by positivity, fun {R} hR {y u} hy1 hy2 hu => ?_⟩
  have hRpos : 0 < R := by linarith
  have hyR : ‖y‖ ≤ R / 4 := by linarith
  have hch_lo : b + 2 ≤ R * chord (lift R y) (lift R u) := by
    have h1 := proj_dist_le_R_chord hRpos.le (lift R y) (lift R u)
    rw [proj_lift hRpos y, proj_lift hRpos u] at h1
    have htri := norm_sub_norm_le y u
    linarith
  have hch_hi : R * chord (lift R y) (lift R u) ≤ 4 * B := by
    have h1 := R_chord_le_two_proj_dist hRpos
      (lift_sphere hRpos (by linarith : ‖y‖ ≤ R)) (lift_sphere hRpos (by linarith : ‖u‖ ≤ R))
      (lift_z2_pos hRpos (by linarith : ‖y‖ < R)) (lift_z2_pos hRpos (by linarith : ‖u‖ < R))
      (by rw [proj_lift hRpos y]; linarith) (by rw [proj_lift hRpos u]; linarith)
    rw [proj_lift hRpos y, proj_lift hRpos u] at h1
    have htri := norm_sub_le y u
    linarith
  have hres := hbd0 hRpos hyR (lift_sphere hRpos (by linarith : ‖u‖ ≤ R)) (by linarith) (z := y)
    (by simp; linarith) (by simp; positivity)
  rw [norm_iteratedFDeriv_zero] at hres
  have hrpow : (R * chord (lift R y) (lift R u)) ^ (-s - ((0 : ℕ) : ℝ) - 1) ≤
      max ((b + 2) ^ (-s - 1)) ((4 * B) ^ (-s - 1)) := by
    have heq : -s - ((0 : ℕ) : ℝ) - 1 = -s - 1 := by norm_num
    rw [heq]
    rcases le_total (-s - 1) 0 with hneg | hpos
    · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hch_lo hneg).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow (by linarith) hch_hi hpos).trans (le_max_right _ _)
  linarith [hres.2.trans (mul_le_mul_of_nonneg_left hrpow hC0.le)]

private lemma polyEval_tendsto {m : ℕ} {πs : ℕ → Poly2D m} {π₀ : Poly2D m} {ys : ℕ → ℂ} {y₀ : ℂ}
    (hπ : ∀ p, Tendsto (fun k => πs k p) atTop (𝓝 (π₀ p))) (hy : Tendsto ys atTop (𝓝 y₀)) :
    Tendsto (fun k => polyEval (πs k) (ys k)) atTop (𝓝 (polyEval π₀ y₀)) := by
  unfold polyEval
  refine tendsto_sum_finset Finset.univ fun p _ => ?_
  have hre : Tendsto (fun k => ((ys k).re : ℂ)) atTop (𝓝 ((y₀.re : ℂ))) :=
    (Complex.ofRealCLM.continuous.comp Complex.reCLM.continuous).continuousAt.tendsto.comp hy
  have him : Tendsto (fun k => ((ys k).im : ℂ)) atTop (𝓝 ((y₀.im : ℂ))) :=
    (Complex.ofRealCLM.continuous.comp Complex.imCLM.continuous).continuousAt.tendsto.comp hy
  exact ((hπ p).mul (hre.pow p.val.1)).mul (him.pow p.val.2)

private lemma polyEval_real_smul {m : ℕ} (c : ℝ) (π : Poly2D m) (z : ℂ) :
    polyEval (c • π) z = c • polyEval π z := by
  unfold polyEval
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Pi.smul_apply, Complex.real_smul]
  ring

private lemma polyNorm_real_smul {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (π : Poly2D m) :
    polyNorm (c • π) = c * polyNorm π := by
  unfold polyNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc]

private lemma r2_case_infty {s b M : ℝ} (hs : -2 < s) (hb : 0 < b) (hM : 0 < M) {m N_P N_Q : ℕ}
    {R D : ℕ → ℝ} {P Q : ℕ → Finset ℂ} {π : ℕ → Poly2D m} {ys : ℕ → ℕ → ℂ}
    {π_lim : Poly2D m} {y_lim : ℕ → ℂ}
    (hD_pos : ∀ k, 0 < D k)
    (hD_eq : ∀ k, D k = matchDist (P k) (Q k) + polyNorm (π k))
    (hR_top : Tendsto R atTop atTop)
    (hP_card : ∀ k, (P k).card = N_P) (hQ_card : ∀ k, (Q k).card = N_Q)
    (hP_b : ∀ k, ∀ u ∈ P k, ‖u‖ ≤ b) (hQ_b : ∀ k, ∀ u ∈ Q k, ‖u‖ ≤ b)
    (hys_close : ∀ k n, ‖ys k n - gridPt n‖ ≤ M)
    (hπ_lim : ∀ r, Tendsto (fun k => (D k)⁻¹ • π k r) atTop (𝓝 (π_lim r)))
    (hy_lim : ∀ n, Tendsto (fun k => ys k n) atTop (𝓝 (y_lim n)))
    (hYlim_cov : ∀ z : ℂ, 2 * b + 2 + (M + 2) < ‖z‖ →
      ∃ y ∈ {y | ∃ n : ℕ, 2 * b + 2 + M + 1 < ‖gridPt n‖ ∧ y = y_lim n}, ‖y - z‖ ≤ M + 2)
    (hfield_zero : ∀ n : ℕ, 2 * b + 2 + M + 1 < ‖gridPt n‖ →
      Tendsto (fun k => (D k)⁻¹ • (innerField s (R k) (P k) (ys k n) -
        innerField s (R k) (Q k) (ys k n) + polyEval (π k) (ys k n))) atTop (𝓝 0))
    (hα0 : Tendsto (fun k => (1 + D k)⁻¹) atTop (𝓝 0)) : False := by
  have hD_inv0 : Tendsto (fun k => (D k)⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hα0)
    filter_upwards [hα0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
    have hD1 : 1 < D k := by
      have hpos : 0 < 1 + D k := by linarith [hD_pos k]
      have h1 : 2 < 1 + D k :=
        (inv_lt_inv₀ hpos (by norm_num : (0 : ℝ) < 2)).mp (by simpa [one_div] using hk)
      linarith
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hD_pos k).le)]
    have hle : 1 + D k ≤ 2 * D k := by linarith
    have hinv : (2 * D k)⁻¹ ≤ (1 + D k)⁻¹ := inv_anti₀ (by linarith) hle
    have h2 : (D k)⁻¹ = 2 * (2 * D k)⁻¹ := by field_simp [(hD_pos k).ne']
    linarith
  have hpolyNorm_lim : Tendsto (fun k => polyNorm ((D k)⁻¹ • π k)) atTop (𝓝 (polyNorm π_lim)) := by
    unfold polyNorm
    exact tendsto_sum_finset Finset.univ fun r _ => continuous_norm.continuousAt.tendsto.comp (hπ_lim r)
  have hpolyNorm_one : polyNorm π_lim = 1 := by
    have hmd_zero : Tendsto (fun k => (D k)⁻¹ * matchDist (P k) (Q k)) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => mul_nonneg (inv_nonneg.mpr (hD_pos k).le) (matchDist_nonneg _ _))
        (fun k => mul_le_of_le_one_right (inv_nonneg.mpr (hD_pos k).le) (matchDist_le_one _ _)) hD_inv0
    have h1 : Tendsto (fun k => polyNorm ((D k)⁻¹ • π k)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun k => 1 - (D k)⁻¹ * matchDist (P k) (Q k)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hmd_zero
      refine hsub.congr fun k => ?_
      rw [polyNorm_real_smul (inv_nonneg.mpr (hD_pos k).le)]
      have hD_k := hD_eq k
      field_simp [(hD_pos k).ne']; linarith
    exact tendsto_nhds_unique hpolyNorm_lim h1
  have hvan : ∀ y ∈ {y | ∃ n : ℕ, 2 * b + 2 + M + 1 < ‖gridPt n‖ ∧ y = y_lim n},
      2 * b + 2 < ‖y‖ → euclField s ∅ (fun _ => 0) (fun _ => 0) y + polyEval π_lim y = 0 := by
    rintro y ⟨n, hgn, rfl⟩ _
    have hinner_zero : Tendsto (fun k => (D k)⁻¹ • (innerField s (R k) (P k) (ys k n) -
        innerField s (R k) (Q k) (ys k n))) atTop (𝓝 0) := by
      set B := ‖gridPt n‖ + M + 1
      obtain ⟨K, hK_nn, hK⟩ := pairGrad_uniform_bound s hb (by linarith : 2 * b + 2 ≤ B)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' ?_
        (by simpa using hD_inv0.mul (tendsto_const_nhds (x := ((N_P : ℝ) + (N_Q : ℝ)) * K)))
      filter_upwards [hR_top.eventually (eventually_ge_atTop (10 * B))] with k hRk
      have hy_lo : 2 * b + 2 ≤ ‖ys k n‖ := by
        have := norm_sub_norm_le (gridPt n) (ys k n); rw [norm_sub_rev] at this
        linarith [hys_close k n]
      have hy_hi : ‖ys k n‖ ≤ B := by
        have htri := norm_add_le (gridPt n) (ys k n - gridPt n); rw [add_sub_cancel] at htri
        linarith [hys_close k n]
      have hP_bd : ‖innerField s (R k) (P k) (ys k n)‖ ≤ (N_P : ℝ) * K := by
        unfold innerField
        calc ‖∑ u ∈ P k, pairGrad s (R k) (lift (R k) u) (ys k n)‖
            ≤ ∑ u ∈ P k, ‖pairGrad s (R k) (lift (R k) u) (ys k n)‖ := norm_sum_le _ _
          _ ≤ ∑ _u ∈ P k, K := Finset.sum_le_sum fun u hu => hK hRk hy_lo hy_hi (hP_b k u hu)
          _ = (N_P : ℝ) * K := by rw [Finset.sum_const, nsmul_eq_mul, hP_card k]
      have hQ_bd : ‖innerField s (R k) (Q k) (ys k n)‖ ≤ (N_Q : ℝ) * K := by
        unfold innerField
        calc ‖∑ u ∈ Q k, pairGrad s (R k) (lift (R k) u) (ys k n)‖
            ≤ ∑ u ∈ Q k, ‖pairGrad s (R k) (lift (R k) u) (ys k n)‖ := norm_sum_le _ _
          _ ≤ ∑ _u ∈ Q k, K := Finset.sum_le_sum fun u hu => hK hRk hy_lo hy_hi (hQ_b k u hu)
          _ = (N_Q : ℝ) * K := by rw [Finset.sum_const, nsmul_eq_mul, hQ_card k]
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hD_pos k).le)]
      have htri := (norm_sub_le _ _).trans (add_le_add hP_bd hQ_bd)
      have hsum : (N_P : ℝ) * K + (N_Q : ℝ) * K = ((N_P : ℝ) + (N_Q : ℝ)) * K := by ring
      rw [hsum] at htri
      exact mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (hD_pos k).le)
    have hpoly_lim : Tendsto (fun k => (D k)⁻¹ • polyEval (π k) (ys k n)) atTop (𝓝 (polyEval π_lim (y_lim n))) :=
      (polyEval_tendsto hπ_lim (hy_lim n)).congr fun k => polyEval_real_smul (D k)⁻¹ (π k) (ys k n)
    have htot := hinner_zero.add hpoly_lim
    rw [zero_add] at htot
    have htot' : Tendsto (fun k => (D k)⁻¹ • (innerField s (R k) (P k) (ys k n) -
        innerField s (R k) (Q k) (ys k n) + polyEval (π k) (ys k n))) atTop (𝓝 (polyEval π_lim (y_lim n))) :=
      htot.congr fun k => (smul_add _ _ _).symm
    have heq := tendsto_nhds_unique htot' (hfield_zero n hgn)
    simp [euclField, heq]
  have hrig := limit_field_rigidity hs hb (by positivity : 0 < M + 2)
    (S := ∅) (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ => 0) (fun _ => 0) π_lim hYlim_cov hvan
  have hpi0 : polyNorm π_lim = 0 := by rw [hrig.2]; simp [polyNorm]
  linarith

private lemma r2_case_finite {s b M α : ℝ} (hs : -2 < s) (hb : 0 < b) (hM : 0 < M)
    (hα_pos : 0 < α) (hα_lt1 : α < 1) {m N_P N_Q : ℕ}
    {R D : ℕ → ℝ} {P Q : ℕ → Finset ℂ} {π : ℕ → Poly2D m} {ys : ℕ → ℕ → ℂ}
    {p : ℕ → Fin N_P → ℂ} {q : ℕ → Fin N_Q → ℂ}
    {p_lim : Fin N_P → ℂ} {q_lim : Fin N_Q → ℂ} {π_lim : Poly2D m} {y_lim : ℕ → ℂ}
    (hD_pos : ∀ k, 0 < D k)
    (hD_eq : ∀ k, D k = matchDist (P k) (Q k) + polyNorm (π k))
    (hR_top : Tendsto R atTop atTop)
    (hp_inj : ∀ k, Function.Injective (p k)) (hp_img : ∀ k, P k = Finset.univ.image (p k))
    (hq_inj : ∀ k, Function.Injective (q k)) (hq_img : ∀ k, Q k = Finset.univ.image (q k))
    (hp_lim : ∀ i, Tendsto (fun k => p k i) atTop (𝓝 (p_lim i)))
    (hq_lim : ∀ j, Tendsto (fun k => q k j) atTop (𝓝 (q_lim j)))
    (hp_lim_b : ∀ i, ‖p_lim i‖ ≤ b) (hq_lim_b : ∀ j, ‖q_lim j‖ ≤ b)
    (hp_lim_inj : Function.Injective p_lim) (hq_lim_inj : Function.Injective q_lim)
    (_hys_close : ∀ k n, ‖ys k n - gridPt n‖ ≤ M)
    (hπ_lim : ∀ r, Tendsto (fun k => (D k)⁻¹ • π k r) atTop (𝓝 (π_lim r)))
    (hy_lim : ∀ n, Tendsto (fun k => ys k n) atTop (𝓝 (y_lim n)))
    (hYlim_cov : ∀ z : ℂ, 2 * b + 2 + (M + 2) < ‖z‖ →
      ∃ y ∈ {y | ∃ n : ℕ, 2 * b + 2 + M + 1 < ‖gridPt n‖ ∧ y = y_lim n}, ‖y - z‖ ≤ M + 2)
    (hfield_zero : ∀ n : ℕ, 2 * b + 2 + M + 1 < ‖gridPt n‖ →
      Tendsto (fun k => (D k)⁻¹ • (innerField s (R k) (P k) (ys k n) -
        innerField s (R k) (Q k) (ys k n) + polyEval (π k) (ys k n))) atTop (𝓝 0))
    (hα_lim : Tendsto (fun k => (1 + D k)⁻¹) atTop (𝓝 α)) : False := by
  set Dstar := α⁻¹ - 1
  have hDstar_pos : 0 < Dstar := by
    have : 1 < α⁻¹ := (one_lt_inv₀ hα_pos).mpr hα_lt1
    linarith
  have hD_lim : Tendsto D atTop (𝓝 Dstar) := by
    have h1 := (hα_lim.inv₀ hα_pos.ne').sub (tendsto_const_nhds (x := (1 : ℝ)))
    exact h1.congr fun k => by simp
  have hD_inv_lim : Tendsto (fun k => (D k)⁻¹) atTop (𝓝 Dstar⁻¹) := hD_lim.inv₀ hDstar_pos.ne'
  classical
  let imgP : Finset ℂ := Finset.univ.image p_lim
  let imgQ : Finset ℂ := Finset.univ.image q_lim
  let S_lim : Finset ℂ := imgP ∪ imgQ
  let c_lim : ℂ → ℝ := fun u =>
    Dstar⁻¹ * ((if u ∈ imgP then (1 : ℝ) else 0) - (if u ∈ imgQ then (1 : ℝ) else 0))
  have hSlim_b : ∀ u ∈ S_lim, ‖u‖ ≤ b := by
    intro u hu
    rcases Finset.mem_union.mp hu with hp | hq
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hp_lim_b i
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq; exact hq_lim_b j
  have hvan : ∀ y ∈ {y | ∃ n : ℕ, 2 * b + 2 + M + 1 < ‖gridPt n‖ ∧ y = y_lim n},
      2 * b + 2 < ‖y‖ → euclField s S_lim c_lim (fun _ => 0) y + polyEval π_lim y = 0 := by
    rintro y ⟨n, hgn, rfl⟩ hy_gt
    have hP_lim : Tendsto (fun k => innerField s (R k) (P k) (ys k n)) atTop
        (𝓝 (∑ u ∈ imgP, euclGrad s u (y_lim n))) := by
      have h1 : Tendsto (fun k => ∑ i : Fin N_P, pairGrad s (R k) (lift (R k) (p k i)) (ys k n)) atTop
          (𝓝 (∑ i : Fin N_P, euclGrad s (p_lim i) (y_lim n))) :=
        tendsto_sum_finset Finset.univ fun i _ =>
          pairGrad_tendsto_euclGrad s hR_top (hy_lim n) (hp_lim i) fun h => by
            rw [h] at hy_gt; linarith [hp_lim_b i]
      have hsum_eq : ∑ i : Fin N_P, euclGrad s (p_lim i) (y_lim n) = ∑ u ∈ imgP, euclGrad s u (y_lim n) := by
        dsimp only [imgP]
        exact (Finset.sum_image (f := fun u => euclGrad s u (y_lim n)) (g := p_lim)
          fun a _ b' _ h => hp_lim_inj h).symm
      rw [hsum_eq] at h1
      refine h1.congr fun k => ?_
      unfold innerField
      rw [hp_img k, Finset.sum_image fun a _ b' _ h => hp_inj k h]
    have hQ_lim : Tendsto (fun k => innerField s (R k) (Q k) (ys k n)) atTop
        (𝓝 (∑ u ∈ imgQ, euclGrad s u (y_lim n))) := by
      have h1 : Tendsto (fun k => ∑ j : Fin N_Q, pairGrad s (R k) (lift (R k) (q k j)) (ys k n)) atTop
          (𝓝 (∑ j : Fin N_Q, euclGrad s (q_lim j) (y_lim n))) :=
        tendsto_sum_finset Finset.univ fun j _ =>
          pairGrad_tendsto_euclGrad s hR_top (hy_lim n) (hq_lim j) fun h => by
            rw [h] at hy_gt; linarith [hq_lim_b j]
      have hsum_eq : ∑ j : Fin N_Q, euclGrad s (q_lim j) (y_lim n) = ∑ u ∈ imgQ, euclGrad s u (y_lim n) := by
        dsimp only [imgQ]
        exact (Finset.sum_image (f := fun u => euclGrad s u (y_lim n)) (g := q_lim)
          fun a _ b' _ h => hq_lim_inj h).symm
      rw [hsum_eq] at h1
      refine h1.congr fun k => ?_
      unfold innerField
      rw [hq_img k, Finset.sum_image fun a _ b' _ h => hq_inj k h]
    have hE_eq : Dstar⁻¹ • ((∑ u ∈ imgP, euclGrad s u (y_lim n)) - (∑ u ∈ imgQ, euclGrad s u (y_lim n))) =
        euclField s S_lim c_lim (fun _ => 0) (y_lim n) := by
      unfold euclField
      have hdip0 : ∑ u ∈ S_lim, euclDipole s u 0 (y_lim n) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hne : y_lim n ≠ u := fun h => by rw [h] at hy_gt; linarith [hSlim_b u hu]
        rw [euclDipole_eq s hne]; simp
      rw [hdip0, add_zero]
      have hsubP : ∑ u ∈ imgP, euclGrad s u (y_lim n) =
          ∑ u ∈ S_lim, if u ∈ imgP then euclGrad s u (y_lim n) else 0 := by
        rw [← Finset.sum_filter]
        have hf : S_lim.filter (fun u => u ∈ imgP) = imgP := by ext u; simp [S_lim]
        rw [hf]
      have hsubQ : ∑ u ∈ imgQ, euclGrad s u (y_lim n) =
          ∑ u ∈ S_lim, if u ∈ imgQ then euclGrad s u (y_lim n) else 0 := by
        rw [← Finset.sum_filter]
        have hf : S_lim.filter (fun u => u ∈ imgQ) = imgQ := by ext u; simp [S_lim]
        rw [hf]
      rw [hsubP, hsubQ, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [c_lim]
      by_cases hp : u ∈ imgP <;> by_cases hq : u ∈ imgQ <;>
        simp [hp, hq, Complex.real_smul]
    have hpoly_lim : Tendsto (fun k => (D k)⁻¹ • polyEval (π k) (ys k n)) atTop (𝓝 (polyEval π_lim (y_lim n))) :=
      (polyEval_tendsto hπ_lim (hy_lim n)).congr fun k => polyEval_real_smul (D k)⁻¹ (π k) (ys k n)
    have htot := (hD_inv_lim.smul (hP_lim.sub hQ_lim)).add hpoly_lim
    rw [hE_eq] at htot
    have htot' : Tendsto (fun k => (D k)⁻¹ • (innerField s (R k) (P k) (ys k n) -
        innerField s (R k) (Q k) (ys k n) + polyEval (π k) (ys k n))) atTop
        (𝓝 (euclField s S_lim c_lim (fun _ => 0) (y_lim n) + polyEval π_lim (y_lim n))) :=
      htot.congr fun k => (smul_add _ _ _).symm
    exact tendsto_nhds_unique htot' (hfield_zero n hgn)
  obtain ⟨hcv_zero, hpi_zero⟩ := limit_field_rigidity hs hb (by positivity : 0 < M + 2)
    hSlim_b c_lim (fun _ => 0) π_lim hYlim_cov hvan
  have himg_eq : imgP = imgQ := by
    ext u
    by_cases hu : u ∈ S_lim
    · have hc0 := (hcv_zero u hu).1
      dsimp only [c_lim] at hc0
      have hdiff0 : (if u ∈ imgP then (1 : ℝ) else 0) - (if u ∈ imgQ then (1 : ℝ) else 0) = 0 :=
        (mul_eq_zero.mp hc0).resolve_left (inv_ne_zero hDstar_pos.ne')
      by_cases hp : u ∈ imgP <;> by_cases hq : u ∈ imgQ <;> simp [hp, hq] at hdiff0 ⊢
    · have hp : u ∉ imgP := fun h => hu (Finset.mem_union_left _ h)
      have hq : u ∉ imgQ := fun h => hu (Finset.mem_union_right _ h)
      simp [hp, hq]
  have hmatch_fn : ∀ i : Fin N_P, ∃ j : Fin N_Q, q_lim j = p_lim i := fun i => by
    have hmem : p_lim i ∈ imgQ := himg_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    exact ⟨j, hj⟩
  choose f hf using hmatch_fn
  have hf_inj : Function.Injective f := fun i₁ i₂ hEq =>
    hp_lim_inj (by rw [← hf i₁, ← hf i₂, hEq])
  have hf_surj : Function.Surjective f := fun j => by
    have hmem : q_lim j ∈ imgP := himg_eq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, hq_lim_inj (by rw [hf i, hi])⟩
  let e_lim : Fin N_P ≃ Fin N_Q := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hmd_zero : Tendsto (fun k => matchDist (P k) (Q k)) atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun k => ∑ i : Fin N_P, ‖p k i - q k (e_lim i)‖) atTop (𝓝 0) := by
      have h1 := tendsto_sum_finset (Finset.univ : Finset (Fin N_P)) fun i _ =>
        continuous_norm.continuousAt.tendsto.comp ((hp_lim i).sub (hq_lim (e_lim i)))
      have hz : ∑ i : Fin N_P, ‖p_lim i - q_lim (e_lim i)‖ = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [show q_lim (e_lim i) = p_lim i from hf i, sub_self, norm_zero]
      rwa [hz] at h1
    refine squeeze_zero (fun k => matchDist_nonneg _ _) (fun k => ?_) hsum0
    let heP : {u // u ∈ P k} ≃ Fin N_P :=
      (Equiv.ofBijective (fun i : Fin N_P => (⟨p k i, by rw [hp_img k]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : {u // u ∈ P k}))
        ⟨fun i₁ i₂ h => hp_inj k (congrArg Subtype.val h), fun ⟨u, hu⟩ => by
          rw [hp_img k] at hu; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact ⟨i, rfl⟩⟩).symm
    let heQ : Fin N_Q ≃ {v // v ∈ Q k} :=
      Equiv.ofBijective (fun j : Fin N_Q => (⟨q k j, by rw [hq_img k]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : {v // v ∈ Q k}))
        ⟨fun j₁ j₂ h => hq_inj k (congrArg Subtype.val h), fun ⟨v, hv⟩ => by
          rw [hq_img k] at hv; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact ⟨j, rfl⟩⟩
    let ek : {u // u ∈ P k} ≃ {v // v ∈ Q k} := (heP.trans e_lim).trans heQ
    have hle := matchDist_le_of_equiv ek (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun u => by
      set i := heP u
      have hu_eq : u.val = p k i := by
        have h1 : heP.symm i = u := Equiv.symm_apply_apply heP u
        exact (congrArg Subtype.val h1).symm
      have hv_eq : (ek u).val = q k (e_lim i) := rfl
      rw [hu_eq, hv_eq]
      exact Finset.single_le_sum (f := fun j => ‖p k j - q k (e_lim j)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    exact hle.trans (min_le_right _ _)
  have hpn_zero : Tendsto (fun k => polyNorm (π k)) atTop (𝓝 0) := by
    have hpn_sc : Tendsto (fun k => polyNorm ((D k)⁻¹ • π k)) atTop (𝓝 (polyNorm π_lim)) := by
      unfold polyNorm
      exact tendsto_sum_finset Finset.univ fun r _ => continuous_norm.continuousAt.tendsto.comp (hπ_lim r)
    rw [hpi_zero, show polyNorm (0 : Poly2D m) = 0 by simp [polyNorm]] at hpn_sc
    have hmul := hD_lim.mul hpn_sc
    rw [mul_zero] at hmul
    refine hmul.congr fun k => ?_
    rw [polyNorm_real_smul (inv_nonneg.mpr (hD_pos k).le)]
    field_simp [(hD_pos k).ne']
  have hD_zero : Tendsto D atTop (𝓝 0) := by
    have h1 := hmd_zero.add hpn_zero
    rw [add_zero] at h1
    exact h1.congr fun k => (hD_eq k).symm
  have hEq0 : Dstar = 0 := tendsto_nhds_unique hD_lim hD_zero
  linarith

private lemma r2_case_zero {s b M : ℝ} (hs : -2 < s) (hb : 0 < b) (hM : 0 < M) {m N_P N_Q : ℕ}
    {R D : ℕ → ℝ} {P Q : ℕ → Finset ℂ} {π : ℕ → Poly2D m} {ys : ℕ → ℕ → ℂ}
    {p : ℕ → Fin N_P → ℂ} {q : ℕ → Fin N_Q → ℂ}
    {p_lim : Fin N_P → ℂ} {v_lim : Fin N_P → ℂ} {π_lim : Poly2D m} {y_lim : ℕ → ℂ}
    (hD_pos : ∀ k, 0 < D k)
    (hD_eq : ∀ k, D k = matchDist (P k) (Q k) + polyNorm (π k))
    (hR_top : Tendsto R atTop atTop)
    (hNP : ∀ k, (P k).card = N_P) (hNQ : ∀ k, (Q k).card = N_Q)
    (hp_inj : ∀ k, Function.Injective (p k)) (hp_img : ∀ k, P k = Finset.univ.image (p k))
    (hq_inj : ∀ k, Function.Injective (q k)) (hq_img : ∀ k, Q k = Finset.univ.image (q k))
    (hq_opt : ∀ k (heq : N_P = N_Q), matchDist (P k) (Q k) < 1 →
      ∀ i : Fin N_P, ‖p k i - q k (Fin.cast heq i)‖ ≤ matchDist (P k) (Q k))
    (hp_lim : ∀ i, Tendsto (fun k => p k i) atTop (𝓝 (p_lim i)))
    (hv_lim : ∀ i, Tendsto (fun k =>
      if h : N_P = N_Q ∧ matchDist (P k) (Q k) < 1 then (D k)⁻¹ • (p k i - q k (Fin.cast h.1 i)) else 0)
      atTop (𝓝 (v_lim i)))
    (hp_lim_b : ∀ i, ‖p_lim i‖ ≤ b) (hp_lim_inj : Function.Injective p_lim)
    (hπ_lim : ∀ r, Tendsto (fun k => (D k)⁻¹ • π k r) atTop (𝓝 (π_lim r)))
    (hy_lim : ∀ n, Tendsto (fun k => ys k n) atTop (𝓝 (y_lim n)))
    (hYlim_cov : ∀ z : ℂ, 2 * b + 2 + (M + 2) < ‖z‖ →
      ∃ y ∈ {y | ∃ n : ℕ, 2 * b + 2 + M + 1 < ‖gridPt n‖ ∧ y = y_lim n}, ‖y - z‖ ≤ M + 2)
    (hfield_zero : ∀ n : ℕ, 2 * b + 2 + M + 1 < ‖gridPt n‖ →
      Tendsto (fun k => (D k)⁻¹ • (innerField s (R k) (P k) (ys k n) -
        innerField s (R k) (Q k) (ys k n) + polyEval (π k) (ys k n))) atTop (𝓝 0))
    (hα1 : Tendsto (fun k => (1 + D k)⁻¹) atTop (𝓝 1)) : False := by
  have hD_zero : Tendsto D atTop (𝓝 0) := by
    have h1 := (hα1.inv₀ one_ne_zero).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [inv_one, sub_self] at h1
    exact h1.congr fun k => by simp
  have hev_lt1 : ∀ᶠ k in atTop, matchDist (P k) (Q k) < 1 := by
    filter_upwards [hD_zero.eventually (gt_mem_nhds one_pos)] with k hk
    linarith [hD_eq k, polyNorm_nonneg (π k)]
  obtain ⟨k0, hk0⟩ := hev_lt1.exists
  have heqN : N_P = N_Q := by
    rw [← hNP k0, ← hNQ k0]
    exact (exists_equiv_of_matchDist_lt_one hk0).1
  have hq_lim_p : ∀ i : Fin N_P, Tendsto (fun k => q k (Fin.cast heqN i)) atTop (𝓝 (p_lim i)) := by
    intro i
    have hdiff0 : Tendsto (fun k => p k i - q k (Fin.cast heqN i)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' ?_ hD_zero
      filter_upwards [hev_lt1] with k hk
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (hq_opt k heqN hk i).trans (by linarith [hD_eq k, polyNorm_nonneg (π k)])
    have h1 := (hp_lim i).sub hdiff0
    rw [sub_zero] at h1
    exact h1.congr fun k => by ring
  have hdiff_lim : ∀ i : Fin N_P,
      Tendsto (fun k => (D k)⁻¹ • (p k i - q k (Fin.cast heqN i))) atTop (𝓝 (v_lim i)) := by
    intro i
    refine (hv_lim i).congr' ?_
    filter_upwards [hev_lt1] with k hk
    split_ifs with h
    · rfl
    · exact absurd ⟨heqN, hk⟩ h
  classical
  let S_lim : Finset ℂ := Finset.univ.image p_lim
  let v_field : ℂ → ℂ := fun u =>
    if h : ∃ i : Fin N_P, p_lim i = u then v_lim (Classical.choose h) else 0
  have hv_field_eq : ∀ i : Fin N_P, v_field (p_lim i) = v_lim i := fun i => by
    have hex : ∃ j : Fin N_P, p_lim j = p_lim i := ⟨i, rfl⟩
    dsimp only [v_field]
    split_ifs
    congr 1
    exact hp_lim_inj (Classical.choose_spec hex)
  have hSlim_b : ∀ u ∈ S_lim, ‖u‖ ≤ b := by
    intro u hu; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hp_lim_b i
  have hvan : ∀ y ∈ {y | ∃ n : ℕ, 2 * b + 2 + M + 1 < ‖gridPt n‖ ∧ y = y_lim n},
      2 * b + 2 < ‖y‖ → euclField s S_lim (fun _ => 0) v_field y + polyEval π_lim y = 0 := by
    rintro y ⟨n, hgn, rfl⟩ hy_gt
    have hdip_lim : Tendsto (fun k => (D k)⁻¹ • (innerField s (R k) (P k) (ys k n) -
        innerField s (R k) (Q k) (ys k n))) atTop (𝓝 (euclField s S_lim (fun _ => 0) v_field (y_lim n))) := by
      have hsum_lim : Tendsto (fun k => ∑ i : Fin N_P, (D k)⁻¹ •
          (pairGrad s (R k) (lift (R k) (p k i)) (ys k n) -
            pairGrad s (R k) (lift (R k) (q k (Fin.cast heqN i))) (ys k n))) atTop
          (𝓝 (∑ i : Fin N_P, euclDipole s (p_lim i) (v_lim i) (y_lim n))) :=
        tendsto_sum_finset Finset.univ fun i _ =>
          pairGrad_diff_tendsto_euclDipole s hR_top (Eventually.of_forall hD_pos) hD_zero
            (hy_lim n) (hp_lim i) (hq_lim_p i) (hdiff_lim i) fun h => by
              rw [h] at hy_gt; linarith [hp_lim_b i]
      have hE_eq : ∑ i : Fin N_P, euclDipole s (p_lim i) (v_lim i) (y_lim n) =
          euclField s S_lim (fun _ => 0) v_field (y_lim n) := by
        unfold euclField
        simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_image fun a _ b' _ h => hp_lim_inj h]
        exact Finset.sum_congr rfl fun i _ => by rw [hv_field_eq i]
      rw [hE_eq] at hsum_lim
      refine hsum_lim.congr fun k => ?_
      unfold innerField
      rw [hp_img k, hq_img k, Finset.sum_image fun a _ b' _ h => hp_inj k h,
        Finset.sum_image fun a _ b' _ h => hq_inj k h]
      have hQ_cast : ∑ j : Fin N_Q, pairGrad s (R k) (lift (R k) (q k j)) (ys k n) =
          ∑ i : Fin N_P, pairGrad s (R k) (lift (R k) (q k (Fin.cast heqN i))) (ys k n) :=
        (Fintype.sum_equiv (Fin.castOrderIso heqN).toEquiv _ _ fun _ => rfl).symm
      rw [hQ_cast, ← Finset.sum_sub_distrib, Finset.smul_sum]
    have hpoly_lim : Tendsto (fun k => (D k)⁻¹ • polyEval (π k) (ys k n)) atTop (𝓝 (polyEval π_lim (y_lim n))) :=
      (polyEval_tendsto hπ_lim (hy_lim n)).congr fun k => polyEval_real_smul (D k)⁻¹ (π k) (ys k n)
    have htot := hdip_lim.add hpoly_lim
    have htot' : Tendsto (fun k => (D k)⁻¹ • (innerField s (R k) (P k) (ys k n) -
        innerField s (R k) (Q k) (ys k n) + polyEval (π k) (ys k n))) atTop
        (𝓝 (euclField s S_lim (fun _ => 0) v_field (y_lim n) + polyEval π_lim (y_lim n))) :=
      htot.congr fun k => (smul_add _ _ _).symm
    exact tendsto_nhds_unique htot' (hfield_zero n hgn)
  obtain ⟨hcv_zero, hpi_zero⟩ := limit_field_rigidity hs hb (by positivity : 0 < M + 2)
    hSlim_b (fun _ => 0) v_field π_lim hYlim_cov hvan
  have hv0 : ∀ i : Fin N_P, v_lim i = 0 := fun i => by
    have h1 := (hcv_zero (p_lim i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).2
    rwa [hv_field_eq i] at h1
  -- Yet `1 = D(k)⁻¹ * matchDist + polyNorm (D(k)⁻¹ • π k) ≤ ∑ i, ‖D(k)⁻¹ • (p k i - q k (cast i))‖ + polyNorm (D(k)⁻¹ • π k) → 0`!
  have hsum_v0 : Tendsto (fun k => (∑ i : Fin N_P, ‖(D k)⁻¹ • (p k i - q k (Fin.cast heqN i))‖) +
      polyNorm ((D k)⁻¹ • π k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => ∑ i : Fin N_P, ‖(D k)⁻¹ • (p k i - q k (Fin.cast heqN i))‖) atTop (𝓝 0) := by
      have h := tendsto_sum_finset (Finset.univ : Finset (Fin N_P)) fun i _ =>
        continuous_norm.continuousAt.tendsto.comp (hdiff_lim i)
      have hz : ∑ i : Fin N_P, ‖v_lim i‖ = 0 := Finset.sum_eq_zero fun i _ => by rw [hv0 i, norm_zero]
      rwa [hz] at h
    have h2 : Tendsto (fun k => polyNorm ((D k)⁻¹ • π k)) atTop (𝓝 0) := by
      have h : Tendsto (fun k => polyNorm ((D k)⁻¹ • π k)) atTop (𝓝 (polyNorm π_lim)) := by
        unfold polyNorm
        exact tendsto_sum_finset Finset.univ fun r _ => continuous_norm.continuousAt.tendsto.comp (hπ_lim r)
      rwa [hpi_zero, show polyNorm (0 : Poly2D m) = 0 by simp [polyNorm]] at h
    simpa using h1.add h2
  have hge1 : ∀ k, 1 ≤ (∑ i : Fin N_P, ‖(D k)⁻¹ • (p k i - q k (Fin.cast heqN i))‖) +
      polyNorm ((D k)⁻¹ • π k) := by
    intro k
    let heP : {u // u ∈ P k} ≃ Fin N_P :=
      (Equiv.ofBijective (fun i : Fin N_P => (⟨p k i, by rw [hp_img k]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : {u // u ∈ P k}))
        ⟨fun i₁ i₂ h => hp_inj k (congrArg Subtype.val h), fun ⟨u, hu⟩ => by
          rw [hp_img k] at hu; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact ⟨i, rfl⟩⟩).symm
    let heQ : Fin N_Q ≃ {v // v ∈ Q k} :=
      Equiv.ofBijective (fun j : Fin N_Q => (⟨q k j, by rw [hq_img k]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : {v // v ∈ Q k}))
        ⟨fun j₁ j₂ h => hq_inj k (congrArg Subtype.val h), fun ⟨v, hv⟩ => by
          rw [hq_img k] at hv; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact ⟨j, rfl⟩⟩
    let ek : {u // u ∈ P k} ≃ {v // v ∈ Q k} := (heP.trans (Fin.castOrderIso heqN).toEquiv).trans heQ
    have hmd_le : matchDist (P k) (Q k) ≤ ∑ i : Fin N_P, ‖p k i - q k (Fin.cast heqN i)‖ := by
      refine (matchDist_le_of_equiv ek (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun u => ?_).trans (min_le_right _ _)
      set i := heP u
      have hu_eq : u.val = p k i := (congrArg Subtype.val (Equiv.symm_apply_apply heP u)).symm
      have hv_eq : (ek u).val = q k (Fin.cast heqN i) := rfl
      rw [hu_eq, hv_eq]
      exact Finset.single_le_sum (f := fun j => ‖p k j - q k (Fin.cast heqN j)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have hsc_sum : (D k)⁻¹ * ∑ i : Fin N_P, ‖p k i - q k (Fin.cast heqN i)‖ =
        ∑ i : Fin N_P, ‖(D k)⁻¹ • (p k i - q k (Fin.cast heqN i))‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hD_pos k).le)]
    have h1_eq : (1 : ℝ) = (D k)⁻¹ * matchDist (P k) (Q k) + polyNorm ((D k)⁻¹ • π k) := by
      rw [polyNorm_real_smul (inv_nonneg.mpr (hD_pos k).le)]
      have hD_k := hD_eq k
      field_simp [(hD_pos k).ne']; linarith
    rw [h1_eq, ← hsc_sum]
    have := mul_le_mul_of_nonneg_left hmd_le (inv_nonneg.mpr (hD_pos k).le)
    linarith
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hsum_v0 (Eventually.of_forall hge1)
  linarith

/-! ### 4. Main R2 Theorem (`uniqueness_R2`) -/

private lemma uniqueness_R2_strong {s b δ M : ℝ} (hs : -2 < s) (hb : 0 < b) (hδ : 0 < δ) (hM : 0 < M) (m : ℕ) :
    ∃ H c : ℝ, 2 * b + 4 + M ≤ H ∧ 0 < c ∧
      ∀ (R : ℝ), 10 * H ≤ R →
      ∀ (P Q : Finset ℂ),
        (∀ u ∈ P, ‖u‖ ≤ b) → (∀ u ∈ P, ∀ v ∈ P, u ≠ v → δ ≤ ‖u - v‖) →
        (∀ u ∈ Q, ‖u‖ ≤ b) → (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → δ ≤ ‖u - v‖) →
      ∀ (Y : Set ℂ),
        (∀ z : ℂ, 2 * b + 2 + M < ‖z‖ → ‖z‖ < H - M → ∃ y ∈ Y, ‖y - z‖ ≤ M) →
      ∀ (π : Poly2D m), 0 < matchDist P Q + polyNorm π →
        ∃ y ∈ Y, 2 * b + 2 < ‖y‖ ∧ ‖y‖ < H ∧
          c * (matchDist P Q + polyNorm π) ≤ ‖innerField s R P y - innerField s R Q y + polyEval π y‖ := by
  by_contra hneg
  push Not at hneg
  have hex_seq : ∀ k : ℕ, ∃ (R : ℝ) (P Q : Finset ℂ) (Y : Set ℂ) (π : Poly2D m),
      10 * (2 * b + 4 + M + (k : ℝ)) ≤ R ∧
      (∀ u ∈ P, ‖u‖ ≤ b) ∧ (∀ u ∈ P, ∀ v ∈ P, u ≠ v → δ ≤ ‖u - v‖) ∧
      (∀ u ∈ Q, ‖u‖ ≤ b) ∧ (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → δ ≤ ‖u - v‖) ∧
      (∀ z : ℂ, 2 * b + 2 + M < ‖z‖ → ‖z‖ < (2 * b + 4 + M + (k : ℝ)) - M → ∃ y ∈ Y, ‖y - z‖ ≤ M) ∧
      0 < matchDist P Q + polyNorm π ∧
      ∀ y ∈ Y, 2 * b + 2 < ‖y‖ → ‖y‖ < 2 * b + 4 + M + (k : ℝ) →
        ‖innerField s R P y - innerField s R Q y + polyEval π y‖ <
          (1 / ((k : ℝ) + 1)) * (matchDist P Q + polyNorm π) := by
    intro k
    have hH : 2 * b + 4 + M ≤ 2 * b + 4 + M + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hc : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    obtain ⟨R, hR, P, Q, hPb, hPsep, hQb, hQsep, Y, hYcov, π, hDpos, hlt⟩ :=
      hneg (2 * b + 4 + M + (k : ℝ)) (1 / ((k : ℝ) + 1)) hH hc
    exact ⟨R, P, Q, Y, π, hR, hPb, hPsep, hQb, hQsep, hYcov, hDpos, hlt⟩
  choose R₀ P₀ Q₀ Y₀ π₀ hR₀ hPb₀ hPsep₀ hQb₀ hQsep₀ hYcov₀ hDpos₀ hlt₀ using hex_seq
  -- Step 1: Extract subsequence with constant cardinalities `N_P, N_Q` and convergent `(1 + D_k)⁻¹ → α ∈ [0, 1]`.
  set N_max := (Nat.floor (4 * b / δ) + 1) ^ 2
  obtain ⟨N_P, φ₁, hφ₁_mono, hφ₁_P⟩ :=
    exists_const_subseq_fin (fun k => (P₀ k).card) fun k => planar_finset_card_le hb hδ (hPb₀ k) (hPsep₀ k)
  obtain ⟨N_Q, φ₂, hφ₂_mono, hφ₂_Q⟩ :=
    exists_const_subseq_fin (fun k => (Q₀ (φ₁ k)).card) fun k =>
      planar_finset_card_le hb hδ (hQb₀ (φ₁ k)) (hQsep₀ (φ₁ k))
  let ψ₁ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ₁_mono : StrictMono ψ₁ := hφ₁_mono.comp hφ₂_mono
  let D₁ : ℕ → ℝ := fun k => matchDist (P₀ (ψ₁ k)) (Q₀ (ψ₁ k)) + polyNorm (π₀ (ψ₁ k))
  have hinv_mem : ∀ k : ℕ, (1 + D₁ k)⁻¹ ∈ Set.Icc (0 : ℝ) 1 := fun k => by
    have hd : 0 < D₁ k := hDpos₀ (ψ₁ k)
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  obtain ⟨α, hα_mem, φ₃, hφ₃_mono, hα_lim⟩ := isCompact_Icc.tendsto_subseq hinv_mem
  let ψ : ℕ → ℕ := ψ₁ ∘ φ₃
  have hψ_mono : StrictMono ψ := hψ₁_mono.comp hφ₃_mono
  -- Shorthands along `ψ`.
  let R := R₀ ∘ ψ
  let P := P₀ ∘ ψ
  let Q := Q₀ ∘ ψ
  let Y := Y₀ ∘ ψ
  let π := π₀ ∘ ψ
  let D : ℕ → ℝ := fun k => matchDist (P k) (Q k) + polyNorm (π k)
  have hNP : ∀ k, (P k).card = N_P := fun k => hφ₁_P (φ₂ (φ₃ k))
  have hNQ : ∀ k, (Q k).card = N_Q := fun k => hφ₂_Q (φ₃ k)
  have hDpos : ∀ k, 0 < D k := fun k => hDpos₀ (ψ k)
  have hR_ge : ∀ k : ℕ, 10 * (2 * b + 4 + M + (k : ℝ)) ≤ R k := fun k => by
    have hle : (k : ℝ) ≤ (ψ k : ℝ) := by exact_mod_cast hψ_mono.id_le k
    change 10 * (2 * b + 4 + M + (k : ℝ)) ≤ R₀ (ψ k)
    linarith [hR₀ (ψ k)]
  have hR_top : Tendsto R atTop atTop := by
    refine tendsto_atTop_mono hR_ge ?_
    have h1 : Tendsto (fun k : ℕ => 10 * (2 * b + 4 + M) + 10 * (k : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    exact h1.congr fun k => by ring
  -- Choose enumerations `p_k : Fin N_P → ℂ` and `q_k : Fin N_Q → ℂ`!
  -- When `α = 1` (`D k → 0`), whenever `matchDist (P k) (Q k) < 1`, align `q_k` with `p_k` via optimal matching!
  have hex_p : ∀ k : ℕ, ∃ p : Fin N_P → ℂ, Function.Injective p ∧ P k = Finset.univ.image p := by
    intro k
    obtain ⟨p', hinj', himg'⟩ := finset_enum_bij (P k)
    let e := Fin.castOrderIso (hNP k)
    refine ⟨p' ∘ e.symm, hinj'.comp e.symm.injective, ?_⟩
    ext u
    conv_lhs => rw [himg']
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨e.symm i, hi⟩⟩
  choose p hp_inj hp_img using hex_p
  have hex_q : ∀ k : ℕ, ∃ q : Fin N_Q → ℂ, Function.Injective q ∧ Q k = Finset.univ.image q ∧
      (∀ (heq : N_P = N_Q), matchDist (P k) (Q k) < 1 →
        ∀ i : Fin N_P, ‖p k i - q (Fin.cast heq i)‖ ≤ matchDist (P k) (Q k)) := by
    intro k
    by_cases hlt_m : matchDist (P k) (Q k) < 1
    · obtain ⟨hcard, e_opt, he_opt⟩ := exists_equiv_of_matchDist_lt_one hlt_m
      have hN_eq : N_P = N_Q := by rw [← hNP k, ← hNQ k, hcard]
      let q : Fin N_Q → ℂ := fun j =>
        (e_opt ⟨p k (Fin.cast hN_eq.symm j), by rw [hp_img k]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩).val
      have hq_inj : Function.Injective q := by
        intro j₁ j₂ hEq
        have h1 := e_opt.injective (Subtype.ext hEq)
        have h2 := hp_inj k (congrArg Subtype.val h1)
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      have hq_img : Q k = Finset.univ.image q := by
        ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro hv
          set u := e_opt.symm ⟨v, hv⟩
          have huP : u.val ∈ Finset.univ.image (p k) := hp_img k ▸ u.property
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp huP
          refine ⟨Fin.cast hN_eq i, ?_⟩
          dsimp [q]
          have hsub : (⟨p k i,
              by rw [hp_img k]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : {u // u ∈ P k}) = u :=
            Subtype.ext hi
          rw [hsub]; simp [u]
        · rintro ⟨j, rfl⟩; exact (e_opt _).property
      refine ⟨q, hq_inj, hq_img, fun heq _ i => ?_⟩
      dsimp [q]
      have h1 := he_opt ⟨p k i, by rw [hp_img k]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      simpa using h1
    · obtain ⟨q', hinj', himg'⟩ := finset_enum_bij (Q k)
      let e := Fin.castOrderIso (hNQ k)
      refine ⟨q' ∘ e.symm, hinj'.comp e.symm.injective, ?_, fun _ hlt => absurd hlt hlt_m⟩
      ext u
      conv_lhs => rw [himg']
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨e.symm i, hi⟩⟩
  choose q hq_inj hq_img hq_opt using hex_q
  -- Choose grid sample sequences `ys k n`.
  have hex_y : ∀ (k n : ℕ), ∃ y : ℂ, ‖y - gridPt n‖ ≤ M ∧
      (2 * b + 2 + M < ‖gridPt n‖ → ‖gridPt n‖ < 2 * b + 4 + (k : ℝ) → y ∈ Y k) := by
    intro k n
    by_cases hdom : 2 * b + 2 + M < ‖gridPt n‖ ∧ ‖gridPt n‖ < 2 * b + 4 + (k : ℝ)
    · have hle : (k : ℝ) ≤ (ψ k : ℝ) := by exact_mod_cast hψ_mono.id_le k
      obtain ⟨y, hyY, hyz⟩ := hYcov₀ (ψ k) (gridPt n) hdom.1 (by linarith [hdom.2])
      exact ⟨y, hyz, fun _ _ => hyY⟩
    · refine ⟨gridPt n, by simp [hM.le], fun h1 h2 => absurd ⟨h1, h2⟩ hdom⟩
  choose ys hys_close hys_mem using hex_y
  -- Pack ALL sequences (`p`, `q`, `diff` if `N_P = N_Q`, `D⁻¹ • π`, `ys`) into one `ℕ → ℕ → ℂ` and run Cantor diagonal!
  let polyIdx : Equiv {p : ℕ × ℕ // p ∈ monoFinset m} (Fin (Fintype.card {p : ℕ × ℕ // p ∈ monoFinset m})) :=
    Fintype.equivFin _
  set K_poly := Fintype.card {p : ℕ × ℕ // p ∈ monoFinset m}
  let diffVec (k : ℕ) (i : Fin N_P) : ℂ :=
    if h : N_P = N_Q ∧ matchDist (P k) (Q k) < 1 then
      (D k)⁻¹ • (p k i - q k (Fin.cast h.1 i))
    else 0
  let bigArr (k : ℕ) (idx : ℕ) : ℂ :=
    if h1 : idx < N_P then p k ⟨idx, h1⟩
    else if h2 : idx - N_P < N_Q then q k ⟨idx - N_P, h2⟩
    else if h3 : idx - N_P - N_Q < N_P then diffVec k ⟨idx - N_P - N_Q, h3⟩
    else if h4 : idx - 2 * N_P - N_Q < K_poly then (D k)⁻¹ • π k (polyIdx.symm ⟨idx - 2 * N_P - N_Q, h4⟩)
    else ys k (idx - 2 * N_P - N_Q - K_poly)
  have hbig_bdd : ∀ idx : ℕ, ∃ B : ℝ, ∀ k : ℕ, ‖bigArr k idx‖ ≤ B := by
    intro idx
    dsimp only [bigArr]
    split_ifs with h1 h2 h3 h4
    · refine ⟨b, fun k => hPb₀ (ψ k) _ (show p k _ ∈ P k by rw [hp_img k]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    · refine ⟨b, fun k => hQb₀ (ψ k) _ (show q k _ ∈ Q k by rw [hq_img k]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    · refine ⟨1, fun k => ?_⟩
      dsimp only [diffVec]
      split_ifs with h
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hDpos k).le)]
        have h1' := hq_opt k h.1 h.2 ⟨idx - N_P - N_Q, h3⟩
        have hle_D : matchDist (P k) (Q k) ≤ D k := le_add_of_nonneg_right (polyNorm_nonneg _)
        exact (mul_le_mul_of_nonneg_left (h1'.trans hle_D) (inv_nonneg.mpr (hDpos k).le)).trans
          (inv_mul_cancel₀ (hDpos k).ne').le
      · simp
    · refine ⟨1, fun k => ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hDpos k).le)]
      have hle : ‖π k (polyIdx.symm ⟨idx - 2 * N_P - N_Q, h4⟩)‖ ≤ D k :=
        (polyNorm_le_coeff (π k) (polyIdx.symm ⟨idx - 2 * N_P - N_Q, h4⟩)).trans
          (le_add_of_nonneg_left (matchDist_nonneg (P k) (Q k)))
      exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (hDpos k).le)).trans
        (inv_mul_cancel₀ (hDpos k).ne').le
    · refine ⟨‖gridPt (idx - 2 * N_P - N_Q - K_poly)‖ + M, fun k => ?_⟩
      have htri := norm_add_le (gridPt (idx - 2 * N_P - N_Q - K_poly))
        (ys k (idx - 2 * N_P - N_Q - K_poly) - gridPt (idx - 2 * N_P - N_Q - K_poly))
      rw [add_sub_cancel] at htri
      linarith [hys_close k (idx - 2 * N_P - N_Q - K_poly)]
  obtain ⟨φ, limArr, hφ_mono, hlimArr⟩ := exists_subseq_tendsto_nat bigArr hbig_bdd
  -- Unpack limits along `φ`!
  let p_lim : Fin N_P → ℂ := fun i => limArr i.val
  let q_lim : Fin N_Q → ℂ := fun j => limArr (N_P + j.val)
  let v_lim : Fin N_P → ℂ := fun i => limArr (N_P + N_Q + i.val)
  let π_lim : Poly2D m := fun r => limArr (2 * N_P + N_Q + (polyIdx r).val)
  let y_lim : ℕ → ℂ := fun n => limArr (2 * N_P + N_Q + K_poly + n)
  have hp_lim : ∀ i : Fin N_P, Tendsto (fun k => p (φ k) i) atTop (𝓝 (p_lim i)) := fun i => by
    have h := hlimArr i.val
    refine h.congr fun k => ?_; dsimp only [bigArr]; split_ifs with h1 <;> try omega
    rfl
  have hq_lim : ∀ j : Fin N_Q, Tendsto (fun k => q (φ k) j) atTop (𝓝 (q_lim j)) := fun j => by
    have h := hlimArr (N_P + j.val)
    refine h.congr fun k => ?_; dsimp only [bigArr]; split_ifs with h1 h2 h3 h4 <;> try omega
    exact congrArg (q (φ k)) (Fin.ext (by dsimp; omega))
  have hv_lim : ∀ i : Fin N_P, Tendsto (fun k => diffVec (φ k) i) atTop (𝓝 (v_lim i)) := fun i => by
    have h := hlimArr (N_P + N_Q + i.val)
    refine h.congr fun k => ?_; dsimp only [bigArr]; split_ifs with h1 h2 h3 h4 <;> try omega
    exact congrArg (diffVec (φ k)) (Fin.ext (by dsimp; omega))
  have hπ_lim : ∀ r, Tendsto (fun k => (D (φ k))⁻¹ • π (φ k) r) atTop (𝓝 (π_lim r)) := fun r => by
    have h := hlimArr (2 * N_P + N_Q + (polyIdx r).val)
    refine h.congr fun k => ?_; dsimp only [bigArr]; split_ifs with h1 h2 h3 h4 <;> try omega
    have hidx : (⟨2 * N_P + N_Q + (polyIdx r).val - 2 * N_P - N_Q, h4⟩ : Fin K_poly) = polyIdx r := by
      ext; dsimp; omega
    rw [hidx, Equiv.symm_apply_apply]
  have hy_lim : ∀ n : ℕ, Tendsto (fun k => ys (φ k) n) atTop (𝓝 (y_lim n)) := fun n => by
    have h := hlimArr (2 * N_P + N_Q + K_poly + n)
    refine h.congr fun k => ?_; dsimp only [bigArr]; split_ifs with h1 h2 h3 h4 <;> try omega
    exact congrArg (ys (φ k)) (by omega)
  -- Limit properties of `p_lim`, `q_lim`, and `Y_lim`.
  have hp_lim_b : ∀ i : Fin N_P, ‖p_lim i‖ ≤ b := fun i =>
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hp_lim i))
      (Eventually.of_forall fun k => hPb₀ (ψ (φ k)) _ (show p (φ k) i ∈ P (φ k) by
        rw [hp_img (φ k)]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hq_lim_b : ∀ j : Fin N_Q, ‖q_lim j‖ ≤ b := fun j =>
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hq_lim j))
      (Eventually.of_forall fun k => hQb₀ (ψ (φ k)) _ (show q (φ k) j ∈ Q (φ k) by
        rw [hq_img (φ k)]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hp_lim_sep : ∀ i₁ i₂ : Fin N_P, i₁ ≠ i₂ → δ ≤ ‖p_lim i₁ - p_lim i₂‖ := fun i₁ i₂ hne =>
    ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp ((hp_lim i₁).sub (hp_lim i₂)))
      (Eventually.of_forall fun k =>
        hPsep₀ (ψ (φ k)) _ (show p (φ k) i₁ ∈ P (φ k) by
            rw [hp_img (φ k)]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
          _ (show p (φ k) i₂ ∈ P (φ k) by
            rw [hp_img (φ k)]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
          ((hp_inj (φ k)).ne hne))
  have hq_lim_sep : ∀ j₁ j₂ : Fin N_Q, j₁ ≠ j₂ → δ ≤ ‖q_lim j₁ - q_lim j₂‖ := fun j₁ j₂ hne =>
    ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp ((hq_lim j₁).sub (hq_lim j₂)))
      (Eventually.of_forall fun k =>
        hQsep₀ (ψ (φ k)) _ (show q (φ k) j₁ ∈ Q (φ k) by
            rw [hq_img (φ k)]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
          _ (show q (φ k) j₂ ∈ Q (φ k) by
            rw [hq_img (φ k)]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
          ((hq_inj (φ k)).ne hne))
  have hp_lim_inj : Function.Injective p_lim := fun i₁ i₂ hEq => by
    by_contra hne
    have := hp_lim_sep i₁ i₂ hne
    rw [hEq, sub_self, norm_zero] at this; linarith
  have hq_lim_inj : Function.Injective q_lim := fun j₁ j₂ hEq => by
    by_contra hne
    have := hq_lim_sep j₁ j₂ hne
    rw [hEq, sub_self, norm_zero] at this; linarith
  -- Define limit covering set `Y_lim := {y_lim n | 2*b + 2 + M + 1 < ‖gridPt n‖}` (which is `(M + 2)`-covering!).
  let Y_lim : Set ℂ := {y | ∃ n : ℕ, 2 * b + 2 + M + 1 < ‖gridPt n‖ ∧ y = y_lim n}
  have hYlim_cov : ∀ z : ℂ, 2 * b + 2 + (M + 2) < ‖z‖ → ∃ y ∈ Y_lim, ‖y - z‖ ≤ M + 2 := by
    intro z hz
    obtain ⟨n, hn⟩ := exists_gridPt_close z
    have hgn : 2 * b + 2 + M + 1 < ‖gridPt n‖ := by
      have := norm_sub_norm_le z (gridPt n); rw [norm_sub_rev] at this; linarith
    have hyc : ‖y_lim n - gridPt n‖ ≤ M :=
      le_of_tendsto (continuous_norm.continuousAt.tendsto.comp ((hy_lim n).sub tendsto_const_nhds))
        (Eventually.of_forall fun k => hys_close (φ k) n)
    refine ⟨y_lim n, ⟨n, hgn, rfl⟩, ?_⟩
    have htri := norm_add_le (y_lim n - gridPt n) (gridPt n - z)
    have heq : (y_lim n - gridPt n) + (gridPt n - z) = y_lim n - z := by ring
    rw [heq] at htri; linarith
  -- Key vanishing lemma: for any `n` with `2*b + 2 + M + 1 < ‖gridPt n‖`, normalized field at `ys (φ k) n` → `0`!
  have hfield_zero : ∀ n : ℕ, 2 * b + 2 + M + 1 < ‖gridPt n‖ →
      Tendsto (fun k => (D (φ k))⁻¹ • (innerField s (R (φ k)) (P (φ k)) (ys (φ k) n) -
        innerField s (R (φ k)) (Q (φ k)) (ys (φ k) n) + polyEval (π (φ k)) (ys (φ k) n))) atTop (𝓝 0) := by
    intro n hgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ (by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact h1)
    filter_upwards [eventually_gt_atTop (Nat.ceil ‖gridPt n‖ + 1)] with k hk
    have hk_ge : ‖gridPt n‖ < 2 * b + 4 + ((φ k : ℕ) : ℝ) := by
      have h1 : (Nat.ceil ‖gridPt n‖ : ℝ) < (k : ℝ) := by exact_mod_cast (show Nat.ceil ‖gridPt n‖ < k by omega)
      have h2 : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
      linarith [Nat.le_ceil ‖gridPt n‖]
    have hy_mem : ys (φ k) n ∈ Y (φ k) := hys_mem (φ k) n (by linarith) hk_ge
    have hy_lo : 2 * b + 2 < ‖ys (φ k) n‖ := by
      have := norm_sub_norm_le (gridPt n) (ys (φ k) n); rw [norm_sub_rev] at this
      linarith [hys_close (φ k) n]
    have hy_hi : ‖ys (φ k) n‖ < 2 * b + 4 + M + (ψ (φ k) : ℝ) := by
      have htri := norm_add_le (gridPt n) (ys (φ k) n - gridPt n); rw [add_sub_cancel] at htri
      have hle : (φ k : ℝ) ≤ (ψ (φ k) : ℝ) := by exact_mod_cast hψ_mono.id_le (φ k)
      linarith [hys_close (φ k) n]
    have hlt_k : ‖innerField s (R (φ k)) (P (φ k)) (ys (φ k) n) -
        innerField s (R (φ k)) (Q (φ k)) (ys (φ k) n) + polyEval (π (φ k)) (ys (φ k) n)‖ <
        1 / ((ψ (φ k) : ℝ) + 1) * D (φ k) := hlt₀ (ψ (φ k)) (ys (φ k) n) hy_mem hy_lo hy_hi
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hDpos (φ k)).le)]
    have h1 : (D (φ k))⁻¹ * ‖innerField s (R (φ k)) (P (φ k)) (ys (φ k) n) -
        innerField s (R (φ k)) (Q (φ k)) (ys (φ k) n) + polyEval (π (φ k)) (ys (φ k) n)‖ ≤
        1 / ((ψ (φ k) : ℝ) + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hlt_k.le (inv_nonneg.mpr (hDpos (φ k)).le)
      have hcancel : (D (φ k))⁻¹ * (1 / ((ψ (φ k) : ℝ) + 1) * D (φ k)) = 1 / ((ψ (φ k) : ℝ) + 1) := by
        field_simp [(hDpos (φ k)).ne']
      linarith
    have hmono : (k : ℝ) ≤ (ψ (φ k) : ℝ) := by
      exact_mod_cast (hφ_mono.id_le k).trans (hψ_mono.id_le (φ k))
    have h2 : 1 / ((ψ (φ k) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact h1.trans h2
  -- Also `hα_lim_sub : Tendsto (fun k => (1 + D (φ k))⁻¹) atTop (𝓝 α)`.
  have hα_lim_sub : Tendsto (fun k => (1 + D (φ k))⁻¹) atTop (𝓝 α) :=
    hα_lim.comp hφ_mono.tendsto_atTop
  have hR_φ : Tendsto (fun k => R (φ k)) atTop atTop :=
    hR_top.comp hφ_mono.tendsto_atTop
  rcases eq_or_lt_of_le hα_mem.1 with hα0 | hα_pos
  · subst hα0
    exact r2_case_infty hs hb hM (fun k => hDpos (φ k)) (fun k => rfl) hR_φ
      (fun k => hNP (φ k)) (fun k => hNQ (φ k))
      (fun k => hPb₀ (ψ (φ k))) (fun k => hQb₀ (ψ (φ k)))
      (fun k n => hys_close (φ k) n) hπ_lim hy_lim hYlim_cov hfield_zero hα_lim_sub
  · rcases eq_or_lt_of_le hα_mem.2 with hα1 | hα_lt1
    · subst hα1
      exact r2_case_zero hs hb hM (fun k => hDpos (φ k)) (fun k => rfl) hR_φ
        (fun k => hNP (φ k)) (fun k => hNQ (φ k))
        (fun k => hp_inj (φ k)) (fun k => hp_img (φ k))
        (fun k => hq_inj (φ k)) (fun k => hq_img (φ k))
        (fun k => hq_opt (φ k))
        hp_lim hv_lim hp_lim_b hp_lim_inj hπ_lim hy_lim hYlim_cov hfield_zero hα_lim_sub
    · exact r2_case_finite hs hb hM hα_pos hα_lt1 (fun k => hDpos (φ k)) (fun k => rfl) hR_φ
        (fun k => hp_inj (φ k)) (fun k => hp_img (φ k))
        (fun k => hq_inj (φ k)) (fun k => hq_img (φ k))
        hp_lim hq_lim hp_lim_b hq_lim_b hp_lim_inj hq_lim_inj
        (fun k n => hys_close (φ k) n) hπ_lim hy_lim hYlim_cov hfield_zero hα_lim_sub

/-- Paper C2 Theorem R2: quantitative finite-sample uniqueness separating inner configurations
and degree-`m` polynomials from an outer `M`-covering set `Y` in `(2b+2, H)`. -/
theorem uniqueness_R2 {s b δ M : ℝ} (hs : -2 < s) (hb : 0 < b) (hδ : 0 < δ) (hM : 0 < M) (m : ℕ) :
    ∃ H c : ℝ, 2 * b + 4 + M ≤ H ∧ 0 < c ∧
      ∀ (R : ℝ), 10 * H ≤ R →
      ∀ (P Q : Finset ℂ),
        (∀ u ∈ P, ‖u‖ ≤ b) → (∀ u ∈ P, ∀ v ∈ P, u ≠ v → δ ≤ ‖u - v‖) →
        (∀ u ∈ Q, ‖u‖ ≤ b) → (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → δ ≤ ‖u - v‖) →
      ∀ (Y : Set ℂ),
        (∀ z : ℂ, 2 * b + 2 + M < ‖z‖ → ‖z‖ < H - M → ∃ y ∈ Y, ‖y - z‖ ≤ M) →
      ∀ (π : Poly2D m),
        c * (matchDist P Q + polyNorm π) ≤
          sSup {r : ℝ | r = 0 ∨ ∃ y ∈ Y, 2 * b + 2 < ‖y‖ ∧ ‖y‖ < H ∧
            r = ‖innerField s R P y - innerField s R Q y + polyEval π y‖} := by
  obtain ⟨H, c, hH, hc, hmain⟩ := uniqueness_R2_strong hs hb hδ hM m
  refine ⟨H, c, hH, hc, fun R hR P Q hPb hPsep hQb hQsep Y hYcov π => ?_⟩
  set S_val : Set ℝ := {r : ℝ | r = 0 ∨ ∃ y ∈ Y, 2 * b + 2 < ‖y‖ ∧ ‖y‖ < H ∧
    r = ‖innerField s R P y - innerField s R Q y + polyEval π y‖}
  have hbdd : BddAbove S_val := by
    obtain ⟨B, hB_nn, hB⟩ := pairGrad_uniform_bound s hb (by linarith : 2 * b + 2 ≤ H)
    refine ⟨max 0 (((P.card : ℝ) + (Q.card : ℝ)) * B + polyNorm π * (max H 1) ^ m), fun r hr => ?_⟩
    rcases hr with rfl | ⟨y, _, hy1, hy2, rfl⟩
    · exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      have h1 : ‖innerField s R P y‖ ≤ (P.card : ℝ) * B := by
        unfold innerField
        calc ‖∑ u ∈ P, pairGrad s R (lift R u) y‖
            ≤ ∑ u ∈ P, ‖pairGrad s R (lift R u) y‖ := norm_sum_le _ _
          _ ≤ ∑ _u ∈ P, B := Finset.sum_le_sum fun u hu => hB hR hy1.le hy2.le (hPb u hu)
          _ = (P.card : ℝ) * B := by simp
      have h2 : ‖innerField s R Q y‖ ≤ (Q.card : ℝ) * B := by
        unfold innerField
        calc ‖∑ u ∈ Q, pairGrad s R (lift R u) y‖
            ≤ ∑ u ∈ Q, ‖pairGrad s R (lift R u) y‖ := norm_sum_le _ _
          _ ≤ ∑ _u ∈ Q, B := Finset.sum_le_sum fun u hu => hB hR hy1.le hy2.le (hQb u hu)
          _ = (Q.card : ℝ) * B := by simp
      have h3 : ‖polyEval π y‖ ≤ polyNorm π * (max H 1) ^ m := by
        unfold polyEval
        calc ‖∑ p : {p : ℕ × ℕ // p ∈ monoFinset m}, π p * (y.re : ℂ) ^ p.val.1 * (y.im : ℂ) ^ p.val.2‖
            ≤ ∑ p : {p : ℕ × ℕ // p ∈ monoFinset m}, ‖π p * (y.re : ℂ) ^ p.val.1 * (y.im : ℂ) ^ p.val.2‖ := norm_sum_le _ _
          _ ≤ ∑ p : {p : ℕ × ℕ // p ∈ monoFinset m}, ‖π p‖ * (max H 1) ^ m := Finset.sum_le_sum fun p _ => by
              simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
              have hre : |y.re| ≤ max H 1 := (Complex.abs_re_le_norm y).trans (hy2.le.trans (le_max_left _ _))
              have him : |y.im| ≤ max H 1 := (Complex.abs_im_le_norm y).trans (hy2.le.trans (le_max_left _ _))
              calc ‖π p‖ * |y.re| ^ p.val.1 * |y.im| ^ p.val.2
                  ≤ ‖π p‖ * (max H 1) ^ p.val.1 * (max H 1) ^ p.val.2 := by gcongr
                _ = ‖π p‖ * (max H 1) ^ (p.val.1 + p.val.2) := by rw [pow_add]; ring
                _ ≤ ‖π p‖ * (max H 1) ^ m := by
                    have h1m : (1 : ℝ) ≤ max H 1 := le_max_right _ _
                    have hpm : p.val.1 + p.val.2 ≤ m := mem_monoFinset_iff.mp p.property
                    gcongr
          _ = polyNorm π * (max H 1) ^ m := by unfold polyNorm; rw [Finset.sum_mul]
      have htri : ‖innerField s R P y - innerField s R Q y + polyEval π y‖ ≤
          ‖innerField s R P y‖ + ‖innerField s R Q y‖ + ‖polyEval π y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      linarith
  by_cases hD0 : matchDist P Q + polyNorm π = 0
  · rw [hD0, mul_zero]
    exact le_csSup hbdd (Or.inl rfl)
  · have hDpos : 0 < matchDist P Q + polyNorm π :=
      lt_of_le_of_ne (add_nonneg (matchDist_nonneg P Q) (polyNorm_nonneg π)) (Ne.symm hD0)
    obtain ⟨y, hyY, hy1, hy2, hge⟩ := hmain R hR P Q hPb hPsep hQb hQsep Y hYcov π hDpos
    exact hge.trans (le_csSup hbdd (Or.inr ⟨y, hyY, hy1, hy2, rfl⟩))

end GeoAnnular
end
