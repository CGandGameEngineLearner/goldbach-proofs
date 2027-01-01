import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.SymProj4

/-
Local time-slice Poisson factorization on [0, β - t) ∪ [β - t, β),
change-of-variables likelihood ratio, and the local reconnection lemma (Z10).
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology
open scoped Classical BigOperators Matrix

section LocalSwap

/- Global k-site symmetrizer on `boxSet l r z` inside `Tor l`. -/
def symBox (l r : ℕ) (z : Tor l) (k : ℕ) : Matrix (Tor l → Bool) (Tor l → Bool) ℝ :=
  ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ •
    ∑ f ∈ (injTuples k (boxSet l r z)).attach,
      symWord (fun i => (f.1 i).1) (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h))

lemma symBox_opLe {l r : ℕ} (hr : r ≤ l + 2) (z : Tor l) (k : ℕ) (hk : k ≤ (r + 1) ^ 3) :
    opLe ((symBox l r z k).map Complex.ofReal) 1 := by
  have hcard : (boxSet l r z).card = (r + 1) ^ 3 := card_boxSet hr z
  have hpos : 0 < (injTuples k (boxSet l r z)).card := by
    rw [card_injTuples, hcard]; exact Nat.descFactorial_pos.mpr hk
  have he : (symBox l r z k).map Complex.ofReal =
      ((((injTuples k (boxSet l r z)).card : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ f ∈ (injTuples k (boxSet l r z)).attach,
          (symWord (fun i => (f.1 i).1)
            (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h))).map Complex.ofReal := by
    ext w v; simp [symBox]
  rw [he]
  have hs := opLe_sum (injTuples k (boxSet l r z)).attach
    (fun f => (symWord (fun i => (f.1 i).1)
      (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h))).map Complex.ofReal)
    (fun _ => 1) fun f _ => symWord_opLe _ _
  simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one] at hs
  have h := opLe_smul ((((injTuples k (boxSet l r z)).card : ℝ)⁻¹ : ℝ) : ℂ) hs
  have hc : ‖((((injTuples k (boxSet l r z)).card : ℝ)⁻¹ : ℝ) : ℂ)‖ *
      ((injTuples k (boxSet l r z)).card : ℝ) = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (by exact_mod_cast hpos.ne')
  rwa [hc] at h

lemma symBox_eq_matKron {l r : ℕ} (hr : r ≤ l + 2) (z : Tor l) (k : ℕ) :
    symBox l r z k = matKron (boxSet l r z)
      (fun u v => symOp (univ : Finset (Cube r)) k (boxConfEquiv hr z u) (boxConfEquiv hr z v))
      (1 : Matrix ({x : Tor l // x ∉ boxSet l r z} → Bool) ({x : Tor l // x ∉ boxSet l r z} → Bool) ℝ) := by
  set S := boxSet l r z
  let e : Cube r ≃ S := boxEquiv hr z
  let ec : (S → Bool) ≃ (Cube r → Bool) := boxConfEquiv hr z
  have hcard : (injTuples k S).card = (injTuples k (univ : Finset (Cube r))).card :=
    Finset.card_bij (fun f _ i => (⟨e.symm (f i), mem_univ _⟩ : (univ : Finset (Cube r))))
      (fun f hf => mem_filter.mpr ⟨mem_univ _, fun i j h =>
        (mem_filter.mp hf).2 (e.symm.injective (congrArg Subtype.val h))⟩)
      (fun f1 _ f2 _ h => funext fun i => e.symm.injective (congrArg Subtype.val (congrFun h i)))
      (fun g hg => ⟨fun i => e (g i).1, mem_filter.mpr ⟨mem_univ _, fun i j h =>
        (mem_filter.mp hg).2 (Subtype.ext (e.injective h))⟩, funext fun i => Subtype.ext (e.symm_apply_apply _)⟩)
  have hword : ∀ (f : Fin k → S) (hf : Function.Injective f) (w v : Tor l → Bool),
      symWord (fun i => (f i).1) (fun i j h => hf (Subtype.ext h)) w v =
      matKron S (fun u1 u2 => symWord (fun i => e.symm (f i))
        (fun i j h => hf (e.symm.injective h)) (ec u1) (ec u2)) 1 w v := by
    intro f hf w v
    simp only [symWord, matKron, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
      Matrix.one_apply, permMat]
    have hiff : ∀ τ : Perm (Fin k),
        w ∘ embPerm (fun i => (f i).1) (fun i j h => hf (Subtype.ext h)) τ = v ↔
        ec (fun x : S => w x.1) ∘ embPerm (fun i => e.symm (f i))
          (fun i j h => hf (e.symm.injective h)) τ = ec (fun x : S => v x.1) ∧
        (fun x : {x : Tor l // x ∉ S} => w x.1) = (fun x => v x.1) := by
      intro τ; constructor
      · intro h; refine ⟨funext fun c => ?_, funext fun ⟨x, hx⟩ => ?_⟩
        · have hc := congrFun h (e c).1
          have hfi : Function.Injective (fun i => (f i).1) := fun i j hij => hf (Subtype.ext hij)
          have hfc : Function.Injective (fun i => e.symm (f i)) := fun i j hij => hf (e.symm.injective hij)
          by_cases hm : ∃ i : Fin k, e.symm (f i) = c
          · obtain ⟨i, hi⟩ := hm
            have hec : (e c).1 = (f i).1 := by rw [← hi, e.apply_symm_apply]
            have h1 := embPerm_apply_mem hfi τ i
            have h2 := embPerm_apply_mem hfc τ i
            rw [Function.comp_apply, hec, h1] at hc
            rw [Function.comp_apply, ← hi, h2]
            simpa [ec, boxConfEquiv, e] using hc
          · push Not at hm
            have hne : ∀ i : Fin k, (f i).1 ≠ (e c).1 := fun i he =>
              hm i (by rw [← e.symm_apply_apply c]; exact congrArg e.symm (Subtype.ext he))
            rw [Function.comp_apply, embPerm_apply_notMem hfi τ hne] at hc
            rw [Function.comp_apply, embPerm_apply_notMem hfc τ hm]
            simpa [ec, boxConfEquiv, e] using hc
        · have hfi : Function.Injective (fun i => (f i).1) := fun i j hij => hf (Subtype.ext hij)
          have hne : ∀ i : Fin k, (f i).1 ≠ x := fun i he => hx (he ▸ (f i).2)
          have hx' := congrFun h x
          rw [Function.comp_apply, embPerm_apply_notMem hfi τ hne] at hx'
          exact hx'
      · rintro ⟨h1, h2⟩; funext x
        have hfi : Function.Injective (fun i => (f i).1) := fun i j hij => hf (Subtype.ext hij)
        have hfc : Function.Injective (fun i => e.symm (f i)) := fun i j hij => hf (e.symm.injective hij)
        by_cases hx : x ∈ S
        · have hc := congrFun h1 (e.symm ⟨x, hx⟩)
          by_cases hm : ∃ i : Fin k, (f i).1 = x
          · obtain ⟨i, hi⟩ := hm
            have h1' := embPerm_apply_mem hfi τ i
            have h2' := embPerm_apply_mem hfc τ i
            have hfi' : e.symm (f i) = e.symm ⟨x, hx⟩ := congrArg e.symm (Subtype.ext hi)
            rw [Function.comp_apply, ← hi, h1']
            rw [Function.comp_apply, ← hfi', h2'] at hc
            simpa [ec, boxConfEquiv, e] using hc
          · push Not at hm
            have hne : ∀ i : Fin k, e.symm (f i) ≠ e.symm ⟨x, hx⟩ := fun i he =>
              hm i (congrArg Subtype.val (e.symm.injective he))
            rw [Function.comp_apply, embPerm_apply_notMem hfi τ hm]
            rw [Function.comp_apply, embPerm_apply_notMem hfc τ hne] at hc
            simpa [ec, boxConfEquiv, e] using hc
        · have hne : ∀ i : Fin k, (f i).1 ≠ x := fun i he => hx (he ▸ (f i).2)
          rw [Function.comp_apply, embPerm_apply_notMem hfi τ hne]
          exact congrFun h2 ⟨x, hx⟩
    by_cases hrest : (fun x : {x : Tor l // x ∉ S} => w x.1) = (fun x => v x.1)
    · simp only [hrest, ite_true, mul_one]
      congr 1; exact Finset.sum_congr rfl fun τ _ => by simp [hiff τ, hrest]
    · simp only [hrest, ite_false, mul_zero]
      have : ∑ τ : Perm (Fin k), (if w ∘ embPerm (fun i => (f i).1) _ τ = v then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun τ _ => ite_eq_right fun h => hrest ((hiff τ).mp h).2
      rw [this, mul_zero]
  ext w v
  simp only [symBox, symOp, matKron, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  rw [hcard]
  have hsum : (∑ f ∈ (injTuples k S).attach,
      symWord (fun i => (f.1 i).1) (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h)) w v) =
      (∑ g ∈ (injTuples k (univ : Finset (Cube r))).attach,
        symWord (fun i => (g.1 i).1) (fun i j h => (mem_filter.mp g.2).2 (Subtype.ext h))
          (ec (fun x : S => w x.1)) (ec (fun x : S => v x.1))) *
      (1 : Matrix ({x : Tor l // x ∉ S} → Bool) ({x : Tor l // x ∉ S} → Bool) ℝ)
        (fun x : {x : Tor l // x ∉ S} => w x.1) (fun x : {x : Tor l // x ∉ S} => v x.1) := by
    simp_rw [hword _ _ w v, matKron]
    rw [← Finset.sum_mul]; congr 1
    refine Finset.sum_bij (fun f _ => (⟨fun i => ⟨e.symm (f.1 i), mem_univ _⟩,
        mem_filter.mpr ⟨mem_univ _, fun i j h =>
          (mem_filter.mp f.2).2 (e.symm.injective (congrArg Subtype.val h))⟩⟩ :
        {g // g ∈ injTuples k (univ : Finset (Cube r))}))
      (fun _ _ => mem_attach _ _)
      (fun f1 _ f2 _ h => Subtype.ext (funext fun i =>
        e.symm.injective (congrArg Subtype.val (congrFun (congrArg Subtype.val h) i))))
      (fun ⟨g, hg⟩ _ => ⟨⟨fun i => e (g i).1, mem_filter.mpr ⟨mem_univ _, fun i j h =>
        (mem_filter.mp hg).2 (Subtype.ext (e.injective h))⟩⟩, mem_attach _ _,
        Subtype.ext (funext fun i => Subtype.ext (e.symm_apply_apply _))⟩)
      (fun f _ => rfl)
  rw [hsum]; ring

lemma symBox_L2_one {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3)))
    (k : ℕ) :
    let c := ((k + 1 : ℕ) : ℝ) * ak k (2 * m)
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let l := 2 * j + 1
      ∀ z : Tor l,
        let M := symBox l r z k - c • (1 : Matrix (Tor l → Bool) (Tor l → Bool) ℝ)
        (torState l β * (Mᵀ * M)).trace < ε := by
  intro c ε hε
  obtain ⟨r₀, hr₀⟩ := symOp_L2_one hβ hm hm_pos hsat k ε hε
  refine ⟨r₀, fun r hr => ?_⟩
  obtain ⟨j₀, hj₀⟩ := hr₀ r hr
  refine ⟨max j₀ r, fun j hj => ?_⟩
  dsimp only; intro z
  let l := 2 * j + 1
  have hr_le : r ≤ l + 2 := by have := le_trans (le_max_right j₀ r) hj; omega
  have hj1 := hj₀ j (le_trans (le_max_left j₀ r) hj) hr_le
  set S := boxSet l r z
  let ec : (S → Bool) ≃ (Cube r → Bool) := boxConfEquiv hr_le z
  let M0 : Matrix (Cube r → Bool) (Cube r → Bool) ℝ :=
    symOp (univ : Finset (Cube r)) k - c • 1
  let MS : Matrix (S → Bool) (S → Bool) ℝ := fun u v => M0 (ec u) (ec v)
  have hM_kron : symBox l r z k - c • 1 = matKron S MS 1 := by
    rw [symBox_eq_matKron hr_le z k]
    ext w v; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      matKron, MS, M0, ec.injective.eq_iff]
    by_cases hw : w = v
    · subst hw; simp only [ite_true, mul_one]; rfl
    · by_cases h1 : (fun x : S => w x.1) = (fun x => v x.1)
      · have h2 : (fun x : {x : Tor l // x ∉ S} => w x.1) ≠ (fun x => v x.1) := fun h2 =>
          hw (funext fun x => if hx : x ∈ S then congrFun h1 ⟨x, hx⟩ else congrFun h2 ⟨x, hx⟩)
        rw [ite_eq_right hw, ite_eq_right h2]; simp only [mul_zero, sub_zero]
      · simp only [hw, h1, ite_false, mul_zero, sub_zero]
        by_cases h2 : (fun x : {x : Tor l // x ∉ S} => w x.1) = (fun x => v x.1)
        · rw [ite_eq_left h2, mul_one]
        · rw [ite_eq_right h2, mul_zero]
  have hgram : (matKron S MS 1)ᵀ * matKron S MS 1 = matKron S (MSᵀ * MS) 1 := by
    have hT : (matKron S MS 1)ᵀ = matKron S MSᵀ 1 := by
      ext w v; simp only [Matrix.transpose_apply, matKron, Matrix.one_apply]
      by_cases h : (fun x : {x : Tor l // x ∉ S} => v x.1) = (fun x => w x.1)
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
    rw [hT, matKron_mul, one_mul]
  have hptr : (torState l β * matKron S (MSᵀ * MS) 1).trace =
      (ptr S (torState l β) * (MSᵀ * MS)).trace := by
    let e : (Tor l → Bool) ≃ (S → Bool) × ({x : Tor l // x ∉ S} → Bool) := {
      toFun := fun w => (fun x => w x.1, fun x => w x.1)
      invFun := fun ⟨u, r0⟩ x => if hx : x ∈ S then u ⟨x, hx⟩ else r0 ⟨x, hx⟩
      left_inv := fun w => by funext x; by_cases hx : x ∈ S <;> simp [hx]
      right_inv := fun ⟨u, r0⟩ => Prod.ext (funext fun ⟨x, hx⟩ => by simp [hx])
        (funext fun ⟨x, hx⟩ => by simp [hx])
    }
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ptr, matKron, Matrix.one_apply]
    calc ∑ w, ∑ v, torState l β w v *
          ((MSᵀ * MS) (fun x => v x.1) (fun x => w x.1) *
            if (fun x : {x : Tor l // x ∉ S} => v x.1) = (fun x => w x.1) then 1 else 0)
        = ∑ u, ∑ r0, ∑ v, ∑ r', torState l β (e.symm (u, r0)) (e.symm (v, r')) *
            ((MSᵀ * MS) v u * if r' = r0 then 1 else 0) := by
          rw [← e.symm.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r0 _ => ?_
          rw [← e.symm.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun r' _ => ?_
          have h1 : (fun x : S => e.symm (u, r0) x.1) = u := funext fun ⟨x, hx⟩ => by simp [e, hx]
          have h2 : (fun x : S => e.symm (v, r') x.1) = v := funext fun ⟨x, hx⟩ => by simp [e, hx]
          have h3 : (fun x : {x : Tor l // x ∉ S} => e.symm (u, r0) x.1) = r0 := funext fun ⟨x, hx⟩ => by simp [e, hx]
          have h4 : (fun x : {x : Tor l // x ∉ S} => e.symm (v, r') x.1) = r' := funext fun ⟨x, hx⟩ => by simp [e, hx]
          simp only [h1, h2, h3, h4]
      _ = ∑ u, ∑ r0, ∑ v, torState l β (e.symm (u, r0)) (e.symm (v, r0)) * (MSᵀ * MS) v u := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r0 _ =>
            Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_eq_single r0 (fun r' _ hne => by simp [hne]) (fun h => (h (mem_univ r0)).elim)]
          simp
      _ = ∑ u, ∑ v, (∑ r0, torState l β (e.symm (u, r0)) (e.symm (v, r0))) * (MSᵀ * MS) v u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
  have hre : (ptr S (torState l β) * (MSᵀ * MS)).trace =
      (cubeState l r hr_le β z * (M0ᵀ * M0)).trace := by
    have hMS : ∀ u v : S → Bool, (MSᵀ * MS) u v = (M0ᵀ * M0) (ec u) (ec v) := fun u v => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, MS]
      exact ec.sum_comp (fun t => M0 t (ec u) * M0 t (ec v))
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cubeState]
    rw [← ec.symm.sum_comp]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← ec.symm.sum_comp]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h := hMS (ec.symm v) (ec.symm u)
    rw [ec.apply_symm_apply, ec.apply_symm_apply] at h
    exact congrArg (ptr S (torState l β) (ec.symm u) (ec.symm v) * ·) h
  change (torState l β * ((symBox l r z k - c • 1)ᵀ * (symBox l r z k - c • 1))).trace < ε
  rw [hM_kron, hgram, hptr, hre, cubeState_eq_zero hr_le β z]
  exact hj1

lemma symBox_L2_two {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3)))
    (k : ℕ) :
    let c := ((k + 1 : ℕ) : ℝ) * ak k (2 * m)
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let l := 2 * j + 1
      ∀ z₁ z₂ : Tor l,
        |(torState l β * (symBox l r z₁ k * symBox l r z₂ k)).trace - c ^ 2| < ε := by
  intro c ε hε
  have hη_le1 : 2 * m ≤ 1 := eta_le_one hβ hm
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) (ak_nonneg (by positivity))
  have hc1 : c ≤ 1 := by
    rw [show c = ((k + 1 : ℕ) : ℝ) * ak k (2 * m) from rfl, ak_eq_integral]
    -- Exact convexity: (1 + η z)/2 = ((1+η)/2)*((1+z)/2) + ((1-η)/2)*((1-z)/2)
    have hint_le : (2 : ℝ)⁻¹ * ∫ z in (-1 : ℝ)..1, ((1 + (2 * m) * z) / 2) ^ k ≤
        1 / ((k + 1 : ℕ) : ℝ) := by
      have hconv : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ((1 + (2 * m) * z) / 2) ^ k ≤
          ((1 + 2 * m) / 2) * ((1 + z) / 2) ^ k + ((1 - 2 * m) / 2) * ((1 - z) / 2) ^ k :=
        fun z hz => by
          have ha : 0 ≤ (1 + 2 * m) / 2 := by linarith
          have hb : 0 ≤ (1 - 2 * m) / 2 := by linarith
          have hab : (1 + 2 * m) / 2 + (1 - 2 * m) / 2 = 1 := by ring
          have hu : 0 ≤ (1 + z) / 2 := by linarith [hz.1]
          have hv : 0 ≤ (1 - z) / 2 := by linarith [hz.2]
          have heq : (1 + (2 * m) * z) / 2 =
              ((1 + 2 * m) / 2) * ((1 + z) / 2) + ((1 - 2 * m) / 2) * ((1 - z) / 2) := by ring
          rw [heq]
          exact convexOn_pow k |>.2 (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr hv) ha hb hab
      have h1 : ∫ z in (-1 : ℝ)..1, ((1 + z) / 2) ^ k = 2 / ((k + 1 : ℕ) : ℝ) := by
        have := beta_integral_sym k 0; simp [Nat.factorial_succ] at this
        have hfp : (k.factorial : ℝ) ≠ 0 := by positivity
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast at this ⊢; field_simp at this ⊢; linarith
      have h2 : ∫ z in (-1 : ℝ)..1, ((1 - z) / 2) ^ k = 2 / ((k + 1 : ℕ) : ℝ) := by
        have := beta_integral_sym 0 k; simp [Nat.factorial_succ] at this
        have hfp : (k.factorial : ℝ) ≠ 0 := by positivity
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast at this ⊢; field_simp at this ⊢; linarith
      have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (-1 : ℝ) ≤ 1)
        ((((continuous_const.add (continuous_const.mul continuous_id)).div_const 2).pow k).intervalIntegrable _ _)
        ((((((continuous_const.add continuous_id).div_const 2).pow k).const_mul _).add
          ((((continuous_const.sub continuous_id).div_const 2).pow k).const_mul _)).intervalIntegrable _ _)
        hconv
      have hint1 : IntervalIntegrable (fun z : ℝ => ((1 + 2 * m) / 2) * ((1 + z) / 2) ^ k) MeasureTheory.volume (-1) 1 :=
        (by fun_prop : Continuous (fun z : ℝ => ((1 + 2 * m) / 2) * ((1 + z) / 2) ^ k)).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun z : ℝ => ((1 - 2 * m) / 2) * ((1 - z) / 2) ^ k) MeasureTheory.volume (-1) 1 :=
        (by fun_prop : Continuous (fun z : ℝ => ((1 - 2 * m) / 2) * ((1 - z) / 2) ^ k)).intervalIntegrable _ _
      have hint_rhs : ∫ z in (-1 : ℝ)..1,
          (((1 + 2 * m) / 2) * ((1 + z) / 2) ^ k + ((1 - 2 * m) / 2) * ((1 - z) / 2) ^ k) =
          2 / ((k + 1 : ℕ) : ℝ) := by
        rw [intervalIntegral.integral_add hint1 hint2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, h2]
        ring
      have hmono' : ∫ z in (-1 : ℝ)..1, ((1 + (2 * m) * z) / 2) ^ k ≤
          ∫ z in (-1 : ℝ)..1,
            (((1 + 2 * m) / 2) * ((1 + z) / 2) ^ k + ((1 - 2 * m) / 2) * ((1 - z) / 2) ^ k) := hmono
      rw [hint_rhs] at hmono'
      have hinv2 : (2 : ℝ)⁻¹ * (2 / ((k + 1 : ℕ) : ℝ)) = 1 / ((k + 1 : ℕ) : ℝ) := by ring
      rw [← hinv2]; exact mul_le_mul_of_nonneg_left hmono' (by norm_num)
    have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    calc ((k + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ * ∫ z in (-1 : ℝ)..1, ((1 + (2 * m) * z) / 2) ^ k)
        ≤ ((k + 1 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hint_le hk1.le
      _ = 1 := by field_simp
  obtain ⟨r1, hr1⟩ := symBox_L2_one hβ hm hm_pos hsat k ((ε / 2) ^ 2) (by positivity)
  refine ⟨max r1 k, fun r hr => ?_⟩
  obtain ⟨j₀, hj₀⟩ := hr1 r (le_trans (le_max_left _ _) hr)
  refine ⟨max j₀ r, fun j hj => ?_⟩
  dsimp only; intro z₁ z₂
  let l := 2 * j + 1
  have hr_le : r ≤ l + 2 := by have := le_trans (le_max_right j₀ r) hj; omega
  have hj1 := hj₀ j (le_trans (le_max_left j₀ r) hj)
  have hk_le : k ≤ (r + 1) ^ 3 := by
    have : k ≤ r := le_trans (le_max_right _ _) hr; nlinarith [sq_nonneg (r + 1)]
  set M₁ := symBox l r z₁ k
  set M₂ := symBox l r z₂ k
  have hM₁_sym : M₁ᵀ = M₁ := by
    have hsw : ∀ (f : Fin k → Tor l) (hf : Function.Injective f), (symWord f hf)ᵀ = symWord f hf := by
      intro f hf; unfold symWord
      rw [transpose_smul, transpose_sum]
      congr 1; simp_rw [permMat_transpose]
      refine Finset.sum_bij (fun τ _ => τ⁻¹) (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => inv_injective h) (fun τ _ => ⟨τ⁻¹, mem_univ _, inv_inv τ⟩)
        (fun τ _ => ?_)
      apply congrArg permMat; apply Equiv.ext; intro x
      by_cases hx : ∃ i, f i = x
      · obtain ⟨i, rfl⟩ := hx
        have h1 : (embPerm f hf τ)⁻¹ (f i) = f (τ⁻¹ i) := by
          apply (embPerm f hf τ).injective
          have ha := embPerm_apply_mem hf τ (τ⁻¹ i)
          simpa using ha.symm
        rw [h1, embPerm_apply_mem]
      · push Not at hx
        have h1 : (embPerm f hf τ)⁻¹ x = x := by
          apply (embPerm f hf τ).injective
          have ha := embPerm_apply_notMem hf τ hx
          simpa using ha.symm
        rw [h1, embPerm_apply_notMem hf τ⁻¹ hx]
    dsimp only [M₁, symBox]; rw [transpose_smul, Matrix.transpose_sum]
    congr 1; exact Finset.sum_congr rfl fun f _ => hsw _ _
  have hsplit : (torState l β * (M₁ * M₂)).trace - c ^ 2 =
      (torState l β * (M₁ᵀ * (M₂ - c • 1))).trace +
      c * (torState l β * (1ᵀ * (M₁ - c • 1))).trace := by
    rw [hM₁_sym, transpose_one, one_mul, mul_sub, Matrix.mul_smul, mul_one,
      mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      mul_one, torState_trace l hβ.le]
    ring
  have hcs1 : |(torState l β * (M₁ᵀ * (M₂ - c • 1))).trace| < ε / 2 := by
    have hcs := qCauchySchwarz (torState l β) (torState_isHermitian l β) (torState_pos l β)
      M₁ (M₂ - c • 1)
    set x1 := (torState l β * (M₁ᵀ * (M₂ - c • 1))).trace
    set a1 := (torState l β * (M₁ᵀ * M₁)).trace
    set b1 := (torState l β * ((M₂ - c • 1)ᵀ * (M₂ - c • 1))).trace
    have h1 : a1 ≤ 1 := (opLe_trace_rho_le (torState l β) (torState_isHermitian l β)
      (torState_pos l β) (torState_trace l hβ.le) (symBox_opLe hr_le z₁ k hk_le)).trans_eq (by norm_num)
    have h2 : b1 < (ε / 2) ^ 2 := hj1 z₂
    have hn1 : 0 ≤ a1 := trace_rho_mul_gram_nonneg (torState l β) (torState_isHermitian l β) (torState_pos l β) M₁
    have hn2 : 0 ≤ b1 := trace_rho_mul_gram_nonneg (torState l β) (torState_isHermitian l β) (torState_pos l β) (M₂ - c • 1)
    have hsq : x1 ^ 2 < (ε / 2) ^ 2 :=
      lt_of_le_of_lt hcs (lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hn2) (by linarith))
    have hle : |x1| < ε / 2 := by
      rw [← sq_lt_sq₀ (abs_nonneg x1) (by positivity), sq_abs]; exact hsq
    exact hle
  have hcs2 : |c * (torState l β * (1ᵀ * (M₁ - c • 1))).trace| < ε / 2 := by
    have hcs := qCauchySchwarz (torState l β) (torState_isHermitian l β) (torState_pos l β)
      1 (M₁ - c • 1)
    have h1 : (torState l β * ((1 : Matrix (Tor l → Bool) (Tor l → Bool) ℝ)ᵀ * 1)).trace = 1 := by
      simp [torState_trace l hβ.le]
    set x2 := (torState l β * (1ᵀ * (M₁ - c • 1))).trace
    set b2 := (torState l β * ((M₁ - c • 1)ᵀ * (M₁ - c • 1))).trace
    have h2 : b2 < (ε / 2) ^ 2 := hj1 z₁
    rw [h1, one_mul] at hcs
    have hsq : x2 ^ 2 < (ε / 2) ^ 2 := lt_of_le_of_lt hcs h2
    have ha : |x2| < ε / 2 := by
      rw [← sq_lt_sq₀ (abs_nonneg x2) (by positivity), sq_abs]; exact hsq
    rw [abs_mul, abs_of_nonneg hc0]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc1 (abs_nonneg x2)) (by linarith)
  rw [hsplit]
  exact (abs_add_le _ _).trans_lt (by linarith)

/- Poisson time-slice factorization of `tot l β` into `[0, β - t)` and `[β - t, β)`. -/
def edgeWt (l : ℕ) (S : Finset (Edge l)) (t : ℝ) (σ : Perm (Tor l)) : ℝ :=
  ∑' n : ℕ, (t / 2) ^ n / (n.factorial : ℝ) *
    (∑ e : Fin n → S, if net (fun i => (e i).1) = σ then (1 : ℝ) else 0)

lemma edgeWt_summable (l : ℕ) (S : Finset (Edge l)) (t : ℝ) (σ : Perm (Tor l)) :
    Summable (fun n : ℕ => (t / 2) ^ n / (n.factorial : ℝ) *
      (∑ e : Fin n → S, if net (fun i => (e i).1) = σ then (1 : ℝ) else 0)) := by
  refine Summable.of_norm_bounded
    (g := fun n : ℕ => (|t / 2| * (S.card : ℝ)) ^ n / (n.factorial : ℝ))
    (Real.summable_pow_div_factorial _) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ))]
  have hs : |∑ e : Fin n → S, if net (fun i => (e i).1) = σ then (1 : ℝ) else 0| ≤
      (S.card : ℝ) ^ n := by
    calc |∑ e : Fin n → S, if net (fun i => (e i).1) = σ then (1 : ℝ) else 0|
        ≤ ∑ e : Fin n → S, |if net (fun i => (e i).1) = σ then (1 : ℝ) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : Fin n → S, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = (S.card : ℝ) ^ n := by simp [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  calc |t / 2| ^ n / (n.factorial : ℝ) * |∑ e : Fin n → S, _|
      ≤ |t / 2| ^ n / (n.factorial : ℝ) * (S.card : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (|t / 2| * (S.card : ℝ)) ^ n / (n.factorial : ℝ) := by rw [mul_pow]; ring

lemma edgeWt_nonneg {l : ℕ} (S : Finset (Edge l)) {t : ℝ} (ht : 0 ≤ t) (σ : Perm (Tor l)) :
    0 ≤ edgeWt l S t σ :=
  tsum_nonneg fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

lemma edgeWt_sum_eq_exp (l : ℕ) (S : Finset (Edge l)) (t : ℝ) :
    ∑ σ : Perm (Tor l), edgeWt l S t σ = Real.exp (t * (S.card : ℝ) / 2) := by
  unfold edgeWt
  rw [← Summable.tsum_finsetSum fun σ _ => edgeWt_summable l S t σ]
  have he : ∀ n : ℕ, (∑ σ : Perm (Tor l), (t / 2) ^ n / (n.factorial : ℝ) *
      (∑ e : Fin n → S, if net (fun i => (e i).1) = σ then (1 : ℝ) else 0)) =
      (t * (S.card : ℝ) / 2) ^ n / (n.factorial : ℝ) := fun n => by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    rw [show t * (S.card : ℝ) / 2 = (t / 2) * (S.card : ℝ) by ring, mul_pow]; ring
  simp_rw [he]
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma edgeWt_term_summable_norm (l : ℕ) (S : Finset (Edge l)) (t : ℝ) (τ : Perm (Tor l)) :
    Summable (fun n : ℕ => ‖(t / 2) ^ n / (n.factorial : ℝ) *
      (∑ e : Fin n → S, if net (fun i => (e i).1) = τ then (1 : ℝ) else 0)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (Real.summable_pow_div_factorial (|t / 2| * (S.card : ℝ)))
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ))]
  have hs : |∑ e : Fin n → S, if net (fun i => (e i).1) = τ then (1 : ℝ) else 0| ≤ (S.card : ℝ) ^ n := by
    calc |∑ e : Fin n → S, if net (fun i => (e i).1) = τ then (1 : ℝ) else 0|
        ≤ ∑ e : Fin n → S, |if net (fun i => (e i).1) = τ then (1 : ℝ) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : Fin n → S, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = (S.card : ℝ) ^ n := by simp [Fintype.card_coe, Fintype.card_fin]
  calc |t / 2| ^ n / (n.factorial : ℝ) * |∑ e : Fin n → S, _|
      ≤ |t / 2| ^ n / (n.factorial : ℝ) * (S.card : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (|t / 2| * (S.card : ℝ)) ^ n / (n.factorial : ℝ) := by rw [mul_pow]; ring

private lemma edgeWt_cauchy_rhs (l : ℕ) (A B : Finset (Edge l)) (t₁ t₂ : ℝ) (σ : Perm (Tor l)) :
    let c := fun (S : Finset (Edge l)) (t : ℝ) (n : ℕ) (τ : Perm (Tor l)) =>
      (t / 2) ^ n / (n.factorial : ℝ) *
        (∑ e : Fin n → S, if net (fun i => (e i).1) = τ then (1 : ℝ) else 0)
    (∑ τ₁ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
      if τ₁.trans τ₂ = σ then edgeWt l A t₁ τ₁ * edgeWt l B t₂ τ₂ else 0) =
    ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), ∑ τ₁ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
      if τ₁.trans τ₂ = σ then c A t₁ k τ₁ * c B t₂ (n - k) τ₂ else 0 := by
  intro c
  have hmul : ∀ τ₁ τ₂ : Perm (Tor l),
      edgeWt l A t₁ τ₁ * edgeWt l B t₂ τ₂ =
      ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), c A t₁ k τ₁ * c B t₂ (n - k) τ₂ := fun τ₁ τ₂ =>
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (edgeWt_term_summable_norm l A t₁ τ₁) (edgeWt_term_summable_norm l B t₂ τ₂)).trans
      (tsum_congr fun n => Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => c A t₁ a τ₁ * c B t₂ b τ₂) n)
  have hsm : ∀ τ₁ τ₂ : Perm (Tor l),
      Summable (fun n : ℕ => ∑ k ∈ Finset.range (n + 1),
        if τ₁.trans τ₂ = σ then c A t₁ k τ₁ * c B t₂ (n - k) τ₂ else 0) := fun τ₁ τ₂ => by
    by_cases h : τ₁.trans τ₂ = σ
    · simp only [h, ite_true]
      have hs1 := edgeWt_term_summable_norm l A t₁ τ₁
      have hs2 := edgeWt_term_summable_norm l B t₂ τ₂
      have hm := summable_sum_mul_antidiagonal_of_summable_mul
        (summable_mul_of_summable_norm hs1 hs2)
      exact hm.congr fun n => Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => c A t₁ a τ₁ * c B t₂ b τ₂) n
    · simp [h, summable_zero]
  calc ∑ τ₁ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
        (if τ₁.trans τ₂ = σ then edgeWt l A t₁ τ₁ * edgeWt l B t₂ τ₂ else 0)
      = ∑ τ₁ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
          ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
            if τ₁.trans τ₂ = σ then c A t₁ k τ₁ * c B t₂ (n - k) τ₂ else 0 :=
        Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ => by
          by_cases h : τ₁.trans τ₂ = σ
          · simp [h, hmul τ₁ τ₂]
          · simp [h]
    _ = ∑' n : ℕ, ∑ τ₁ : Perm (Tor l), ∑ τ₂ : Perm (Tor l), ∑ k ∈ Finset.range (n + 1),
          if τ₁.trans τ₂ = σ then c A t₁ k τ₁ * c B t₂ (n - k) τ₂ else 0 := by
        simp_rw [← Summable.tsum_finsetSum (fun τ₂ _ => hsm _ τ₂)]
        exact (Summable.tsum_finsetSum fun τ₁ _ =>
          summable_sum fun τ₂ _ => hsm τ₁ τ₂).symm
    _ = _ := tsum_congr fun n => by
        conv_lhs => arg 2; ext τ₁; rw [Finset.sum_comm]
        rw [Finset.sum_comm]

private lemma finRange_add_split (a b : ℕ) :
    List.finRange (a + b) =
    (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_finRange, List.getElem_append, List.length_map,
      List.length_finRange, List.getElem_map]
    split_ifs with h
    · rfl
    · exact Fin.ext (by simp; omega)

private lemma net_split {l a b : ℕ} (e : Fin (a + b) → Edge l) :
    net e = (net (fun i : Fin a => e (Fin.castAdd b i))).trans
      (net (fun i : Fin b => e (Fin.natAdd a i))) := by
  unfold net
  rw [finRange_add_split a b, List.foldl_append, List.foldl_map, List.foldl_map]
  have hfold : ∀ (xs : List (Fin b)) (p : Perm (Tor l)),
      xs.foldl (fun acc i => acc.trans (edgeSwap (e (Fin.natAdd a i)))) p =
      p.trans (xs.foldl (fun acc i => acc.trans (edgeSwap (e (Fin.natAdd a i)))) 1) := by
    intro xs; induction xs with
    | nil => intro p; ext x; rfl
    | cons x xs ih =>
      intro p; simp only [List.foldl_cons]
      rw [ih (p.trans _), ih ((1 : Perm (Tor l)).trans _)]
      ext y; rfl
  exact hfold (List.finRange b) _

private lemma net_cat {l a b : ℕ} (ea : Fin a → Edge l) (eb : Fin b → Edge l) :
    net (fun i : Fin (a + b) => if h : i.val < a then ea ⟨i.val, h⟩ else eb ⟨i.val - a, by omega⟩) =
    (net ea).trans (net eb) := by
  rw [net_split]
  congr 1
  · congr 1; funext i; simp [i.isLt]
  · congr 1; funext i; simp [show ¬a + i.val < a by omega]

lemma edgeWt_conv {l : ℕ} (S : Finset (Edge l)) (t₁ t₂ : ℝ) (σ : Perm (Tor l)) :
    edgeWt l S (t₁ + t₂) σ = ∑ τ₁ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
      if τ₁.trans τ₂ = σ then edgeWt l S t₁ τ₁ * edgeWt l S t₂ τ₂ else 0 := by
  -- Use matrix exponential: exp((t₁+t₂)/2 ∑_{e ∈ S} P_e) = exp(t₁/2 ∑ P_e) * exp(t₂/2 ∑ P_e)!
  -- Actually directly by binomial convolution of series:
  have hnet_split : ∀ (n₁ n₂ : ℕ) (e : Fin (n₁ + n₂) → S),
      net (fun i => (e i).1) =
      (net (fun i : Fin n₁ => (e (Fin.castAdd n₂ i)).1)).trans
      (net (fun i : Fin n₂ => (e (Fin.natAdd n₁ i)).1)) := fun n₁ n₂ e => net_split (fun i => (e i).1)
  let c_n : ℝ → ℕ → Perm (Tor l) → ℝ := fun t n τ =>
    (t / 2) ^ n / (n.factorial : ℝ) *
      (∑ e : Fin n → S, if net (fun i => (e i).1) = τ then (1 : ℝ) else 0)
  have hsum_eq : ∀ n : ℕ, c_n (t₁ + t₂) n σ =
      ∑ k ∈ Finset.range (n + 1), ∑ τ₁ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
        if τ₁.trans τ₂ = σ then c_n t₁ k τ₁ * c_n t₂ (n - k) τ₂ else 0 := by
    intro n
    have hbinom : ((t₁ + t₂) / 2) ^ n / (n.factorial : ℝ) =
        ∑ k ∈ Finset.range (n + 1),
          ((t₁ / 2) ^ k / (k.factorial : ℝ)) * ((t₂ / 2) ^ (n - k) / ((n - k).factorial : ℝ)) := by
      rw [show (t₁ + t₂) / 2 = t₁ / 2 + t₂ / 2 by ring, add_pow, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
      have hcb := Nat.choose_mul_factorial_mul_factorial hkn
      have hcr : (n.choose k : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) = (n.factorial : ℝ) := by
        exact_mod_cast (by linarith : n.choose k * (k.factorial * (n - k).factorial) = n.factorial)
      have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
      have h2 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
      have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
      have hc : (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
        field_simp; linarith
      rw [hc]; field_simp
    have hcount : ∀ k ∈ Finset.range (n + 1),
        (∑ e : Fin n → S, if net (fun i => (e i).1) = σ then (1 : ℝ) else 0) =
        ∑ τ₁ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
          if τ₁.trans τ₂ = σ then
            (∑ e₁ : Fin k → S, if net (fun i => (e₁ i).1) = τ₁ then (1 : ℝ) else 0) *
            (∑ e₂ : Fin (n - k) → S, if net (fun i => (e₂ i).1) = τ₂ then (1 : ℝ) else 0)
          else 0 := by
      intro k hk
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
      let ek : (Fin n → S) ≃ (Fin k → S) × (Fin (n - k) → S) :=
        { toFun := fun e => (fun i => e ⟨i.val, by omega⟩, fun i => e ⟨k + i.val, by omega⟩)
          invFun := fun ⟨e₁, e₂⟩ i =>
            if h : i.val < k then e₁ ⟨i.val, h⟩ else e₂ ⟨i.val - k, by omega⟩
          left_inv := fun e => funext fun i => by
            by_cases h : i.val < k
            · simp [h]
            · simp only [h, dite_false]; congr 1; exact Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt h))
          right_inv := fun ⟨e₁, e₂⟩ => Prod.ext
            (funext fun i => by simp [i.isLt])
            (funext fun i => by simp [show ¬k + i.val < k by omega]) }
      rw [← ek.symm.sum_comp, Fintype.sum_prod_type]
      have hns : ∀ e₁ e₂, net (fun i => (ek.symm (e₁, e₂) i).1) =
          (net (fun i => (e₁ i).1)).trans (net (fun i => (e₂ i).1)) := fun e₁ e₂ => by
        let f : Fin (k + (n - k)) → S := fun i => ek.symm (e₁, e₂) ⟨i.val, by omega⟩
        have h1 : net (fun i => (ek.symm (e₁, e₂) i).1) = net (fun i => (f i).1) := by
          unfold net
          have hfr : (List.finRange n).map (fun i : Fin n => edgeSwap (ek.symm (e₁, e₂) i).1) =
              (List.finRange (k + (n - k))).map (fun i => edgeSwap (f i).1) := by
            apply List.ext_getElem
            · simp; omega
            · intro i h1 h2; simp [f]
          have hf1 := (List.foldl_map (l := List.finRange n)
            (f := fun i : Fin n => edgeSwap (ek.symm (e₁, e₂) i).1)
            (g := fun (a p : Perm (Tor l)) => a.trans p) (init := (1 : Perm (Tor l)))).symm
          have hf2 := List.foldl_map (l := List.finRange (k + (n - k)))
            (f := fun i : Fin (k + (n - k)) => edgeSwap (f i).1)
            (g := fun (a p : Perm (Tor l)) => a.trans p) (init := (1 : Perm (Tor l)))
          exact hf1.trans ((congrArg (List.foldl (fun (a p : Perm (Tor l)) => a.trans p) 1) hfr).trans hf2)
        rw [h1, hnet_split k (n - k) f]
        congr 1
        · congr 1; funext i; simp [f, ek, i.isLt]
        · congr 1; funext i; simp [f, ek, show ¬k + i.val < k by omega]
      simp_rw [hns]
      calc ∑ e₁ : Fin k → S, ∑ e₂ : Fin (n - k) → S,
            (if (net (fun i => (e₁ i).1)).trans (net (fun i => (e₂ i).1)) = σ then (1 : ℝ) else 0)
          = ∑ e₁ : Fin k → S, ∑ e₂ : Fin (n - k) → S,
              ∑ τ₁ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
                if τ₁.trans τ₂ = σ then
                  (if net (fun i => (e₁ i).1) = τ₁ then (1 : ℝ) else 0) *
                  (if net (fun i => (e₂ i).1) = τ₂ then (1 : ℝ) else 0)
                else 0 := Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => by
              rw [Finset.sum_eq_single (net (fun i => (e₁ i).1))
                (fun τ₁ _ hne => Finset.sum_eq_zero fun τ₂ _ => by simp [hne.symm])
                (fun hn => (hn (mem_univ _)).elim)]
              rw [Finset.sum_eq_single (net (fun i => (e₂ i).1))
                (fun τ₂ _ hne => by simp [hne.symm])
                (fun hn => (hn (mem_univ _)).elim)]
              simp
        _ = ∑ τ₁ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
              if τ₁.trans τ₂ = σ then
                (∑ e₁ : Fin k → S, if net (fun i => (e₁ i).1) = τ₁ then (1 : ℝ) else 0) *
                (∑ e₂ : Fin (n - k) → S, if net (fun i => (e₂ i).1) = τ₂ then (1 : ℝ) else 0)
              else 0 := by
              trans ∑ e₁ : Fin k → S, ∑ τ₁ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
                ∑ e₂ : Fin (n - k) → S,
                  if τ₁.trans τ₂ = σ then
                    (if net (fun i => (e₁ i).1) = τ₁ then (1 : ℝ) else 0) *
                    (if net (fun i => (e₂ i).1) = τ₂ then (1 : ℝ) else 0)
                  else 0
              · refine Finset.sum_congr rfl fun e₁ _ => ?_
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun τ₁ _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun τ₁ _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun τ₂ _ => ?_
                by_cases h : τ₁.trans τ₂ = σ
                · simp only [h, ite_true, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
                · simp only [h, ite_false, Finset.sum_const_zero]
    dsimp only [c_n]
    rw [hbinom, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hcount k hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ₂ _ => ?_
    split_ifs <;> ring
  have hRHS := edgeWt_cauchy_rhs l S S t₁ t₂ σ
  rw [hRHS]; exact tsum_congr hsum_eq

/- Edge decomposition of `Tor l` with respect to a box `boxSet l r z`. -/
def intEdges (l r : ℕ) (z : Tor l) : Finset (Edge l) :=
  univ.filter fun e => e.1 ∈ boxSet l r z ∧ tip e ∈ boxSet l r z

def extEdges (l r : ℕ) (z : Tor l) : Finset (Edge l) :=
  univ.filter fun e => e.1 ∉ boxSet l r z ∧ tip e ∉ boxSet l r z

def bdryEdges (l r : ℕ) (z : Tor l) : Finset (Edge l) :=
  univ \ (intEdges l r z ∪ extEdges l r z)

lemma card_bdryEdges_le {l r : ℕ} (hr : r ≤ l + 2) (z : Tor l) :
    (bdryEdges l r z).card ≤ 6 * (r + 1) ^ 2 := by
  set B := boxSet l r z
  have hsub : bdryEdges l r z ⊆
      ((univ.filter fun p : Cube r × Fin 3 => (p.1 p.2).val = r).image
        (fun p => (boxEmbed l r z p.1, p.2))) ∪
      ((univ.filter fun p : Cube r × Fin 3 => (p.1 p.2).val = 0).image
        (fun p => (fun i => boxEmbed l r z p.1 i - if i = p.2 then 1 else 0, p.2))) := by
    intro e he
    rw [bdryEdges, Finset.mem_sdiff, mem_union, intEdges, extEdges, mem_filter, mem_filter] at he
    have hnot : ¬(e.1 ∈ B ∧ tip e ∈ B) ∧ ¬(e.1 ∉ B ∧ tip e ∉ B) := by tauto
    by_cases h1 : e.1 ∈ B
    · have h2 : tip e ∉ B := fun ht => hnot.1 ⟨h1, ht⟩
      obtain ⟨x, _, hx⟩ := mem_image.mp h1
      have hface : (x e.2).val = r := by
        by_contra hne
        have hlt : (x e.2).val + 1 < r + 1 := by have := (x e.2).isLt; omega
        apply h2; refine mem_image.mpr ⟨cubeTip ⟨(x, e.2), hlt⟩, mem_univ _, ?_⟩
        funext i; have hi := congrFun hx i; simp only [tip, boxEmbed, cubeTip] at hi ⊢
        by_cases hie : i = e.2
        · subst hie; simp only [dite_true, ite_true, Nat.cast_add, Nat.cast_one]; linear_combination hi
        · simp [hie, hi]
      exact mem_union_left _ (mem_image.mpr ⟨(x, e.2), mem_filter.mpr ⟨mem_univ _, hface⟩, Prod.ext hx rfl⟩)
    · have h2 : tip e ∈ B := by by_contra ht; exact hnot.2 ⟨h1, ht⟩
      obtain ⟨x, _, hx⟩ := mem_image.mp h2
      have hface : (x e.2).val = 0 := by
        by_contra hne
        have hpos : 0 < (x e.2).val := Nat.pos_of_ne_zero hne
        let y : Cube r := fun i => if i = e.2 then ⟨(x i).val - 1, by omega⟩ else x i
        apply h1; refine mem_image.mpr ⟨y, mem_univ _, ?_⟩
        funext i; have hi := congrFun hx i; simp only [tip, boxEmbed, y] at hi ⊢
        by_cases hie : i = e.2
        · subst hie; simp only [ite_true] at hi ⊢
          have hc : (((x e.2).val - 1 : ℕ) : ZMod (l + 3)) + 1 = ((x e.2).val : ZMod (l + 3)) := by
            have hnat : ((x e.2).val - 1) + 1 = (x e.2).val := Nat.sub_add_cancel hpos
            have := congrArg (Nat.cast (R := ZMod (l + 3))) hnat
            simpa [Nat.cast_add] using this
          rw [← hc, ← add_assoc] at hi; exact add_right_cancel hi
        · simp [hie, hi]
      refine mem_union_right _ (mem_image.mpr ⟨(x, e.2), mem_filter.mpr ⟨mem_univ _, hface⟩, ?_⟩)
      refine Prod.ext (funext fun i => ?_) rfl
      have hi := congrFun hx i; simp only [tip] at hi ⊢
      by_cases hie : i = e.2
      · subst hie; simp only [ite_true] at hi ⊢
        rw [show boxEmbed l r z x e.2 = e.1 e.2 + 1 from hi]; ring
      · simp only [hie, ite_false, sub_zero, add_zero] at hi ⊢; exact hi
  have hface_card : ∀ (val : ℕ) (hv : val < r + 1),
      (univ.filter fun p : Cube r × Fin 3 => (p.1 p.2).val = val).card = 3 * (r + 1) ^ 2 := by
    intro val hv
    have hd : ∀ d : Fin 3, (univ.filter fun x : Cube r => (x d).val = val).card = (r + 1) ^ 2 := by
      intro d
      rw [← Fintype.card_subtype]
      let e : {x : Cube r // (x d).val = val} ≃ ({i : Fin 3 // i ≠ d} → Fin (r + 1)) :=
        { toFun := fun x i => x.1 i.1
          invFun := fun f => ⟨fun i => if h : i = d then ⟨val, hv⟩ else f ⟨i, h⟩, by simp⟩
          left_inv := fun ⟨x, hx⟩ => Subtype.ext (funext fun i => by
            by_cases h : i = d
            · subst h; exact Fin.ext (by simpa using hx.symm)
            · simp [h])
          right_inv := fun f => funext fun ⟨i, h⟩ => by simp [h] }
      rw [Fintype.card_congr e, Fintype.card_pi]
      have hc : Fintype.card {i : Fin 3 // i ≠ d} = 2 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, show Fintype.card {i : Fin 3 // i = d} = 1 from Fintype.card_unique]
      simp [hc]
    rw [← Fintype.card_subtype]
    let es : {p : Cube r × Fin 3 // (p.1 p.2).val = val} ≃ Σ d : Fin 3, {x : Cube r // (x d).val = val} :=
      { toFun := fun ⟨⟨x, d⟩, h⟩ => ⟨d, ⟨x, h⟩⟩, invFun := fun ⟨d, ⟨x, h⟩⟩ => ⟨⟨x, d⟩, h⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Fintype.card_congr es, Fintype.card_sigma]
    simp_rw [Fintype.card_subtype, hd]; simp
  calc (bdryEdges l r z).card
      ≤ ((univ.filter fun p : Cube r × Fin 3 => (p.1 p.2).val = r).image _).card +
        ((univ.filter fun p : Cube r × Fin 3 => (p.1 p.2).val = 0).image _).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    _ ≤ 3 * (r + 1) ^ 2 + 3 * (r + 1) ^ 2 := add_le_add (Finset.card_image_le.trans_eq (hface_card r (by omega)))
          (Finset.card_image_le.trans_eq (hface_card 0 (by omega)))
    _ = 6 * (r + 1) ^ 2 := by ring

lemma edgeWt_union_comm {l : ℕ} {A B : Finset (Edge l)} (hdisj : Disjoint A B)
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute (edgeSwap a) (edgeSwap b))
    (t : ℝ) (σ : Perm (Tor l)) :
    edgeWt l (A ∪ B) t σ = ∑ τ₁ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
      if τ₁.trans τ₂ = σ then edgeWt l A t τ₁ * edgeWt l B t τ₂ else 0 := by
  let c : Finset (Edge l) → ℕ → Perm (Tor l) → ℝ := fun S n τ =>
    (t / 2) ^ n / (n.factorial : ℝ) *
      (∑ e : Fin n → S, if net (fun i => (e i).1) = τ then (1 : ℝ) else 0)
  have hsplit_n : ∀ n : ℕ, c (A ∪ B) n σ =
      ∑ k ∈ Finset.range (n + 1), ∑ τ₁ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
        if τ₁.trans τ₂ = σ then c A k τ₁ * c B (n - k) τ₂ else 0 := by
    intro n
    have hnet_part : ∀ (e : Fin n → ↑(A ∪ B)),
        let IA : Finset (Fin n) := univ.filter fun i => (e i).1 ∈ A
        let IB : Finset (Fin n) := univ.filter fun i => (e i).1 ∉ A
        net (fun i => (e i).1) =
        (((List.finRange n).filter (fun i => decide ((e i).1 ∈ A))).foldl
          (fun (a : Perm (Tor l)) i => a.trans (edgeSwap (e i).1)) 1).trans
        (((List.finRange n).filter (fun i => decide ((e i).1 ∉ A))).foldl
          (fun (a : Perm (Tor l)) i => a.trans (edgeSwap (e i).1)) 1) := by
      intro e
      have hcomm_l : ∀ (xs : List (Fin n)) (p q : Perm (Tor l)),
          (∀ i ∈ xs, (e i).1 ∉ A → Commute (edgeSwap (e i).1) q) →
          (∀ i ∈ xs, (e i).1 ∈ A) ∨ True := fun _ _ _ _ => Or.inr trivial
      have hfold : ∀ (xs : List (Fin n)) (p q : Perm (Tor l)),
          (∀ i ∈ xs, (e i).1 ∈ A → ∀ j ∈ xs, (e j).1 ∉ A → Commute (edgeSwap (e i).1) (edgeSwap (e j).1)) →
          (∀ i ∈ xs, (e i).1 ∈ A → Commute (edgeSwap (e i).1) q) →
          xs.foldl (fun (a : Perm (Tor l)) i => a.trans (edgeSwap (e i).1)) (p.trans q) =
          ((xs.filter (fun i => decide ((e i).1 ∈ A))).foldl (fun (a : Perm (Tor l)) i => a.trans (edgeSwap (e i).1)) p).trans
          ((xs.filter (fun i => decide ((e i).1 ∉ A))).foldl (fun (a : Perm (Tor l)) i => a.trans (edgeSwap (e i).1)) q) := by
        intro xs; induction xs with
        | nil => intros; rfl
        | cons x xs ih =>
          intro p q hcc hcq
          simp only [List.foldl_cons, List.filter_cons]
          by_cases hx : (e x).1 ∈ A
          · simp only [hx, decide_true, ↓reduceIte, not_true_eq_false, decide_false,
              Bool.false_eq_true, List.foldl_cons]
            have hswap : (p.trans q).trans (edgeSwap (e x).1) = (p.trans (edgeSwap (e x).1)).trans q := by
              have hc := hcq x List.mem_cons_self hx
              apply Equiv.ext; intro y; simp only [Equiv.trans_apply]
              have := congrFun (congrArg DFunLike.coe hc.eq) (p y)
              simpa [Perm.mul_apply] using this
            rw [hswap]
            exact ih (p.trans (edgeSwap (e x).1)) q
              (fun i hi hia j hj hjb => hcc i (List.mem_cons_of_mem _ hi) hia j (List.mem_cons_of_mem _ hj) hjb)
              (fun i hi hia => hcq i (List.mem_cons_of_mem _ hi) hia)
          · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, not_false_eq_true,
              decide_true, List.foldl_cons]
            have hassoc : (p.trans q).trans (edgeSwap (e x).1) = p.trans (q.trans (edgeSwap (e x).1)) := by
              ext y; rfl
            rw [hassoc]
            exact ih p (q.trans (edgeSwap (e x).1))
              (fun i hi hia j hj hjb => hcc i (List.mem_cons_of_mem _ hi) hia j (List.mem_cons_of_mem _ hj) hjb)
              (fun i hi hia => by
                have h1 := hcq i (List.mem_cons_of_mem _ hi) hia
                have h2 := hcc i (List.mem_cons_of_mem _ hi) hia x List.mem_cons_self hx
                change Commute (edgeSwap (e i).1) (edgeSwap (e x).1 * q)
                exact h2.mul_right h1)
      have h := hfold (List.finRange n) 1 1 (fun i _ hia j _ hjb => by
        have hjb' : (e j).1 ∈ B := (Finset.mem_union.mp (e j).2).resolve_left hjb
        exact hcomm _ hia _ hjb') (fun _ _ _ => Commute.one_right _)
      exact h
    -- Partition `(Fin n → A ∪ B)` by the subset `I = {i | e i ∈ A}` of size `k`!
    have hcount : (∑ e : Fin n → ↑(A ∪ B), if net (fun i => (e i).1) = σ then (1 : ℝ) else 0) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
          ∑ τ₁ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
            if τ₁.trans τ₂ = σ then
              (∑ e₁ : Fin k → A, if net (fun i => (e₁ i).1) = τ₁ then (1 : ℝ) else 0) *
              (∑ e₂ : Fin (n - k) → B, if net (fun i => (e₂ i).1) = τ₂ then (1 : ℝ) else 0)
            else 0 := by
      let subs : (Fin n → ↑(A ∪ B)) → Finset (Fin n) := fun e => univ.filter fun i => (e i).1 ∈ A
      rw [show (∑ e : Fin n → ↑(A ∪ B), if net (fun i => (e i).1) = σ then (1 : ℝ) else 0) =
          ∑ I : Finset (Fin n), ∑ e ∈ univ.filter (fun e : Fin n → ↑(A ∪ B) => subs e = I),
            if net (fun i => (e i).1) = σ then (1 : ℝ) else 0 by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext e; simp [Finset.mem_biUnion, mem_filter]
        · intro I1 _ I2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
          exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)]
      have hI_val : ∀ I : Finset (Fin n),
          (∑ e ∈ univ.filter (fun e : Fin n → ↑(A ∪ B) => subs e = I),
            if net (fun i => (e i).1) = σ then (1 : ℝ) else 0) =
          ∑ τ₁ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
            if τ₁.trans τ₂ = σ then
              (∑ e₁ : Fin I.card → A, if net (fun i => (e₁ i).1) = τ₁ then (1 : ℝ) else 0) *
              (∑ e₂ : Fin (n - I.card) → B, if net (fun i => (e₂ i).1) = τ₂ then (1 : ℝ) else 0)
            else 0 := by
        intro I
        let ordA : Fin I.card ≃o I := I.orderIsoOfFin rfl
        have hIc : (Iᶜ : Finset (Fin n)).card = n - I.card := by
          rw [Finset.card_compl, Fintype.card_fin]
        let ordB : Fin (n - I.card) ≃o (Iᶜ : Finset (Fin n)) := (Iᶜ : Finset (Fin n)).orderIsoOfFin hIc
        let eI : {e : Fin n → ↑(A ∪ B) // subs e = I} ≃
            (Fin I.card → A) × (Fin (n - I.card) → B) := {
          toFun := fun ⟨e, he⟩ =>
            (fun i => ⟨(e (ordA i).1).1, by
              have : (ordA i).1 ∈ subs e := by rw [he]; exact (ordA i).2
              exact (mem_filter.mp this).2⟩,
             fun j => ⟨(e (ordB j).1).1, by
              have : (ordB j).1 ∉ subs e := by rw [he]; exact Finset.mem_compl.mp (ordB j).2
              exact (Finset.mem_union.mp (e (ordB j).1).2).resolve_left (fun hm =>
                this (mem_filter.mpr ⟨mem_univ _, hm⟩))⟩)
          invFun := fun ⟨e₁, e₂⟩ =>
            ⟨fun x => if hx : x ∈ I then
                ⟨(e₁ (ordA.symm ⟨x, hx⟩)).1, Finset.mem_union_left B (e₁ _).2⟩
              else
                ⟨(e₂ (ordB.symm ⟨x, Finset.mem_compl.mpr hx⟩)).1, Finset.mem_union_right A (e₂ _).2⟩,
             by
               ext x; simp only [subs, mem_filter, mem_univ, true_and]
               by_cases hx : x ∈ I
               · simp [hx, (e₁ _).2]
               · simp only [hx, dite_false, iff_false]
                 exact Finset.disjoint_right.mp hdisj (e₂ _).2⟩
          left_inv := fun ⟨e, he⟩ => Subtype.ext (funext fun x => Subtype.ext (by
            by_cases hx : x ∈ I <;> simp [hx]))
          right_inv := fun ⟨e₁, e₂⟩ => Prod.ext
            (funext fun i => Subtype.ext (by simp [(ordA i).2]))
            (funext fun j => Subtype.ext (by
              have hnot : (ordB j).1 ∉ I := Finset.mem_compl.mp (ordB j).2
              simp [hnot]))
        }
        have hsub_s : (∑ e ∈ univ.filter (fun e : Fin n → ↑(A ∪ B) => subs e = I),
            if net (fun i => (e i).1) = σ then (1 : ℝ) else 0) =
            ∑ e : {e : Fin n → ↑(A ∪ B) // subs e = I},
              if net (fun i => (e.1 i).1) = σ then (1 : ℝ) else 0 :=
          Finset.sum_bij (fun e he => ⟨e, (mem_filter.mp he).2⟩)
            (fun _ _ => mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨e, he⟩ _ => ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [hsub_s]
        rw [← eI.symm.sum_comp, Fintype.sum_prod_type]
        have heq_pw : ∀ {l₁ l₂ : List (Fin n)},
            l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
          intro l₁
          induction l₁ with
          | nil => intro l₂ _ _ h; cases l₂ with | nil => rfl | cons b bs => nomatch (h b).mpr (by simp)
          | cons a as ih =>
            intro l₂ h1 h2 hm
            cases l₂ with
            | nil => nomatch (hm a).mp (by simp)
            | cons b bs =>
              have hab : a = b := le_antisymm
                (by
                  rcases List.mem_cons.mp ((hm b).mpr (by simp)) with rfl | hbas
                  · exact le_rfl
                  · exact le_of_lt ((List.pairwise_cons.mp h1).1 b hbas))
                (by
                  rcases List.mem_cons.mp ((hm a).mp (by simp)) with rfl | habs
                  · exact le_rfl
                  · exact le_of_lt ((List.pairwise_cons.mp h2).1 a habs))
              subst hab; congr 1
              refine ih (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2 fun x => ?_
              constructor
              · intro hxa
                rcases List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem _ hxa)) with rfl | hxb
                · exact (lt_irrefl x ((List.pairwise_cons.mp h1).1 x hxa)).elim
                · exact hxb
              · intro hxb
                rcases List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem _ hxb)) with rfl | hxa
                · exact (lt_irrefl x ((List.pairwise_cons.mp h2).1 x hxb)).elim
                · exact hxa
        have hns : ∀ e₁ e₂, net (fun i => ((eI.symm (e₁, e₂)).1 i).1) =
            (net (fun i => (e₁ i).1)).trans (net (fun i => (e₂ i).1)) := fun e₁ e₂ => by
          have hp := hnet_part (eI.symm (e₁, e₂)).1
          rw [hp]
          have hsub_eq := (eI.symm (e₁, e₂)).2
          have hlistA : (List.finRange n).filter (fun i => decide (((eI.symm (e₁, e₂)).1 i).1 ∈ A)) =
              (List.finRange I.card).map (fun i => (ordA i).1) := by
            have h1 : (List.finRange n).filter (fun i => decide (((eI.symm (e₁, e₂)).1 i).1 ∈ A)) =
                (List.finRange n).filter (fun i => decide (i ∈ I)) :=
              List.filter_congr fun i _ => by
                have := congrArg (i ∈ ·) hsub_eq
                simpa [subs] using this
            rw [h1]
            have hpw1 : ((List.finRange n).filter (fun i => decide (i ∈ I))).Pairwise (· < ·) :=
              (List.pairwise_lt_finRange n).filter _
            have hpw2 : ((List.finRange I.card).map (fun i => (ordA i).1)).Pairwise (· < ·) := by
              rw [List.pairwise_map]
              exact (List.pairwise_lt_finRange I.card).imp fun h => ordA.strictMono h
            have hmem : ∀ x : Fin n, x ∈ (List.finRange n).filter (fun i => decide (i ∈ I)) ↔
                x ∈ (List.finRange I.card).map (fun i => (ordA i).1) := fun x => by
              simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
              exact ⟨fun hx => ⟨ordA.symm ⟨x, hx⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (ordA i).2⟩
            exact heq_pw hpw1 hpw2 hmem
          have hlistB : (List.finRange n).filter (fun i => decide (((eI.symm (e₁, e₂)).1 i).1 ∉ A)) =
              (List.finRange (n - I.card)).map (fun i => (ordB i).1) := by
            have h1 : (List.finRange n).filter (fun i => decide (((eI.symm (e₁, e₂)).1 i).1 ∉ A)) =
                (List.finRange n).filter (fun i => decide (i ∈ Iᶜ)) :=
              List.filter_congr fun i _ => by
                have := congrArg (i ∈ ·) hsub_eq
                simpa [subs] using this
            rw [h1]
            have hpw1 : ((List.finRange n).filter (fun i => decide (i ∈ Iᶜ))).Pairwise (· < ·) :=
              (List.pairwise_lt_finRange n).filter _
            have hpw2 : ((List.finRange (n - I.card)).map (fun i => (ordB i).1)).Pairwise (· < ·) := by
              rw [List.pairwise_map]
              exact (List.pairwise_lt_finRange (n - I.card)).imp fun h => ordB.strictMono h
            have hmem : ∀ x : Fin n, x ∈ (List.finRange n).filter (fun i => decide (i ∈ Iᶜ)) ↔
                x ∈ (List.finRange (n - I.card)).map (fun i => (ordB i).1) := fun x => by
              simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
              exact ⟨fun hx => ⟨ordB.symm ⟨x, hx⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (ordB i).2⟩
            exact heq_pw hpw1 hpw2 hmem
          rw [hlistA, hlistB, List.foldl_map, List.foldl_map]
          congr 1
          · unfold net; exact congrArg (fun f => List.foldl f 1 (List.finRange I.card))
              (funext fun a => funext fun i => by simp [eI, (ordA i).2])
          · unfold net; exact congrArg (fun f => List.foldl f 1 (List.finRange (n - I.card)))
              (funext fun a => funext fun j => by simp [eI, Finset.mem_compl.mp (ordB j).2])
        simp_rw [hns]
        calc ∑ e₁ : Fin I.card → A, ∑ e₂ : Fin (n - I.card) → B,
              (if (net (fun i => (e₁ i).1)).trans (net (fun i => (e₂ i).1)) = σ then (1 : ℝ) else 0)
            = ∑ e₁ : Fin I.card → A, ∑ e₂ : Fin (n - I.card) → B,
                ∑ τ₁ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
                  if τ₁.trans τ₂ = σ then
                    (if net (fun i => (e₁ i).1) = τ₁ then (1 : ℝ) else 0) *
                    (if net (fun i => (e₂ i).1) = τ₂ then (1 : ℝ) else 0)
                  else 0 := Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => by
                rw [Finset.sum_eq_single (net (fun i => (e₁ i).1))
                  (fun τ₁ _ hne => Finset.sum_eq_zero fun τ₂ _ => by simp [hne.symm])
                  (fun hn => (hn (mem_univ _)).elim)]
                rw [Finset.sum_eq_single (net (fun i => (e₂ i).1))
                  (fun τ₂ _ hne => by simp [hne.symm])
                  (fun hn => (hn (mem_univ _)).elim)]
                simp
          _ = ∑ e₁ : Fin I.card → A, ∑ τ₁ : Perm (Tor l), ∑ τ₂ : Perm (Tor l), ∑ e₂ : Fin (n - I.card) → B,
                if τ₁.trans τ₂ = σ then
                  (if net (fun i => (e₁ i).1) = τ₁ then (1 : ℝ) else 0) *
                  (if net (fun i => (e₂ i).1) = τ₂ then (1 : ℝ) else 0)
                else 0 := Finset.sum_congr rfl fun _ _ => by
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ τ₁ : Perm (Tor l), ∑ τ₂ : Perm (Tor l), ∑ e₁ : Fin I.card → A, ∑ e₂ : Fin (n - I.card) → B,
                if τ₁.trans τ₂ = σ then
                  (if net (fun i => (e₁ i).1) = τ₁ then (1 : ℝ) else 0) *
                  (if net (fun i => (e₂ i).1) = τ₂ then (1 : ℝ) else 0)
                else 0 := by
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ => by
                  by_cases h : τ₁.trans τ₂ = σ
                  · simp only [h, ite_true, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
                  · simp [h]
      rw [Finset.sum_congr rfl fun I _ => hI_val I]
      rw [show (∑ I : Finset (Fin n), _) =
          ∑ k ∈ Finset.range (n + 1), ∑ I ∈ univ.filter (fun I : Finset (Fin n) => I.card = k), _ by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext I; simp only [mem_univ, true_iff, mem_biUnion, Finset.mem_range, mem_filter]
          exact ⟨I.card, Nat.lt_succ_of_le ((Finset.card_le_univ I).trans_eq (Fintype.card_fin n)), trivial, rfl⟩
        · intro k1 _ k2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro I h1 h2
          exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hcard_k : (univ.filter fun I : Finset (Fin n) => I.card = k).card = n.choose k := by
        rw [show (univ.filter fun I : Finset (Fin n) => I.card = k) =
            Finset.powersetCard k (univ : Finset (Fin n)) by ext I; simp [Finset.mem_powersetCard],
          Finset.card_powersetCard, card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl fun I hI => by rw [(mem_filter.mp hI).2],
        Finset.sum_const, hcard_k, nsmul_eq_mul]
    dsimp only [c]
    rw [hcount, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
    have hcb := Nat.choose_mul_factorial_mul_factorial hkn
    have hcr : (n.choose k : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) = (n.factorial : ℝ) := by
      exact_mod_cast (by linarith : n.choose k * (k.factorial * (n - k).factorial) = n.factorial)
    have ht : (t / 2) ^ n = (t / 2) ^ k * (t / 2) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
    have hcoeff : (t / 2) ^ n / (n.factorial : ℝ) * (n.choose k : ℝ) =
        ((t / 2) ^ k / (k.factorial : ℝ)) * ((t / 2) ^ (n - k) / ((n - k).factorial : ℝ)) := by
      have hcn : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
      rw [ht, ← hcr]; field_simp
    rw [← mul_assoc, hcoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ₂ _ => ?_
    split_ifs <;> ring
  have hRHS := edgeWt_cauchy_rhs l A B t t σ
  rw [hRHS]; exact tsum_congr hsplit_n

/- Every permutation supported on `boxSet l r z` is a product of at most `6 * r * (r + 1)^3`
   internal edge swaps, giving a uniform polynomial lower bound on `edgeWt l (intEdges l r z) t σ`. -/
lemma edgeWt_int_lower {l r : ℕ} (hr : r ≤ l + 2) (z : Tor l) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1)
    (σ : Perm (Tor l)) (hsupp : ∀ x, x ∉ boxSet l r z → σ x = x) :
    let d : ℕ := 6 * r * (r + 1) ^ 3
    (t / 2) ^ d / (d.factorial : ℝ) ≤ edgeWt l (intEdges l r z) t σ := by
  intro d
  have hword : ∃ (n : ℕ) (e : Fin n → intEdges l r z), n ≤ d ∧ net (fun i => (e i).1) = σ := by
    -- Helper: any two points in `boxSet l r z` have a swap expressed as ≤ 6r internal swaps!
    have hstep_adj : ∀ (x : Cube r) (dir : Fin 3) (h : (x dir).val + 1 < r + 1),
        (boxEmbed l r z x, dir) ∈ intEdges l r z := fun x dir h => by
      refine mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ (mem_univ x), ?_⟩
      refine mem_image.mpr ⟨cubeTip ⟨(x, dir), h⟩, mem_univ _, ?_⟩
      funext i; simp only [tip, boxEmbed, cubeTip]
      by_cases hi : i = dir
      · subst hi; simp; push_cast; ring
      · simp [hi]
    have hstep_conj : ∀ (p q : Cube r) (m : ℕ) (em : Fin m → intEdges l r z),
        net (fun i => (em i).1) = Equiv.swap (boxEmbed l r z p) (boxEmbed l r z q) →
        ∀ (s : intEdges l r z) (q' : Cube r),
          edgeSwap s.1 = Equiv.swap (boxEmbed l r z q) (boxEmbed l r z q') →
          q' ≠ p → q' ≠ q → p ≠ q →
          ∃ (m' : ℕ) (em' : Fin m' → intEdges l r z),
            m' ≤ m + 2 ∧ net (fun i => (em' i).1) = Equiv.swap (boxEmbed l r z p) (boxEmbed l r z q') := by
      intro p q m em hem s q' hs hqp hqq hpq
      let e' : Fin (m + 2) → intEdges l r z := Fin.cons s (Fin.snoc em s)
      refine ⟨m + 2, e', le_rfl, ?_⟩
      have he' : (fun i => (e' i).1) = Fin.cons s.1 (Fin.snoc (fun i => (em i).1) s.1) := by
        funext i; cases i using Fin.cases with
        | zero => simp [e']
        | succ j => cases j using Fin.lastCases <;> simp [e']
      rw [he', net_cons, net_snoc, hem, hs]
      have hpq' : boxEmbed l r z p ≠ boxEmbed l r z q' := fun h => hqp (boxEmbed_injective hr z h).symm
      have hpq_e : boxEmbed l r z p ≠ boxEmbed l r z q := fun h => hpq (boxEmbed_injective hr z h)
      have hqq_e : boxEmbed l r z q ≠ boxEmbed l r z q' := fun h => hqq (boxEmbed_injective hr z h).symm
      apply Equiv.ext; intro w
      simp only [Equiv.trans_apply]
      by_cases h1 : w = boxEmbed l r z p
      · subst h1
        rw [Equiv.swap_apply_of_ne_of_ne hpq_e hpq', Equiv.swap_apply_left, Equiv.swap_apply_left,
          Equiv.swap_apply_left]
      · by_cases h2 : w = boxEmbed l r z q'
        · subst h2
          rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hpq_e hpq', Equiv.swap_apply_right]
        · by_cases h3 : w = boxEmbed l r z q
          · subst h3
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hpq'.symm hqq_e.symm,
              Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 h2]
          · rw [Equiv.swap_apply_of_ne_of_ne h3 h2, Equiv.swap_apply_of_ne_of_ne h1 h3,
              Equiv.swap_apply_of_ne_of_ne h3 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hswap_step_ext : ∀ (p q q' : Cube r) (m : ℕ) (em : Fin m → intEdges l r z) (s : intEdges l r z),
        net (fun i => (em i).1) = Equiv.swap (boxEmbed l r z p) (boxEmbed l r z q) →
        edgeSwap s.1 = Equiv.swap (boxEmbed l r z q) (boxEmbed l r z q') →
        q' ≠ p → q' ≠ q →
        ∃ (m' : ℕ) (em' : Fin m' → intEdges l r z),
          m' ≤ m + 2 ∧ net (fun i => (em' i).1) = Equiv.swap (boxEmbed l r z p) (boxEmbed l r z q') := by
      intro p q q' m em s hem hs hqp hqq
      by_cases hpq : p = q
      · subst hpq; exact ⟨1, fun _ => s, by omega, by rw [show net (fun _ : Fin 1 => s.1) = edgeSwap s.1 from Equiv.ext fun _ => rfl, hs]⟩
      · exact hstep_conj p q m em hem s q' hs hqp hqq hpq
    -- Advance along a single coordinate `dir` from `q` to `t`, preserving the invariant that `dir` moves monotonically
    -- away from `p` (so every intermediate `q'` is distinct from `p` and `q`!).
    have haxis_ext : ∀ (p q : Cube r) (dir : Fin 3) (t : Fin (r + 1)),
        (∀ dir' : Fin 3, dir' ≠ dir → q dir' = p dir' → True) →
        ((q dir = p dir) ∨ (∀ d : Fin 3, d ≠ dir → (q d ≠ p d)) ∨ True) →
        (q dir = p dir ∨ t.val = (q dir).val ∨
          (∀ k : ℕ, 0 < k → k ≤ (if (q dir).val ≤ t.val then t.val - (q dir).val else (q dir).val - t.val) →
            (if (q dir).val ≤ t.val then (q dir).val + k else (q dir).val - k) ≠ (p dir).val)) →
        ∀ (m : ℕ) (em : Fin m → intEdges l r z),
          net (fun i => (em i).1) = Equiv.swap (boxEmbed l r z p) (boxEmbed l r z q) →
          ∃ (m' : ℕ) (em' : Fin m' → intEdges l r z),
            m' ≤ m + 2 * (if (q dir).val ≤ t.val then t.val - (q dir).val else (q dir).val - t.val) ∧
            net (fun i => (em' i).1) = Equiv.swap (boxEmbed l r z p)
              (boxEmbed l r z (fun i => if i = dir then t else q i)) := by
      intro p q dir t _ _ hsafe m em hem
      by_cases hle : (q dir).val ≤ t.val
      · have hind : ∀ (k : ℕ) (hk : (q dir).val + k < r + 1),
            (∀ s : ℕ, 0 < s → s ≤ k → (q dir).val + s ≠ (p dir).val) →
            ∃ (m' : ℕ) (em' : Fin m' → intEdges l r z),
              m' ≤ m + 2 * k ∧
              net (fun i => (em' i).1) = Equiv.swap (boxEmbed l r z p)
                (boxEmbed l r z (fun i => if i = dir then ⟨(q dir).val + k, hk⟩ else q i)) := by
          intro k; induction k with
          | zero =>
            intro hk _
            have hq : (fun i => if i = dir then ⟨(q dir).val + 0, hk⟩ else q i) = q :=
              funext fun i => by by_cases hi : i = dir <;> simp [hi]
            exact ⟨m, em, by omega, by rwa [hq]⟩
          | succ k ihk =>
            intro hk hne
            obtain ⟨mk, emk, hmk, hemk⟩ := ihk (by omega) (fun s h0 hsk => hne s h0 (by omega))
            let cur : Cube r := fun i => if i = dir then ⟨(q dir).val + k, by omega⟩ else q i
            let nxt : Cube r := fun i => if i = dir then ⟨(q dir).val + (k + 1), hk⟩ else q i
            have hlt : (cur dir).val + 1 < r + 1 := by simp [cur]; omega
            let step : intEdges l r z := ⟨(boxEmbed l r z cur, dir), hstep_adj cur dir hlt⟩
            have htip : tip step.1 = boxEmbed l r z nxt := by
              funext i; simp only [step, tip, boxEmbed, cur, nxt]
              by_cases hi : i = dir
              · subst hi; simp only [ite_true]; push_cast; ring
              · simp [hi]
            have hnp : nxt ≠ p := fun h => by
              have hv := congrArg Fin.val (congrFun h dir)
              simp only [nxt, ite_true] at hv
              exact hne (k + 1) (by omega) le_rfl hv
            have hnc : nxt ≠ cur := fun h => by
              have hv := congrArg Fin.val (congrFun h dir)
              simp only [nxt, cur, ite_true] at hv; omega
            obtain ⟨m', em', hm', hem'⟩ := hswap_step_ext p cur nxt mk emk step hemk
              (by simp [step, edgeSwap, htip]) hnp hnc
            exact ⟨m', em', by omega, hem'⟩
        have hne' : ∀ s : ℕ, 0 < s → s ≤ t.val - (q dir).val → (q dir).val + s ≠ (p dir).val := by
          intro s h0 hs; rcases hsafe with hqp | heq | hs'
          · rw [hqp]; omega
          · omega
          · have := hs' s h0 (by simpa [hle] using hs); simpa [hle] using this
        obtain ⟨m', em', hm', hem'⟩ := hind (t.val - (q dir).val) (by have := t.isLt; omega) hne'
        refine ⟨m', em', by simpa [hle] using hm', ?_⟩
        rw [hem']; congr 2; funext i; by_cases hi : i = dir <;> simp [hi, Fin.ext_iff]; omega
      · push Not at hle
        have hind : ∀ (k : ℕ) (hk : k ≤ (q dir).val),
            (∀ s : ℕ, 0 < s → s ≤ k → (q dir).val - s ≠ (p dir).val) →
            ∃ (m' : ℕ) (em' : Fin m' → intEdges l r z),
              m' ≤ m + 2 * k ∧
              net (fun i => (em' i).1) = Equiv.swap (boxEmbed l r z p)
                (boxEmbed l r z (fun i => if i = dir then ⟨(q dir).val - k, by have := (q dir).isLt; omega⟩ else q i)) := by
          intro k; induction k with
          | zero =>
            intro hk _
            have hq : (fun i => if i = dir then ⟨(q dir).val - 0, by have := (q dir).isLt; omega⟩ else q i) = q :=
              funext fun i => by by_cases hi : i = dir <;> simp [hi]
            exact ⟨m, em, by omega, by rwa [hq]⟩
          | succ k ihk =>
            intro hk hne
            obtain ⟨mk, emk, hmk, hemk⟩ := ihk (by omega) (fun s h0 hsk => hne s h0 (by omega))
            let cur : Cube r := fun i => if i = dir then ⟨(q dir).val - k, by have := (q dir).isLt; omega⟩ else q i
            let nxt : Cube r := fun i => if i = dir then ⟨(q dir).val - (k + 1), by have := (q dir).isLt; omega⟩ else q i
            have hlt : (nxt dir).val + 1 < r + 1 := by simp [nxt]; have := (q dir).isLt; omega
            let step : intEdges l r z := ⟨(boxEmbed l r z nxt, dir), hstep_adj nxt dir hlt⟩
            have htip : tip step.1 = boxEmbed l r z cur := by
              funext i; simp only [step, tip, boxEmbed, cur, nxt]
              by_cases hi : i = dir
              · rw [hi]; simp only [ite_true]
                have hnat : ((q dir).val - (k + 1)) + 1 = (q dir).val - k := by omega
                have hcast := congrArg (Nat.cast (R := ZMod (l + 3))) hnat
                simp only [Nat.cast_add, Nat.cast_one] at hcast
                rw [add_assoc, hcast]
              · simp [hi]
            have hnp : nxt ≠ p := fun h => by
              have hv := congrArg Fin.val (congrFun h dir)
              simp only [nxt, ite_true] at hv
              exact hne (k + 1) (by omega) le_rfl hv
            have hnc : nxt ≠ cur := fun h => by
              have hv := congrArg Fin.val (congrFun h dir)
              simp only [nxt, cur, ite_true] at hv; omega
            obtain ⟨m', em', hm', hem'⟩ := hswap_step_ext p cur nxt mk emk step hemk
              (by simp [step, edgeSwap, htip, Equiv.swap_comm]) hnp hnc
            exact ⟨m', em', by omega, hem'⟩
        have hne' : ∀ s : ℕ, 0 < s → s ≤ (q dir).val - t.val → (q dir).val - s ≠ (p dir).val := by
          intro s h0 hs; rcases hsafe with hqp | heq | hs'
          · rw [hqp]; omega
          · omega
          · have := hs' s h0 (by simp [show ¬(q dir).val ≤ t.val by omega]; exact hs)
            simpa [show ¬(q dir).val ≤ t.val by omega] using this
        obtain ⟨m', em', hm', hem'⟩ := hind ((q dir).val - t.val) (by omega) hne'
        refine ⟨m', em', by simpa [show ¬(q dir).val ≤ t.val by omega] using hm', ?_⟩
        rw [hem']; congr 2; funext i; by_cases hi : i = dir <;> simp [hi, Fin.ext_iff]; omega
    have hswap_word : ∀ (x y : Cube r),
        ∃ (n : ℕ) (e : Fin n → intEdges l r z),
          n ≤ 6 * r ∧ net (fun i => (e i).1) = Equiv.swap (boxEmbed l r z x) (boxEmbed l r z y) := by
      intro x y
      let x1 : Cube r := fun i => if i = 0 then y 0 else x i
      let x2 : Cube r := fun i => if i = 1 then y 1 else x1 i
      have hx2 : (fun i => if i = 2 then y 2 else x2 i) = y := funext fun i => by
        fin_cases i <;> simp [x2, x1]
      have h0_eq : net (fun i : Fin 0 => ((Fin.elim0 i : intEdges l r z).1)) = Equiv.swap (boxEmbed l r z x) (boxEmbed l r z x) := by
        rw [net_zero, Equiv.swap_self]; rfl
      -- Step 1: x -> x1 (coord 0)
      obtain ⟨m1, e1, hm1, he1⟩ := haxis_ext x x 0 (y 0) (fun _ _ _ => trivial) (Or.inl rfl)
        (Or.inl rfl) 0 Fin.elim0 h0_eq
      -- Step 2: x1 -> x2 (coord 1). If x1 0 ≠ x 0 then x1 ≠ x on coord 0; else x1 = x so coord 1 moves away from x 1!
      have hs2 : x1 1 = x 1 ∨ (y 1).val = (x1 1).val ∨
          (∀ k : ℕ, 0 < k → k ≤ (if (x1 1).val ≤ (y 1).val then (y 1).val - (x1 1).val else (x1 1).val - (y 1).val) →
            (if (x1 1).val ≤ (y 1).val then (x1 1).val + k else (x1 1).val - k) ≠ (x 1).val) :=
        Or.inl (by simp [x1])
      obtain ⟨m2, e2, hm2, he2⟩ := haxis_ext x x1 1 (y 1) (fun _ _ _ => trivial) (Or.inr (Or.inr trivial))
        hs2 m1 e1 he1
      -- Step 3: x2 -> y (coord 2)
      have hs3 : x2 2 = x 2 ∨ (y 2).val = (x2 2).val ∨
          (∀ k : ℕ, 0 < k → k ≤ (if (x2 2).val ≤ (y 2).val then (y 2).val - (x2 2).val else (x2 2).val - (y 2).val) →
            (if (x2 2).val ≤ (y 2).val then (x2 2).val + k else (x2 2).val - k) ≠ (x 2).val) :=
        Or.inl (by simp [x2, x1])
      obtain ⟨m3, e3, hm3, he3⟩ := haxis_ext x x2 2 (y 2) (fun _ _ _ => trivial) (Or.inr (Or.inr trivial))
        hs3 m2 e2 he2
      rw [hx2] at he3
      have hd0 : (if (x 0).val ≤ (y 0).val then (y 0).val - (x 0).val else (x 0).val - (y 0).val) ≤ r := by
        have := (x 0).isLt; have := (y 0).isLt; split_ifs <;> omega
      have hd1 : (if (x1 1).val ≤ (y 1).val then (y 1).val - (x1 1).val else (x1 1).val - (y 1).val) ≤ r := by
        have := (x1 1).isLt; have := (y 1).isLt; split_ifs <;> omega
      have hd2 : (if (x2 2).val ≤ (y 2).val then (y 2).val - (x2 2).val else (x2 2).val - (y 2).val) ≤ r := by
        have := (x2 2).isLt; have := (y 2).isLt; split_ifs <;> omega
      exact ⟨m3, e3, by omega, he3⟩
    -- Express σ as a product of at most |boxSet| = (r+1)^3 transpositions!
    have hprod_swaps : ∀ (S : Finset (Tor l)), S ⊆ boxSet l r z →
        ∀ τ : Perm (Tor l), (∀ x, x ∉ S → τ x = x) →
        ∃ (n : ℕ) (e : Fin n → intEdges l r z), n ≤ 6 * r * S.card ∧ net (fun i => (e i).1) = τ := by
      intro S; induction S using Finset.induction_on with
      | empty =>
        intro _ τ hτ; exact ⟨0, Fin.elim0, by simp, by ext x; simp [net, hτ x]⟩
      | @insert a S ha ih =>
        intro hsub τ hτ
        have haB : a ∈ boxSet l r z := hsub (mem_insert_self a S)
        have hτaB : τ a ∈ boxSet l r z := by
          by_cases hm : τ a ∈ insert a S
          · exact hsub hm
          · have hfx := hτ (τ a) hm
            exact (τ.injective hfx).symm ▸ haB
        obtain ⟨xa, _, hxa⟩ := mem_image.mp haB
        obtain ⟨xb, _, hxb⟩ := mem_image.mp hτaB
        obtain ⟨ns, es, hns, hes⟩ := hswap_word xa xb
        rw [hxa, hxb] at hes
        set τ' := τ.trans (Equiv.swap a (τ a))
        have hτ'_fix : ∀ x, x ∉ S → τ' x = x := by
          intro x hx
          by_cases hxa' : x = a
          · subst hxa'; simp [τ', Equiv.trans_apply]
          · have hx_not : x ∉ insert a S := by simp [hxa', hx]
            have hτx : τ x = x := hτ x hx_not
            have hne2 : x ≠ τ a := fun h => hxa' (τ.injective (hτx.trans h))
            simp [τ', Equiv.trans_apply, hτx, Equiv.swap_apply_of_ne_of_ne hxa' hne2]
        obtain ⟨nt, et, hnt, het⟩ := ih ((Finset.subset_insert a S).trans hsub) τ' hτ'_fix
        let e : Fin (nt + ns) → intEdges l r z := fun i =>
          if h : i.val < nt then et ⟨i.val, h⟩ else es ⟨i.val - nt, by omega⟩
        refine ⟨nt + ns, e, by rw [Finset.card_insert_of_notMem ha]; linarith, ?_⟩
        have hcat : net (fun i => (e i).1) = (net (fun i => (et i).1)).trans (net (fun i => (es i).1)) := by
          have hfun : (fun i => (e i).1) =
              (fun i : Fin (nt + ns) => if h : i.val < nt then (et ⟨i.val, h⟩).1 else (es ⟨i.val - nt, by omega⟩).1) :=
            funext fun i => by dsimp only [e]; split_ifs <;> rfl
          rw [hfun]; exact net_cat (fun i => (et i).1) (fun i => (es i).1)
        rw [hcat, het, hes]
        ext x; simp [τ', Equiv.trans_apply]
    obtain ⟨n, e, hn, he⟩ := hprod_swaps (boxSet l r z) (Subset.refl _) σ hsupp
    exact ⟨n, e, by rwa [card_boxSet hr z] at hn, he⟩
  obtain ⟨n, e, hnd, hnet⟩ := hword
  have h1 : (t / 2) ^ d / (d.factorial : ℝ) ≤ (t / 2) ^ n / (n.factorial : ℝ) :=
    div_le_div₀ (by positivity)
      (pow_le_pow_of_le_one (by positivity) (by linarith) hnd)
      (by positivity) (by exact_mod_cast Nat.factorial_le hnd)
  have h2 : (1 : ℝ) ≤ ∑ e' : Fin n → intEdges l r z, if net (fun i => (e' i).1) = σ then (1 : ℝ) else 0 := by
    have := Finset.single_le_sum (s := univ)
      (f := fun e' : Fin n → intEdges l r z => if net (fun i => (e' i).1) = σ then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) (mem_univ e)
    simpa [hnet] using this
  have h3 := (edgeWt_summable l (intEdges l r z) t σ).le_tsum n fun m _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  calc (t / 2) ^ d / (d.factorial : ℝ)
      ≤ (t / 2) ^ n / (n.factorial : ℝ) * 1 := by linarith
    _ ≤ (t / 2) ^ n / (n.factorial : ℝ) *
          (∑ e' : Fin n → intEdges l r z, if net (fun i => (e' i).1) = σ then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ edgeWt l (intEdges l r z) t σ := h3

end LocalSwap

end FerroODCM
end
