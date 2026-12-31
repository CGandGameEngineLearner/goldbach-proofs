import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.ColorUnif2

/-
Positive-mass concentration (S_h ≤ η and X_δ ≈ η), infinite positive cycles
(p_M ≥ δ_M), two-swap (Z9), uniform arc equidistribution, and the main
ordered distinct cycle moments limit theorem.
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology
open scoped Classical BigOperators Matrix

section MassAndArcs

/-- Distinct cycles hit by a tuple `f : Fin k → X` under permutation `π`. -/
def hitCycs {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ} (π : Perm X) (f : Fin k → X) :
    Finset (Finset X) :=
  univ.image (fun i : Fin k => cycSet π (f i))

/-- Fraction of sites in cycles of length `≥ δ * Vol l`. -/
def bigMass {l : ℕ} (δ : ℝ) (π : Perm (Tor l)) : ℝ :=
  (∑ x : Tor l, if δ * (Vol l : ℝ) ≤ (len π x : ℝ) then (1 : ℝ) else 0) / (Vol l : ℝ)

lemma bigMass_mem_Icc {l : ℕ} (δ : ℝ) (π : Perm (Tor l)) :
    bigMass δ π ∈ Set.Icc (0 : ℝ) 1 := by
  have hV : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hV.le
  · unfold bigMass; rw [div_le_one hV]
    calc _ ≤ ∑ _x : Tor l, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = (Vol l : ℝ) := by rw [Finset.sum_const, card_univ, card_tor, nsmul_eq_mul, mul_one]

/-- Deterministic Lipschitz bound: reconnecting `k` sites changes `bigMass δ` by at most `k * δ`. -/
lemma bigMass_mul_embPerm_diff {l k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (π : Perm (Tor l))
    (f : Fin k → Tor l) (hf : Function.Injective f) (τ : Perm (Fin k)) :
    |bigMass δ (π * embPerm f hf τ) - bigMass δ π| ≤ (k : ℝ) * δ := by
  set ρ := π * embPerm f hf τ
  set R : Finset (Tor l) := univ.image f
  have hhit_same : ∀ x : Tor l, (∃ i : Fin k, π.SameCycle x (f i)) ↔ (∃ i : Fin k, ρ.SameCycle x (f i)) := by
    have hdir : ∀ (σ : Perm (Tor l)) (g : Fin k → Tor l) (hg : Function.Injective g) (ν : Perm (Fin k)),
        ∀ x : Tor l, (∃ i, σ.SameCycle x (g i)) → (∃ i, (σ * embPerm g hg ν).SameCycle x (g i)) := by
      intro σ g hg ν x ⟨i, hi⟩
      obtain ⟨m, hm⟩ := sameCycle_exists_nat σ x (g i) hi
      -- Walk forward from x until first hitting R = image g!
      have hpos_ex : ∃ m' : ℕ, (σ ^ m') x ∈ univ.image g := ⟨m, mem_image.mpr ⟨i, mem_univ i, hm.symm⟩⟩
      let m0 := Nat.find hpos_ex
      have hm0_mem := Nat.find_spec hpos_ex
      have hstep' : ∀ s : ℕ, s ≤ m0 → ((σ * embPerm g hg ν) ^ s) x = (σ ^ s) x := by
        intro s; induction s with
        | zero => intro _; simp
        | succ s ihs =>
          intro hs
          rw [pow_succ', Perm.mul_apply, ihs (by omega)]
          have hnot : (σ ^ s) x ∉ univ.image g := Nat.find_min hpos_ex (by omega)
          have hne : ∀ j : Fin k, g j ≠ (σ ^ s) x := fun j he => hnot (mem_image.mpr ⟨j, mem_univ j, he⟩)
          rw [Perm.mul_apply, embPerm_apply_notMem hg ν hne, ← Perm.mul_apply, ← pow_succ']
      obtain ⟨j, _, hj⟩ := mem_image.mp hm0_mem
      exact ⟨j, ⟨m0, by rw [zpow_natCast, hstep' m0 le_rfl, hj]⟩⟩
    intro x; constructor
    · exact hdir π f hf τ x
    · intro h
      have hinv : π = ρ * embPerm f hf τ⁻¹ := by
        ext y; simp only [ρ, Perm.mul_apply]
        by_cases hm : ∃ i, f i = y
        · obtain ⟨i, rfl⟩ := hm; simp [embPerm_apply_mem]
        · push Not at hm; simp [embPerm_apply_notMem hf _ hm]
      rw [hinv]; exact hdir ρ f hf τ⁻¹ x h
  have hcyc_eq : ∀ x : Tor l, (¬∃ i : Fin k, π.SameCycle x (f i)) → len ρ x = len π x := by
    intro x hmiss
    have hpow : ∀ s : ℕ, (ρ ^ s) x = (π ^ s) x := fun s => by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [pow_succ', Perm.mul_apply, ih]
        have hne : ∀ i, f i ≠ (π ^ s) x := fun i he => hmiss ⟨i, ⟨s, by rw [zpow_natCast, he]⟩⟩
        rw [show ρ = π * embPerm f hf τ from rfl, Perm.mul_apply, embPerm_apply_notMem hf τ hne,
          ← Perm.mul_apply, ← pow_succ']
    rw [len_eq_minimalPeriod, len_eq_minimalPeriod]
    exact Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n => by
      simp only [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow, hpow]
  -- Total mass of `< δ`-cycles hitting `R` is ≤ k * δ * Vol l for ANY permutation!
  have hsmall_bd : ∀ (σ : Perm (Tor l)),
      (∑ x : Tor l, if (∃ i : Fin k, σ.SameCycle x (f i)) ∧ (len σ x : ℝ) < δ * (Vol l : ℝ)
        then (1 : ℝ) else 0) ≤ (k : ℝ) * (δ * (Vol l : ℝ)) := fun σ => by
    have hsub : (univ.filter fun x : Tor l =>
        (∃ i : Fin k, σ.SameCycle x (f i)) ∧ (len σ x : ℝ) < δ * (Vol l : ℝ)) ⊆
        univ.biUnion fun i : Fin k => if (len σ (f i) : ℝ) < δ * (Vol l : ℝ) then cycSet σ (f i) else ∅ := by
      intro x hx; obtain ⟨⟨i, hi⟩, hlt⟩ := (mem_filter.mp hx).2
      refine mem_biUnion.mpr ⟨i, mem_univ i, ?_⟩
      rw [len_same hi] at hlt; simp [hlt, mem_cycSet, hi.symm]
    rw [Finset.sum_boole]
    calc ((univ.filter _).card : ℝ)
        ≤ ∑ i : Fin k, ((if (len σ (f i) : ℝ) < δ * (Vol l : ℝ) then cycSet σ (f i) else ∅).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, (δ * (Vol l : ℝ)) := Finset.sum_le_sum fun i _ => by
          split_ifs with hlt
          · rw [card_cycSet, ← len_eq_minimalPeriod]; exact hlt.le
          · simp; positivity
      _ = (k : ℝ) * (δ * (Vol l : ℝ)) := by simp
  have hV : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hdiff : (∑ x : Tor l, if δ * (Vol l : ℝ) ≤ (len ρ x : ℝ) then (1 : ℝ) else 0) -
      (∑ x : Tor l, if δ * (Vol l : ℝ) ≤ (len π x : ℝ) then (1 : ℝ) else 0) =
      (∑ x : Tor l, if (∃ i, π.SameCycle x (f i)) ∧ (len π x : ℝ) < δ * (Vol l : ℝ) then (1 : ℝ) else 0) -
      (∑ x : Tor l, if (∃ i, ρ.SameCycle x (f i)) ∧ (len ρ x : ℝ) < δ * (Vol l : ℝ) then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hm : ∃ i, π.SameCycle x (f i)
    · have hm' := (hhit_same x).mp hm
      simp only [hm, hm', true_and]
      by_cases h1 : δ * (Vol l : ℝ) ≤ (len ρ x : ℝ) <;>
      by_cases h2 : δ * (Vol l : ℝ) ≤ (len π x : ℝ) <;>
      simp [h1, h2, not_lt.mpr, not_le.mp]
    · have hm' : ¬∃ i, ρ.SameCycle x (f i) := fun h => hm ((hhit_same x).mpr h)
      simp only [hm, hm', false_and, ite_false, sub_self, hcyc_eq x hm]
  unfold bigMass
  rw [← sub_div, hdiff, abs_div, abs_of_pos hV, div_le_iff₀ hV]
  have h1 := hsmall_bd π
  have h2 := hsmall_bd ρ
  have h1n : 0 ≤ ∑ x : Tor l, if (∃ i, π.SameCycle x (f i)) ∧ (len π x : ℝ) < δ * (Vol l : ℝ) then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have h2n : 0 ≤ ∑ x : Tor l, if (∃ i, ρ.SameCycle x (f i)) ∧ (len ρ x : ℝ) < δ * (Vol l : ℝ) then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Key identity: averaging `2^{c(π * embPerm f τ) - c(π)}` over `τ ∈ Perm (Fin k)`
    gives `(k + 1) * 2^{-|hitCycs π f|}`. -/
lemma avg_embPerm_weight {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (π : Perm X) (f : Fin k → X) (hf : Function.Injective f) :
    (k.factorial : ℝ)⁻¹ * ∑ τ : Perm (Fin k),
      (2 : ℝ) ^ ((numCyc (π * embPerm f hf τ) : ℤ) - (numCyc π : ℤ)) =
    ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) := by
  set S : Finset X := univ.image f
  let eS : Fin k ≃ S := Equiv.ofBijective (fun i => ⟨f i, mem_image_of_mem _ (mem_univ i)⟩)
    ⟨fun i j h => hf (congrArg Subtype.val h),
     fun ⟨x, hx⟩ => by obtain ⟨i, _, hi⟩ := mem_image.mp hx; exact ⟨i, Subtype.ext hi⟩⟩
  have hemb_eq : ∀ τ : Perm (Fin k), embPerm f hf τ = extendPerm S (eS.permCongr τ) := fun τ => by
    ext x; by_cases hx : x ∈ S
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      have h1 : eS.symm ⟨f i, hx⟩ = i := eS.symm_apply_eq.mpr rfl
      rw [embPerm_apply_mem, extendPerm_mem S _ ⟨f i, hx⟩]
      simp only [Equiv.permCongr_apply, h1]; rfl
    · have hne : ∀ i, f i ≠ x := fun i he => hx (he ▸ mem_image_of_mem _ (mem_univ i))
      rw [embPerm_apply_notMem hf τ hne, extendPerm_notMem S _ hx]
  have hret_c : numCyc (retPerm π S) = (hitCycs π f).card := by
    unfold numCyc cycRep hitCycs
    refine Finset.card_bij
      (fun C hC => cycSet π ((mem_image.mp (show C ∈ univ.image (cycSet (retPerm π S)) from hC)).choose).1)
      (fun C hC => by
        obtain ⟨i, _, hi⟩ := mem_image.mp (mem_image.mp (show C ∈ univ.image (cycSet (retPerm π S)) from hC)).choose.2
        exact mem_image.mpr ⟨i, mem_univ i, congrArg (cycSet π) hi⟩)
      (fun C1 hC1 C2 hC2 heq => by
        have h1 := (mem_image.mp (show C1 ∈ univ.image (cycSet (retPerm π S)) from hC1)).choose_spec.2
        have h2 := (mem_image.mp (show C2 ∈ univ.image (cycSet (retPerm π S)) from hC2)).choose_spec.2
        rw [← h1, ← h2]; ext y; simp only [mem_cycSet, sameCycle_retPerm_iff]
        have hy := congrArg (y.1 ∈ ·) heq
        simp only [mem_cycSet] at hy
        exact Eq.to_iff hy)
      (fun C hC => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hC
        have hmemC : cycSet (retPerm π S) (eS i) ∈ univ.image (cycSet (retPerm π S)) :=
          mem_image_of_mem _ (mem_univ _)
        refine ⟨cycSet (retPerm π S) (eS i), hmemC, ?_⟩
        set y0 := (mem_image.mp hmemC).choose
        have hsp := (mem_image.mp hmemC).choose_spec.2
        have hmem : π.SameCycle y0.1 (f i) := by
          have h1 : eS i ∈ cycSet (retPerm π S) y0 := by rw [hsp]; exact (mem_cycSet _ _ _).mpr SameCycle.rfl
          exact (sameCycle_retPerm_iff π S y0 (eS i)).mp ((mem_cycSet _ _ _).mp h1)
        ext y; simp only [mem_cycSet]
        exact ⟨fun hy => hmem.symm.trans hy, fun hy => hmem.trans hy⟩)
  have hnc : ∀ τ : Perm (Fin k),
      (numCyc (π * embPerm f hf τ) : ℤ) - (numCyc π : ℤ) =
      (numCyc (retPerm π S * eS.permCongr τ) : ℤ) - (numCyc (retPerm π S) : ℤ) := fun τ => by
    rw [hemb_eq τ, numCyc_mul_extend π S (eS.permCongr τ)]
  simp_rw [hnc]
  have hbij : ∑ τ : Perm (Fin k), (2 : ℝ) ^ (numCyc (retPerm π S * eS.permCongr τ)) =
      ∑ σ : Perm (Fin k), (2 : ℝ) ^ numCyc σ := by
    let bij : Perm (Fin k) ≃ Perm (Fin k) :=
      { toFun := fun τ => eS.symm.permCongr (retPerm π S * eS.permCongr τ)
        invFun := fun σ => eS.symm.permCongr ((retPerm π S)⁻¹ * eS.permCongr σ)
        left_inv := fun τ => by
          ext i; simp [Equiv.permCongr_apply, Perm.mul_apply]
        right_inv := fun σ => by
          ext i; simp [Equiv.permCongr_apply, Perm.mul_apply] }
    rw [← bij.symm.sum_comp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    have he : retPerm π S * eS.permCongr (bij.symm σ) = eS.permCongr σ := by
      ext y; simp [bij, Equiv.permCongr_apply, Perm.mul_apply]
    rw [he]; exact numCyc_conj eS σ
  have hz : ∀ τ : Perm (Fin k),
      (2 : ℝ) ^ ((numCyc (retPerm π S * eS.permCongr τ) : ℤ) - (numCyc (retPerm π S) : ℤ)) =
      (2 : ℝ) ^ (-(numCyc (retPerm π S) : ℤ)) * (2 : ℝ) ^ numCyc (retPerm π S * eS.permCongr τ) := fun τ => by
    rw [← zpow_natCast (2 : ℝ) (numCyc _), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  simp_rw [hz, ← Finset.mul_sum, hbij, ewens_sum_two k, hret_c]
  rw [Nat.factorial_succ k]; push_cast
  have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Telescoping total-variation bound for product distributions on `Fin k → α`. -/
lemma tv_prod_bound {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ)
    (q₁ q₂ : α → ℝ) (h1 : ∀ a, 0 ≤ q₁ a) (h2 : ∀ a, 0 ≤ q₂ a)
    (hs1 : ∑ a, q₁ a = 1) (hs2 : ∑ a, q₂ a = 1)
    (ψ : (Fin k → α) → ℝ) (hψ : ∀ o, |ψ o| ≤ 1) :
    |∑ o : Fin k → α, ((∏ i, q₁ (o i)) - (∏ i, q₂ (o i))) * ψ o| ≤
    (k : ℝ) * ∑ a : α, |q₁ a - q₂ a| := by
  induction k with
  | zero => simp
  | succ k ih =>
    let e : (α × (Fin k → α)) ≃ (Fin (k + 1) → α) := Fin.consEquiv (fun _ : Fin (k + 1) => α)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ a : α, ∀ o : Fin k → α,
        ((∏ i : Fin (k + 1), q₁ (e (a, o) i)) - (∏ i : Fin (k + 1), q₂ (e (a, o) i))) * ψ (e (a, o)) =
        (q₁ a - q₂ a) * ((∏ i, q₁ (o i)) * ψ (e (a, o))) +
        q₂ a * (((∏ i, q₁ (o i)) - (∏ i, q₂ (o i))) * ψ (e (a, o))) := fun a o => by
      simp only [Fin.prod_univ_succ, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hA : |∑ a : α, ∑ o : Fin k → α, (q₁ a - q₂ a) * ((∏ i, q₁ (o i)) * ψ (e (a, o)))| ≤
        ∑ a : α, |q₁ a - q₂ a| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [← Finset.mul_sum, abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      calc |∑ o : Fin k → α, (∏ i, q₁ (o i)) * ψ (e (a, o))|
          ≤ ∑ o : Fin k → α, (∏ i, q₁ (o i)) * 1 := (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun o _ => by
              rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => h1 _)]
              exact mul_le_mul_of_nonneg_left (hψ _) (Finset.prod_nonneg fun _ _ => h1 _))
        _ = ∑ o : Fin k → α, ∏ i, q₁ (o i) := Finset.sum_congr rfl fun o _ => mul_one _
        _ = ∏ _i : Fin k, ∑ a : α, q₁ a := (Fintype.prod_sum (fun (_ : Fin k) (a : α) => q₁ a)).symm
        _ = (∑ a : α, q₁ a) ^ k := by rw [Finset.prod_const, card_univ, Fintype.card_fin]
        _ = 1 := by rw [hs1, one_pow]
    have hB : |∑ a : α, ∑ o : Fin k → α, q₂ a * (((∏ i, q₁ (o i)) - (∏ i, q₂ (o i))) * ψ (e (a, o)))| ≤
        (k : ℝ) * ∑ a : α, |q₁ a - q₂ a| := by
      simp_rw [← Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a : α, |q₂ a * ∑ o, ((∏ i, q₁ (o i)) - (∏ i, q₂ (o i))) * ψ (e (a, o))|
          = ∑ a : α, q₂ a * |∑ o, ((∏ i, q₁ (o i)) - (∏ i, q₂ (o i))) * ψ (e (a, o))| := by
            refine Finset.sum_congr rfl fun a _ => by rw [abs_mul, abs_of_nonneg (h2 a)]
        _ ≤ ∑ a : α, q₂ a * ((k : ℝ) * ∑ b : α, |q₁ b - q₂ b|) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
              (ih (fun o => ψ (e (a, o))) (fun o => hψ _)) (h2 a)
        _ = (k : ℝ) * ∑ b : α, |q₁ b - q₂ b| := by rw [← Finset.sum_mul, hs2, one_mul]
    have htri := abs_add_le
      (∑ a : α, ∑ o : Fin k → α, (q₁ a - q₂ a) * ((∏ i, q₁ (o i)) * ψ (e (a, o))))
      (∑ a : α, ∑ o : Fin k → α, q₂ a * (((∏ i, q₁ (o i)) - (∏ i, q₂ (o i))) * ψ (e (a, o))))
    calc |∑ a, ∑ o, (q₁ a - q₂ a) * ((∏ i, q₁ (o i)) * ψ (e (a, o))) +
            ∑ a, ∑ o, q₂ a * (((∏ i, q₁ (o i)) - (∏ i, q₂ (o i))) * ψ (e (a, o)))|
        ≤ (∑ a : α, |q₁ a - q₂ a|) + (k : ℝ) * ∑ a : α, |q₁ a - q₂ a| := htri.trans (add_le_add hA hB)
      _ = ((k + 1 : ℕ) : ℝ) * ∑ a : α, |q₁ a - q₂ a| := by push_cast; ring

private lemma push_expect {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (k : ℕ)
    (lab : α → β) (q : β → ℝ) (ψ : (Fin k → β) → ℝ)
    (hcard : ∀ o : β, ((univ.filter fun x : α => lab x = o).card : ℝ) / (Fintype.card α : ℝ) = q o) :
    ((Fintype.card α : ℝ) ^ k)⁻¹ * ∑ f : Fin k → α, ψ (fun i => lab (f i)) =
    ∑ o : Fin k → β, (∏ i, q (o i)) * ψ o := by
  rw [Finset.mul_sum]
  symm
  trans ∑ o : Fin k → β, ∑ f ∈ univ.filter (fun f : Fin k → α => (fun i => lab (f i)) = o),
      ((Fintype.card α : ℝ) ^ k)⁻¹ * ψ o
  · refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    congr 1
    have hcf : (univ.filter fun f : Fin k → α => (fun i => lab (f i)) = o).card =
        ∏ i : Fin k, (univ.filter fun x : α => lab x = o i).card := by
      rw [← Fintype.card_subtype]
      let e : {f : Fin k → α // (fun i => lab (f i)) = o} ≃
          ∀ i : Fin k, {x : α // lab x = o i} :=
        { toFun := fun ⟨f, hf⟩ i => ⟨f i, congrFun hf i⟩
          invFun := fun g => ⟨fun i => (g i).1, funext fun i => (g i).2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_pi]
      exact Finset.prod_congr rfl fun i _ => Fintype.card_subtype _
    rw [hcf, Nat.cast_prod]
    simp_rw [← hcard, Finset.prod_div_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
    rw [div_eq_mul_inv, mul_comm]
  · trans ∑ o : Fin k → β, ∑ f ∈ univ.filter (fun f : Fin k → α => (fun i => lab (f i)) = o),
        ((Fintype.card α : ℝ) ^ k)⁻¹ * ψ (fun i => lab (f i))
    · refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun f hf => ?_
      rw [(mem_filter.mp hf).2]
    · exact Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

private lemma coll_pair_expect {α : Type*} [Fintype α] [DecidableEq α] {l k : ℕ}
    (π : Perm (Tor l)) (T : Finset (Finset (Tor l))) (hT_sub : T ⊆ univ.image (cycSet π))
    (g : α → Tor l) (hα : 0 < Fintype.card α) (i j : Fin k) (hne : i ≠ j) :
    ((Fintype.card α : ℝ) ^ k)⁻¹ * ∑ f : Fin k → α,
      (if cycSet π (g (f i)) ∈ T ∧ cycSet π (g (f i)) = cycSet π (g (f j)) then (1 : ℝ) else 0) =
    ∑ C ∈ T, (((univ.filter fun x : α => g x ∈ C).card : ℝ) / (Fintype.card α : ℝ)) ^ 2 := by
  have hαR : (0 : ℝ) < Fintype.card α := by exact_mod_cast hα
  have hdisj : Set.PairwiseDisjoint (T : Set (Finset (Tor l)))
      (fun C => univ.filter fun f : Fin k → α => g (f i) ∈ C ∧ g (f j) ∈ C) := by
    intro C1 h1 C2 h2 hneC
    obtain ⟨x1, _, rfl⟩ := mem_image.mp (hT_sub h1)
    obtain ⟨x2, _, rfl⟩ := mem_image.mp (hT_sub h2)
    refine Finset.disjoint_left.mpr fun f hf1 hf2 => hneC ?_
    have hs1 := (mem_cycSet π x1 (g (f i))).mp (mem_filter.mp hf1).2.1
    have hs2 := (mem_cycSet π x2 (g (f i))).mp (mem_filter.mp hf2).2.1
    ext z; simp only [mem_cycSet]; exact ⟨fun hz => hs2.trans (hs1.symm.trans hz), fun hz => hs1.trans (hs2.symm.trans hz)⟩
  have hcard : (univ.filter fun f : Fin k → α =>
      cycSet π (g (f i)) ∈ T ∧ cycSet π (g (f i)) = cycSet π (g (f j))).card =
      ∑ C ∈ T, (univ.filter fun f : Fin k → α => g (f i) ∈ C ∧ g (f j) ∈ C).card := by
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext f; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨hT, heq⟩; exact ⟨cycSet π (g (f i)), hT, (mem_cycSet _ _ _).mpr SameCycle.rfl, heq ▸ (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
    · rintro ⟨C, hCT, hiC, hjC⟩
      obtain ⟨x0, _, rfl⟩ := mem_image.mp (hT_sub hCT)
      have hsi := (mem_cycSet π x0 (g (f i))).mp hiC
      have hsj := (mem_cycSet π x0 (g (f j))).mp hjC
      have hci : cycSet π (g (f i)) = cycSet π x0 := by
        ext z; simp only [mem_cycSet]; exact ⟨fun hz => hsi.trans hz, fun hz => hsi.symm.trans hz⟩
      have hcj : cycSet π (g (f j)) = cycSet π x0 := by
        ext z; simp only [mem_cycSet]; exact ⟨fun hz => hsj.trans hz, fun hz => hsj.symm.trans hz⟩
      exact ⟨hci ▸ hCT, hci.trans hcj.symm⟩
  have h2 : ∑ f : Fin k → α,
      (if cycSet π (g (f i)) ∈ T ∧ cycSet π (g (f i)) = cycSet π (g (f j)) then (1 : ℝ) else 0) =
      ∑ C ∈ T, (((univ.filter fun x : α => g x ∈ C).card : ℝ) ^ 2 * (Fintype.card α : ℝ) ^ (k - 2)) := by
    rw [Finset.sum_boole]
    trans ∑ C ∈ T, ((univ.filter fun f : Fin k → α => g (f i) ∈ C ∧ g (f j) ∈ C).card : ℝ)
    · exact_mod_cast hcard
    · refine Finset.sum_congr rfl fun C _ => ?_
      rw [← Fintype.card_subtype]
      let A := univ.filter fun x : α => g x ∈ C
      let e : {f : Fin k → α // g (f i) ∈ C ∧ g (f j) ∈ C} ≃
          A × A × ({t : Fin k // t ≠ i ∧ t ≠ j} → α) :=
        { toFun := fun ⟨f, hi, hj⟩ =>
            (⟨f i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩,
             ⟨f j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩, fun t => f t.1)
          invFun := fun ⟨a, b, r⟩ =>
            ⟨fun t => if h1 : t = i then a.1 else if h2 : t = j then b.1 else r ⟨t, h1, h2⟩,
             by simp [(mem_filter.mp a.2).2], by simp [hne.symm, (mem_filter.mp b.2).2]⟩
          left_inv := fun ⟨f, _, _⟩ => Subtype.ext (funext fun t => by
            by_cases h1 : t = i
            · subst h1; simp
            · by_cases h2 : t = j
              · subst h2; simp [h1]
              · simp [h1, h2])
          right_inv := fun ⟨a, b, r⟩ => Prod.ext (by simp)
            (Prod.ext (by simp [hne.symm]) (funext fun ⟨t, h1, h2⟩ => by simp [h1, h2])) }
      have hck : (univ.filter fun t : Fin k => t ≠ i ∧ t ≠ j).card = k - 2 := by
        have hset : (univ.filter fun t : Fin k => t ≠ i ∧ t ≠ j) = univ \ {i, j} := by ext t; simp
        rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), card_univ, Fintype.card_fin,
          Finset.card_pair hne]
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fun, Fintype.card_subtype, hck]
      push_cast; ring
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  have hk2 : 2 ≤ k := by
    by_contra hlt; have := i.isLt; have := j.isLt; exact hne (Fin.ext (by omega))
  rw [show (Fintype.card α : ℝ) ^ k = (Fintype.card α : ℝ) ^ 2 * (Fintype.card α : ℝ) ^ (k - 2) by
    rw [← pow_add, Nat.add_sub_cancel' hk2]]
  field_simp

private lemma sbvi_step1 {l r k : ℕ} (hr : r ≤ l + 2) (hk : k ≤ (r + 1) ^ 3)
    (z : Tor l) (gB : (Fin k → boxSet l r z) → ℝ)
    (hg0 : ∀ f, 0 ≤ gB f) (hg1 : ∀ f, gB f ≤ 1) :
    let B := boxSet l r z
    |((injTuples k B).card : ℝ)⁻¹ * ∑ f ∈ injTuples k B, gB f -
      ((B.card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → B, gB f| ≤ (k : ℝ) ^ 2 / (B.card : ℝ) := by
  intro B
  have hBcard : B.card = (r + 1) ^ 3 := card_boxSet hr z
  have hBpos : 0 < B.card := by rw [hBcard]; positivity
  have hBposR : (0 : ℝ) < B.card := by exact_mod_cast hBpos
  have hinj_pos : 0 < (injTuples k B).card := by
    rw [card_injTuples, hBcard]; exact Nat.descFactorial_pos.mpr hk
  have hinj_posR : (0 : ℝ) < (injTuples k B).card := by exact_mod_cast hinj_pos
  set S := injTuples k B
  set T := (univ : Finset (Fin k → B))
  have hTcard : (T.card : ℝ) = (B.card : ℝ) ^ k := by simp [T, Fintype.card_fin]
  have hST : S ⊆ T := Finset.subset_univ S
  have hdiff_eq : (S.card : ℝ)⁻¹ * ∑ f ∈ S, gB f - (T.card : ℝ)⁻¹ * ∑ f ∈ T, gB f =
      ((T.card : ℝ) - (S.card : ℝ)) / ((S.card : ℝ) * (T.card : ℝ)) * ∑ f ∈ S, gB f -
      (T.card : ℝ)⁻¹ * ∑ f ∈ T \ S, gB f := by
    rw [← Finset.sum_sdiff hST]
    have h1 : (S.card : ℝ) ≠ 0 := hinj_posR.ne'
    have h2 : (T.card : ℝ) ≠ 0 := by rw [hTcard]; positivity
    field_simp; ring
  have hs1_nn : 0 ≤ ∑ f ∈ S, gB f := Finset.sum_nonneg fun _ _ => hg0 _
  have hs1_le : ∑ f ∈ S, gB f ≤ S.card :=
    (Finset.sum_le_sum fun f _ => hg1 _).trans_eq (by simp)
  have hs2_nn : 0 ≤ ∑ f ∈ T \ S, gB f := Finset.sum_nonneg fun _ _ => hg0 _
  have hs2_le : ∑ f ∈ T \ S, gB f ≤ (T.card : ℝ) - (S.card : ℝ) := by
    calc ∑ f ∈ T \ S, gB f ≤ ∑ _f ∈ T \ S, (1 : ℝ) := Finset.sum_le_sum fun _ _ => hg1 _
      _ = ((T \ S).card : ℝ) := by simp
      _ = (T.card : ℝ) - (S.card : ℝ) := by
          rw [Finset.card_sdiff_of_subset hST, Nat.cast_sub (Finset.card_le_card hST)]
  have hTpos : (0 : ℝ) < T.card := by rw [hTcard]; positivity
  have hTS_nn : 0 ≤ (T.card : ℝ) - (S.card : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast Finset.card_le_card hST)
  have hA_bd : ((T.card : ℝ) - (S.card : ℝ)) / ((S.card : ℝ) * (T.card : ℝ)) * ∑ f ∈ S, gB f ≤
      ((T.card : ℝ) - (S.card : ℝ)) / (T.card : ℝ) := by
    calc _ ≤ ((T.card : ℝ) - (S.card : ℝ)) / ((S.card : ℝ) * (T.card : ℝ)) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_left hs1_le (by positivity)
      _ = _ := by field_simp
  have hB_bd : (T.card : ℝ)⁻¹ * ∑ f ∈ T \ S, gB f ≤ ((T.card : ℝ) - (S.card : ℝ)) / (T.card : ℝ) := by
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hs2_le (by positivity)
  have hA_nn : 0 ≤ ((T.card : ℝ) - (S.card : ℝ)) / ((S.card : ℝ) * (T.card : ℝ)) * ∑ f ∈ S, gB f :=
    mul_nonneg (by positivity) hs1_nn
  have hB_nn : 0 ≤ (T.card : ℝ)⁻¹ * ∑ f ∈ T \ S, gB f := mul_nonneg (by positivity) hs2_nn
  have hnoninj : (T.card : ℝ) - (S.card : ℝ) ≤ (k : ℝ) ^ 2 * (B.card : ℝ) ^ (k - 1) := by
    have hsub : T \ S ⊆ (univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2).biUnion
        (fun p => univ.filter fun f : Fin k → B => f p.1 = f p.2) := by
      intro f hf
      have hn : ¬Function.Injective f := by
        have := (Finset.mem_sdiff.mp hf).2; simp [S, injTuples] at this; exact this
      unfold Function.Injective at hn; push Not at hn
      obtain ⟨i, j, heq, hne⟩ := hn
      exact mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hne⟩, mem_filter.mpr ⟨mem_univ _, heq⟩⟩
    have hpair : ∀ p : Fin k × Fin k, p.1 ≠ p.2 →
        (univ.filter fun f : Fin k → B => f p.1 = f p.2).card = B.card ^ (k - 1) := by
      intro ⟨i, j⟩ hne
      rw [← Fintype.card_subtype]
      let e : {f : Fin k → B // f i = f j} ≃ ({t : Fin k // t ≠ j} → B) :=
        { toFun := fun ⟨f, _⟩ t => f t.1
          invFun := fun g => ⟨fun t => if ht : t = j then g ⟨i, hne⟩ else g ⟨t, ht⟩, by simp [hne]⟩
          left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun t => by
            by_cases ht : t = j
            · subst ht; simp [hf]
            · simp [ht])
          right_inv := fun g => funext fun ⟨t, ht⟩ => by simp [ht] }
      rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_fin, Fintype.card_coe]
    have hnat : (T \ S).card ≤ k ^ 2 * B.card ^ (k - 1) :=
      calc (T \ S).card
          ≤ ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
              (univ.filter fun f : Fin k → B => f p.1 = f p.2).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ = ∑ _p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2), B.card ^ (k - 1) :=
            Finset.sum_congr rfl fun p hp => hpair p (mem_filter.mp hp).2
        _ ≤ (univ : Finset (Fin k × Fin k)).card * B.card ^ (k - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
        _ = k ^ 2 * B.card ^ (k - 1) := by simp [sq]
    rw [← Nat.cast_sub (Finset.card_le_card hST), ← Finset.card_sdiff_of_subset hST]
    exact_mod_cast hnat
  have hdiff_abs : |(S.card : ℝ)⁻¹ * ∑ f ∈ S, gB f - (T.card : ℝ)⁻¹ * ∑ f ∈ T, gB f| ≤
      ((T.card : ℝ) - (S.card : ℝ)) / (T.card : ℝ) := by
    rw [hdiff_eq]; exact abs_le.mpr ⟨by linarith [hA_nn, hB_bd], by linarith [hB_nn, hA_bd]⟩
  calc |(S.card : ℝ)⁻¹ * ∑ f ∈ S, gB f - ((B.card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → B, gB f|
      = |(S.card : ℝ)⁻¹ * ∑ f ∈ S, gB f - (T.card : ℝ)⁻¹ * ∑ f ∈ T, gB f| := by rw [← hTcard]
    _ ≤ ((T.card : ℝ) - (S.card : ℝ)) / (T.card : ℝ) := hdiff_abs
    _ ≤ (k : ℝ) ^ 2 / (B.card : ℝ) := by
        rw [hTcard]
        cases k with
        | zero =>
          have hTS : T.card = S.card := le_antisymm (by simpa using hnoninj) (Finset.card_le_card hST)
          rw [← hTcard, hTS, sub_self, zero_div]; norm_num
        | succ k =>
          have hpow : (B.card : ℝ) ^ (k + 1) = (B.card : ℝ) * (B.card : ℝ) ^ k := by ring
          rw [hTcard] at hnoninj
          simp only [Nat.add_sub_cancel] at hnoninj
          rw [hpow] at hnoninj ⊢
          rw [div_le_div_iff₀ (by positivity) hBposR]
          calc ((B.card : ℝ) * (B.card : ℝ) ^ k - (S.card : ℝ)) * (B.card : ℝ)
              ≤ (((k + 1 : ℕ) : ℝ) ^ 2 * (B.card : ℝ) ^ k) * (B.card : ℝ) :=
                mul_le_mul_of_nonneg_right hnoninj hBposR.le
            _ = ((k + 1 : ℕ) : ℝ) ^ 2 * ((B.card : ℝ) * (B.card : ℝ) ^ k) := by ring

private lemma sbvi_coll_bound {α : Type*} [Fintype α] [DecidableEq α] {l k : ℕ}
    (π : Perm (Tor l)) (T : Finset (Finset (Tor l))) (hT_sub : T ⊆ univ.image (cycSet π))
    (g : α → Tor l) (hα : 0 < Fintype.card α) (f_val ψ_val : (Fin k → α) → ℝ)
    (hgap : ∀ f : Fin k → α, f_val f - ψ_val f ≤
      ∑ pr ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
        if cycSet π (g (f pr.1)) ∈ T ∧ cycSet π (g (f pr.1)) = cycSet π (g (f pr.2)) then (1 : ℝ) else 0)
    (U : ℝ) (hsumT : ∑ C ∈ T, (((univ.filter fun x : α => g x ∈ C).card : ℝ) / (Fintype.card α : ℝ)) ^ 2 ≤ U) :
    ((Fintype.card α : ℝ) ^ k)⁻¹ * ∑ f : Fin k → α, (f_val f - ψ_val f) ≤ (k : ℝ) ^ 2 * U := by
  have hpt := Finset.sum_le_sum fun f (_ : f ∈ univ) => hgap f
  rw [Finset.sum_comm] at hpt
  calc ((Fintype.card α : ℝ) ^ k)⁻¹ * ∑ f : Fin k → α, (f_val f - ψ_val f)
      ≤ ∑ pr ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
          ∑ C ∈ T, (((univ.filter fun x : α => g x ∈ C).card : ℝ) / (Fintype.card α : ℝ)) ^ 2 := by
        refine (mul_le_mul_of_nonneg_left hpt (by positivity)).trans_eq ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ⟨i, j⟩ hpr =>
          coll_pair_expect π T hT_sub g hα i j (mem_filter.mp hpr).2
    _ ≤ (k : ℝ) ^ 2 * U := by
        rw [Finset.sum_const, nsmul_eq_mul]
        calc ((univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2).card : ℝ) * _
            ≤ ((univ : Finset (Fin k × Fin k)).card : ℝ) * U :=
              mul_le_mul (by exact_mod_cast Finset.card_le_univ _) hsumT
                (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
          _ = (k : ℝ) ^ 2 * U := by simp [sq]

/-- Compare sampling `k` distinct sites in `boxSet l r z` against `k` i.i.d. uniform sites in `Tor l`
    for `2^{-|hitCycs π f|}`, using the `Z9` collision variance of `boxSet l r z`. -/
lemma sample_box_vs_iid_bound {l r k h : ℕ} (hr : r ≤ l + 2) (hk : k ≤ (r + 1) ^ 3) (hh : 1 ≤ h)
    (π : Perm (Tor l)) (z : Tor l) :
    let B := boxSet l r z
    let Z9 := ∑ C ∈ univ.image (cycSet π),
      (((C ∩ B).card : ℝ) / (B.card : ℝ) - (C.card : ℝ) / (Vol l : ℝ)) ^ 2
    |((injTuples k B).card : ℝ)⁻¹ *
      ∑ f ∈ injTuples k B, (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) -
      (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ))| ≤
    (k : ℝ) ^ 2 / (B.card : ℝ) +
    2 * (k : ℝ) * Real.sqrt ((h : ℝ) * Z9) +
    (k : ℝ) ^ 2 * (3 / (h : ℝ) + 2 * Z9) := by
  intro B Z9
  have hBcard : B.card = (r + 1) ^ 3 := card_boxSet hr z
  have hBpos : 0 < B.card := by rw [hBcard]; positivity
  have hBposR : (0 : ℝ) < B.card := by exact_mod_cast hBpos
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh
  have hinj_pos : 0 < (injTuples k B).card := by
    rw [card_injTuples, hBcard]; exact Nat.descFactorial_pos.mpr hk
  have hinj_posR : (0 : ℝ) < (injTuples k B).card := by exact_mod_cast hinj_pos
  let gB : (Fin k → B) → ℝ := fun f => (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ))
  let gV : (Fin k → Tor l) → ℝ := fun f => (2 : ℝ) ^ (-((hitCycs π f).card : ℤ))
  have hgV0 : ∀ f, 0 ≤ gV f := fun _ => by positivity
  have hgV1 : ∀ f, gV f ≤ 1 := fun f => by
    dsimp only [gV]
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show -((hitCycs π f).card : ℤ) ≤ 0 by omega)
    simpa using this
  -- Step 1: injective tuples in B vs all tuples in B (error ≤ k^2 / |B|)
  have hstep1 : |((injTuples k B).card : ℝ)⁻¹ * ∑ f ∈ injTuples k B, gB f -
      ((B.card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → B, gB f| ≤ (k : ℝ) ^ 2 / (B.card : ℝ) :=
    sbvi_step1 hr hk z gB (fun f => hgV0 (fun i => (f i).1)) (fun f => hgV1 (fun i => (f i).1))
  -- Step 2: cycle laws p and pB, heavy set H and light set T
  set cycs : Finset (Finset (Tor l)) := univ.image (cycSet π)
  let p : Finset (Tor l) → ℝ := fun C => (C.card : ℝ) / (Vol l : ℝ)
  let pB : Finset (Tor l) → ℝ := fun C => ((C ∩ B).card : ℝ) / (B.card : ℝ)
  have hpart : ∀ (S : Finset (Tor l)), ∑ C ∈ cycs, ((C ∩ S).card : ℝ) = (S.card : ℝ) := fun S => by
    have hdisj : Set.PairwiseDisjoint (cycs : Set (Finset (Tor l))) (fun C => C ∩ S) := by
      intro C1 h1 C2 h2 hne
      obtain ⟨x1, _, rfl⟩ := mem_image.mp h1; obtain ⟨x2, _, rfl⟩ := mem_image.mp h2
      refine Finset.disjoint_left.mpr fun y hy1 hy2 => hne ?_
      have hs1 := (mem_cycSet π x1 y).mp (mem_inter.mp hy1).1
      have hs2 := (mem_cycSet π x2 y).mp (mem_inter.mp hy2).1
      ext z; simp only [mem_cycSet]
      exact ⟨fun hz => hs2.trans (hs1.symm.trans hz), fun hz => hs1.trans (hs2.symm.trans hz)⟩
    have hunion : cycs.biUnion (fun C => C ∩ S) = S := by
      ext y; simp only [mem_biUnion, mem_inter, cycs, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨_, _, _, hy⟩ => hy, fun hy => ⟨cycSet π y, ⟨y, rfl⟩, (mem_cycSet _ _ _).mpr SameCycle.rfl, hy⟩⟩
    exact_mod_cast (by rw [← Finset.card_biUnion hdisj, hunion] : ∑ C ∈ cycs, (C ∩ S).card = S.card)
  have hsum_p : ∑ C ∈ cycs, p C = 1 := by
    have := hpart univ; simp only [inter_univ, card_univ, card_tor] at this
    dsimp only [p]; rw [← Finset.sum_div, this, div_self hVpos.ne']
  have hsum_pB : ∑ C ∈ cycs, pB C = 1 := by
    dsimp only [pB]; rw [← Finset.sum_div, hpart B, div_self hBposR.ne']
  let H : Finset (Finset (Tor l)) := cycs.filter fun C => (1 : ℝ) / (h : ℝ) ≤ p C
  let T : Finset (Finset (Tor l)) := cycs \ H
  have hcard_H : (H.card : ℝ) ≤ (h : ℝ) := by
    have h1 : (H.card : ℝ) * ((1 : ℝ) / (h : ℝ)) ≤ ∑ C ∈ H, p C := by
      calc _ = ∑ _C ∈ H, ((1 : ℝ) / (h : ℝ)) := by simp
        _ ≤ ∑ C ∈ H, p C := Finset.sum_le_sum fun C hC => (mem_filter.mp hC).2
    have h2 : ∑ C ∈ H, p C ≤ 1 := by
      rw [← hsum_p]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    have h3 : (H.card : ℝ) / (h : ℝ) ≤ 1 := by simpa [div_eq_mul_inv] using h1.trans h2
    exact (div_le_one hhpos).mp h3
  -- Pushforward laws q, qB on Option H
  let q : Option H → ℝ
    | some C => p C.1
    | none => ∑ C ∈ T, p C
  let qB : Option H → ℝ
    | some C => pB C.1
    | none => ∑ C ∈ T, pB C
  have hq_nn : ∀ o, 0 ≤ q o := fun o => by
    cases o
    · exact Finset.sum_nonneg fun _ _ => by positivity
    · positivity
  have hqB_nn : ∀ o, 0 ≤ qB o := fun o => by
    cases o
    · exact Finset.sum_nonneg fun _ _ => by positivity
    · positivity
  have hsum_HT : ∀ (fn : Finset (Tor l) → ℝ), ∑ C ∈ H, fn C + ∑ C ∈ T, fn C = ∑ C ∈ cycs, fn C :=
    fun fn => by
      have he := Finset.sum_sdiff (s₁ := H) (s₂ := cycs) (f := fn) (Finset.filter_subset _ _)
      rw [add_comm]; exact he
  have hsum_q : ∑ o : Option H, q o = 1 := by
    rw [Fintype.sum_option]; dsimp only [q]
    have hs : ∑ C : H, p C.1 = ∑ C ∈ H, p C := Finset.sum_coe_sort H p
    rw [hs, add_comm, hsum_HT p, hsum_p]
  have hsum_qB : ∑ o : Option H, qB o = 1 := by
    rw [Fintype.sum_option]; dsimp only [qB]
    have hs : ∑ C : H, pB C.1 = ∑ C ∈ H, pB C := Finset.sum_coe_sort H pB
    rw [hs, add_comm, hsum_HT pB, hsum_pB]
  let ψ : (Fin k → Option H) → ℝ := fun o =>
    (2 : ℝ) ^ (-(((univ.filter fun C : H => ∃ i : Fin k, o i = some C).card +
      (univ.filter fun i : Fin k => o i = none).card) : ℤ))
  have hψ_bd : ∀ o, |ψ o| ≤ 1 := fun o => by
    dsimp only [ψ]; rw [abs_of_nonneg (by positivity)]
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show -(((univ.filter fun C : H => ∃ i : Fin k, o i = some C).card +
        (univ.filter fun i : Fin k => o i = none).card) : ℤ) ≤ 0 by omega)
    simpa using this
  let lab : Tor l → Option H := fun x =>
    if hx : cycSet π x ∈ H then some ⟨cycSet π x, hx⟩ else none
  have hcard_lab_p : ∀ o : Option H,
      ((univ.filter fun x : Tor l => lab x = o).card : ℝ) / (Vol l : ℝ) = q o := by
    intro o; cases o with
    | some C =>
      have hC_mem : C.1 ∈ cycs := (mem_filter.mp C.2).1
      obtain ⟨x0, _, hx0⟩ := mem_image.mp hC_mem
      have hfeq : (univ.filter fun x : Tor l => lab x = some C) = C.1 := by
        ext x; simp only [mem_filter, mem_univ, true_and, lab]; constructor
        · intro h; split_ifs at h with hx
          · have : cycSet π x = C.1 := congrArg Subtype.val (Option.some.inj h)
            rw [← this]; exact (mem_cycSet _ _ _).mpr SameCycle.rfl
        · intro hx
          have hsc : cycSet π x = C.1 := by
            rw [← hx0] at hx ⊢; have h := (mem_cycSet π x0 x).mp hx
            ext y; simp only [mem_cycSet]; exact ⟨fun hy => h.trans hy, fun hy => h.symm.trans hy⟩
          rw [dite_eq_left (hsc ▸ C.2)]; congr 1; exact Subtype.ext hsc
      rw [hfeq]
    | none =>
      have hfeq : (univ.filter fun x : Tor l => lab x = none) = T.biUnion id := by
        ext x; simp only [mem_filter, mem_univ, true_and, lab, mem_biUnion, id_eq, T, Finset.mem_sdiff]
        constructor
        · intro h; split_ifs at h with hx
          exact ⟨cycSet π x, ⟨mem_image_of_mem _ (mem_univ x), hx⟩, (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
        · rintro ⟨C, ⟨hCc, hCH⟩, hxC⟩
          obtain ⟨x0, _, rfl⟩ := mem_image.mp hCc
          have hsc : cycSet π x = cycSet π x0 := by
            have h := (mem_cycSet π x0 x).mp hxC
            ext y; simp only [mem_cycSet]; exact ⟨fun hy => h.trans hy, fun hy => h.symm.trans hy⟩
          rw [dite_eq_right (hsc ▸ hCH)]
      have hdisj : Set.PairwiseDisjoint (T : Set (Finset (Tor l))) id := by
        intro C1 h1 C2 h2 hne
        obtain ⟨x1, _, rfl⟩ := mem_image.mp (Finset.mem_sdiff.mp h1).1
        obtain ⟨x2, _, rfl⟩ := mem_image.mp (Finset.mem_sdiff.mp h2).1
        refine Finset.disjoint_left.mpr fun y hy1 hy2 => hne ?_
        have hs1 := (mem_cycSet π x1 y).mp hy1; have hs2 := (mem_cycSet π x2 y).mp hy2
        ext z; simp only [mem_cycSet]; exact ⟨fun hz => hs2.trans (hs1.symm.trans hz), fun hz => hs1.trans (hs2.symm.trans hz)⟩
      rw [hfeq, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_div]; rfl
  have hcard_lab_pB : ∀ o : Option H,
      ((univ.filter fun x : B => lab x.1 = o).card : ℝ) / (B.card : ℝ) = qB o := by
    intro o; cases o with
    | some C =>
      have hC_mem : C.1 ∈ cycs := (mem_filter.mp C.2).1
      obtain ⟨x0, _, hx0⟩ := mem_image.mp hC_mem
      have hcard_eq : (univ.filter fun x : B => lab x.1 = some C).card = (C.1 ∩ B).card :=
        Finset.card_bij (fun x _ => x.1)
          (fun x hx => by
            have h := (mem_filter.mp hx).2; dsimp only [lab] at h
            split_ifs at h with hmem
            · have : cycSet π x.1 = C.1 := congrArg Subtype.val (Option.some.inj h)
              exact mem_inter.mpr ⟨this ▸ (mem_cycSet _ _ _).mpr SameCycle.rfl, x.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun y hy => by
            obtain ⟨hyC, hyB⟩ := mem_inter.mp hy
            refine ⟨⟨y, hyB⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
            have hsc : cycSet π y = C.1 := by
              rw [← hx0] at hyC ⊢; have h := (mem_cycSet π x0 y).mp hyC
              ext z; simp only [mem_cycSet]; exact ⟨fun hz => h.trans hz, fun hz => h.symm.trans hz⟩
            dsimp only [lab]; rw [dite_eq_left (hsc ▸ C.2)]; congr 1; exact Subtype.ext hsc)
      rw [hcard_eq]
    | none =>
      have hcard_eq : (univ.filter fun x : B => lab x.1 = none).card = ∑ C ∈ T, (C ∩ B).card := by
        have hdisj : Set.PairwiseDisjoint (T : Set (Finset (Tor l))) (fun C => C ∩ B) := by
          intro C1 h1 C2 h2 hne
          obtain ⟨x1, _, rfl⟩ := mem_image.mp (Finset.mem_sdiff.mp h1).1
          obtain ⟨x2, _, rfl⟩ := mem_image.mp (Finset.mem_sdiff.mp h2).1
          refine Finset.disjoint_left.mpr fun y hy1 hy2 => hne ?_
          have hs1 := (mem_cycSet π x1 y).mp (mem_inter.mp hy1).1
          have hs2 := (mem_cycSet π x2 y).mp (mem_inter.mp hy2).1
          ext z; simp only [mem_cycSet]; exact ⟨fun hz => hs2.trans (hs1.symm.trans hz), fun hz => hs1.trans (hs2.symm.trans hz)⟩
        rw [← Finset.card_biUnion hdisj]
        refine Finset.card_bij (fun x _ => x.1)
          (fun x hx => by
            have h := (mem_filter.mp hx).2; dsimp only [lab] at h
            split_ifs at h with hmem
            exact mem_biUnion.mpr ⟨cycSet π x.1, Finset.mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _), hmem⟩,
              mem_inter.mpr ⟨(mem_cycSet _ _ _).mpr SameCycle.rfl, x.2⟩⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun y hy => by
            obtain ⟨C, hCT, hyCB⟩ := mem_biUnion.mp hy
            obtain ⟨hyC, hyB⟩ := mem_inter.mp hyCB
            obtain ⟨x0, _, rfl⟩ := mem_image.mp (Finset.mem_sdiff.mp hCT).1
            have hsc : cycSet π y = cycSet π x0 := by
              have h := (mem_cycSet π x0 y).mp hyC
              ext z; simp only [mem_cycSet]; exact ⟨fun hz => h.trans hz, fun hz => h.symm.trans hz⟩
            refine ⟨⟨y, hyB⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
            dsimp only [lab]; rw [dite_eq_right (hsc ▸ (Finset.mem_sdiff.mp hCT).2)])
      rw [hcard_eq, Nat.cast_sum, Finset.sum_div]
  -- Pushforward expectations of ψ
  have hpush_p : (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l, ψ (fun i => lab (f i)) =
      ∑ o : Fin k → Option H, (∏ i, q (o i)) * ψ o := by
    have hct : (Fintype.card (Tor l) : ℝ) = (Vol l : ℝ) := by rw [card_tor]
    rw [show (Vol l : ℝ) ^ (-(k : ℤ)) = ((Fintype.card (Tor l) : ℝ) ^ k)⁻¹ by
      rw [r_zpow_neg, zpow_natCast, hct]]
    exact push_expect k lab q ψ (fun o => by rw [hct]; exact hcard_lab_p o)
  have hpush_pB : ((B.card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → B, ψ (fun i => lab (f i).1) =
      ∑ o : Fin k → Option H, (∏ i, qB (o i)) * ψ o := by
    simpa [Fintype.card_coe] using push_expect k (fun x : B => lab x.1) qB ψ
      (by simpa [Fintype.card_coe] using hcard_lab_pB)
  -- Bound ∑ |qB - q| ≤ 2 * √(h * Z9)
  have htv : ∑ o : Option H, |qB o - q o| ≤ 2 * Real.sqrt ((h : ℝ) * Z9) := by
    have hnone : |qB none - q none| ≤ ∑ C ∈ H, |pB C - p C| := by
      have heq : qB none - q none = -(∑ C ∈ H, (pB C - p C)) := by
        dsimp only [qB, q]; rw [Finset.sum_sub_distrib]
        linarith [hsum_HT pB, hsum_HT p, hsum_pB, hsum_p]
      rw [heq, abs_neg]; exact Finset.abs_sum_le_sum_abs _ _
    have hcs : ∑ C ∈ H, |pB C - p C| ≤ Real.sqrt ((h : ℝ) * Z9) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq H (fun _ => (1 : ℝ)) (fun C => |pB C - p C|)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h1
      have hZ_sub : ∑ C ∈ H, (pB C - p C) ^ 2 ≤ Z9 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      have hsq : (∑ C ∈ H, |pB C - p C|) ^ 2 ≤ (h : ℝ) * Z9 :=
        h1.trans (mul_le_mul hcard_H hZ_sub (Finset.sum_nonneg fun _ _ => sq_nonneg _) hhpos.le)
      exact le_of_sq_le_sq (by rwa [Real.sq_sqrt (mul_nonneg hhpos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))])
        (Real.sqrt_nonneg _)
    rw [Fintype.sum_option]
    have hsome : ∑ C : H, |qB (some C) - q (some C)| = ∑ C ∈ H, |pB C - p C| :=
      Finset.sum_coe_sort H (fun C => |pB C - p C|)
    rw [hsome]; linarith
  have hstep2 : |((B.card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → B, ψ (fun i => lab (f i).1) -
      (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l, ψ (fun i => lab (f i))| ≤
      2 * (k : ℝ) * Real.sqrt ((h : ℝ) * Z9) := by
    rw [hpush_pB, hpush_p, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    calc _ ≤ (k : ℝ) * ∑ o : Option H, |qB o - q o| := tv_prod_bound k qB q hqB_nn hq_nn hsum_qB hsum_q ψ hψ_bd
      _ ≤ (k : ℝ) * (2 * Real.sqrt ((h : ℝ) * Z9)) := mul_le_mul_of_nonneg_left htv (Nat.cast_nonneg k)
      _ = _ := by ring
  -- Collision gap: 0 ≤ gV f - ψ(lab ∘ f) ≤ ∑_{i ≠ j} 1_{lab(fi)=none ∧ cyc(fi)=cyc(fj)}
  have hgap_pt : ∀ f : Fin k → Tor l,
      0 ≤ gV f - ψ (fun i => lab (f i)) ∧
      gV f - ψ (fun i => lab (f i)) ≤
        ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
          if cycSet π (f p.1) ∈ T ∧ cycSet π (f p.1) = cycSet π (f p.2) then (1 : ℝ) else 0 := by
    intro f
    have hle_c : (hitCycs π f).card ≤
        (univ.filter fun C : H => ∃ i : Fin k, lab (f i) = some C).card +
        (univ.filter fun i : Fin k => lab (f i) = none).card := by
      have hsub : hitCycs π f ⊆
          (univ.filter fun C : H => ∃ i : Fin k, lab (f i) = some C).image Subtype.val ∪
          (univ.filter fun i : Fin k => lab (f i) = none).image (fun i => cycSet π (f i)) := by
        intro C hC; obtain ⟨i, _, rfl⟩ := mem_image.mp hC
        by_cases hmem : cycSet π (f i) ∈ H
        · exact mem_union_left _ (mem_image.mpr ⟨⟨cycSet π (f i), hmem⟩,
            mem_filter.mpr ⟨mem_univ _, i, by simp [lab, hmem]⟩, rfl⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨i,
            mem_filter.mpr ⟨mem_univ _, by simp [lab, hmem]⟩, rfl⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
    have h0 : 0 ≤ gV f - ψ (fun i => lab (f i)) := by
      dsimp only [gV, ψ]
      refine sub_nonneg.mpr (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_)
      have h1 : ((hitCycs π f).card : ℤ) ≤
          ((univ.filter fun C : H => ∃ i : Fin k, lab (f i) = some C).card : ℤ) +
          ((univ.filter fun i : Fin k => lab (f i) = none).card : ℤ) := by exact_mod_cast hle_c
      linarith
    refine ⟨h0, ?_⟩
    by_cases hcoll : ∃ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
        cycSet π (f p.1) ∈ T ∧ cycSet π (f p.1) = cycSet π (f p.2)
    · obtain ⟨p0, hp0, hc0⟩ := hcoll
      have h1 : (1 : ℝ) ≤ ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
          if cycSet π (f p.1) ∈ T ∧ cycSet π (f p.1) = cycSet π (f p.2) then (1 : ℝ) else 0 := by
        have hle := Finset.single_le_sum (s := univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2)
          (f := fun p : Fin k × Fin k => if cycSet π (f p.1) ∈ T ∧ cycSet π (f p.1) = cycSet π (f p.2) then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hp0
        rw [ite_eq_left hc0] at hle; exact hle
      have hψ0 : 0 ≤ ψ (fun i => lab (f i)) := by positivity
      linarith [hgV1 f]
    · push Not at hcoll
      have heq_c : (hitCycs π f).card =
          (univ.filter fun C : H => ∃ i : Fin k, lab (f i) = some C).card +
          (univ.filter fun i : Fin k => lab (f i) = none).card := by
        have hdisj : Disjoint
            ((univ.filter fun C : H => ∃ i : Fin k, lab (f i) = some C).image Subtype.val)
            ((univ.filter fun i : Fin k => lab (f i) = none).image (fun i => cycSet π (f i))) := by
          refine Finset.disjoint_left.mpr fun C h1 h2 => ?_
          obtain ⟨C', _, rfl⟩ := mem_image.mp h1
          obtain ⟨i, hi, heq⟩ := mem_image.mp h2
          have hni := (mem_filter.mp hi).2; dsimp only [lab] at hni
          split_ifs at hni with hm
          exact hm (heq ▸ C'.2)
        have hset : hitCycs π f =
            (univ.filter fun C : H => ∃ i : Fin k, lab (f i) = some C).image Subtype.val ∪
            (univ.filter fun i : Fin k => lab (f i) = none).image (fun i => cycSet π (f i)) := by
          ext C; constructor
          · intro hC; obtain ⟨i, _, rfl⟩ := mem_image.mp hC
            by_cases hm : cycSet π (f i) ∈ H
            · exact mem_union_left _ (mem_image.mpr ⟨⟨cycSet π (f i), hm⟩,
                mem_filter.mpr ⟨mem_univ _, i, by simp [lab, hm]⟩, rfl⟩)
            · exact mem_union_right _ (mem_image.mpr ⟨i,
                mem_filter.mpr ⟨mem_univ _, by simp [lab, hm]⟩, rfl⟩)
          · intro hC; rcases mem_union.mp hC with h1 | h2
            · obtain ⟨C', hC', rfl⟩ := mem_image.mp h1
              obtain ⟨i, hi⟩ := (mem_filter.mp hC').2; dsimp only [lab] at hi
              split_ifs at hi with hm
              · exact mem_image.mpr ⟨i, mem_univ i, congrArg Subtype.val (Option.some.inj hi)⟩
            · obtain ⟨i, _, rfl⟩ := mem_image.mp h2; exact mem_image_of_mem _ (mem_univ i)
        rw [hset, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_image_of_injOn]
        intro i hi j hj heq
        by_contra hne
        have hni := (mem_filter.mp hi).2; dsimp only [lab] at hni
        split_ifs at hni with hm
        exact hcoll (i, j) (mem_filter.mpr ⟨mem_univ _, hne⟩)
          (Finset.mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _), hm⟩) heq
      have hsub0 : gV f - ψ (fun i => lab (f i)) = 0 := by
        dsimp only [gV, ψ]; rw [heq_c]; push_cast; rw [sub_self]
      rw [hsub0]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hsumT_p : ∑ C ∈ T, (p C) ^ 2 ≤ 1 / (h : ℝ) := by
    calc ∑ C ∈ T, (p C) ^ 2
        ≤ ∑ C ∈ T, (1 / (h : ℝ)) * p C := Finset.sum_le_sum fun C hC => by
          have hlt : p C < 1 / (h : ℝ) := lt_of_not_ge fun hge =>
            (Finset.mem_sdiff.mp hC).2 (mem_filter.mpr ⟨(Finset.mem_sdiff.mp hC).1, hge⟩)
          rw [sq]; exact mul_le_mul_of_nonneg_right hlt.le (by positivity)
      _ = (1 / (h : ℝ)) * ∑ C ∈ T, p C := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (h : ℝ)) * 1 := mul_le_mul_of_nonneg_left (by
          rw [← hsum_p]; exact Finset.sum_le_sum_of_subset_of_nonneg
            Finset.sdiff_subset fun _ _ _ => by positivity) (by positivity)
      _ = 1 / (h : ℝ) := mul_one _
  have hcoll_p : (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l, (gV f - ψ (fun i => lab (f i))) ≤
      (k : ℝ) ^ 2 / (h : ℝ) := by
    have hct : (Fintype.card (Tor l) : ℝ) = (Vol l : ℝ) := by rw [card_tor]
    have h1 := sbvi_coll_bound π T Finset.sdiff_subset (id : Tor l → Tor l)
      (by rw [card_tor]; exact vol_pos l) gV (fun f => ψ (fun i => lab (f i)))
      (fun f => (hgap_pt f).2) (1 / (h : ℝ)) (by
        refine (Finset.sum_congr rfl fun C _ => ?_).trans_le hsumT_p
        dsimp only [p, id_eq]; rw [hct, Finset.filter_mem_eq_inter, Finset.univ_inter])
    rw [hct, show ((Vol l : ℝ) ^ k)⁻¹ = (Vol l : ℝ) ^ (-(k : ℤ)) by rw [r_zpow_neg, zpow_natCast]] at h1
    exact h1.trans_eq (by ring)
  have hcoll_pB : ((B.card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → B, (gB f - ψ (fun i => lab (f i).1)) ≤
      (k : ℝ) ^ 2 * (2 / (h : ℝ) + 2 * Z9) := by
    have hsumT_B : ∑ C ∈ T, (pB C) ^ 2 ≤ 2 / (h : ℝ) + 2 * Z9 := by
      have h1 : ∀ C ∈ T, (pB C) ^ 2 ≤ 2 * (p C) ^ 2 + 2 * (pB C - p C) ^ 2 := fun C _ => by
        have hsq : 0 ≤ (pB C - 2 * p C) ^ 2 := sq_nonneg _
        linarith [show 2 * (p C) ^ 2 + 2 * (pB C - p C) ^ 2 - (pB C) ^ 2 = (pB C - 2 * p C) ^ 2 by ring]
      have h3 : ∑ C ∈ T, (pB C - p C) ^ 2 ≤ Z9 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sq_nonneg _
      calc ∑ C ∈ T, (pB C) ^ 2
          ≤ ∑ C ∈ T, (2 * (p C) ^ 2 + 2 * (pB C - p C) ^ 2) := Finset.sum_le_sum h1
        _ = 2 * ∑ C ∈ T, (p C) ^ 2 + 2 * ∑ C ∈ T, (pB C - p C) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 / (h : ℝ) + 2 * Z9 := by
            have := mul_le_mul_of_nonneg_left hsumT_p (by norm_num : (0 : ℝ) ≤ 2)
            rw [show (2 : ℝ) * (1 / (h : ℝ)) = 2 / (h : ℝ) by ring] at this
            linarith [this, h3]
    have h1 := sbvi_coll_bound π T Finset.sdiff_subset (Subtype.val : B → Tor l)
      (by rw [Fintype.card_coe]; exact hBpos) gB (fun f => ψ (fun i => lab (f i).1))
      (fun f => (hgap_pt (fun i => (f i).1)).2) (2 / (h : ℝ) + 2 * Z9) (by
        refine (Finset.sum_congr rfl fun C _ => ?_).trans_le hsumT_B
        dsimp only [pB]; rw [Fintype.card_coe]; congr 2
        exact_mod_cast Finset.card_bij (fun (x : B) _ => x.1)
          (fun x hx => mem_inter.mpr ⟨(mem_filter.mp hx).2, x.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun y hy => ⟨⟨y, (mem_inter.mp hy).2⟩, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hy).1⟩, rfl⟩))
    rwa [Fintype.card_coe] at h1
  have hgp_nn : 0 ≤ (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l, (gV f - ψ (fun i => lab (f i))) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun f _ => (hgap_pt f).1)
  have hgpB_nn : 0 ≤ ((B.card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → B, (gB f - ψ (fun i => lab (f i).1)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun f _ => (hgap_pt (fun i => (f i).1)).1)
  rw [Finset.sum_sub_distrib, mul_sub] at hcoll_p hcoll_pB hgp_nn hgpB_nn
  have h1 := abs_le.mp hstep1
  have h2 := abs_le.mp hstep2
  have hZ9_nn : 0 ≤ Z9 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hkh_nn : 0 ≤ (k : ℝ) ^ 2 / (h : ℝ) := by positivity
  have hkZ_nn : 0 ≤ (k : ℝ) ^ 2 * Z9 := mul_nonneg (sq_nonneg _) hZ9_nn
  rw [show (k : ℝ) ^ 2 * (2 / (h : ℝ) + 2 * Z9) = 2 * ((k : ℝ) ^ 2 / (h : ℝ)) + 2 * ((k : ℝ) ^ 2 * Z9) by ring] at hcoll_pB
  rw [show (k : ℝ) ^ 2 * (3 / (h : ℝ) + 2 * Z9) = 3 * ((k : ℝ) ^ 2 / (h : ℝ)) + 2 * ((k : ℝ) ^ 2 * Z9) by ring]
  dsimp only [gB, gV] at h1 hcoll_p hcoll_pB hgp_nn hgpB_nn
  exact abs_le.mpr ⟨by linarith [h1.1, h2.1, hcoll_p, hgpB_nn, hkh_nn, hkZ_nn],
    by linarith [h1.2, h2.2, hcoll_pB, hgp_nn, hkh_nn]⟩

private lemma two_zpow_sum {α : Type*} (s : Finset α) (g : α → ℤ) :
    ∏ i ∈ s, (2 : ℝ) ^ g i = (2 : ℝ) ^ ∑ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Lower bound on `E_{iid}[2^{-|hitCycs π f|}]` when some `≤ h` cycles hold mass `≥ s`. -/
lemma iid_hitCycs_lower {l k h : ℕ} (π : Perm (Tor l)) {s : ℝ} (hs0 : 0 ≤ s) (_hs1 : s ≤ 1)
    (H : Finset (Finset (Tor l))) (hH_sub : H ⊆ univ.image (cycSet π))
    (hH_card : H.card ≤ h) (hH_mass : s ≤ (∑ C ∈ H, (C.card : ℝ)) / (Vol l : ℝ)) :
    (2 : ℝ) ^ (-(h : ℤ)) * ((1 + s) / 2) ^ k ≤
    (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  let S : Finset (Tor l) := H.biUnion id
  have hdisj : Set.PairwiseDisjoint (H : Set (Finset (Tor l))) id := by
    intro C1 h1 C2 h2 hne
    obtain ⟨x1, _, rfl⟩ := mem_image.mp (hH_sub h1)
    obtain ⟨x2, _, rfl⟩ := mem_image.mp (hH_sub h2)
    refine Finset.disjoint_left.mpr fun y hy1 hy2 => hne ?_
    have hs1 := (mem_cycSet π x1 y).mp hy1; have hs2 := (mem_cycSet π x2 y).mp hy2
    ext z; simp only [mem_cycSet]; exact ⟨fun hz => hs2.trans (hs1.symm.trans hz), fun hz => hs1.trans (hs2.symm.trans hz)⟩
  have hScard : (S.card : ℝ) = ∑ C ∈ H, (C.card : ℝ) := by
    rw [Finset.card_biUnion hdisj, Nat.cast_sum]; rfl
  have hpt : ∀ f : Fin k → Tor l,
      (2 : ℝ) ^ (-(h : ℤ)) * ∏ i : Fin k, (if f i ∈ S then (1 : ℝ) else (2 : ℝ)⁻¹) ≤
      (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) := by
    intro f
    have hprod_eq : ∏ i : Fin k, (if f i ∈ S then (1 : ℝ) else (2 : ℝ)⁻¹) =
        (2 : ℝ) ^ (-((univ.filter fun i : Fin k => f i ∉ S).card : ℤ)) := by
      have hcard_sum : ((univ.filter fun i : Fin k => f i ∉ S).card : ℤ) =
          ∑ i : Fin k, if f i ∉ S then (1 : ℤ) else 0 := by
        rw [← Finset.sum_boole]
      have hpt2 : ∀ i : Fin k, (if f i ∈ S then (1 : ℝ) else (2 : ℝ)⁻¹) =
          (2 : ℝ) ^ (-(if f i ∉ S then (1 : ℤ) else 0)) := fun i => by
        by_cases hi : f i ∈ S <;> simp [hi]
      simp_rw [hpt2]
      rw [two_zpow_sum, Finset.sum_neg_distrib, hcard_sum]
    have hcard_le : (hitCycs π f).card ≤ h + (univ.filter fun i : Fin k => f i ∉ S).card := by
      have hsub : hitCycs π f ⊆ H ∪ (univ.filter fun i : Fin k => f i ∉ S).image (cycSet π ∘ f) := by
        intro C hC; obtain ⟨i, _, rfl⟩ := mem_image.mp hC
        by_cases hi : f i ∈ S
        · obtain ⟨C', hC'H, hfi⟩ := mem_biUnion.mp hi
          obtain ⟨x0, _, rfl⟩ := mem_image.mp (hH_sub hC'H)
          have hsc : cycSet π (f i) = cycSet π x0 := by
            have hh := (mem_cycSet π x0 (f i)).mp hfi
            ext z; simp only [mem_cycSet]; exact ⟨fun hz => hh.trans hz, fun hz => hh.symm.trans hz⟩
          exact mem_union_left _ (hsc ▸ hC'H)
        · exact mem_union_right _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add hH_card Finset.card_image_le))
    rw [hprod_eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hsum_eq : (Vol l : ℝ) ^ (-(k : ℤ)) *
      ∑ f : Fin k → Tor l, ∏ i : Fin k, (if f i ∈ S then (1 : ℝ) else (2 : ℝ)⁻¹) =
      ((1 + (S.card : ℝ) / (Vol l : ℝ)) / 2) ^ k := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) (x : Tor l) => if x ∈ S then (1 : ℝ) else (2 : ℝ)⁻¹),
      Finset.prod_const, card_univ, Fintype.card_fin]
    rw [r_zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow]
    congr 1
    have hs : ∑ x : Tor l, (if x ∈ S then (1 : ℝ) else (2 : ℝ)⁻¹) =
        (S.card : ℝ) + ((Vol l : ℝ) - (S.card : ℝ)) / 2 := by
      have : ∀ x : Tor l, (if x ∈ S then (1 : ℝ) else (2 : ℝ)⁻¹) =
          (2 : ℝ)⁻¹ + if x ∈ S then (2 : ℝ)⁻¹ else 0 := fun x => by split_ifs <;> norm_num
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, card_univ, card_tor, nsmul_eq_mul,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        Finset.filter_mem_eq_inter, univ_inter]
      ring
    rw [hs]; field_simp; ring
  have hmono : ((1 + s) / 2) ^ k ≤ ((1 + (S.card : ℝ) / (Vol l : ℝ)) / 2) ^ k :=
    pow_le_pow_left₀ (by linarith) (by rw [hScard]; linarith) k
  calc (2 : ℝ) ^ (-(h : ℤ)) * ((1 + s) / 2) ^ k
      ≤ (2 : ℝ) ^ (-(h : ℤ)) * ((1 + (S.card : ℝ) / (Vol l : ℝ)) / 2) ^ k :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l,
          (2 : ℝ) ^ (-(h : ℤ)) * ∏ i : Fin k, (if f i ∈ S then (1 : ℝ) else (2 : ℝ)⁻¹) := by
        rw [← hsum_eq, ← Finset.mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => hpt f) (by positivity)

/-- Upper bound on `E_{iid}[2^{-|hitCycs π f|}]` via dust collision union bound. -/
lemma iid_hitCycs_upper {l k : ℕ} (π : Perm (Tor l)) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) ≤
    ((1 + bigMass δ π) / 2) ^ k + (k : ℝ) ^ 2 * δ := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  let S : Finset (Tor l) := univ.filter fun x => δ * (Vol l : ℝ) ≤ (len π x : ℝ)
  have hX : (S.card : ℝ) / (Vol l : ℝ) = bigMass δ π := by
    unfold bigMass; simp [S, Finset.sum_boole]
  let T : Finset (Finset (Tor l)) := (univ.image (cycSet π)).filter fun C => (C.card : ℝ) < δ * (Vol l : ℝ)
  have hpt : ∀ f : Fin k → Tor l,
      (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) ≤
      (∏ i : Fin k, (if f i ∈ S then (1 : ℝ) else (2 : ℝ)⁻¹)) +
      ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
        if cycSet π (f p.1) ∈ T ∧ cycSet π (f p.1) = cycSet π (f p.2) then (1 : ℝ) else 0 := by
    intro f
    by_cases hcoll : ∃ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
        cycSet π (f p.1) ∈ T ∧ cycSet π (f p.1) = cycSet π (f p.2)
    · obtain ⟨p0, hp0, hc0⟩ := hcoll
      have h1 : (1 : ℝ) ≤ ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
          if cycSet π (f p.1) ∈ T ∧ cycSet π (f p.1) = cycSet π (f p.2) then (1 : ℝ) else 0 := by
        have hle := Finset.single_le_sum (s := univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2)
          (f := fun p : Fin k × Fin k => if cycSet π (f p.1) ∈ T ∧ cycSet π (f p.1) = cycSet π (f p.2) then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hp0
        rw [ite_eq_left hc0] at hle; exact hle
      have hle1 : (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) ≤ 1 := by
        have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show -((hitCycs π f).card : ℤ) ≤ 0 by omega)
        simpa using this
      linarith [Finset.prod_nonneg (s := univ) fun i (_ : i ∈ univ) =>
        show 0 ≤ (if f i ∈ S then (1 : ℝ) else (2 : ℝ)⁻¹) by split_ifs <;> norm_num]
    · push Not at hcoll
      have hprod_eq : ∏ i : Fin k, (if f i ∈ S then (1 : ℝ) else (2 : ℝ)⁻¹) =
          (2 : ℝ) ^ (-((univ.filter fun i : Fin k => f i ∉ S).card : ℤ)) := by
        have hcard_sum : ((univ.filter fun i : Fin k => f i ∉ S).card : ℤ) =
            ∑ i : Fin k, if f i ∉ S then (1 : ℤ) else 0 := by
          rw [← Finset.sum_boole]
        have hpt2 : ∀ i : Fin k, (if f i ∈ S then (1 : ℝ) else (2 : ℝ)⁻¹) =
            (2 : ℝ) ^ (-(if f i ∉ S then (1 : ℤ) else 0)) := fun i => by
          by_cases hi : f i ∈ S <;> simp [hi]
        simp_rw [hpt2]
        rw [two_zpow_sum, Finset.sum_neg_distrib, hcard_sum]
      have hle_c : (univ.filter fun i : Fin k => f i ∉ S).card ≤ (hitCycs π f).card := by
        have hinj : Set.InjOn (fun i : Fin k => cycSet π (f i)) (univ.filter fun i : Fin k => f i ∉ S) := by
          intro i hi j hj heq; by_contra hne
          have hlt : ((cycSet π (f i)).card : ℝ) < δ * (Vol l : ℝ) := by
            have := (mem_filter.mp hi).2; simp only [S, mem_filter, mem_univ, true_and, not_le] at this
            rwa [card_cycSet, ← len_eq_minimalPeriod]
          exact hcoll (i, j) (mem_filter.mpr ⟨mem_univ _, hne⟩)
            (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), hlt⟩) heq
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))
      have h1 : (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) ≤
          ∏ i : Fin k, (if f i ∈ S then (1 : ℝ) else (2 : ℝ)⁻¹) := by
        rw [hprod_eq]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith [Finset.sum_nonneg (s := univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2)
        fun p (_ : p ∈ _) => show 0 ≤ (if cycSet π (f p.1) ∈ T ∧ cycSet π (f p.1) = cycSet π (f p.2) then (1 : ℝ) else 0) by
          split_ifs <;> norm_num]
  have hsum_eq : (Vol l : ℝ) ^ (-(k : ℤ)) *
      ∑ f : Fin k → Tor l, ∏ i : Fin k, (if f i ∈ S then (1 : ℝ) else (2 : ℝ)⁻¹) =
      ((1 + bigMass δ π) / 2) ^ k := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) (x : Tor l) => if x ∈ S then (1 : ℝ) else (2 : ℝ)⁻¹),
      Finset.prod_const, card_univ, Fintype.card_fin,
      r_zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow]
    congr 1
    have hs : ∑ x : Tor l, (if x ∈ S then (1 : ℝ) else (2 : ℝ)⁻¹) =
        (S.card : ℝ) + ((Vol l : ℝ) - (S.card : ℝ)) / 2 := by
      have : ∀ x : Tor l, (if x ∈ S then (1 : ℝ) else (2 : ℝ)⁻¹) =
          (2 : ℝ)⁻¹ + if x ∈ S then (2 : ℝ)⁻¹ else 0 := fun x => by split_ifs <;> norm_num
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, card_univ, card_tor, nsmul_eq_mul,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        Finset.filter_mem_eq_inter, univ_inter]
      ring
    rw [hs, ← hX]; field_simp; ring
  have hcoll_bd : (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l,
      ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
        (if cycSet π (f p.1) ∈ T ∧ cycSet π (f p.1) = cycSet π (f p.2) then (1 : ℝ) else 0) ≤
      (k : ℝ) ^ 2 * δ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hpair : ∀ pr : Fin k × Fin k, pr.1 ≠ pr.2 →
        (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l,
          (if cycSet π (f pr.1) ∈ T ∧ cycSet π (f pr.1) = cycSet π (f pr.2) then (1 : ℝ) else 0) =
        ∑ C ∈ T, ((C.card : ℝ) / (Vol l : ℝ)) ^ 2 := by
      intro ⟨i, j⟩ hne
      have hdisj : Set.PairwiseDisjoint (T : Set (Finset (Tor l)))
          (fun C => univ.filter fun f : Fin k → Tor l => f i ∈ C ∧ f j ∈ C) := by
        intro C1 h1 C2 h2 hneC
        obtain ⟨x1, _, rfl⟩ := mem_image.mp (mem_filter.mp h1).1
        obtain ⟨x2, _, rfl⟩ := mem_image.mp (mem_filter.mp h2).1
        refine Finset.disjoint_left.mpr fun f hf1 hf2 => hneC ?_
        have hs1 := (mem_cycSet π x1 (f i)).mp (mem_filter.mp hf1).2.1
        have hs2 := (mem_cycSet π x2 (f i)).mp (mem_filter.mp hf2).2.1
        ext z; simp only [mem_cycSet]; exact ⟨fun hz => hs2.trans (hs1.symm.trans hz), fun hz => hs1.trans (hs2.symm.trans hz)⟩
      have hcard : (univ.filter fun f : Fin k → Tor l =>
          cycSet π (f i) ∈ T ∧ cycSet π (f i) = cycSet π (f j)).card =
          ∑ C ∈ T, (univ.filter fun f : Fin k → Tor l => f i ∈ C ∧ f j ∈ C).card := by
        rw [← Finset.card_biUnion hdisj]
        congr 1; ext f; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
        constructor
        · rintro ⟨hT, heq⟩; exact ⟨cycSet π (f i), hT, (mem_cycSet _ _ _).mpr SameCycle.rfl, heq ▸ (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
        · rintro ⟨C, hCT, hiC, hjC⟩
          obtain ⟨x0, _, rfl⟩ := mem_image.mp (mem_filter.mp hCT).1
          have hsi := (mem_cycSet π x0 (f i)).mp hiC; have hsj := (mem_cycSet π x0 (f j)).mp hjC
          have hci : cycSet π (f i) = cycSet π x0 := by
            ext z; simp only [mem_cycSet]; exact ⟨fun hz => hsi.trans hz, fun hz => hsi.symm.trans hz⟩
          have hcj : cycSet π (f j) = cycSet π x0 := by
            ext z; simp only [mem_cycSet]; exact ⟨fun hz => hsj.trans hz, fun hz => hsj.symm.trans hz⟩
          exact ⟨hci ▸ hCT, hci.trans hcj.symm⟩
      have h2 : ∑ f : Fin k → Tor l,
          (if cycSet π (f i) ∈ T ∧ cycSet π (f i) = cycSet π (f j) then (1 : ℝ) else 0) =
          ∑ C ∈ T, ((C.card : ℝ) ^ 2 * (Vol l : ℝ) ^ (k - 2)) := by
        rw [Finset.sum_boole]
        trans ∑ C ∈ T, ((univ.filter fun f : Fin k → Tor l => f i ∈ C ∧ f j ∈ C).card : ℝ)
        · exact_mod_cast hcard
        · refine Finset.sum_congr rfl fun C _ => ?_
          rw [← Fintype.card_subtype]
          let e : {f : Fin k → Tor l // f i ∈ C ∧ f j ∈ C} ≃
              C × C × ({t : Fin k // t ≠ i ∧ t ≠ j} → Tor l) :=
            { toFun := fun ⟨f, hi, hj⟩ => (⟨f i, hi⟩, ⟨f j, hj⟩, fun t => f t.1)
              invFun := fun ⟨a, b, g⟩ =>
                ⟨fun t => if h1 : t = i then a.1 else if h2 : t = j then b.1 else g ⟨t, h1, h2⟩,
                 by simp [a.2], by simp [hne.symm, b.2]⟩
              left_inv := fun ⟨f, _, _⟩ => Subtype.ext (funext fun t => by
                by_cases h1 : t = i; · subst h1; simp
                · by_cases h2 : t = j; · subst h2; simp [h1]
                  · simp [h1, h2])
              right_inv := fun ⟨a, b, g⟩ => Prod.ext (by simp)
                (Prod.ext (by simp [hne.symm]) (funext fun ⟨t, h1, h2⟩ => by simp [h1, h2])) }
          rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
            Fintype.card_fun, card_tor, Fintype.card_subtype]
          have hck : (univ.filter fun t : Fin k => t ≠ i ∧ t ≠ j).card = k - 2 := by
            have : (univ.filter fun t : Fin k => t ≠ i ∧ t ≠ j) = univ \ {i, j} := by ext t; simp
            rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), card_univ, Fintype.card_fin,
              Finset.card_pair hne]
          rw [hck]; push_cast; ring
      rw [h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ => ?_
      have hk2 : 2 ≤ k := by
        by_contra hlt; have := i.isLt; have := j.isLt; exact hne (Fin.ext (by omega))
      rw [r_zpow_neg, zpow_natCast, show (Vol l : ℝ) ^ k = (Vol l : ℝ) ^ 2 * (Vol l : ℝ) ^ (k - 2) by
        rw [← pow_add, Nat.add_sub_cancel' hk2]]
      field_simp
    have hsumT : ∑ C ∈ T, ((C.card : ℝ) / (Vol l : ℝ)) ^ 2 ≤ δ := by
      have hdisj : Set.PairwiseDisjoint (univ.image (cycSet π) : Set (Finset (Tor l))) id := by
        intro C1 h1 C2 h2 hne
        obtain ⟨x1, _, rfl⟩ := mem_image.mp h1; obtain ⟨x2, _, rfl⟩ := mem_image.mp h2
        refine Finset.disjoint_left.mpr fun y hy1 hy2 => hne ?_
        have hs1 := (mem_cycSet π x1 y).mp hy1; have hs2 := (mem_cycSet π x2 y).mp hy2
        ext z; simp only [mem_cycSet]; exact ⟨fun hz => hs2.trans (hs1.symm.trans hz), fun hz => hs1.trans (hs2.symm.trans hz)⟩
      have htot : ∑ C ∈ univ.image (cycSet π), (C.card : ℝ) / (Vol l : ℝ) = 1 := by
        have hun : (univ.image (cycSet π)).biUnion id = univ := by
          ext y; simp only [mem_biUnion, id_eq, mem_image, mem_univ, true_and, iff_true]
          exact ⟨cycSet π y, ⟨y, rfl⟩, (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
        have hc : ∑ C ∈ univ.image (cycSet π), C.card = Vol l := by
          have := Finset.card_biUnion hdisj
          rw [hun, card_univ, card_tor] at this
          exact this.symm
        rw [← Finset.sum_div, ← Nat.cast_sum, hc, div_self hVpos.ne']
      calc ∑ C ∈ T, ((C.card : ℝ) / (Vol l : ℝ)) ^ 2
          ≤ ∑ C ∈ T, δ * ((C.card : ℝ) / (Vol l : ℝ)) := Finset.sum_le_sum fun C hC => by
            have hlt : (C.card : ℝ) / (Vol l : ℝ) ≤ δ :=
              (div_le_iff₀ hVpos).mpr (mem_filter.mp hC).2.le
            rw [sq]; exact mul_le_mul_of_nonneg_right hlt (by positivity)
        _ = δ * ∑ C ∈ T, (C.card : ℝ) / (Vol l : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (by
            rw [← htot]; exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ => by positivity) hδ
        _ = δ := mul_one δ
    calc ∑ pr ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
            (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l,
              (if cycSet π (f pr.1) ∈ T ∧ cycSet π (f pr.1) = cycSet π (f pr.2) then (1 : ℝ) else 0)
        = ∑ _pr ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
            ∑ C ∈ T, ((C.card : ℝ) / (Vol l : ℝ)) ^ 2 :=
          Finset.sum_congr rfl fun pr hpr => hpair pr (mem_filter.mp hpr).2
      _ ≤ ((univ : Finset (Fin k × Fin k)).card : ℝ) * δ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul (by exact_mod_cast Finset.card_le_univ _) hsumT
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
      _ = (k : ℝ) ^ 2 * δ := by simp [sq]
  calc (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ))
      ≤ (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l, _ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => hpt f) (by positivity)
    _ = ((1 + bigMass δ π) / 2) ^ k + _ := by rw [Finset.sum_add_distrib, mul_add, hsum_eq]
    _ ≤ ((1 + bigMass δ π) / 2) ^ k + (k : ℝ) ^ 2 * δ := by linarith

end MassAndArcs

end FerroODCM
end
