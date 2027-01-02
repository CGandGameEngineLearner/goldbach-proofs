import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.CourantFischer
import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.NearDensity
import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.TreeMerge

namespace Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit

open scoped BigOperators RealInnerProductSpace Matrix
open Conjectures.EdgePublic.FerroSingleDeficitEntropy

noncomputable section

/-! ### Part 3: Embedding `emb`, projection `proj`, `(Qa4)`, reverse bound, and top projection -/

def emb (l p : ℕ) : (HSec (torus l) p → ℝ) →ₗ[ℝ] (Tuple l p → ℝ) where
  toFun ψ x := if h : Function.Injective x then embInj ψ ⟨x, h⟩ else 0
  map_add' ψ₁ ψ₂ := by
    funext x
    by_cases h : Function.Injective x
    · simp only [Pi.add_apply, h, ↓reduceDIte, embInj]; ring
    · simp only [Pi.add_apply, h, ↓reduceDIte, add_zero]
  map_smul' c ψ := by
    funext x
    by_cases h : Function.Injective x
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h, ↓reduceDIte, embInj]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h, ↓reduceDIte, mul_zero]

def proj (l p : ℕ) : (Tuple l p → ℝ) →ₗ[ℝ] (HSec (torus l) p → ℝ) where
  toFun φ A := (Real.sqrt (p.factorial : ℝ))⁻¹ *
    ∑ x ∈ Finset.univ.filter (fun x : InjTuple l p => (injImg x).1 = A.1), φ x.1
  map_add' φ₁ φ₂ := by
    funext A; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' c φ := by
    funext A; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring

lemma emb_isometry (l p : ℕ) (ψ : HSec (torus l) p → ℝ) :
    dotProduct (emb l p ψ) (emb l p ψ) = dotProduct ψ ψ := by
  rw [← embInj_isometry]
  unfold dotProduct emb
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hfilt : (∑ x : Tuple l p, (if h : Function.Injective x then embInj ψ ⟨x, h⟩ else 0) *
      (if h : Function.Injective x then embInj ψ ⟨x, h⟩ else 0)) =
      ∑ x ∈ Finset.univ.filter (fun x : Tuple l p => Function.Injective x),
        (if h : Function.Injective x then embInj ψ ⟨x, h⟩ else 0) *
        (if h : Function.Injective x then embInj ψ ⟨x, h⟩ else 0) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    have hni : ¬ Function.Injective x := fun hi => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    simp [hni]
  rw [hfilt]
  refine Finset.sum_bij (fun (x : Tuple l p) (hx : x ∈ Finset.univ.filter Function.Injective) =>
      (⟨x, (Finset.mem_filter.mp hx).2⟩ : InjTuple l p))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congr_arg Subtype.val h)
    (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
    (fun x hx => by have hi := (Finset.mem_filter.mp hx).2; simp [hi])

lemma emb_perm_invariant (l p : ℕ) (ψ : HSec (torus l) p → ℝ)
    (σ : Equiv.Perm (Fin p)) (x : Tuple l p) :
    emb l p ψ (fun j => x (σ j)) = emb l p ψ x := by
  simp only [emb, LinearMap.coe_mk, AddHom.coe_mk]
  have hiff : Function.Injective (fun j => x (σ j)) ↔ Function.Injective x := by
    constructor
    · intro h i j hij; have := h (a₁ := σ.symm i) (a₂ := σ.symm j) (by simpa using hij)
      exact σ.symm.injective this
    · intro h i j hij; exact σ.injective (h hij)
  by_cases hi : Function.Injective x
  · have hi' : Function.Injective (fun j => x (σ j)) := hiff.mpr hi
    simp only [hi', hi, ↓reduceDIte]
    unfold embInj
    congr 2
    apply Subtype.ext; ext a
    simp only [injImg, injFun, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ => ⟨σ j, hj⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
  · have hi' : ¬ Function.Injective (fun j => x (σ j)) := mt hiff.mp hi
    simp only [hi', hi, ↓reduceDIte]

lemma proj_apply_of_symm {l p : ℕ} {φ : Tuple l p → ℝ}
    (hsym : ∀ (σ : Equiv.Perm (Fin p)) (x : Tuple l p), φ (fun j => x (σ j)) = φ x)
    (x : InjTuple l p) :
    proj l p φ (injImg x) = Real.sqrt (p.factorial : ℝ) * φ x.1 := by
  simp only [proj, LinearMap.coe_mk, AddHom.coe_mk]
  set A : HSec (torus l) p := injImg x
  have hconst : ∀ y ∈ Finset.univ.filter (fun y : InjTuple l p => (injImg y).1 = A.1),
      φ y.1 = φ x.1 := by
    intro y hy
    have himg : (injImg y).1 = (injImg x).1 := (Finset.mem_filter.mp hy).2
    have hex : ∀ j : Fin p, ∃ i : Fin p, x.1 i = y.1 j := fun j => by
      have hm : injFun y j ∈ (injImg x).1 := by
        rw [← himg]; exact Finset.mem_image_of_mem (injFun y) (Finset.mem_univ j)
      rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    let σfun : Fin p → Fin p := fun j => (hex j).choose
    have hσ_eq : ∀ j : Fin p, x.1 (σfun j) = y.1 j := fun j => (hex j).choose_spec
    have hσ_inj : Function.Injective σfun := fun j₁ j₂ h =>
      y.2 (by rw [← hσ_eq j₁, ← hσ_eq j₂, h])
    let σ : Equiv.Perm (Fin p) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
    have hyx : y.1 = fun j => x.1 (σ j) := funext fun j => (hσ_eq j).symm
    rw [hyx, hsym σ x.1]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_injTuple_fiber l p A, nsmul_eq_mul]
  have hpos : Real.sqrt (p.factorial : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos p))).ne'
  rw [← mul_assoc]
  congr 1
  rw [inv_mul_eq_iff_eq_mul₀ hpos, Real.mul_self_sqrt (Nat.cast_nonneg _)]

lemma emb_proj_of_symm {l p : ℕ} {φ : Tuple l p → ℝ}
    (hsym : ∀ (σ : Equiv.Perm (Fin p)) (x : Tuple l p), φ (fun j => x (σ j)) = φ x)
    (x : Tuple l p) :
    emb l p (proj l p φ) x = if Function.Injective x then φ x else 0 := by
  simp only [emb, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi : Function.Injective x
  · simp only [hi, ↓reduceDIte, ↓reduceIte]
    unfold embInj
    rw [proj_apply_of_symm hsym ⟨x, hi⟩]
    have hpos : Real.sqrt (p.factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos p))).ne'
    field_simp [hpos]
  · simp only [hi, ↓reduceDIte, ↓reduceIte]

lemma norm_sq_sub_proj_of_symm {l p : ℕ} {φ : Tuple l p → ℝ}
    (hsym : ∀ (σ : Equiv.Perm (Fin p)) (x : Tuple l p), φ (fun j => x (σ j)) = φ x) :
    dotProduct φ φ - dotProduct (proj l p φ) (proj l p φ) =
      ∑ x : Tuple l p, if Function.Injective x then 0 else (φ x) ^ 2 := by
  rw [← emb_isometry l p (proj l p φ)]
  unfold dotProduct
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [emb_proj_of_symm hsym x]
  split_ifs <;> ring

lemma ann0_emb (l q : ℕ) (ψ : HSec (torus l) (q + 1) → ℝ) :
    ann0 l q (emb l (q + 1) ψ) = (Real.sqrt ((q + 1 : ℕ) : ℝ))⁻¹ • emb l q (Sp (torus l) q ψ) := by
  funext y
  simp only [ann0, emb, Sp, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  by_cases hy : Function.Injective y
  · simp only [hy, ↓reduceDIte]
    set B : HSec (torus l) q := injImg ⟨y, hy⟩
    have hcons_inj : ∀ z : X (torus l), Function.Injective (Fin.cons (α := fun _ => TorX l) z y) ↔ z ∉ B.1 := by
      intro z
      let zT : TorX l := z
      change Function.Injective (Fin.cons zT y) ↔ z ∉ B.1
      constructor
      · intro hc hz
        rcases Finset.mem_image.mp hz with ⟨j, _, hj⟩
        have hj' : y j = zT := hj
        have hEq : Fin.cons (α := fun _ => TorX l) zT y 0 = Fin.cons (α := fun _ => TorX l) zT y j.succ := by
          rw [Fin.cons_zero, Fin.cons_succ, hj']
        exact Fin.succ_ne_zero j (hc hEq).symm
      · intro hz i₁ i₂
        refine Fin.cases ?_ ?_ i₁
        · refine Fin.cases (fun _ => rfl) (fun j h => ?_) i₂
          rw [Fin.cons_zero, Fin.cons_succ] at h
          have hmem : z ∈ B.1 := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩
          exact (hz hmem).elim
        · intro j₁
          refine Fin.cases (fun h => ?_) (fun j₂ h => ?_) i₂
          · rw [Fin.cons_zero, Fin.cons_succ] at h
            have hmem : z ∈ B.1 := Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, h⟩
            exact (hz hmem).elim
          · rw [Fin.cons_succ, Fin.cons_succ] at h; exact congr_arg Fin.succ (hy h)
    have hfilt : (∑ z : TorX l, if h : Function.Injective (Fin.cons z y) then embInj ψ ⟨Fin.cons z y, h⟩ else 0) =
        ∑ z : {z : X (torus l) // z ∉ B.1},
          (Real.sqrt (((q + 1).factorial : ℕ) : ℝ))⁻¹ *
            ψ ⟨insert z.1 B.1, by rw [Finset.card_insert_of_notMem z.2, B.2]⟩ := by
      have hsub : (∑ z : X (torus l), if h : Function.Injective (Fin.cons (α := fun _ => TorX l) z y) then embInj ψ ⟨Fin.cons (α := fun _ => TorX l) z y, h⟩ else 0) =
          ∑ z ∈ Finset.univ.filter (fun z : X (torus l) => z ∉ B.1),
            if h : Function.Injective (Fin.cons (α := fun _ => TorX l) z y) then embInj ψ ⟨Fin.cons (α := fun _ => TorX l) z y, h⟩ else 0 := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        have hnot : ¬ Function.Injective (Fin.cons (α := fun _ => TorX l) z y) :=
          mt (hcons_inj z).mp fun hmem => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        simp only [hnot, ↓reduceDIte]
      change (∑ z : X (torus l), if h : Function.Injective (Fin.cons (α := fun _ => TorX l) z y) then embInj ψ ⟨Fin.cons (α := fun _ => TorX l) z y, h⟩ else 0) = _
      rw [hsub]
      refine Finset.sum_bij (fun (z : X (torus l)) (hz : z ∈ Finset.univ.filter (fun z : X (torus l) => z ∉ B.1)) =>
          (⟨z, (Finset.mem_filter.mp hz).2⟩ : {z : X (torus l) // z ∉ B.1}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun z _ => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, rfl⟩)
        (fun z hz => ?_)
      have hzB : z ∉ B.1 := (Finset.mem_filter.mp hz).2
      have hinj : Function.Injective (Fin.cons (α := fun _ => TorX l) z y) := (hcons_inj z).mpr hzB
      simp only [hinj, ↓reduceDIte]
      unfold embInj
      congr 2
      apply Subtype.ext; ext a
      simp only [injImg, injFun, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, B]
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨j.succ, rfl⟩
    rw [hfilt, ← Finset.mul_sum]
    unfold embInj
    have hfac : (Real.sqrt (((q + 1).factorial : ℕ) : ℝ))⁻¹ =
        (Real.sqrt ((q + 1 : ℕ) : ℝ))⁻¹ * (Real.sqrt ((q.factorial : ℕ) : ℝ))⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]
    rw [hfac, mul_assoc]
  · simp only [hy, ↓reduceDIte, mul_zero]
    refine Finset.sum_eq_zero fun z _ => ?_
    have hni : ¬ Function.Injective (Fin.cons z y) := fun hc =>
      hy fun i j h => Fin.succ_injective _ (hc (a₁ := i.succ) (a₂ := j.succ) (by simpa using h))
    simp only [hni, ↓reduceDIte]

lemma emb_mem_F0Euc (l p : ℕ) (v : KEuc (torus l) p) :
    toEucP l p (emb l p v.1.ofLp) ∈ F0Euc l p := by
  refine mem_F0Euc_of_sym_ann0 (emb l p v.1.ofLp) (emb_perm_invariant l p v.1.ofLp) ?_
  intro q hq; subst hq
  rw [ann0_emb]
  rcases v.2 with ⟨ψ, hψ, heq⟩
  have hof : v.1.ofLp = ψ := congr_arg WithLp.ofLp heq.symm
  rw [hof]
  have hSp0 : Sp (torus l) q ψ = 0 := hψ
  rw [hSp0, map_zero, smul_zero]

/-- Coerce `X (torus l)` to `TorX l` cleanly for `Tuple l p` indexing. -/
private def toTorX {l : ℕ} (a : X (torus l)) : TorX l := a

private lemma swap_edge_symm {l p : ℕ} (a b : X (torus l)) (ψ : HSec (torus l) p → ℝ) :
    (1 / 4 : ℝ) * ∑ A : HSec (torus l) p, (ψ (permAction (Equiv.swap a b) A) - ψ A) ^ 2 =
      (1 / 2 : ℝ) * ∑ A : HSec (torus l) p,
        if a ∈ A.1 ∧ b ∉ A.1 then (ψ (permAction (Equiv.swap a b) A) - ψ A) ^ 2 else 0 := by
  classical
  have hsplitA : ∀ A : HSec (torus l) p,
      (ψ (permAction (Equiv.swap a b) A) - ψ A) ^ 2 =
      (if a ∈ A.1 ∧ b ∉ A.1 then (ψ (permAction (Equiv.swap a b) A) - ψ A) ^ 2 else 0) +
      (if a ∉ A.1 ∧ b ∈ A.1 then (ψ (permAction (Equiv.swap a b) A) - ψ A) ^ 2 else 0) := by
    intro A
    by_cases ha : a ∈ A.1 <;> by_cases hb : b ∈ A.1
    · have hfix : permAction (Equiv.swap a b) A = A := by
        apply Subtype.ext; ext u
        simp only [permAction_val, Finset.mem_image]
        constructor
        · rintro ⟨v, hv, rfl⟩
          by_cases hva : v = a
          · subst hva; simpa using hb
          · by_cases hvb : v = b
            · subst hvb; simpa using ha
            · rwa [Equiv.swap_apply_of_ne_of_ne hva hvb]
        · intro hu
          by_cases hua : u = a
          · subst hua; exact ⟨b, hb, by simp⟩
          · by_cases hub : u = b
            · subst hub; exact ⟨a, ha, by simp⟩
            · exact ⟨u, hu, Equiv.swap_apply_of_ne_of_ne hua hub⟩
      simp [ha, hb, hfix]
    · simp [ha, hb]
    · simp [ha, hb]
    · have hfix : permAction (Equiv.swap a b) A = A := by
        apply Subtype.ext; ext u
        simp only [permAction_val, Finset.mem_image]
        constructor
        · rintro ⟨v, hv, rfl⟩
          have hva : v ≠ a := fun h => ha (h ▸ hv)
          have hvb : v ≠ b := fun h => hb (h ▸ hv)
          rwa [Equiv.swap_apply_of_ne_of_ne hva hvb]
        · intro hu
          have hua : u ≠ a := fun h => ha (h ▸ hu)
          have hub : u ≠ b := fun h => hb (h ▸ hu)
          exact ⟨u, hu, Equiv.swap_apply_of_ne_of_ne hua hub⟩
      simp [ha, hb, hfix]
  rw [Finset.sum_congr rfl (fun A _ => hsplitA A), Finset.sum_add_distrib]
  have hsym_ab : (∑ A : HSec (torus l) p,
      if a ∉ A.1 ∧ b ∈ A.1 then (ψ (permAction (Equiv.swap a b) A) - ψ A) ^ 2 else 0) =
      ∑ A : HSec (torus l) p,
        if a ∈ A.1 ∧ b ∉ A.1 then (ψ (permAction (Equiv.swap a b) A) - ψ A) ^ 2 else 0 := by
    refine Fintype.sum_equiv (permAction (Equiv.swap a b)) _ _ fun A => ?_
    have hmem_a : a ∈ (permAction (Equiv.swap a b) A).1 ↔ b ∈ A.1 := by
      simp only [permAction_val, Finset.mem_image]
      constructor
      · rintro ⟨v, hv, hEq⟩
        have : v = b := (Equiv.swap a b).injective (hEq.trans (Equiv.swap_apply_right a b).symm)
        rwa [← this]
      · intro hb; exact ⟨b, hb, Equiv.swap_apply_right a b⟩
    have hmem_b : b ∈ (permAction (Equiv.swap a b) A).1 ↔ a ∈ A.1 := by
      simp only [permAction_val, Finset.mem_image]
      constructor
      · rintro ⟨v, hv, hEq⟩
        have : v = a := (Equiv.swap a b).injective (hEq.trans (Equiv.swap_apply_left a b).symm)
        rwa [← this]
      · intro ha; exact ⟨a, ha, Equiv.swap_apply_left a b⟩
    rw [permAction_swap_invol]
    by_cases ha : a ∈ A.1 <;> by_cases hb : b ∈ A.1
    · simp only [ha, hb, hmem_a, hmem_b, not_true_eq_false, false_and, and_false, ↓reduceIte]
    · simp only [ha, hb, hmem_a, hmem_b, not_true_eq_false, and_false, ↓reduceIte]
    · simp only [ha, hb, hmem_a, hmem_b, not_false_eq_true, and_self, ↓reduceIte]; ring
    · simp only [ha, hb, hmem_a, hmem_b, not_false_eq_true, false_and, and_false, ↓reduceIte]
  rw [hsym_ab]; ring

private lemma sum_inj_at_eq {l p : ℕ} (c : X (torus l)) (P : HSec (torus l) p → Prop) [DecidablePred P]
    (F : HSec (torus l) p → ℝ) :
    (∑ j : Fin p, ∑ x : Tuple l p,
      if hx : Function.Injective x then
        if x j = toTorX c ∧ P (injImg ⟨x, hx⟩) then (p.factorial : ℝ)⁻¹ * F (injImg ⟨x, hx⟩) else 0
      else 0) =
    ∑ A : HSec (torus l) p, if c ∈ A.1 ∧ P A then F A else 0 := by
  classical
  rw [Finset.sum_comm]
  have hcoll : ∀ x : Tuple l p,
      (∑ j : Fin p,
        if hx : Function.Injective x then
          if x j = toTorX c ∧ P (injImg ⟨x, hx⟩) then (p.factorial : ℝ)⁻¹ * F (injImg ⟨x, hx⟩) else 0
        else 0) =
      if hx : Function.Injective x then
        let A : HSec (torus l) p := injImg ⟨x, hx⟩
        if c ∈ A.1 ∧ P A then (p.factorial : ℝ)⁻¹ * F A else 0
      else 0 := by
    intro x
    by_cases hx : Function.Injective x
    · simp only [hx, ↓reduceDIte]
      set A : HSec (torus l) p := injImg ⟨x, hx⟩
      by_cases hA : c ∈ A.1 ∧ P A
      · simp only [hA]
        rcases Finset.mem_image.mp hA.1 with ⟨j₀, _, hj₀⟩
        have hj₀' : x j₀ = toTorX c := hj₀
        rw [Finset.sum_eq_single j₀]
        · simp only [hj₀', and_self, ↓reduceIte]
        · intro j _ hj
          have hne : x j ≠ toTorX c := fun h => hj (hx (h.trans hj₀'.symm))
          simp only [hne, false_and, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hA, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [ite_eq_right_iff]
        intro h
        exfalso
        exact hA ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.1⟩, h.2⟩
    · simp only [hx, ↓reduceDIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun x _ => hcoll x]
  have hfilt : (∑ x : Tuple l p, if h : Function.Injective x then
        let A : HSec (torus l) p := injImg ⟨x, h⟩
        if c ∈ A.1 ∧ P A then (p.factorial : ℝ)⁻¹ * F A else 0 else 0) =
      ∑ x : InjTuple l p,
        let A : HSec (torus l) p := injImg x
        if c ∈ A.1 ∧ P A then (p.factorial : ℝ)⁻¹ * F A else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter Function.Injective))
      (fun x _ hx => by
        have hni : ¬ Function.Injective x := fun hi => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        simp only [hni, ↓reduceDIte])]
    refine Finset.sum_bij (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2⟩ : InjTuple l p))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
      (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
      (fun x hx => by simp [(Finset.mem_filter.mp hx).2])
  rw [hfilt, ← Finset.sum_fiberwise_of_maps_to
    (g := fun x : InjTuple l p => injImg x)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hval : ∀ x ∈ Finset.univ.filter (fun x : InjTuple l p => injImg x = A),
      (let B : HSec (torus l) p := injImg x
       if c ∈ B.1 ∧ P B then (p.factorial : ℝ)⁻¹ * F B else 0) =
      if c ∈ A.1 ∧ P A then (p.factorial : ℝ)⁻¹ * F A else 0 := fun x hx => by
    dsimp only; rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun x : InjTuple l p => injImg x = A)).card = p.factorial := by
    have hfeq : Finset.univ.filter (fun x : InjTuple l p => injImg x = A) =
        Finset.univ.filter (fun x : InjTuple l p => (injImg x).1 = A.1) := by
      ext x; simp [Subtype.ext_iff]
    rw [hfeq, card_injTuple_fiber l p A]
  rw [hcard]
  have hpos : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  split_ifs <;> [field_simp [hpos]; simp]

private lemma H0_quad_edge_split (l p : ℕ) (φ : Tuple l p → ℝ) :
    H0_quad l p φ =
      ∑ e : E (torus l), (1 / 2 : ℝ) * ∑ j : Fin p, ∑ x : Tuple l p,
        if x j = toTorX e.1 then (φ (Function.update x j (toTorX (tip e))) - φ x) ^ 2 else 0 := by
  have htip : ∀ (a : X (torus l)) (r : Fin 3), toTorX (tip (l := torus l) (a, r)) = shiftCoord l r (toTorX a) := by
    intro a r; funext i; simp [toTorX, tip, torus, shiftCoord]
  unfold H0_quad
  rw [Fintype.sum_prod_type_right]
  simp_rw [← Finset.mul_sum]
  refine congrArg ((1 / 2 : ℝ) * ·) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hsplit_x : ∀ j : Fin p,
      ∑ x : Tuple l p, (φ (Function.update x j (shiftCoord l r (x j))) - φ x) ^ 2 =
      ∑ a : X (torus l), ∑ x : Tuple l p,
        if x j = toTorX a then (φ (Function.update x j (toTorX (tip (l := torus l) (a, r)))) - φ x) ^ 2 else 0 := by
    intro j
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    symm
    let a0 : X (torus l) := x j
    rw [Finset.sum_eq_single a0]
    · have ha0 : x j = toTorX a0 := rfl
      rw [if_pos ha0, htip a0 r]; rfl
    · intro a _ ha
      have hne : x j ≠ toTorX a := fun h => ha h.symm
      rw [if_neg hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Finset.sum_congr rfl fun j _ => hsplit_x j]
  exact Finset.sum_comm

private lemma hinj_upd_iff {l p : ℕ} {a b : X (torus l)} (hab : a ≠ b)
    {j : Fin p} {x : Tuple l p} (hxa : x j = toTorX a) (hx : Function.Injective x) :
    Function.Injective (Function.update x j (toTorX b)) ↔ b ∉ (injImg ⟨x, hx⟩).1 := by
  constructor
  · intro hy hb
    rcases Finset.mem_image.mp hb with ⟨i, _, hi⟩
    have hi' : x i = toTorX b := hi
    have hij : i ≠ j := fun h => hab (hxa.symm.trans (h ▸ hi'))
    exact hij (hy (a₁ := i) (a₂ := j) (by simp [hij, hi']))
  · intro hb i₁ i₂ hEq
    by_cases h1 : i₁ = j <;> by_cases h2 : i₂ = j
    · exact h1.trans h2.symm
    · subst h1; simp [h2] at hEq
      exact (hb (Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, hEq.symm⟩)).elim
    · subst h2; simp [h1] at hEq
      exact (hb (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, hEq⟩)).elim
    · simp [h1, h2] at hEq; exact hx hEq

private lemma himg_upd_eq {l p : ℕ} {a b : X (torus l)} (hab : a ≠ b)
    {j : Fin p} {x : Tuple l p} (hxa : x j = toTorX a) (hx : Function.Injective x)
    (hy : Function.Injective (Function.update x j (toTorX b))) :
    injImg ⟨Function.update x j (toTorX b), hy⟩ = permAction (Equiv.swap a b) (injImg ⟨x, hx⟩) := by
  have hb_not : b ∉ (injImg ⟨x, hx⟩).1 := (hinj_upd_iff hab hxa hx).mp hy
  apply Subtype.ext; ext u
  simp only [injImg, injFun, Finset.mem_image, Finset.mem_univ, true_and, permAction_val]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i = j
    · subst hi
      refine ⟨a, ⟨i, hxa⟩, ?_⟩
      change Equiv.swap a b a = Function.update x i (toTorX b) i
      rw [Equiv.swap_apply_left, Function.update_self]; rfl
    · let xi : X (torus l) := x i
      have hne_a : xi ≠ a := fun h => hi (hx (h.trans hxa.symm))
      have hne_b : xi ≠ b := fun h => hb_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
      refine ⟨xi, ⟨i, rfl⟩, ?_⟩
      change Equiv.swap a b xi = Function.update x j (toTorX b) i
      rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b, Function.update_of_ne hi]
  · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
    by_cases hi : i = j
    · subst hi
      refine ⟨i, ?_⟩
      let xi : X (torus l) := x i
      change Function.update x i (toTorX b) i = Equiv.swap a b xi
      have h1 : xi = a := hxa
      rw [h1, Equiv.swap_apply_left, Function.update_self]; rfl
    · let xi : X (torus l) := x i
      have hne_a : xi ≠ a := fun h => hi (hx (h.trans hxa.symm))
      have hne_b : xi ≠ b := fun h => hb_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
      refine ⟨i, ?_⟩
      change Function.update x j (toTorX b) i = Equiv.swap a b xi
      rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b, Function.update_of_ne hi]

/-- Exact `(Qa4)` identity on `Tuple l p`:
    `H0_quad (emb ψ) = ⟨ψ, HMat ψ⟩ + ∑ A, adjCount A * (ψ A)²`. -/
lemma H0_quad_emb (l p : ℕ) (ψ : HSec (torus l) p → ℝ) :
    H0_quad l p (emb l p ψ) =
      dotProduct ψ (HMat (torus l) p *ᵥ ψ) +
        ∑ A : HSec (torus l) p, (adjCount A : ℝ) * (ψ A) ^ 2 := by
  classical
  have hquad_edge : ∀ (a : X (torus l)) (r : Fin 3),
      (1 / 2 : ℝ) * ∑ j : Fin p, ∑ x : Tuple l p,
        (if x j = toTorX a then (emb l p ψ (Function.update x j (toTorX (tip (l := torus l) (a, r)))) - emb l p ψ x) ^ 2 else 0) =
      (1 / 4 : ℝ) * ∑ A : HSec (torus l) p, (ψ (permAction (Equiv.swap a (tip (l := torus l) (a, r))) A) - ψ A) ^ 2 +
      ∑ A : HSec (torus l) p, (if a ∈ A.1 ∧ tip (l := torus l) (a, r) ∈ A.1 then (ψ A) ^ 2 else 0) := by
    intro a r
    set b : X (torus l) := tip (l := torus l) (a, r)
    have hab : a ≠ b := torus_tip_ne l (a, r)
    have hsplit_term : ∀ (j : Fin p) (x : Tuple l p),
        (if x j = toTorX a then (emb l p ψ (Function.update x j (toTorX b)) - emb l p ψ x) ^ 2 else 0) =
        (if x j = toTorX a ∧ Function.Injective x ∧ Function.Injective (Function.update x j (toTorX b))
          then (emb l p ψ (Function.update x j (toTorX b)) - emb l p ψ x) ^ 2 else 0) +
        (if x j = toTorX a ∧ Function.Injective x ∧ ¬ Function.Injective (Function.update x j (toTorX b))
          then (emb l p ψ x) ^ 2 else 0) +
        (if x j = toTorX a ∧ ¬ Function.Injective x ∧ Function.Injective (Function.update x j (toTorX b))
          then (emb l p ψ (Function.update x j (toTorX b))) ^ 2 else 0) := by
      intro j x
      by_cases hxa : x j = toTorX a
      · by_cases hx : Function.Injective x <;> by_cases hy : Function.Injective (Function.update x j (toTorX b))
        · simp [hxa, hx, hy]
        · have he0 : emb l p ψ (Function.update x j (toTorX b)) = 0 := by simp [emb, hy]
          simp [hxa, hx, hy, he0]
        · have he0 : emb l p ψ x = 0 := by simp [emb, hx]
          simp [hxa, hx, hy, he0]
        · have he1 : emb l p ψ x = 0 := by simp [emb, hx]
          have he2 : emb l p ψ (Function.update x j (toTorX b)) = 0 := by simp [emb, hy]
          simp [hxa, hx, hy, he1, he2]
      · simp [hxa]
    have hsum_split : (∑ j : Fin p, ∑ x : Tuple l p,
        if x j = toTorX a then (emb l p ψ (Function.update x j (toTorX b)) - emb l p ψ x) ^ 2 else 0) =
        (∑ j : Fin p, ∑ x : Tuple l p,
          if x j = toTorX a ∧ Function.Injective x ∧ Function.Injective (Function.update x j (toTorX b))
          then (emb l p ψ (Function.update x j (toTorX b)) - emb l p ψ x) ^ 2 else 0) +
        (∑ j : Fin p, ∑ x : Tuple l p,
          if x j = toTorX a ∧ Function.Injective x ∧ ¬ Function.Injective (Function.update x j (toTorX b))
          then (emb l p ψ x) ^ 2 else 0) +
        (∑ j : Fin p, ∑ x : Tuple l p,
          if x j = toTorX a ∧ ¬ Function.Injective x ∧ Function.Injective (Function.update x j (toTorX b))
          then (emb l p ψ (Function.update x j (toTorX b))) ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => hsplit_term j x
    rw [hsum_split]
    have hT1 : (∑ j : Fin p, ∑ x : Tuple l p,
        if x j = toTorX a ∧ Function.Injective x ∧ Function.Injective (Function.update x j (toTorX b))
        then (emb l p ψ (Function.update x j (toTorX b)) - emb l p ψ x) ^ 2 else 0) =
        ∑ A : HSec (torus l) p, if a ∈ A.1 ∧ b ∉ A.1 then
          (ψ (permAction (Equiv.swap a b) A) - ψ A) ^ 2 else 0 := by
      rw [← sum_inj_at_eq a (fun A => b ∉ A.1) (fun A => (ψ (permAction (Equiv.swap a b) A) - ψ A) ^ 2)]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : Function.Injective x
      · simp only [hx, ↓reduceDIte]
        by_cases hxa : x j = toTorX a
        · by_cases hy : Function.Injective (Function.update x j (toTorX b))
          · have hb : b ∉ (injImg ⟨x, hx⟩).1 := (hinj_upd_iff hab hxa hx).mp hy
            simp only [hxa, hx, hy, hb, not_false_eq_true, and_self, ↓reduceIte, emb, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte, embInj]
            rw [himg_upd_eq hab hxa hx hy, ← mul_sub, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          · have hb : ¬ b ∉ (injImg ⟨x, hx⟩).1 := mt (hinj_upd_iff hab hxa hx).mpr hy
            simp only [hy, hb, and_false, ↓reduceIte]
        · simp only [hxa, false_and, ↓reduceIte]
      · simp only [hx, ↓reduceDIte, false_and, and_false, ↓reduceIte]
    have hT2 : (∑ j : Fin p, ∑ x : Tuple l p,
        if x j = toTorX a ∧ Function.Injective x ∧ ¬ Function.Injective (Function.update x j (toTorX b))
        then (emb l p ψ x) ^ 2 else 0) =
        ∑ A : HSec (torus l) p, if a ∈ A.1 ∧ b ∈ A.1 then (ψ A) ^ 2 else 0 := by
      rw [← sum_inj_at_eq a (fun A => b ∈ A.1) (fun A => (ψ A) ^ 2)]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : Function.Injective x
      · simp only [hx, ↓reduceDIte]
        by_cases hxa : x j = toTorX a
        · by_cases hy : Function.Injective (Function.update x j (toTorX b))
          · have hb : b ∉ (injImg ⟨x, hx⟩).1 := (hinj_upd_iff hab hxa hx).mp hy
            simp only [hy, hb, not_true_eq_false, and_false, ↓reduceIte]
          · have hb : b ∈ (injImg ⟨x, hx⟩).1 := by
              by_contra hnb; exact hy ((hinj_upd_iff hab hxa hx).mpr hnb)
            simp only [hxa, hx, hy, hb, not_false_eq_true, and_self, ↓reduceIte, emb,
              LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte, embInj]
            rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        · simp only [hxa, false_and, ↓reduceIte]
      · simp only [hx, ↓reduceDIte, false_and, and_false, ↓reduceIte]
    have hT3 : (∑ j : Fin p, ∑ x : Tuple l p,
        if x j = toTorX a ∧ ¬ Function.Injective x ∧ Function.Injective (Function.update x j (toTorX b))
        then (emb l p ψ (Function.update x j (toTorX b))) ^ 2 else 0) =
        ∑ A : HSec (torus l) p, if a ∈ A.1 ∧ b ∈ A.1 then (ψ A) ^ 2 else 0 := by
      have hreidx : (∑ j : Fin p, ∑ x : Tuple l p,
          if x j = toTorX a ∧ ¬ Function.Injective x ∧ Function.Injective (Function.update x j (toTorX b))
          then (emb l p ψ (Function.update x j (toTorX b))) ^ 2 else 0) =
          ∑ j : Fin p, ∑ y : Tuple l p,
            if y j = toTorX b ∧ Function.Injective y ∧ ¬ Function.Injective (Function.update y j (toTorX a))
            then (emb l p ψ y) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hL : (∑ x : Tuple l p,
            if x j = toTorX a ∧ ¬ Function.Injective x ∧ Function.Injective (Function.update x j (toTorX b))
            then (emb l p ψ (Function.update x j (toTorX b))) ^ 2 else 0) =
            ∑ x ∈ Finset.univ.filter (fun x : Tuple l p => x j = toTorX a),
              if ¬ Function.Injective x ∧ Function.Injective (Function.update x j (toTorX b))
              then (emb l p ψ (Function.update x j (toTorX b))) ^ 2 else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => by by_cases h : x j = toTorX a <;> simp [h]
        have hR : (∑ y : Tuple l p,
            if y j = toTorX b ∧ Function.Injective y ∧ ¬ Function.Injective (Function.update y j (toTorX a))
            then (emb l p ψ y) ^ 2 else 0) =
            ∑ y ∈ Finset.univ.filter (fun y : Tuple l p => y j = toTorX b),
              if Function.Injective y ∧ ¬ Function.Injective (Function.update y j (toTorX a))
              then (emb l p ψ y) ^ 2 else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => by by_cases h : y j = toTorX b <;> simp [h]
        rw [hL, hR]
        refine Finset.sum_bij (fun x _ => Function.update x j (toTorX b))
          (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
          (fun x₁ hx₁ x₂ hx₂ hEq => funext fun i => by
            by_cases hi : i = j
            · subst hi; rw [(Finset.mem_filter.mp hx₁).2, (Finset.mem_filter.mp hx₂).2]
            · have := congr_fun hEq i; simpa [hi] using this)
          (fun y hy => ⟨Function.update y j (toTorX a),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by
            funext i; by_cases hi : i = j <;> simp [hi, (Finset.mem_filter.mp hy).2]⟩)
          (fun x hx => by
            have hupd : Function.update (Function.update x j (toTorX b)) j (toTorX a) = x := by
              funext i; by_cases hi : i = j <;> simp [hi, (Finset.mem_filter.mp hx).2]
            rw [hupd]
            by_cases h1 : Function.Injective x <;>
              by_cases h2 : Function.Injective (Function.update x j (toTorX b)) <;> simp [h1, h2])
      rw [hreidx]
      have hT3' : (∑ j : Fin p, ∑ y : Tuple l p,
          if y j = toTorX b ∧ Function.Injective y ∧ ¬ Function.Injective (Function.update y j (toTorX a))
          then (emb l p ψ y) ^ 2 else 0) =
          ∑ A : HSec (torus l) p, if b ∈ A.1 ∧ a ∈ A.1 then (ψ A) ^ 2 else 0 := by
        rw [← sum_inj_at_eq b (fun A => a ∈ A.1) (fun A => (ψ A) ^ 2)]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : Function.Injective y
        · simp only [hy, ↓reduceDIte]
          by_cases hyb : y j = toTorX b
          · by_cases hx : Function.Injective (Function.update y j (toTorX a))
            · have ha : a ∉ (injImg ⟨y, hy⟩).1 := (hinj_upd_iff hab.symm hyb hy).mp hx
              simp only [hx, ha, not_true_eq_false, and_false, ↓reduceIte]
            · have ha : a ∈ (injImg ⟨y, hy⟩).1 := by
                by_contra hna; exact hx ((hinj_upd_iff hab.symm hyb hy).mpr hna)
              simp only [hyb, hy, hx, ha, not_false_eq_true, and_self, ↓reduceIte, emb,
                LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte, embInj]
              rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          · simp only [hyb, false_and, ↓reduceIte]
        · simp only [hy, ↓reduceDIte, false_and, and_false, ↓reduceIte]
      rw [hT3']
      refine Finset.sum_congr rfl fun A _ => by by_cases ha : a ∈ A.1 <;> by_cases hb : b ∈ A.1 <;> simp [ha, hb]
    rw [hT1, hT2, hT3, swap_edge_symm a b ψ]; ring
  rw [H0_quad_edge_split]
  have hsum_e : (∑ e : E (torus l), (1 / 2 : ℝ) * ∑ j : Fin p, ∑ x : Tuple l p,
      if x j = toTorX e.1 then (emb l p ψ (Function.update x j (toTorX (tip e))) - emb l p ψ x) ^ 2 else 0) =
      (1 / 4 : ℝ) * ∑ e : E (torus l), ∑ A : HSec (torus l) p,
        (ψ (permAction (Equiv.swap e.1 (tip e)) A) - ψ A) ^ 2 +
      ∑ A : HSec (torus l) p, (adjCount A : ℝ) * (ψ A) ^ 2 := by
    have hstep : ∀ e : E (torus l),
        (1 / 2 : ℝ) * ∑ j : Fin p, ∑ x : Tuple l p,
          (if x j = toTorX e.1 then (emb l p ψ (Function.update x j (toTorX (tip e))) - emb l p ψ x) ^ 2 else 0) =
        (1 / 4 : ℝ) * ∑ A : HSec (torus l) p, (ψ (permAction (Equiv.swap e.1 (tip e)) A) - ψ A) ^ 2 +
        ∑ A : HSec (torus l) p, (if e.1 ∈ A.1 ∧ tip e ∈ A.1 then (ψ A) ^ 2 else 0) :=
      fun ⟨a, r⟩ => hquad_edge a r
    rw [Finset.sum_congr rfl fun e _ => hstep e, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    unfold adjCount
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_e, quad_HMat]

/-- Reverse Dirichlet inequality: for symmetric `φ`, `⟨proj φ, HMat (proj φ)⟩ ≤ H0_quad φ`. -/
lemma quad_HMat_proj_le {l p : ℕ} {φ : Tuple l p → ℝ}
    (hsym : ∀ (σ : Equiv.Perm (Fin p)) (x : Tuple l p), φ (fun j => x (σ j)) = φ x) :
    dotProduct (proj l p φ) (HMat (torus l) p *ᵥ proj l p φ) ≤ H0_quad l p φ := by
  classical
  have hedge : ∀ (a : X (torus l)) (r : Fin 3),
      (1 / 4 : ℝ) * ∑ A : HSec (torus l) p,
        (proj l p φ (permAction (Equiv.swap a (tip (l := torus l) (a, r))) A) - proj l p φ A) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ j : Fin p, ∑ x : Tuple l p,
        if x j = toTorX a then (φ (Function.update x j (toTorX (tip (l := torus l) (a, r)))) - φ x) ^ 2 else 0 := by
    intro a r
    set b : X (torus l) := tip (l := torus l) (a, r)
    have hab : a ≠ b := torus_tip_ne l (a, r)
    have h1 : (1 / 4 : ℝ) * ∑ A : HSec (torus l) p,
          (proj l p φ (permAction (Equiv.swap a b) A) - proj l p φ A) ^ 2 =
        (1 / 2 : ℝ) * ∑ j : Fin p, ∑ x : Tuple l p,
          if x j = toTorX a ∧ Function.Injective x ∧ Function.Injective (Function.update x j (toTorX b))
          then (φ (Function.update x j (toTorX b)) - φ x) ^ 2 else 0 := by
      rw [swap_edge_symm a b (proj l p φ)]
      refine congrArg ((1 / 2 : ℝ) * ·) ?_
      rw [← sum_inj_at_eq a (fun A => b ∉ A.1) (fun A => (proj l p φ (permAction (Equiv.swap a b) A) - proj l p φ A) ^ 2)]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : Function.Injective x
      · simp only [hx, ↓reduceDIte]
        by_cases hxa : x j = toTorX a
        · by_cases hy : Function.Injective (Function.update x j (toTorX b))
          · have hb : b ∉ (injImg ⟨x, hx⟩).1 := (hinj_upd_iff hab hxa hx).mp hy
            simp only [hxa, hy, hb, not_false_eq_true, and_self, ↓reduceIte]
            rw [← himg_upd_eq hab hxa hx hy,
              proj_apply_of_symm hsym ⟨Function.update x j (toTorX b), hy⟩,
              proj_apply_of_symm hsym ⟨x, hx⟩, ← mul_sub, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
            have hpos : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
            field_simp [hpos]
          · have hb : ¬ b ∉ (injImg ⟨x, hx⟩).1 := mt (hinj_upd_iff hab hxa hx).mpr hy
            simp only [hy, hb, and_false, ↓reduceIte]
        · simp only [hxa, false_and, ↓reduceIte]
      · simp only [hx, ↓reduceDIte, false_and, and_false, ↓reduceIte]
    rw [h1]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun x _ => ?_) (by norm_num)
    split_ifs with hc1 hc2 <;> [exact le_rfl; exact (hc2 hc1.1).elim; exact sq_nonneg _; exact le_rfl]
  rw [quad_HMat, H0_quad_edge_split, Finset.mul_sum]
  exact Finset.sum_le_sum fun ⟨a, r⟩ _ => hedge a r

/-- Orthogonal projection onto `KEuc (torus l) p`, its energy contraction, and its norm bound. -/
def topProj (l p : ℕ) : Vec (torus l) p →ₗ[ℝ] KEuc (torus l) p :=
  (KEuc (torus l) p).orthogonalProjectionOnto.toLinearMap

lemma quad_HMat_topProj_le (l p : ℕ) (v : Vec (torus l) p) :
    (∑ i : Fin (kDim (torus l) p), kEval (torus l) p i * ⟪kBasis (torus l) p i, topProj l p v⟫ ^ 2) ≤
      dotProduct v.ofLp (HMat (torus l) p *ᵥ v.ofLp) := by
  set w : KEuc (torus l) p := topProj l p v
  set z : Vec (torus l) p := v - w.1
  have hz_orth : z ∈ (KEuc (torus l) p)ᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hHw_mem : HEuc (torus l) p w.1 ∈ KEuc (torus l) p := HEuc_mem_KEuc (torus l) p w.2
  have hcross : ⟪HEuc (torus l) p w.1, z⟫ = 0 :=
    (Submodule.mem_orthogonal (KEuc (torus l) p) z).mp hz_orth _ hHw_mem
  have hcross2 : ⟪HEuc (torus l) p z, w.1⟫ = 0 := by
    rw [HEuc_isSymmetric (torus l) p z w.1, real_inner_comm]; exact hcross
  have hsplit : ⟪HEuc (torus l) p v, v⟫ = ⟪HEuc (torus l) p w.1, w.1⟫ + ⟪HEuc (torus l) p z, z⟫ := by
    have hv : v = w.1 + z := by dsimp [z]; abel
    conv_lhs => rw [hv]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hcross, hcross2]
    ring
  have hinner_eq : ∀ u : Vec (torus l) p, ⟪HEuc (torus l) p u, u⟫ = dotProduct u.ofLp (HMat (torus l) p *ᵥ u.ofLp) := by
    intro u
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, HEuc, HLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      toEuc_symm_apply, toEuc_ofLp, Matrix.toLin'_apply]
  have hHz_nn : 0 ≤ ⟪HEuc (torus l) p z, z⟫ := by
    rw [hinner_eq]; exact quad_HMat_nonneg z.ofLp
  have hHw_spec : ⟪HEuc (torus l) p w.1, w.1⟫ =
      ∑ i : Fin (kDim (torus l) p), kEval (torus l) p i * ⟪kBasis (torus l) p i, w⟫ ^ 2 := by
    have hw_exp : w = ∑ i : Fin (kDim (torus l) p), ⟪kBasis (torus l) p i, w⟫ • kBasis (torus l) p i :=
      ((kBasis (torus l) p).sum_repr' w).symm
    have hHw_exp : HK (torus l) p w =
        ∑ i : Fin (kDim (torus l) p), (kEval (torus l) p i * ⟪kBasis (torus l) p i, w⟫) • kBasis (torus l) p i := by
      conv_lhs => rw [hw_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      have heig : HK (torus l) p (kBasis (torus l) p i) = kEval (torus l) p i • kBasis (torus l) p i := by
        apply Subtype.ext; apply (toEuc (torus l) p).symm.injective
        exact HK_kBasis (torus l) p i
      rw [heig, smul_smul, mul_comm]
    change ⟪(HK (torus l) p w : Vec (torus l) p), (w : Vec (torus l) p)⟫ = _
    change ⟪HK (torus l) p w, w⟫ = _
    rw [hHw_exp, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsm := real_inner_smul_left (kBasis (torus l) p i) w (kEval (torus l) p i * ⟪kBasis (torus l) p i, w⟫)
    linarith
  rw [← hinner_eq v, hsplit, hHw_spec]; linarith

lemma norm_sq_topProj_ge {l p : ℕ} (hp : 2 * p ≤ V (torus l) / 2) (v : F0Euc l p) :
    ‖v‖ ^ 2 - (1 + 2 * (p : ℝ)) * (∑ x : Tuple l p, if Function.Injective x then 0 else (v.1.ofLp x) ^ 2) ≤
      ‖topProj l p (toEuc (torus l) p (proj l p v.1.ofLp))‖ ^ 2 := by
  have hsym := (F0Euc_perm_ann0 l p v).1
  have hann := (F0Euc_perm_ann0 l p v).2
  set ψ : HSec (torus l) p → ℝ := proj l p v.1.ofLp
  set u : Vec (torus l) p := toEuc (torus l) p ψ
  set u_top : KEuc (torus l) p := topProj l p u
  set u_perp : Vec (torus l) p := u - u_top.1
  have hpyth : ‖u‖ ^ 2 = ‖u_top‖ ^ 2 + ‖u_perp‖ ^ 2 := by
    have horth : ⟪u_top.1, u_perp⟫ = 0 :=
      (Submodule.mem_orthogonal (KEuc (torus l) p) u_perp).mp
        (Submodule.sub_starProjection_mem_orthogonal u) _ u_top.2
    have hu : u = u_top.1 + u_perp := by dsimp [u_perp]; abel
    have h1 := norm_add_sq_real u_top.1 u_perp
    rw [← hu, horth] at h1
    change ‖u‖ ^ 2 = ‖u_top.1‖ ^ 2 + ‖u_perp‖ ^ 2
    linarith
  have hdiff_v : ‖v‖ ^ 2 - ‖u‖ ^ 2 =
      ∑ x : Tuple l p, if Function.Injective x then 0 else (v.1.ofLp x) ^ 2 := by
    change ‖v.1‖ ^ 2 - ‖u‖ ^ 2 = _
    rw [eucP_norm_sq_eq_dot, euc_norm_sq_eq_dot, toEuc_ofLp]
    exact norm_sq_sub_proj_of_symm hsym
  cases p with
  | zero =>
    have hperp0 : u_perp = 0 := by
      have htop : KEuc (torus l) 0 = ⊤ := by
        rw [eq_top_iff]; intro w _; exact ⟨w.ofLp, Submodule.mem_top, rfl⟩
      have horth : u_perp ∈ (KEuc (torus l) 0)ᗮ := Submodule.sub_starProjection_mem_orthogonal u
      rw [htop, Submodule.top_orthogonal_eq_bot] at horth
      exact horth
    rw [hperp0, norm_zero, zero_pow two_ne_zero, add_zero] at hpyth
    have hnn : 0 ≤ ∑ x : Tuple l 0, if Function.Injective x then 0 else (v.1.ofLp x) ^ 2 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    simp only [Nat.cast_zero, mul_zero, add_zero, one_mul]
    linarith
  | succ q =>
    have hq_le : 2 * (q + 1) ≤ V (torus l) := by omega
    -- Show `u_perp.ofLp ∈ LinearMap.range (Sm (torus l) q)` because `(ker Sp)ᗮ = range Sm`!
    have hperp_mem : u_perp.ofLp ∈ LinearMap.range (Sm (torus l) q) := by
      -- Let `R_E := (LinearMap.range (Sm (torus l) q)).map (toEuc (torus l) (q + 1)).toLinearMap`.
      -- Since `Sp` and `Sm` are adjoints, `R_Eᗮ = KEuc (torus l) (q + 1)`, so `(KEuc)ᗮ = R_E`!
      let R_E : Submodule ℝ (Vec (torus l) (q + 1)) :=
        (LinearMap.range (Sm (torus l) q)).map (toEuc (torus l) (q + 1)).toLinearMap
      have hRE_orth : R_Eᗮ = KEuc (torus l) (q + 1) := by
        ext w
        simp only [Submodule.mem_orthogonal, R_E, Submodule.mem_map, LinearMap.mem_range,
          LinearEquiv.coe_toLinearMap, KEuc, KSub, LinearMap.mem_ker]
        constructor
        · intro hw
          refine ⟨w.ofLp, ?_, rfl⟩
          ext B
          have := hw (toEuc (torus l) (q + 1) (Sm (torus l) q (Pi.single B 1)))
            ⟨Sm (torus l) q (Pi.single B 1), ⟨Pi.single B 1, rfl⟩, rfl⟩
          rw [EuclideanSpace.inner_eq_star_dotProduct] at this
          simp only [star_trivial, toEuc_ofLp] at this
          rw [← Sp_Sm_adjoint] at this
          simpa [dotProduct, Pi.single_apply] using this
        · rintro ⟨χ, hχ, rfl⟩ _ ⟨_, ⟨φ, rfl⟩, rfl⟩
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [star_trivial, toEuc_ofLp]
          rw [← Sp_Sm_adjoint, hχ, zero_dotProduct]
      have hu_in_RE : u_perp ∈ R_E := by
        have horth : u_perp ∈ (KEuc (torus l) (q + 1))ᗮ := Submodule.sub_starProjection_mem_orthogonal u
        rw [← hRE_orth, Submodule.orthogonal_orthogonal] at horth
        exact horth
      rcases hu_in_RE with ⟨χ, hχ, hEq⟩
      have : u_perp.ofLp = χ := congr_arg WithLp.ofLp hEq.symm
      rwa [this]
    have hker : Sp (torus l) q (ψ - u_perp.ofLp) = 0 := by
      have hsub : ψ - u_perp.ofLp = u_top.1.ofLp := by
        ext A; change ψ A - (ψ A - u_top.1.ofLp A) = u_top.1.ofLp A; ring
      rw [hsub]
      rcases u_top.2 with ⟨χ, hχ, hEq⟩
      have : u_top.1.ofLp = χ := congr_arg WithLp.ofLp hEq.symm
      rw [this]; exact hχ
    have hperp_bd := norm_sq_proj_perp_le hq_le ψ u_perp.ofLp hperp_mem hker
    -- Bound `dotProduct (Sp ψ) (Sp ψ) ≤ (q + 1) * V * ∑_{¬ Inj x} (v x)²`!
    have hSp_bd : dotProduct (Sp (torus l) q ψ) (Sp (torus l) q ψ) ≤
        ((q + 1 : ℕ) : ℝ) * (V (torus l) : ℝ) *
          ∑ x : Tuple l (q + 1), if Function.Injective x then 0 else (v.1.ofLp x) ^ 2 := by
      rw [← emb_isometry l q (Sp (torus l) q ψ)]
      have hann_eq : ann0 l q (emb l (q + 1) ψ - v.1.ofLp) =
          (Real.sqrt ((q + 1 : ℕ) : ℝ))⁻¹ • emb l q (Sp (torus l) q ψ) := by
        rw [map_sub, ann0_emb, hann q rfl, sub_zero]
      have hsq : dotProduct (ann0 l q (emb l (q + 1) ψ - v.1.ofLp)) (ann0 l q (emb l (q + 1) ψ - v.1.ofLp)) =
          (((q + 1 : ℕ) : ℝ))⁻¹ * dotProduct (emb l q (Sp (torus l) q ψ)) (emb l q (Sp (torus l) q ψ)) := by
        rw [hann_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
          ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      have hle := norm_sq_ann0_le l q (emb l (q + 1) ψ - v.1.ofLp)
      rw [hsq] at hle
      have hdiff_g : dotProduct (emb l (q + 1) ψ - v.1.ofLp) (emb l (q + 1) ψ - v.1.ofLp) =
          ∑ x : Tuple l (q + 1), if Function.Injective x then 0 else (v.1.ofLp x) ^ 2 := by
        unfold dotProduct
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Pi.sub_apply]
        dsimp only [ψ]
        rw [emb_proj_of_symm hsym x]
        split_ifs <;> ring
      rw [hdiff_g] at hle
      have hqpos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos q)
      have := mul_le_mul_of_nonneg_left hle hqpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hqpos.ne', one_mul] at this
      linarith
    have hV_half : (V (torus l) : ℝ) / 2 ≤ (V (torus l) : ℝ) - 2 * (q : ℝ) := by
      have : 2 * (q + 1) * 2 ≤ V (torus l) := by omega
      have hcast : (2 * ((q : ℝ) + 1)) * 2 ≤ (V (torus l) : ℝ) := by exact_mod_cast this
      linarith
    have hVpos : (0 : ℝ) < (V (torus l) : ℝ) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
    have hperp_sq : ‖u_perp‖ ^ 2 ≤
        2 * ((q + 1 : ℕ) : ℝ) *
          ∑ x : Tuple l (q + 1), if Function.Injective x then 0 else (v.1.ofLp x) ^ 2 := by
      rw [euc_norm_sq_eq_dot]
      have h1 : ((V (torus l) : ℝ) / 2) * dotProduct u_perp.ofLp u_perp.ofLp ≤
          ((q + 1 : ℕ) : ℝ) * (V (torus l) : ℝ) *
            ∑ x : Tuple l (q + 1), if Function.Injective x then 0 else (v.1.ofLp x) ^ 2 := by
        calc ((V (torus l) : ℝ) / 2) * dotProduct u_perp.ofLp u_perp.ofLp
            ≤ ((V (torus l) : ℝ) - 2 * (q : ℝ)) * dotProduct u_perp.ofLp u_perp.ofLp :=
              mul_le_mul_of_nonneg_right hV_half (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
          _ ≤ dotProduct (Sp (torus l) q ψ) (Sp (torus l) q ψ) := hperp_bd
          _ ≤ _ := hSp_bd
      nlinarith
    linarith

/-! ### Part 4: Sector trace upper & lower bounds `W` vs `W0` -/

/-- Upper bound on physical sector trace `W` in terms of free `W0` plus high-energy physical tail. -/
theorem W_le_exp_mul_W0_plus_tail {l p : ℕ} {t L : ℝ} (ht : 0 < t) (hL : 1 ≤ L)
    (hp : 2 * p ≤ V (torus l)) :
    let u := t / R l ^ 2
    let η : ℝ := 10 ^ 12 * (p : ℝ) ^ 2 * L ^ ((3 : ℝ) / 2) / R l
    W (torus l) t p ≤
      Real.exp (u * η) * W0 l t p +
        Real.exp (-(u * L) / 2) * topZ (torus l) (t / 2) 0 := by
  intro u η
  have hRpos : 0 < R l := R_pos l
  have hR2pos : 0 < R l ^ 2 := pow_pos hRpos 2
  have hu : 0 < u := div_pos ht hR2pos
  have hVpos : 0 < (V (torus l) : ℝ) := by rw [V_eq_R_pow]; exact pow_pos hRpos 3
  rw [W_eq_sum_kEval (torus l) p hp t]
  set S : Finset (Fin (kDim (torus l) p)) :=
    Finset.univ.filter fun i => R l ^ 2 * kEval (torus l) p i ≤ L
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => R l ^ 2 * kEval (torus l) p i ≤ L)]
  -- Low-energy part via Courant-Fischer + `NearDensity.phys_near_density`!
  have hlow : (∑ i ∈ S, Real.exp (-t * kEval (torus l) p i)) ≤ Real.exp (u * η) * W0 l t p := by
    let T : KEuc (torus l) p →ₗ[ℝ] F0Euc l p :=
      { toFun := fun v => ⟨toEucP l p (emb l p v.1.ofLp), emb_mem_F0Euc l p v⟩
        map_add' := fun v w => by apply Subtype.ext; apply (toEucP l p).symm.injective; simp [map_add]
        map_smul' := fun c v => by apply Subtype.ext; apply (toEucP l p).symm.injective; simp [map_smul] }
    have hCF := courant_fischer_trace_le (kBasis (torus l) p) (fun i => R l ^ 2 * kEval (torus l) p i)
      (symBasis l p) (fun n => R l ^ 2 * occEn l p n) S T
      (L := L) (δ := 0) (η := η) (u := u) le_rfl (by norm_num) hu.le
      (fun n => mul_nonneg hR2pos.le (occEn_nonneg l p n))
      (fun i hi => ⟨mul_nonneg hR2pos.le (kEval_nonneg _ _ _), (Finset.mem_filter.mp hi).2⟩)
      (fun v _ => by
        rw [sub_zero, one_mul]
        change ‖v.1‖ ^ 2 ≤ ‖toEucP l p (emb l p v.1.ofLp)‖ ^ 2
        rw [euc_norm_sq_eq_dot, eucP_norm_sq_eq_dot, toEucP_ofLp, emb_isometry])
      (fun v hv => by
        -- Show `R² * H0_quad (emb v) ≤ R² * ⟨v, HMat v⟩ + η * ‖v‖²`!
        have hLHS : (∑ n : Occ l p, R l ^ 2 * occEn l p n * ⟪symBasis l p n, T v⟫ ^ 2) =
            R l ^ 2 * H0_quad l p (emb l p v.1.ofLp) := by
          have hTv : (T v).1.ofLp = emb l p v.1.ofLp := toEucP_ofLp (emb l p v.1.ofLp)
          rw [← hTv, H0_quad_F0Euc l p (T v), Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by ring
        have hRHS : (∑ i : Fin (kDim (torus l) p), R l ^ 2 * kEval (torus l) p i * ⟪kBasis (torus l) p i, v⟫ ^ 2) =
            R l ^ 2 * dotProduct v.1.ofLp (HMat (torus l) p *ᵥ v.1.ofLp) := by
          have hv_exp : v = ∑ i : Fin (kDim (torus l) p), ⟪kBasis (torus l) p i, v⟫ • kBasis (torus l) p i :=
            ((kBasis (torus l) p).sum_repr' v).symm
          have hHv : HK (torus l) p v =
              ∑ i : Fin (kDim (torus l) p), (kEval (torus l) p i * ⟪kBasis (torus l) p i, v⟫) • kBasis (torus l) p i := by
            conv_lhs => rw [hv_exp]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul]
            have heig : HK (torus l) p (kBasis (torus l) p i) = kEval (torus l) p i • kBasis (torus l) p i := by
              apply Subtype.ext; apply (toEuc (torus l) p).symm.injective; exact HK_kBasis _ _ _
            rw [heig, smul_smul, mul_comm]
          have hdot : dotProduct v.1.ofLp (HMat (torus l) p *ᵥ v.1.ofLp) = ⟪HK (torus l) p v, v⟫ := by
            change _ = ⟪HEuc (torus l) p v.1, v.1⟫
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp only [star_trivial, HEuc, HLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              toEuc_symm_apply, toEuc_ofLp, Matrix.toLin'_apply]
          rw [hdot, hHv, sum_inner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsm := real_inner_smul_left (kBasis (torus l) p i) v (kEval (torus l) p i * ⟪kBasis (torus l) p i, v⟫)
          rw [hsm]; ring
        rw [hLHS, hRHS, H0_quad_emb, mul_add]
        have hspec : ∀ i : HSec (torus l) p,
            L < R l ^ 2 * (HMat_isHermitian (torus l) p).eigenvalues i →
            dotProduct ((HMat_isHermitian (torus l) p).eigenvectorBasis i).ofLp v.1.ofLp = 0 := by
          intro i hi
          -- Any eigenvector of `HMat` with eigenvalue `μ > L / R²` is orthogonal to `kBasis j` for `j ∈ S`!
          refine Submodule.span_induction ?_ (by simp)
            (fun a b _ _ ha hb => by change dotProduct _ (a.1.ofLp + b.1.ofLp) = 0; rw [dotProduct_add, ha, hb, add_zero])
            (fun c a _ ha => by change dotProduct _ (c • a.1.ofLp) = 0; rw [dotProduct_smul, ha, smul_zero]) hv
          rintro _ ⟨j, hj, rfl⟩
          have hjle : R l ^ 2 * kEval (torus l) p j ≤ L := (Finset.mem_filter.mp hj).2
          set e_i : HSec (torus l) p → ℝ := ((HMat_isHermitian (torus l) p).eigenvectorBasis i).ofLp
          set μ : ℝ := (HMat_isHermitian (torus l) p).eigenvalues i
          have hμ_ne : μ ≠ kEval (torus l) p j := fun hEq => by rw [hEq] at hi; linarith
          have hHe : HMat (torus l) p *ᵥ e_i = μ • e_i :=
            (HMat_isHermitian (torus l) p).mulVec_eigenvectorBasis i
          have hHj : HMat (torus l) p *ᵥ (kBasis (torus l) p j).1.ofLp =
              kEval (torus l) p j • (kBasis (torus l) p j).1.ofLp := HK_kBasis _ _ _
          have hsym_H : dotProduct (HMat (torus l) p *ᵥ e_i) (kBasis (torus l) p j).1.ofLp =
              dotProduct e_i (HMat (torus l) p *ᵥ (kBasis (torus l) p j).1.ofLp) := by
            have hT : (HMat (torus l) p)ᵀ = HMat (torus l) p := by
              ext A B
              simpa [Matrix.conjTranspose_apply, star_trivial] using
                congr_fun (congr_fun (HMat_isHermitian (torus l) p).eq A) B
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
          rw [hHe, hHj, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hsym_H
          have hmul0 : (μ - kEval (torus l) p j) * dotProduct e_i (kBasis (torus l) p j).1.ofLp = 0 := by linarith
          exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hμ_ne)
        have hnear := phys_near_density l p hL v.1.ofLp hspec
        have hmul_R2 : R l ^ 2 * ((10 ^ 12 * (p : ℝ) ^ 2 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) *
            dotProduct v.1.ofLp v.1.ofLp) = η * ‖v‖ ^ 2 := by
          change _ = η * ‖v.1‖ ^ 2
          rw [euc_norm_sq_eq_dot, V_eq_R_pow]
          dsimp [η]; field_simp [hRpos.ne']
        have hle := mul_le_mul_of_nonneg_left hnear hR2pos.le
        rw [hmul_R2] at hle
        linarith)
    have hCF' : (∑ i ∈ S, Real.exp (-t * kEval (torus l) p i)) ≤
        Real.exp (u * η) * ∑ n : Occ l p, Real.exp (-t * occEn l p n) := by
      have heq_u : ∀ x : ℝ, -u * (R l ^ 2 * x) = -t * x := fun x => by
        dsimp [u]; field_simp [hRpos.ne']
      simp_rw [heq_u, zero_mul, add_zero, sub_zero, div_one] at hCF
      exact hCF
    rwa [sum_exp_occEn_eq_W0] at hCF'
  -- High-energy tail bounded by `exp(-u L / 2) * W(t/2, p) ≤ exp(-u L / 2) * topZ(t/2, 0)`.
  have htail : (∑ i ∈ Finset.univ.filter (fun i => ¬ R l ^ 2 * kEval (torus l) p i ≤ L),
      Real.exp (-t * kEval (torus l) p i)) ≤
      Real.exp (-(u * L) / 2) * topZ (torus l) (t / 2) 0 := by
    have h1 : (∑ i ∈ Finset.univ.filter (fun i => ¬ R l ^ 2 * kEval (torus l) p i ≤ L),
        Real.exp (-t * kEval (torus l) p i)) ≤
        Real.exp (-(u * L) / 2) * W (torus l) (t / 2) p := by
      rw [W_eq_sum_kEval (torus l) p hp (t / 2), Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun i hi => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      have hgt : L < R l ^ 2 * kEval (torus l) p i := lt_of_not_ge (Finset.mem_filter.mp hi).2
      rw [← Real.exp_add, Real.exp_le_exp]
      have htu : t * kEval (torus l) p i = u * (R l ^ 2 * kEval (torus l) p i) := by
        dsimp [u]; field_simp [hRpos.ne']
      have hmul : u * L < u * (R l ^ 2 * kEval (torus l) p i) := mul_lt_mul_of_pos_left hgt hu
      linarith
    have h2 : W (torus l) (t / 2) p ≤ topZ (torus l) (t / 2) 0 := by
      unfold topZ
      have hp_mem : p ∈ Finset.range (V (torus l) / 2 + 1) := Finset.mem_range.mpr (by omega)
      have hterm : Real.exp (-(0 : ℝ) * (p : ℝ)) * W (torus l) (t / 2) p = W (torus l) (t / 2) p := by simp
      rw [← hterm]
      exact Finset.single_le_sum (f := fun q : ℕ => Real.exp (-(0 : ℝ) * (q : ℝ)) * W (torus l) (t / 2) q)
        (fun q hq => mul_nonneg (Real.exp_pos _).le (W_pos (by rw [Finset.mem_range] at hq; omega) _).le)
        hp_mem
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  linarith

/-- Lower bound on physical sector trace `W` in terms of free `W0` minus high-energy free tail. -/
theorem W0_sub_tail_le_exp_mul_W {l p : ℕ} {t L : ℝ} (ht : 0 < t) (hL : 1 ≤ L)
    (hp : 2 * p ≤ V (torus l) / 2)
    (hδ1 : (1 + 2 * (p : ℝ)) * (27 * (p : ℝ) ^ 2 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) < 1) :
    let u := t / R l ^ 2
    let δ : ℝ := (1 + 2 * (p : ℝ)) * (27 * (p : ℝ) ^ 2 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ))
    W0 l t p - Real.exp (-(u * L) / 2) * Zstar l (t / 2) ≤
      Real.exp (u * (δ * L / (1 - δ))) * W (torus l) t p := by
  intro u δ
  have hRpos : 0 < R l := R_pos l
  have hR2pos : 0 < R l ^ 2 := pow_pos hRpos 2
  have hu : 0 < u := div_pos ht hR2pos
  have hVpos : 0 < (V (torus l) : ℝ) := by rw [V_eq_R_pow]; exact pow_pos hRpos 3
  have hp2 : 2 * p ≤ V (torus l) := by omega
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  rw [← sum_exp_occEn_eq_W0 l p t, W_eq_sum_kEval (torus l) p hp2 t]
  set S : Finset (Occ l p) := Finset.univ.filter fun n => R l ^ 2 * occEn l p n ≤ L
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun n => R l ^ 2 * occEn l p n ≤ L)]
  -- Low-energy part via Courant-Fischer + `TorFourier.free_collision_bound`!
  have hlow : (∑ n ∈ S, Real.exp (-t * occEn l p n)) ≤
      Real.exp (u * (δ * L / (1 - δ))) * ∑ i : Fin (kDim (torus l) p), Real.exp (-t * kEval (torus l) p i) := by
    let T : F0Euc l p →ₗ[ℝ] KEuc (torus l) p :=
      (topProj l p) ∘ₗ (toEuc (torus l) p).toLinearMap ∘ₗ (proj l p) ∘ₗ (toEucP l p).symm.toLinearMap ∘ₗ (F0Euc l p).subtype
    have hCF := courant_fischer_trace_le (symBasis l p) (fun n => R l ^ 2 * occEn l p n)
      (kBasis (torus l) p) (fun i => R l ^ 2 * kEval (torus l) p i) S T
      (L := L) (δ := δ) (η := 0) (u := u) hδ0 hδ1 hu.le
      (fun i => mul_nonneg hR2pos.le (kEval_nonneg _ _ _))
      (fun n hn => ⟨mul_nonneg hR2pos.le (occEn_nonneg l p n), (Finset.mem_filter.mp hn).2⟩)
      (fun v hv => by
        have hspec := cHatP_eq_zero_of_mem_low_span l p L v hv
        have hcoll := free_collision_bound l p hL v.1.ofLp hspec
        have htop := norm_sq_topProj_ge hp v
        have hv_sq : ∑ x : Tuple l p, (v.1.ofLp x) ^ 2 = ‖v‖ ^ 2 := by
          change _ = ‖v.1‖ ^ 2; rw [eucP_norm_sq_eq_dot]; simp [dotProduct, sq]
        rw [hv_sq] at hcoll
        have hmul : (1 + 2 * (p : ℝ)) * (∑ x : Tuple l p, if Function.Injective x then 0 else (v.1.ofLp x) ^ 2) ≤
            δ * ‖v‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hcoll (by positivity : 0 ≤ 1 + 2 * (p : ℝ))
          simpa [δ, mul_assoc] using this
        change (1 - δ) * ‖v‖ ^ 2 ≤ ‖topProj l p (toEuc (torus l) p (proj l p v.1.ofLp))‖ ^ 2
        linarith)
      (fun v _ => by
        rw [zero_mul, add_zero]
        have hsym := (F0Euc_perm_ann0 l p v).1
        have hLHS : (∑ i : Fin (kDim (torus l) p), R l ^ 2 * kEval (torus l) p i * ⟪kBasis (torus l) p i, T v⟫ ^ 2) =
            R l ^ 2 * ∑ i : Fin (kDim (torus l) p), kEval (torus l) p i *
              ⟪kBasis (torus l) p i, topProj l p (toEuc (torus l) p (proj l p v.1.ofLp))⟫ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by dsimp [T]; ring
        have hRHS : (∑ n : Occ l p, R l ^ 2 * occEn l p n * ⟪symBasis l p n, v⟫ ^ 2) =
            R l ^ 2 * H0_quad l p v.1.ofLp := by
          rw [H0_quad_F0Euc l p v, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
        rw [hLHS, hRHS]
        refine mul_le_mul_of_nonneg_left ?_ hR2pos.le
        exact (quad_HMat_topProj_le l p (toEuc (torus l) p (proj l p v.1.ofLp))).trans
          (quad_HMat_proj_le hsym))
    have heq_u : ∀ x : ℝ, -u * (R l ^ 2 * x) = -t * x := fun x => by
      dsimp [u]; field_simp [hRpos.ne']
    simp_rw [heq_u, zero_add] at hCF
    exact hCF
  -- High-energy free tail bounded by `exp(-u L / 2) * W0(t/2, p) ≤ exp(-u L / 2) * Zstar(t/2)`.
  have htail : (∑ n ∈ Finset.univ.filter (fun n => ¬ R l ^ 2 * occEn l p n ≤ L),
      Real.exp (-t * occEn l p n)) ≤ Real.exp (-(u * L) / 2) * Zstar l (t / 2) := by
    have h1 : (∑ n ∈ Finset.univ.filter (fun n => ¬ R l ^ 2 * occEn l p n ≤ L),
        Real.exp (-t * occEn l p n)) ≤ Real.exp (-(u * L) / 2) * W0 l (t / 2) p := by
      rw [← sum_exp_occEn_eq_W0 l p (t / 2), Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun n hn => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      have hgt : L < R l ^ 2 * occEn l p n := lt_of_not_ge (Finset.mem_filter.mp hn).2
      rw [← Real.exp_add, Real.exp_le_exp]
      have htu : t * occEn l p n = u * (R l ^ 2 * occEn l p n) := by
        dsimp [u]; field_simp [hRpos.ne']
      have hmul : u * L < u * (R l ^ 2 * occEn l p n) := mul_lt_mul_of_pos_left hgt hu
      linarith
    have h2 : W0 l (t / 2) p ≤ Zstar l (t / 2) := by
      have hsum := hasSum_p0_one (l := l) (show 0 < t / 2 by positivity)
      have hp_le : p0 l (t / 2) p ≤ 1 := by
        have h1' := hsum.summable.sum_le_tsum ({p} : Finset ℕ) (fun k _ => (p0_pos (by positivity) k).le)
        rw [Finset.sum_singleton, hsum.tsum_eq] at h1'
        exact h1'
      have hZ := Zstar_pos (l := l) (show 0 < t / 2 by positivity)
      exact (div_le_one hZ).mp hp_le
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  linarith

end
end Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit
