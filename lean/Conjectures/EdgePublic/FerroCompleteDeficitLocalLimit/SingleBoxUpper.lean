import Mathlib

namespace Conjectures.EdgePublic.FerroSingleDeficitEntropy

noncomputable section

open Finset
open scoped Classical

section Modes
variable {ι : Type*} {X : ι → Type*} [Fintype ι]

/-- Coordinate products work for both a rectangular grid and its labelled powers. -/
def tMode (φ : ∀ i, X i → X i → ℝ) (k x : ∀ i, X i) : ℝ :=
  ∏ i, φ i (k i) (x i)

variable [DecidableEq ι] [∀ i, Fintype (X i)]

def tLap (H : ∀ i, X i → X i → ℝ) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) : ℝ :=
  ∑ i, ∑ y : X i, H i (x i) y * f (Function.update x i y)

lemma tMode_orth [∀ i, DecidableEq (X i)] (φ : ∀ i, X i → X i → ℝ)
    (ho : ∀ i a b, ∑ x, φ i a x * φ i b x = if a = b then 1 else 0)
    (k j : ∀ i, X i) :
    ∑ x, tMode φ k x * tMode φ j x = if k = j then 1 else 0 := by
  simp only [tMode, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => φ i (k i) x * φ i (j i) x)]
  simp only [ho, Fintype.prod_boole, funext_iff]

omit [∀ i, Fintype (X i)] in
lemma tMode_update (φ : ∀ i, X i → X i → ℝ) (k x : ∀ i, X i) (i : ι) (y : X i) :
    tMode φ k (Function.update x i y) =
      φ i (k i) y * ∏ j ∈ univ.erase i, φ j (k j) (x j) := by
  unfold tMode
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma tMode_eigen (φ H : ∀ i, X i → X i → ℝ) (e : ∀ i, X i → ℝ)
    (he : ∀ i k x, (∑ y, H i x y * φ i k y) = e i k * φ i k x)
    (k x : ∀ i, X i) :
    tLap H (tMode φ k) x = (∑ i, e i (k i)) * tMode φ k x := by
  rw [tLap, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [tMode_update, ← mul_assoc, ← sum_mul, he]
  rw [mul_assoc, mul_prod_erase _ (fun j => φ j (k j) (x j)) (mem_univ i)]
  rfl

omit [∀ i, Fintype (X i)] [DecidableEq ι] in
lemma tMode_abs_le (φ : ∀ i, X i → X i → ℝ) (A : ι → ℝ)
    (ha : ∀ i k x, |φ i k x| ≤ A i) (k x : ∀ i, X i) :
    |tMode φ k x| ≤ ∏ i, A i := by
  rw [tMode, Finset.abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ha i _ _

omit [∀ i, Fintype (X i)] in
lemma tMode_diff_le (φ : ∀ i, X i → X i → ℝ) (A : ι → ℝ)
    (ha : ∀ i k x, |φ i k x| ≤ A i) (k x : ∀ i, X i) (i : ι) (y : X i)
    (d : ℝ) (hd : |φ i (k i) (x i) - φ i (k i) y| ≤ d) :
    |tMode φ k x - tMode φ k (Function.update x i y)| ≤
      d * ∏ j ∈ univ.erase i, A j := by
  have eq : tMode φ k x = φ i (k i) (x i) * ∏ j ∈ univ.erase i, φ j (k j) (x j) :=
    (mul_prod_erase _ (fun j => φ j (k j) (x j)) (mem_univ i)).symm
  rw [eq, tMode_update, ← sub_mul, abs_mul, Finset.abs_prod]
  exact mul_le_mul hd
    (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ha j _ _)
    (prod_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans hd)

end Modes

section Fourier
variable {B : Type*} [Fintype B] [DecidableEq B]

def coeff (φ : B → B → ℝ) (f : B → ℝ) (k : B) : ℝ := ∑ x, φ k x * f x

variable (φ : B → B → ℝ)
  (ho : ∀ k j, ∑ x, φ k x * φ j x = if k = j then 1 else 0)
include ho

lemma modes_complete (x y : B) :
    ∑ k, φ k x * φ k y = if x = y then 1 else 0 := by
  let A : Matrix B B ℝ := Matrix.of φ
  have hA : A * A.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact ho i j
  have h := congrArg (fun T : Matrix B B ℝ => T x y) (mul_eq_one_comm.mp hA)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, A, Matrix.of_apply] using h

lemma modes_expand (f : B → ℝ) (x : B) : ∑ k, coeff φ f k * φ k x = f x := by
  simp only [coeff, sum_mul]
  rw [sum_comm]
  simp_rw [show ∀ (y k : B), φ k y * f y * φ k x = φ k y * φ k x * f y by
    intros; ring, ← sum_mul, modes_complete φ ho]
  simp

lemma modes_parseval (f g : B → ℝ) :
    ∑ k, coeff φ f k * coeff φ g k = ∑ x, f x * g x := by
  conv_lhs =>
    arg 2; ext k; arg 2; unfold coeff
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc, ← sum_mul, modes_expand φ ho]

end Fourier


section Distinct
variable {B : Type*} [DecidableEq B] {p : ℕ}

abbrev ParticleSet (B : Type*) (p : ℕ) := {A : Finset B // A.card = p}
abbrev Distinct (B : Type*) (p : ℕ) := {x : Fin p → B // Function.Injective x}

def occupied (x : Distinct B p) : ParticleSet B p :=
  ⟨univ.image x.val, by rw [card_image_of_injective _ x.property, card_univ, Fintype.card_fin]⟩

lemma mem_occupied (x : Distinct B p) (a : B) : a ∈ (occupied x).val ↔ ∃ r, x.val r = a := by
  simp [occupied]

def permuteSet (σ : Equiv.Perm B) (A : ParticleSet B p) : ParticleSet B p :=
  ⟨A.val.image σ, by rw [card_image_of_injective _ σ.injective, A.property]⟩

lemma occupied_perm (σ : Equiv.Perm B) (x : Distinct B p) :
    occupied ⟨σ ∘ x.val, σ.injective.comp x.property⟩ = permuteSet σ (occupied x) := by
  apply Subtype.ext
  change univ.image (σ ∘ x.val) = (univ.image x.val).image σ
  rw [image_image]

/-- Label the particles and extend by zero on diagonals. -/
def labelled (ψ : ParticleSet B p → ℝ) (x : Fin p → B) : ℝ :=
  if hx : Function.Injective x then ψ (occupied ⟨x, hx⟩) / Real.sqrt p.factorial else 0

lemma labelled_apply (ψ : ParticleSet B p → ℝ) (x : Distinct B p) :
    labelled ψ x.val = ψ (occupied x) / Real.sqrt p.factorial :=
  dite_eq_left x.property

lemma labelled_symm (ψ : ParticleSet B p → ℝ) (x : Fin p → B) (τ : Equiv.Perm (Fin p)) :
    labelled ψ (x ∘ τ) = labelled ψ x := by
  by_cases hx : Function.Injective x
  · have ht := hx.comp τ.injective
    have e : occupied ⟨x ∘ τ, ht⟩ = occupied ⟨x, hx⟩ := by
      apply Subtype.ext
      ext a
      simp only [mem_occupied, Function.comp_apply]
      exact (τ.surjective.exists (p := fun r => x r = a)).symm
    rw [labelled, labelled, dite_eq_left hx, dite_eq_left ht, e]
  · have ht : ¬Function.Injective (x ∘ τ) := by
      intro h
      exact hx (by simpa [Function.comp_assoc] using h.comp τ.symm.injective)
    simp only [labelled, dite_eq_right hx, dite_eq_right ht]

variable [Fintype B]

lemma occupied_fibre (A : ParticleSet B p) :
    Fintype.card {x : Distinct B p // occupied x = A} = p.factorial := by
  let f : {x : Distinct B p // occupied x = A} → (Fin p ↪ A.val) := fun x =>
    ⟨fun i => ⟨x.val.val i, by
      have hm : x.val.val i ∈ (occupied x.val).val := (mem_occupied _ _).mpr ⟨i, rfl⟩
      rw [x.property] at hm
      exact hm⟩, fun _ _ h => x.val.property (congrArg Subtype.val h)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext <| Subtype.ext <| funext fun i =>
        congrArg Subtype.val (DFunLike.congr_fun h i)
    · intro y
      let x : Distinct B p :=
        ⟨fun i => (y i).val, fun _ _ h => y.injective (Subtype.ext h)⟩
      have he : occupied x = A := by
        apply Subtype.ext
        refine eq_of_subset_of_card_le ?_ (by rw [(occupied x).property, A.property])
        intro a ha
        obtain ⟨i, rfl⟩ := (mem_occupied x _).mp ha
        exact (y i).property
      exact ⟨⟨x, he⟩, by ext i; rfl⟩
  rw [Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_embedding_eq,
    Fintype.card_coe, A.property, Fintype.card_fin, Nat.descFactorial_self]

lemma occupied_sum (g : ParticleSet B p → ℝ) :
    ∑ x : Distinct B p, g (occupied x) = p.factorial * ∑ A, g A := by
  rw [← Fintype.sum_fiberwise' occupied g]
  simp [occupied_fibre, mul_sum]

lemma labelled_orth (ψ χ : ParticleSet B p → ℝ) :
    ∑ x, labelled ψ x * labelled χ x = ∑ A, ψ A * χ A := by
  have hp : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => Function.Injective x)]
  have hz : ∑ x : {x : Fin p → B // ¬Function.Injective x},
      labelled ψ x.val * labelled χ x.val = 0 := by
    exact sum_eq_zero fun x _ => by simp [labelled, x.property]
  rw [hz, add_zero]
  change ∑ x : Distinct B p, labelled ψ x.val * labelled χ x.val = _
  simp_rw [labelled_apply, div_mul_div_comm, Real.mul_self_sqrt hp.le, ← sum_div]
  rw [occupied_sum (fun A => ψ A * χ A), mul_div_cancel_left₀ _ hp.ne']

end Distinct


section Restriction
variable {B : Type*} [DecidableEq B] {p : ℕ}

/-- A choice of labelling. The restricted value below is independent of this
    choice for symmetric wave functions. -/
def enumeration (A : ParticleSet B p) : Fin p ≃ A.val :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, A.property])

def restrictSym (v : (Fin p → B) → ℝ) (A : ParticleSet B p) : ℝ :=
  Real.sqrt p.factorial * v (fun i => (enumeration A i).val)

lemma enumeration_perm (x : Distinct B p) :
    ∃ τ : Equiv.Perm (Fin p), (fun i => (enumeration (occupied x) i).val) = x.val ∘ τ := by
  let f : Fin p → (occupied x).val :=
    fun i => ⟨x.val i, (mem_occupied x _).mpr ⟨i, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h => x.property (congrArg Subtype.val h)
    · intro b
      obtain ⟨i, hi⟩ := (mem_occupied x _).mp b.property
      exact ⟨i, Subtype.ext hi⟩
  let e := Equiv.ofBijective f hf
  refine ⟨(enumeration (occupied x)).trans e.symm, ?_⟩
  ext i
  exact congrArg Subtype.val (e.apply_symm_apply (enumeration (occupied x) i)).symm

lemma labelled_restrictSym (v : (Fin p → B) → ℝ)
    (hv : ∀ x (τ : Equiv.Perm (Fin p)), v (x ∘ τ) = v x) (x : Distinct B p) :
    labelled (restrictSym v) x.val = v x.val := by
  obtain ⟨τ, hτ⟩ := enumeration_perm x
  have hp : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  rw [labelled_apply, restrictSym, hτ, hv, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hp).ne']

variable [Fintype B]

lemma restrictSym_orth (v w : (Fin p → B) → ℝ)
    (hv : ∀ x (τ : Equiv.Perm (Fin p)), v (x ∘ τ) = v x)
    (hw : ∀ x (τ : Equiv.Perm (Fin p)), w (x ∘ τ) = w x) :
    ∑ A, restrictSym v A * restrictSym w A =
      ∑ x : Distinct B p, v x.val * w x.val := by
  rw [← labelled_orth, ← Fintype.sum_subtype_add_sum_subtype (fun x => Function.Injective x)]
  have hz : ∑ x : {x : Fin p → B // ¬Function.Injective x},
      labelled (restrictSym v) x.val * labelled (restrictSym w) x.val = 0 := by
    exact sum_eq_zero fun x _ => by simp [labelled, x.property]
  rw [hz, add_zero]
  exact sum_congr rfl fun x _ => by rw [labelled_restrictSym v hv x, labelled_restrictSym w hw x]

end Restriction


section EdgeForms
variable {B : Type*} [DecidableEq B] {p : ℕ}

lemma permuteSet_swap_eq (A : ParticleSet B p) (a b : B)
    (h : a ∈ A.val ↔ b ∈ A.val) : permuteSet (Equiv.swap a b) A = A := by
  apply Subtype.ext
  ext y
  change y ∈ A.val.image (Equiv.swap a b) ↔ _
  rw [mem_image]
  have he : ∀ z, Equiv.swap a b z = y ↔ z = Equiv.swap a b y :=
    fun z => by rw [← Equiv.eq_symm_apply, Equiv.symm_swap]
  simp only [he, exists_eq_right]
  by_cases hya : y = a
  · simpa [hya] using h.symm
  by_cases hyb : y = b
  · simpa [hyb] using h
  rw [Equiv.swap_apply_of_ne_of_ne hya hyb]

lemma update_eq_swap (x : Distinct B p) (i : Fin p) {a b : B}
    (hi : x.val i = a) (hb : b ∉ (occupied x).val) :
    Function.update x.val i b = Equiv.swap a b ∘ x.val := by
  ext j
  by_cases hji : j = i
  · simp [hji, hi]
  have hay : x.val j ≠ a := fun h => hji (x.property (h.trans hi.symm))
  have hby : x.val j ≠ b := fun h => hb ((mem_occupied x b).mpr ⟨j, h⟩)
  rw [Function.update_of_ne hji, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hay hby]

variable [Fintype B]

def freeEdge (v : (Fin p → B) → ℝ) (a b : B) : ℝ :=
  ∑ x : Fin p → B, ∑ i, if x i = a then (v (Function.update x i b) - v x) ^ 2 else 0

def safeEdge (v : (Fin p → B) → ℝ) (a b : B) : ℝ :=
  ∑ x : Distinct B p, ∑ i, if x.val i = a ∧ b ∉ (occupied x).val then
    (v (Function.update x.val i b) - v x.val) ^ 2 else 0

def swapEdge (ψ : ParticleSet B p → ℝ) (a b : B) : ℝ :=
  ∑ A, (ψ (permuteSet (Equiv.swap a b) A) - ψ A) ^ 2

def directedSwap (ψ : ParticleSet B p → ℝ) (a b : B) (A : ParticleSet B p) : ℝ :=
  if a ∈ A.val ∧ b ∉ A.val then (ψ (permuteSet (Equiv.swap a b) A) - ψ A) ^ 2 else 0

lemma swapEdge_split (ψ : ParticleSet B p → ℝ) (a b : B) :
    swapEdge ψ a b = ∑ A, directedSwap ψ a b A + ∑ A, directedSwap ψ b a A := by
  rw [swapEdge, ← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  by_cases h : a ∈ A.val ↔ b ∈ A.val
  · simp [directedSwap, h, permuteSet_swap_eq A a b h]
  · by_cases ha : a ∈ A.val
    · have hb : b ∉ A.val := fun hb => h (iff_of_true ha hb)
      simp [directedSwap, ha, hb]
    · have hb : b ∈ A.val := by tauto
      simp [directedSwap, ha, hb, Equiv.swap_comm b a]

lemma safeEdge_le_free (v : (Fin p → B) → ℝ) (a b : B) :
    safeEdge v a b ≤ freeEdge v a b := by
  rw [freeEdge, ← Fintype.sum_subtype_add_sum_subtype (fun x => Function.Injective x)]
  apply le_add_of_le_of_nonneg
  · unfold safeEdge
    refine sum_le_sum fun x _ => sum_le_sum fun i _ => ?_
    split_ifs with h h' <;> first | rfl | exact sq_nonneg _ | simp_all
  · exact sum_nonneg fun x _ => sum_nonneg fun i _ => by split <;> positivity

omit [Fintype B] in
lemma safeEdge_step (ψ : ParticleSet B p → ℝ) (v : (Fin p → B) → ℝ)
    (h : ∀ x : Distinct B p, labelled ψ x.val = v x.val) (a b : B) (x : Distinct B p) :
    (∑ i, if x.val i = a ∧ b ∉ (occupied x).val then
      (v (Function.update x.val i b) - v x.val) ^ 2 else 0) =
      directedSwap ψ a b (occupied x) / p.factorial := by
  unfold directedSwap
  by_cases hmem : a ∈ (occupied x).val ∧ b ∉ (occupied x).val
  · rw [ite_eq_left hmem]
    obtain ⟨i, hi⟩ := (mem_occupied x a).mp hmem.1
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · let σ := Equiv.swap a b
      let y : Distinct B p := ⟨σ ∘ x.val, σ.injective.comp x.property⟩
      have he : occupied y = permuteSet σ (occupied x) := occupied_perm σ x
      have hp : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
      rw [ite_eq_left ⟨hi, hmem.2⟩, show Function.update x.val i b = y.val from
        update_eq_swap x i hi hmem.2, ← h y, ← h x, labelled_apply, labelled_apply,
        he, ← sub_div, div_pow, Real.sq_sqrt hp.le]
    · intro j _ hj
      exact ite_eq_right fun hja => hj (x.property (hja.1.trans hi.symm))
  · rw [ite_eq_right hmem, zero_div]
    refine sum_eq_zero fun i _ => ite_eq_right ?_
    exact fun hi => hmem ⟨(mem_occupied x a).mpr ⟨i, hi.1⟩, hi.2⟩

lemma safeEdge_directed (ψ : ParticleSet B p → ℝ) (v : (Fin p → B) → ℝ)
    (h : ∀ x : Distinct B p, labelled ψ x.val = v x.val) (a b : B) :
    safeEdge v a b = ∑ A, directedSwap ψ a b A := by
  have hp : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  simp_rw [safeEdge, safeEdge_step ψ v h a b, ← sum_div, occupied_sum, mul_div_cancel_left₀ _ hp.ne']

lemma swapEdge_eq_safe (ψ : ParticleSet B p → ℝ) (v : (Fin p → B) → ℝ)
    (h : ∀ x : Distinct B p, labelled ψ x.val = v x.val) (a b : B) :
    swapEdge ψ a b = safeEdge v a b + safeEdge v b a := by
  rw [safeEdge_directed ψ v h, safeEdge_directed ψ v h, swapEdge_split]

lemma restrictSym_edge_le (v : (Fin p → B) → ℝ)
    (hv : ∀ x (τ : Equiv.Perm (Fin p)), v (x ∘ τ) = v x) (a b : B) :
    swapEdge (restrictSym v) a b ≤ freeEdge v a b + freeEdge v b a := by
  rw [swapEdge_eq_safe _ v (labelled_restrictSym v hv)]
  exact add_le_add (safeEdge_le_free v a b) (safeEdge_le_free v b a)

end EdgeForms


section ZeroMode
variable {B : Type*} [DecidableEq B] [Fintype B] {p : ℕ}

def topSector (ψ : ParticleSet B (p + 1) → ℝ) : Prop :=
  ∀ A : ParticleSet B p,
    (∑ y : {z : B // z ∉ A.val}, ψ ⟨insert y.val A.val,
      by rw [card_insert_of_notMem y.property, A.property]⟩) = 0

lemma labelled_zero_sum (ψ : ParticleSet B (p + 1) → ℝ) (ht : topSector ψ)
    (x : Fin (p + 1) → B) (i : Fin (p + 1)) :
    ∑ y, labelled ψ (Function.update x i y) = 0 := by
  let A := (univ.erase i).image x
  have hA : A.card ≤ p := by
    have hi : (univ.erase i).card = p := by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    exact card_image_le.trans hi.le
  have him (y : B) : univ.image (Function.update x i y) = insert y A := by
    have h : (univ.erase i).image (Function.update x i y) = A := by
      exact image_congr fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
    rw [← insert_erase (mem_univ i), image_insert, Function.update_self, h]
  have hiff (y : B) : Function.Injective (Function.update x i y) ↔
      y ∉ A ∧ A.card = p := by
    rw [← Set.injOn_univ, ← coe_univ, ← card_image_iff, him, card_univ, Fintype.card_fin]
    by_cases hy : y ∈ A
    · rw [insert_eq_of_mem hy]
      simp [hy, show A.card ≠ p + 1 by omega]
    · simp [hy, card_insert_of_notMem]
  by_cases hcard : A.card = p
  · rw [← Fintype.sum_subtype_add_sum_subtype (fun y : B => y ∉ A)]
    have hz : (∑ y : {z : B // ¬ z ∉ A}, labelled ψ (Function.update x i y.val)) = 0 := by
      refine sum_eq_zero fun y _ => dite_eq_right ?_
      exact fun h => y.property ((hiff _).mp h).1
    rw [hz, add_zero]
    let C : ParticleSet B p := ⟨A, hcard⟩
    calc
      _ = (∑ y : {z : B // z ∉ C.val}, ψ ⟨insert y.val C.val,
              by rw [card_insert_of_notMem y.property, C.property]⟩) /
            Real.sqrt (p + 1).factorial := by
          rw [sum_div]
          refine sum_congr rfl fun y _ => ?_
          rw [labelled, dite_eq_left ((hiff _).mpr ⟨y.property, hcard⟩)]
          exact congrArg (fun D => ψ D / Real.sqrt (p + 1).factorial) (Subtype.ext (him _))
      _ = 0 := by rw [ht C, zero_div]
  · refine sum_eq_zero fun y _ => dite_eq_right ?_
    exact fun h => hcard ((hiff _).mp h).2

omit [DecidableEq B] in
lemma update_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (f : (ι → B) → ℝ) :
    ∑ x : ι → B, ∑ y : B, f (Function.update x i y) = Fintype.card B * ∑ x, f x := by
  let e : ((ι → B) × B) ≃ ((ι → B) × B) :=
    { toFun := fun z => (Function.update z.1 i z.2, z.1 i)
      invFun := fun z => (Function.update z.1 i z.2, z.1 i)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  rw [← Fintype.sum_prod_type' (fun x y => f (Function.update x i y))]
  have h := e.sum_comp (fun z => f z.1)
  refine h.trans ?_
  rw [Fintype.sum_prod_type, mul_sum]
  simp

lemma coeff_zero_mode (φ : B → B → ℝ) (ψ : ParticleSet B (p + 1) → ℝ)
    (ht : topSector ψ) (k : Fin (p + 1) → B) (i : Fin (p + 1))
    (hφ : ∀ y, φ (k i) y = φ (k i) (k i)) :
    coeff (tMode (X := fun _ : Fin (p + 1) => B) (fun _ => φ)) (labelled ψ) k = 0 := by
  have hB : (Fintype.card B : ℝ) ≠ 0 := by
    let _ : Nonempty B := ⟨k i⟩
    positivity
  apply (mul_right_injective₀ hB)
  dsimp only
  rw [mul_zero]
  rw [coeff, ← update_sum i]
  refine sum_eq_zero fun x _ => ?_
  simp only [tMode_update, hφ, ← mul_sum, labelled_zero_sum ψ ht, mul_zero]

end ZeroMode


section Collision
variable {B : Type*} [DecidableEq B] {p : ℕ}

/-- Swapping one coordinate is an involution even on repeated tuples. -/
def swapCoord (i : Fin p) (a b : B) : Equiv.Perm (Fin p → B) :=
  let f := fun x : Fin p → B => Function.update x i (Equiv.swap a b (x i))
  have hf : Function.Involutive f := by
    intro x
    simp [f]
  ⟨f, f, hf, hf⟩

def moveTerm (v : (Fin p → B) → ℝ) (a b : B) (x : Fin p → B) (i : Fin p) : ℝ :=
  if x i = a then (v (Function.update x i b) - v x) ^ 2 else 0

def distinctTerm (v : (Fin p → B) → ℝ) (a b : B) (x : Fin p → B) (i : Fin p) : ℝ :=
  if Function.Injective x then moveTerm v a b x i else 0

lemma moveTerm_bound (ψ : ParticleSet B p → ℝ) (a b : B) (x : Fin p → B) (i : Fin p) :
    moveTerm (labelled ψ) a b x i ≤ distinctTerm (labelled ψ) a b x i +
      distinctTerm (labelled ψ) b a (swapCoord i a b x) i := by
  by_cases hx : Function.Injective x
  · rw [distinctTerm, ite_eq_left hx]
    apply le_add_of_nonneg_right
    unfold distinctTerm moveTerm
    split_ifs <;> positivity
  rw [distinctTerm, ite_eq_right hx, zero_add]
  by_cases hi : x i = a
  · have he : swapCoord i a b x = Function.update x i b := by simp [swapCoord, hi]
    have hu : Function.update (Function.update x i b) i a = x := by
      rw [Function.update_idem, ← hi, Function.update_eq_self]
    rw [he, distinctTerm, moveTerm, ite_eq_left hi]
    by_cases hy : Function.Injective (Function.update x i b)
    · rw [ite_eq_left hy, moveTerm, ite_eq_left (Function.update_self _ _ _), hu, sub_sq_comm]
    · simp [labelled, hy, hx]
  · rw [moveTerm, ite_eq_right hi]
    unfold distinctTerm moveTerm
    split_ifs <;> positivity

lemma update_collision (x : Distinct B p) (i : Fin p) {a b : B}
    (hi : x.val i = a) (hab : a ≠ b) (hb : b ∈ (occupied x).val) :
    ¬Function.Injective (Function.update x.val i b) := by
  obtain ⟨j, hj⟩ := (mem_occupied x b).mp hb
  have hji : j ≠ i := fun h => hab (hi.symm.trans ((congrArg x.val h.symm).trans hj))
  intro h
  exact hji (h (by rw [Function.update_of_ne hji, hj, Function.update_self]))

variable [Fintype B]

def blockedMass (ψ : ParticleSet B p → ℝ) (a b : B) : ℝ :=
  ∑ A, if a ∈ A.val ∧ b ∈ A.val then ψ A ^ 2 else 0

lemma distinctTerm_sum (ψ : ParticleSet B p → ℝ) (a b : B) (hab : a ≠ b) :
    ∑ x : Fin p → B, ∑ i, distinctTerm (labelled ψ) a b x i =
      safeEdge (labelled ψ) a b + blockedMass ψ a b := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => Function.Injective x)]
  have hz : (∑ x : {x : Fin p → B // ¬Function.Injective x},
      ∑ i, distinctTerm (labelled ψ) a b x.val i) = 0 := by
    exact sum_eq_zero fun x _ => sum_eq_zero fun i _ => ite_eq_right x.property
  rw [hz, add_zero]
  have hp : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  let g := fun A : ParticleSet B p => if a ∈ A.val ∧ b ∈ A.val then ψ A ^ 2 else 0
  have hg : blockedMass ψ a b = ∑ x : Distinct B p, g (occupied x) / p.factorial := by
    rw [← sum_div, occupied_sum, mul_div_cancel_left₀ _ hp.ne']
    rfl
  rw [hg, safeEdge, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [distinctTerm, ite_eq_left x.property, moveTerm]
  by_cases hb : b ∈ (occupied x).val
  · simp only [hb, not_true_eq_false, and_false, ite_false, sum_const_zero, zero_add, g, and_true]
    by_cases ha : a ∈ (occupied x).val
    · obtain ⟨i, hi⟩ := (mem_occupied x _).mp ha
      rw [ite_eq_left ha, sum_eq_single_of_mem i (mem_univ i)]
      · rw [ite_eq_left hi, labelled_apply]
        have hn := update_collision x i hi hab hb
        rw [labelled, dite_eq_right hn, zero_sub, neg_sq, div_pow, Real.sq_sqrt hp.le]
      · intro j _ hj
        exact ite_eq_right fun h => hj (x.property (h.trans hi.symm))
    · rw [ite_eq_right ha, zero_div]
      exact sum_eq_zero fun i _ => ite_eq_right fun hi => ha ((mem_occupied x _).mpr ⟨i, hi⟩)
  · simp [hb, g]

lemma freeEdge_labelled_le (ψ : ParticleSet B p → ℝ) (a b : B) :
    freeEdge (labelled ψ) a b ≤ swapEdge ψ a b + 2 * blockedMass ψ a b := by
  by_cases hab : a = b
  · subst b
    have hz : freeEdge (labelled ψ) a a = 0 := by
      refine sum_eq_zero fun x _ => sum_eq_zero fun i _ => ?_
      by_cases hi : x i = a
      · rw [← hi, Function.update_eq_self]; simp
      · simp [hi]
    rw [hz]
    unfold swapEdge blockedMass
    exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by split <;> positivity))
  have he : (∑ x, ∑ i, distinctTerm (labelled ψ) b a (swapCoord i a b x) i) =
      ∑ x, ∑ i, distinctTerm (labelled ψ) b a x i := by
    rw [sum_comm, sum_comm (f := fun x i => distinctTerm (labelled ψ) b a x i)]
    exact sum_congr rfl fun i _ => Equiv.sum_comp (swapCoord i a b)
      (fun x => distinctTerm (labelled ψ) b a x i)
  have hm : blockedMass ψ b a = blockedMass ψ a b := by simp only [blockedMass, and_comm]
  refine (sum_le_sum fun x _ => sum_le_sum fun i _ => moveTerm_bound ψ a b x i).trans ?_
  simp only [sum_add_distrib, he, distinctTerm_sum ψ a b hab, distinctTerm_sum ψ b a (Ne.symm hab),
    hm, swapEdge_eq_safe ψ (labelled ψ) (fun _ => rfl) a b]
  exact le_of_eq (by ring)

lemma blockedMass_sum (ψ : ParticleSet B p → ℝ) :
    ∑ a, ∑ b, blockedMass ψ a b = (p : ℝ) ^ 2 * ∑ A, ψ A ^ 2 := by
  unfold blockedMass
  have h (A : ParticleSet B p) : univ.filter (fun x => x ∈ A.val) = A.val := by ext; simp
  have hi (a : B) :
      (∑ b, ∑ A : ParticleSet B p, if a ∈ A.val ∧ b ∈ A.val then ψ A ^ 2 else 0) =
      ∑ A : ParticleSet B p, if a ∈ A.val then (p : ℝ) * ψ A ^ 2 else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    by_cases ha : a ∈ A.val
    · simp only [ha, true_and, ite_true, ← sum_filter, h, sum_const, A.property, nsmul_eq_mul]
    · simp [ha]
  simp_rw [hi]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [← sum_filter, h, sum_const, A.property, nsmul_eq_mul, ← mul_assoc, sq (p : ℝ)]

end Collision


section Kernels
variable {B : Type*} [DecidableEq B] [Fintype B] {p : ℕ}

def freeForm (K : B → B → ℝ) (v : (Fin p → B) → ℝ) : ℝ :=
  ∑ a, ∑ b, K a b * freeEdge v a b

def spinForm (K : B → B → ℝ) (ψ : ParticleSet B p → ℝ) : ℝ :=
  ∑ a, ∑ b, K a b * swapEdge ψ a b

/-- A bounded kernel loses at most twice its largest atom per pair of particles
when passing from swaps to independent moves on the extension by zero. -/
lemma form_bound (K : B → B → ℝ) {D : ℝ}
    (hk : ∀ a b, 0 ≤ K a b) (hd : ∀ a b, K a b ≤ D) (ψ : ParticleSet B p → ℝ) :
    freeForm K (labelled ψ) ≤ spinForm K ψ + 2 * D * ((p : ℝ) ^ 2 * ∑ A, ψ A ^ 2) := by
  rw [freeForm, spinForm, ← blockedMass_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ => (mul_le_mul_of_nonneg_left
    (freeEdge_labelled_le ψ a b) (hk a b)).trans ?_
  rw [mul_add, ← mul_assoc, mul_comm (K a b) 2]
  gcongr
  exact sum_nonneg fun _ _ => by split <;> positivity
  exact hd a b

def kernelLap (K : B → B → ℝ) (x y : B) : ℝ :=
  (if x = y then ∑ b, K x b else 0) - K x y

lemma kernelLap_act (K : B → B → ℝ) (v : B → ℝ) (a : B) :
    ∑ b, kernelLap K a b * v b = ∑ b, K a b * (v a - v b) := by
  simp only [kernelLap, sub_mul, sum_sub_distrib, ite_mul, zero_mul, mul_sub, sum_ite_eq,
    mem_univ, ite_true, sum_mul]

lemma freeEdge_cross (v : (Fin p → B) → ℝ) (a b : B) :
    freeEdge v a b =
      (∑ x : Fin p → B, ∑ i, if x i = a then
        v x * (v x - v (Function.update x i b)) else 0) +
      (∑ x : Fin p → B, ∑ i, if x i = b then
        v x * (v x - v (Function.update x i a)) else 0) := by
  let T := fun (a b : B) (x : Fin p → B) (i : Fin p) =>
    if x i = a then v x * (v x - v (Function.update x i b)) else 0
  have he : (∑ x, ∑ i, T b a (swapCoord i a b x) i) = ∑ x, ∑ i, T b a x i := by
    rw [sum_comm, sum_comm (f := T b a)]
    exact sum_congr rfl fun i _ => Equiv.sum_comp (swapCoord i a b) (fun x => T b a x i)
  change freeEdge v a b = (∑ x, ∑ i, T a b x i) + ∑ x, ∑ i, T b a x i
  rw [← he, ← sum_add_distrib, freeEdge]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : x i = a
  · have h : swapCoord i a b x = Function.update x i b := by simp [swapCoord, hi]
    simp only [T, h, ite_eq_left hi, Function.update_self, ite_true, Function.update_idem,
      show Function.update x i a = x by rw [← hi, Function.update_eq_self]]
    ring
  · have hb : swapCoord i a b x i ≠ b := by
      simpa [swapCoord, ← Equiv.eq_symm_apply] using hi
    simp only [T, ite_eq_right hi, ite_eq_right hb, add_zero]

lemma freeForm_quad (K : B → B → ℝ) (hs : ∀ a b, K a b = K b a)
    (v : (Fin p → B) → ℝ) :
    freeForm K v = 2 * ∑ x, v x *
      tLap (X := fun _ : Fin p => B) (fun _ => kernelLap K) v x := by
  let T := fun (a b : B) (x : Fin p → B) (i : Fin p) =>
    if x i = a then v x * (v x - v (Function.update x i b)) else 0
  have hswap : (∑ a, ∑ b, K a b * ∑ x, ∑ i, T b a x i) =
      ∑ a, ∑ b, K a b * ∑ x, ∑ i, T a b x i := by
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by rw [hs a b]
  have he (a b : B) : freeEdge v a b =
      (∑ x, ∑ i, T a b x i) + ∑ x, ∑ i, T b a x i := freeEdge_cross v a b
  simp only [freeForm, he, mul_add, sum_add_distrib, hswap, ← two_mul]
  congr 1
  have hre (a : B) : (∑ b, K a b * ∑ x, ∑ i, T a b x i) =
      ∑ x, ∑ i, ∑ b, K a b * T a b x i := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [hre]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [tLap, sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (x i) (mem_univ _)]
  · rw [kernelLap_act K (fun y => v (Function.update x i y)) (x i), Function.update_eq_self,
      mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [T, ite_true]
    ring
  · intro a _ ha
    simp [T, Ne.symm ha]

end Kernels


section FourierEnergy
variable {B : Type*} [DecidableEq B] [Fintype B] {p : ℕ}

lemma tensor_coeff_lap (φ H : B → B → ℝ) (e : B → ℝ)
    (ho : ∀ k j, ∑ x, φ k x * φ j x = if k = j then 1 else 0)
    (he : ∀ k x, ∑ y, H x y * φ k y = e k * φ k x)
    (v : (Fin p → B) → ℝ) (k : Fin p → B) :
    let Φ := tMode (X := fun _ : Fin p => B) (fun _ => φ)
    coeff Φ (tLap (X := fun _ : Fin p => B) (fun _ => H) v) k =
      (∑ i, e (k i)) * coeff Φ v k := by
  let Φ := tMode (X := fun _ : Fin p => B) (fun _ => φ)
  have hΦ : ∀ k j, ∑ x, Φ k x * Φ j x = if k = j then 1 else 0 :=
    tMode_orth _ (fun _ => ho)
  have hexp (x : Fin p → B) :
      tLap (X := fun _ : Fin p => B) (fun _ => H) v x =
        ∑ j, (coeff Φ v j * ∑ i, e (j i)) * Φ j x := by
    have ha (j : Fin p → B) :
        (coeff Φ v j * ∑ i, e (j i)) * Φ j x =
          ∑ i, ∑ y, (coeff Φ v j * Φ j (Function.update x i y)) * H (x i) y := by
      rw [mul_assoc, ← tMode_eigen (X := fun _ : Fin p => B)
        (fun _ => φ) (fun _ => H) (fun _ => e) (fun _ => he)]
      simp only [tLap, Φ, mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp_rw [ha]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by rw [← sum_mul, modes_expand Φ hΦ, mul_comm]
  change (∑ x, Φ k x * _) = _
  simp_rw [hexp, mul_sum _ _ (Φ k _)]
  rw [sum_comm]
  have h (x j : Fin p → B) : Φ k x * (coeff Φ v j * (∑ i, e (j i)) * Φ j x) =
      (Φ k x * Φ j x) * (coeff Φ v j * ∑ i, e (j i)) := by ring
  simp_rw [h, ← sum_mul _ _ (coeff Φ v _ * _), hΦ]
  simp [mul_comm, Φ]

lemma freeForm_fourier (φ K : B → B → ℝ) (e : B → ℝ)
    (ho : ∀ k j, ∑ x, φ k x * φ j x = if k = j then 1 else 0)
    (hs : ∀ a b, K a b = K b a)
    (he : ∀ k x, ∑ y, kernelLap K x y * φ k y = e k * φ k x)
    (v : (Fin p → B) → ℝ) :
    freeForm K v = 2 * ∑ k : Fin p → B, (∑ i, e (k i)) *
      (coeff (tMode (X := fun _ : Fin p => B) (fun _ => φ)) v k) ^ 2 := by
  let Φ := tMode (X := fun _ : Fin p => B) (fun _ => φ)
  have hΦ : ∀ k j, ∑ x, Φ k x * Φ j x = if k = j then 1 else 0 :=
    tMode_orth _ (fun _ => ho)
  rw [freeForm_quad K hs, ← modes_parseval Φ hΦ]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [tensor_coeff_lap φ (kernelLap K) e ho he]
  unfold Φ
  ring

lemma high_modes_bound (φ K : B → B → ℝ) (e : B → ℝ)
    (ho : ∀ k j, ∑ x, φ k x * φ j x = if k = j then 1 else 0)
    (hs : ∀ a b, K a b = K b a)
    (he : ∀ k x, ∑ y, kernelLap K x y * φ k y = e k * φ k x)
    (hn : ∀ k, 0 ≤ e k) {D : ℝ} (hk : ∀ a b, 0 ≤ K a b) (hd : ∀ a b, K a b ≤ D)
    (ψ : ParticleSet B p → ℝ) (S : Finset (Fin p → B)) {L : ℝ}
    (hL : ∀ k ∈ S, L ≤ ∑ i, e (k i)) :
    2 * L * (∑ k ∈ S, (coeff (tMode (X := fun _ : Fin p => B)
      (fun _ => φ)) (labelled ψ) k) ^ 2) ≤ spinForm K ψ +
        2 * D * ((p : ℝ) ^ 2 * ∑ A, ψ A ^ 2) := by
  refine le_trans ?_ (form_bound K hk hd ψ)
  rw [freeForm_fourier φ K e ho hs he, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  exact (sum_le_sum fun k hh => mul_le_mul_of_nonneg_right (hL k hh) (sq_nonneg _)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ =>
      mul_nonneg (sum_nonneg fun i _ => hn _) (sq_nonneg _))

end FourierEnergy

section Reflected
open Real
variable {n s : ℕ}

def reflectR (h : s ≤ n) (x : Fin n) (r : Fin s) : Fin n :=
  ⟨if x.val + r.val + 1 < n then x.val + r.val + 1
    else 2 * n - (x.val + r.val + 2), by split <;> omega⟩

def reflectL (h : s ≤ n) (x : Fin n) (r : Fin s) : Fin n :=
  ⟨if r.val < x.val then x.val - (r.val + 1) else r.val - x.val, by split <;> omega⟩

def reflectK (h : s ≤ n) (x y : Fin n) : ℝ :=
  ∑ r : Fin s, ((if reflectR h x r = y then 1 else 0) +
    (if reflectL h x r = y then 1 else 0))

lemma reflectK_symm (h : s ≤ n) (x y : Fin n) : reflectK h x y = reflectK h y x := by
  unfold reflectK
  refine sum_congr rfl fun r _ => ?_
  simp only [Fin.ext_iff, reflectR, reflectL]
  split_ifs <;> first | norm_num1; done | omega

lemma reflectK_nonneg (h : s ≤ n) (x y : Fin n) : 0 ≤ reflectK h x y := by
  unfold reflectK
  positivity

lemma reflectK_le (h : s ≤ n) (x y : Fin n) : reflectK h x y ≤ 4 := by
  have hu (P : Fin s → Prop) [DecidablePred P] (hP : ∀ a b, P a → P b → a = b) :
      (∑ r, if P r then (1 : ℝ) else 0) ≤ 1 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_le_one.mpr fun i hi j hj =>
      hP i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hr : ∀ r : Fin s, ((if reflectR h x r = y then 1 else 0) : ℝ) +
      (if reflectL h x r = y then 1 else 0) ≤
      ((if x.val + r.val + 1 = y.val then 1 else 0) +
       (if x.val + r.val + y.val + 2 = 2 * n then 1 else 0)) +
      ((if y.val + r.val + 1 = x.val then 1 else 0) +
       (if y.val + x.val = r.val then 1 else 0)) := by
    intro r
    apply add_le_add
    · simp only [Fin.ext_iff, reflectR]
      split_ifs <;> first | norm_num1; done | omega
    · simp only [Fin.ext_iff, reflectL]
      split_ifs <;> first | norm_num1; done | omega
  refine (sum_le_sum fun r _ => hr r).trans ?_
  simp only [sum_add_distrib]
  rw [show (4 : ℝ) = (1 + 1) + (1 + 1) by norm_num]
  exact add_le_add (add_le_add (hu _ (by intros; omega)) (hu _ (by intros; omega)))
    (add_le_add (hu _ (by intros; omega)) (hu _ (by intros; omega)))

lemma reflectK_band (h : s ≤ n) (x y : Fin n)
    (hxy : reflectK h x y ≠ 0) : x.val ≤ y.val + s ∧ y.val ≤ x.val + s := by
  by_contra hbad
  apply hxy
  unfold reflectK
  refine sum_eq_zero fun r _ => ?_
  simp only [Fin.ext_iff, reflectR, reflectL]
  split_ifs <;> first | norm_num1; done | omega


def shiftAngle (k : Fin n) : ℝ := (k.val : ℝ) * π / n

def reflectEig (s : ℕ) (k : Fin n) : ℝ :=
  ∑ r : Fin s, 2 * (1 - cos (shiftAngle k * r.val + shiftAngle k))

lemma reflected_cosines (h : s ≤ n) (k x : Fin n) (r : Fin s) :
    cos (((reflectR h x r).val + (1 / 2 : ℝ)) * shiftAngle k) +
      cos (((reflectL h x r).val + (1 / 2 : ℝ)) * shiftAngle k) =
    2 * cos (shiftAngle k * r.val + shiftAngle k) *
      cos (((x.val : ℝ) + 1 / 2) * shiftAngle k) := by
  let t := ((x.val : ℝ) + 1 / 2) * shiftAngle k
  let d := shiftAngle k * r.val + shiftAngle k
  have right : cos (((reflectR h x r).val + (1 / 2 : ℝ)) * shiftAngle k) = cos (t + d) := by
    unfold reflectR
    dsimp only
    split_ifs with hc
    · push_cast
      congr 1
      dsimp [t, d]; ring
    · rw [Nat.cast_sub (by omega : x.val + r.val + 2 ≤ 2 * n)]
      push_cast
      rw [← cos_nat_mul_two_pi_sub (t + d) k.val]
      congr 1
      have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt x.isLt
      dsimp [t, d, shiftAngle]
      field_simp
      ring
  have left : cos (((reflectL h x r).val + (1 / 2 : ℝ)) * shiftAngle k) = cos (t - d) := by
    unfold reflectL
    dsimp only
    split_ifs with hc
    · rw [Nat.cast_sub (by omega : r.val + 1 ≤ x.val)]
      push_cast
      congr 1
      dsimp [t, d]; ring
    · rw [Nat.cast_sub (by omega : x.val ≤ r.val), ← cos_neg (t - d)]
      congr 1
      dsimp [t, d]; ring
  rw [right, left, cos_add t d, cos_sub t d]
  change _ = 2 * cos d * cos t
  ring

lemma reflect_eigen (h : s ≤ n) (φ : Fin n → Fin n → ℝ)
    (hφ : ∀ k, ∃ C, ∀ x, φ k x = C * cos (((x.val : ℝ) + 1 / 2) * shiftAngle k))
    (k x : Fin n) :
    ∑ y, kernelLap (reflectK h) x y * φ k y = reflectEig s k * φ k x := by
  obtain ⟨C, hC⟩ := hφ k
  rw [kernelLap_act, reflectEig, sum_mul]
  simp only [reflectK, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp only [add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq, mem_univ,
    ite_true, hC]
  have hc := reflected_cosines h k x r
  simp only [add_mul] at hc
  linear_combination -C * hc

lemma reflectEig_nonneg (s : ℕ) (k : Fin n) : 0 ≤ reflectEig s k :=
  sum_nonneg fun _ _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one _))

lemma reflectEig_gap (s : ℕ) (k : Fin n) (hk : 2 * n ≤ k.val * s) :
    (s : ℝ) ≤ reflectEig s k := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
  have hk' : 0 < k.val := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_mul] at hk
    omega
  have hkn : (k.val : ℝ) ≤ n := by exact_mod_cast k.isLt.le
  have hsin : (k.val : ℝ) / n ≤ sin (shiftAngle k / 2) := by
    rw [show shiftAngle k / 2 = π / 2 * ((k.val : ℝ) / n) by unfold shiftAngle; ring]
    exact le_sin_mul (by positivity) ((div_le_one hn).mpr hkn)
  have hs : 2 ≤ (s : ℝ) * sin (shiftAngle k / 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsin (Nat.cast_nonneg s))
    rw [← mul_div_assoc, le_div_iff₀ hn, mul_comm (s : ℝ)]
    exact_mod_cast hk
  have hcos : sin (shiftAngle k / 2) *
      (∑ r : Fin s, cos (shiftAngle k * r.val + shiftAngle k)) ≤ 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun r => cos (shiftAngle k * (r : ℝ) + shiftAngle k)),
      sin_mul_sum_cos]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_mul (abs_sin_le_one _) (abs_cos_le_one _) (abs_nonneg _)
        zero_le_one).trans (by norm_num))
  have hpos : 0 < sin (shiftAngle k / 2) :=
    lt_of_lt_of_le (by positivity) hsin
  unfold reflectEig
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  apply le_of_mul_le_mul_left _ hpos
  nlinarith [hs, hcos]

end Reflected


section Axis
variable {L : Fin 3 → ℕ} {s : ℕ}

abbrev Lattice (L : Fin 3 → ℕ) := ∀ i, Fin (L i)

def axisK (h : ∀ i, s ≤ L i) (i : Fin 3) (x y : Lattice L) : ℝ :=
  if Function.update x i (y i) = y then reflectK (h i) (x i) (y i) else 0

def gridK (h : ∀ i, s ≤ L i) (x y : Lattice L) : ℝ := ∑ i, axisK h i x y

lemma gridK_symm (h : ∀ i, s ≤ L i) (x y : Lattice L) : gridK h x y = gridK h y x := by
  unfold gridK
  refine sum_congr rfl fun i _ => ?_
  have eq (a b : Lattice L) (he : Function.update a i (b i) = b) :
      Function.update b i (a i) = a := by
    conv_lhs => arg 1; rw [← he]
    simp
  unfold axisK
  simp only [show Function.update x i (y i) = y ↔ Function.update y i (x i) = x from
    ⟨eq x y, eq y x⟩, reflectK_symm (h i) (x i) (y i)]

lemma gridK_nonneg (h : ∀ i, s ≤ L i) (x y : Lattice L) : 0 ≤ gridK h x y :=
  sum_nonneg fun _ _ => by unfold axisK; split; exact reflectK_nonneg _ _ _; exact le_rfl

lemma gridK_le (h : ∀ i, s ≤ L i) (x y : Lattice L) : gridK h x y ≤ 12 := by
  have h₁ (i : Fin 3) : axisK h i x y ≤ 4 := by
    unfold axisK
    split
    · exact reflectK_le _ _ _
    · norm_num
  exact (sum_le_sum (fun i _ => h₁ i)).trans (by norm_num)

lemma gridK_act (h : ∀ i, s ≤ L i) (f : Lattice L → ℝ) (x : Lattice L) :
    ∑ y, gridK h x y * f y =
      ∑ i, ∑ z : Fin (L i), reflectK (h i) (x i) z * f (Function.update x i z) := by
  have he (i : Fin 3) (y : Lattice L) :
      axisK h i x y = ∑ z : Fin (L i), if Function.update x i z = y then
        reflectK (h i) (x i) z else 0 := by
    rw [sum_eq_single_of_mem (y i) (mem_univ _)]
    · rfl
    · intro z _ hz
      refine ite_eq_right fun hu => hz ?_
      exact (Function.update_self i z x).symm.trans (congrFun hu i)
  simp only [gridK, he, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [sum_comm]; simp

def gridEig (s : ℕ) (k : Lattice L) : ℝ := ∑ i, reflectEig s (k i)

def gridMode (φ : ∀ i, Fin (L i) → Fin (L i) → ℝ) : Lattice L → Lattice L → ℝ :=
  tMode (X := fun i => Fin (L i)) φ

lemma gridK_eigen (h : ∀ i, s ≤ L i) (φ : ∀ i, Fin (L i) → Fin (L i) → ℝ)
    (hφ : ∀ i k, ∃ C, ∀ x : Fin (L i), φ i k x =
      C * Real.cos (((x.val : ℝ) + 1 / 2) * shiftAngle k)) (k x : Lattice L) :
    ∑ y, kernelLap (gridK h) x y * gridMode φ k y = gridEig s k * gridMode φ k x := by
  rw [kernelLap_act, gridK_act h (fun y => gridMode φ k x - gridMode φ k y), gridEig, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  let P := ∏ j ∈ univ.erase i, φ j (k j) (x j)
  have h₁ : gridMode φ k x = φ i (k i) (x i) * P :=
    (mul_prod_erase _ (fun j => φ j (k j) (x j)) (mem_univ i)).symm
  have h₂ (z : Fin (L i)) : gridMode φ k (Function.update x i z) = φ i (k i) z * P :=
    tMode_update φ k x i z
  simp_rw [h₁, h₂, ← sub_mul, ← mul_assoc, ← sum_mul]
  rw [← kernelLap_act _ (φ i (k i)) (x i), reflect_eigen _ (φ i) (hφ i)]

lemma gridEig_nonneg (s : ℕ) (k : Lattice L) : 0 ≤ gridEig s k :=
  sum_nonneg fun _ _ => reflectEig_nonneg _ _

def highWords (L : Fin 3 → ℕ) (s p : ℕ) : Finset (Fin p → Lattice L) :=
  univ.filter fun k => ∃ r i, 2 * L i ≤ (k r i).val * s

lemma highWords_bound {p : ℕ} (h : ∀ i, s ≤ L i) (φ : ∀ i, Fin (L i) → Fin (L i) → ℝ)
    (hφ : ∀ i k, ∃ C, ∀ x : Fin (L i), φ i k x =
      C * Real.cos (((x.val : ℝ) + 1 / 2) * shiftAngle k))
    (ho : ∀ i k j, ∑ x, φ i k x * φ i j x = if k = j then 1 else 0)
    (ψ : ParticleSet (Lattice L) p → ℝ) :
    2 * (s : ℝ) * (∑ k ∈ highWords L s p, (coeff
      (tMode (X := fun _ : Fin p => Lattice L) (fun _ => gridMode φ)) (labelled ψ) k) ^ 2) ≤
      spinForm (gridK h) ψ + 2 * 12 * ((p : ℝ) ^ 2 * ∑ A, ψ A ^ 2) := by
  apply high_modes_bound (gridMode φ) (gridK h) (gridEig s)
    (tMode_orth φ ho) (gridK_symm h) (gridK_eigen h φ hφ) (gridEig_nonneg s)
    (gridK_nonneg h) (gridK_le h)
  intro k hk
  obtain ⟨r, i, hi⟩ := (mem_filter.mp hk).2
  refine le_trans ?_ (single_le_sum (fun j _ => gridEig_nonneg s (k j)) (mem_univ r))
  exact (reflectEig_gap s _ hi).trans
    (single_le_sum (fun j _ => reflectEig_nonneg s (k r j)) (mem_univ i))

end Axis


section ShortPaths
variable {L : Fin 3 → ℕ} {s n p : ℕ}

/-- Endpoints at distance at most s from x along its row. -/
def window (s : ℕ) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun k => k.val ≤ x.val + s ∧ x.val ≤ k.val + s

lemma window_card (hs : 0 < s) (x : Fin n) : (window s x).card ≤ 3 * s := by
  have he : (window s x).card ≤ (Icc (x.val - s) (x.val + s)).card := by
    refine card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ h => Fin.ext h)
    intro k hk
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hk).2
    exact mem_Icc.mpr (by omega)
  rw [Nat.card_Icc] at he
  omega

lemma window_sum (hs : 0 < s) (i : Fin 3) (g : Lattice L → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x, ∑ z ∈ window s (x i), g (Function.update x i z) ≤
      3 * (s : ℝ) * ∑ x, g x := by
  let e : (Lattice L × Fin (L i)) ≃ (Lattice L × Fin (L i)) :=
    { toFun := fun z => (Function.update z.1 i z.2, z.1 i)
      invFun := fun z => (Function.update z.1 i z.2, z.1 i)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  have he : (∑ x, ∑ z ∈ window s (x i), g (Function.update x i z)) =
      ∑ x : Lattice L, ∑ _z ∈ window s (x i), g x := by
    simp only [window, sum_filter]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun z => ?_
    simp [e, and_comm]
  rw [he, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast window_card hs (x i)) (hg _)

def SegmentControl {B : Type*} [Fintype B] [DecidableEq B]
    (ψ : ParticleSet B p → ℝ) (step : ∀ {m : ℕ}, Fin m → Fin m) : Prop :=
  ∀ {m : ℕ} (f : Fin m → B) (i j : Fin m), i ≤ j →
    swapEdge ψ (f i) (f j) ≤ 4 * ((j.val - i.val : ℕ) : ℝ) *
      ∑ k ∈ Ico i j, swapEdge ψ (f k) (f (step k))

lemma swapEdge_nonneg {B : Type*} [Fintype B] [DecidableEq B]
    (ψ : ParticleSet B p → ℝ) (a b : B) : 0 ≤ swapEdge ψ a b :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma reflectK_sum (h : s ≤ n) (x : Fin n) : ∑ z, reflectK h x z = 2 * (s : ℝ) := by
  unfold reflectK
  rw [sum_comm]
  simp [sum_add_distrib]
  ring

lemma short_swap {B : Type*} [Fintype B] [DecidableEq B]
    (ψ : ParticleSet B p → ℝ) (step : ∀ {m : ℕ}, Fin m → Fin m)
    (hc : SegmentControl ψ (@step)) (h : s ≤ n) (f : Fin n → B) (x : Fin n) :
    ∑ y, reflectK h x y * swapEdge ψ (f x) (f y) ≤
      2 * (s : ℝ) * (4 * (s : ℝ) * ∑ k ∈ window s x, swapEdge ψ (f k) (f (step k))) := by
  conv_rhs => lhs; rw [← reflectK_sum h x]
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  by_cases hxy : reflectK h x y = 0
  · rw [hxy, zero_mul, zero_mul]
  have hb := reflectK_band h x y hxy
  apply mul_le_mul_of_nonneg_left _ (reflectK_nonneg _ _ _)
  have aux (i j : Fin n) (hij : i ≤ j) (h₀ : j.val ≤ i.val + s)
      (h₁ : x.val ≤ i.val + s) (h₂ : j.val ≤ x.val + s) :
      swapEdge ψ (f i) (f j) ≤
        4 * (s : ℝ) * ∑ k ∈ window s x, swapEdge ψ (f k) (f (step k)) := by
    refine (hc f i j hij).trans (mul_le_mul ?_ ?_ ?_ (by positivity))
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show j.val - i.val ≤ s by omega))
        (by norm_num)
    · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => swapEdge_nonneg _ _ _)
      intro k hk
      obtain ⟨hki,hkj⟩ := mem_Ico.mp hk
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    · exact sum_nonneg fun _ _ => swapEdge_nonneg _ _ _
  rcases le_total x y with hle | hle
  · exact aux x y hle hb.2 (by omega) hb.2
  · have hsym : swapEdge ψ (f x) (f y) = swapEdge ψ (f y) (f x) := by
      unfold swapEdge
      rw [Equiv.swap_comm]
    rw [hsym]
    exact aux y x hle hb.1 hb.1 (by omega)

def rectEdgeSum (ψ : ParticleSet (Lattice L) p → ℝ)
    (step : ∀ {m : ℕ}, Fin m → Fin m) : ℝ :=
  ∑ i : Fin 3, ∑ x : Lattice L, swapEdge ψ x (Function.update x i (step (x i)))

lemma gridK_compare (h : ∀ i, s ≤ L i) (hs : 0 < s)
    (ψ : ParticleSet (Lattice L) p → ℝ) (step : ∀ {m : ℕ}, Fin m → Fin m)
    (hc : SegmentControl ψ (@step)) :
    spinForm (gridK h) ψ ≤ 24 * (s : ℝ) ^ 3 * rectEdgeSum ψ (@step) := by
  unfold spinForm rectEdgeSum
  simp_rw [gridK_act]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  let g := fun x : Lattice L => swapEdge ψ x (Function.update x i (step (x i)))
  have hu (x : Lattice L) :
      ∑ z, reflectK (h i) (x i) z * swapEdge ψ x (Function.update x i z) ≤
      2 * (s : ℝ) * (4 * (s : ℝ) * ∑ k ∈ window s (x i), g (Function.update x i k)) := by
    simpa only [g, Function.update_self, Function.update_idem, Function.update_eq_self] using
      short_swap ψ (@step) hc (h i) (fun z => Function.update x i z) (x i)
  refine (sum_le_sum fun x _ => hu x).trans ?_
  rw [← mul_sum, ← mul_sum]
  have hw := window_sum hs i g (fun _ => swapEdge_nonneg _ _ _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 4 * (s : ℝ))) (by positivity : 0 ≤ 2 * (s : ℝ))).trans ?_
  unfold g
  exact le_of_eq (by ring)

lemma highWords_energy (h : ∀ i, s ≤ L i) (hs : 0 < s)
    (φ : ∀ i, Fin (L i) → Fin (L i) → ℝ)
    (hφ : ∀ i k, ∃ C, ∀ x : Fin (L i), φ i k x =
      C * Real.cos (((x.val : ℝ) + 1 / 2) * shiftAngle k))
    (ho : ∀ i k j, ∑ x, φ i k x * φ i j x = if k = j then 1 else 0)
    (ψ : ParticleSet (Lattice L) p → ℝ) (step : ∀ {m : ℕ}, Fin m → Fin m)
    (hc : SegmentControl ψ (@step)) :
    2 * (s : ℝ) * (∑ k ∈ highWords L s p, (coeff
      (tMode (X := fun _ : Fin p => Lattice L) (fun _ => gridMode φ)) (labelled ψ) k) ^ 2) ≤
      24 * (s : ℝ) ^ 3 * rectEdgeSum ψ (@step) + 24 * ((p : ℝ) ^ 2 * ∑ A, ψ A ^ 2) := by
  refine (highWords_bound h φ hφ ho ψ).trans (add_le_add (gridK_compare h hs ψ (@step) hc) ?_)
  norm_num

end ShortPaths


section TraceComparison
open Real

lemma mode_tangent {E e a R : ℝ} (ha : |a| ≤ 1) (hr : |(e - E) * a| ≤ R) :
    exp (-E) * a ^ 2 ≤ exp (-e) * a ^ 2 + exp (-E) * R := by
  have h : exp (-E) - exp (-e) ≤ exp (-E) * (e - E) := by
    have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (E - e)) (exp_pos (-E)).le
    rw [← exp_add, show -E + (E - e) = -e by ring] at hh
    linarith
  have hr' : (e - E) * a ^ 2 ≤ R := by
    rw [sq, ← mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans hr
  rw [← sub_le_iff_le_add', ← sub_mul]
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hr' (exp_pos _).le)

lemma mode_row {J : Type*} (S : Finset J) (a e : J → ℝ) (E D C R : ℝ)
    (hE : 0 ≤ E) (hd : 0 ≤ D) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (ha : ∀ j ∈ S, |a j| ≤ 1)
    (hm : 1 ≤ (∑ j ∈ S, (a j) ^ 2) + D + C * E)
    (hres : ∀ j ∈ S, |(e j - E) * a j| ≤ R) :
    exp (-E) ≤ (∑ j ∈ S, exp (-e j) * (a j) ^ 2) +
      (D + 2 * C + S.card * R) * exp (-E / 2) := by
  have h₁ := sum_le_sum fun j hj => mode_tangent (ha j hj) (hres j hj)
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hm (exp_pos (-E)).le
  have h₃ : exp (-E) ≤ exp (-E / 2) := exp_le_exp.mpr (by linarith)
  have h₄ : E * exp (-E) ≤ 2 * exp (-E / 2) := by
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (E / 2)) (exp_pos (-E)).le
    rw [← exp_add, show E / 2 + -E = -E / 2 by ring] at hh
    linarith [exp_pos (-E)]
  linarith [mul_le_mul_of_nonneg_left h₃ hd, mul_le_mul_of_nonneg_left h₄ hc,
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (S.card : ℝ) * R)]

/-- Compare traces without ordering eigenvalues. The leakage coefficient C is allowed
to multiply the energy, since the loss is charged against a half-time trace. -/
lemma trace_upper_modes {I J : Type*} [Fintype I]
    (S : Finset J) (a : I → J → ℝ) (E : I → ℝ) (e w : J → ℝ) (D C R : ℝ)
    (hE : ∀ i, 0 ≤ E i) (hd : 0 ≤ D) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (ha : ∀ i, ∀ j ∈ S, |a i j| ≤ 1)
    (hm : ∀ i, 1 ≤ (∑ j ∈ S, (a i j) ^ 2) + D + C * E i)
    (hres : ∀ i, ∀ j ∈ S, |(e j - E i) * a i j| ≤ R)
    (hb : ∀ j ∈ S, ∑ i, (a i j) ^ 2 ≤ w j) :
    ∑ i, exp (-E i) ≤ (∑ j ∈ S, exp (-e j) * w j) +
      (D + 2 * C + S.card * R) * ∑ i, exp (-E i / 2) := by
  refine (sum_le_sum fun i _ =>
    mode_row S (a i) e (E i) D C R (hE i) hd hc hr (ha i) (hm i) (hres i)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  apply add_le_add_left
  refine sum_le_sum fun j hj => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hb j hj) (exp_pos _).le

end TraceComparison

section Residual
variable {B : Type*} [Fintype B] [DecidableEq B] {p : ℕ}

def spinAct (K : B → B → ℝ) (ψ : ParticleSet B p → ℝ) (A : ParticleSet B p) : ℝ :=
  (∑ a, ∑ b, K a b * (ψ A - ψ (permuteSet (Equiv.swap a b) A))) / 2

def orientedAct (K : B → B → ℝ) (ψ : ParticleSet B p → ℝ) (A : ParticleSet B p)
    (a b : B) : ℝ :=
  if a ∈ A.val ∧ b ∉ A.val then K a b * (ψ A - ψ (permuteSet (Equiv.swap a b) A)) else 0

lemma spinAct_split (K : B → B → ℝ) (hs : ∀ a b, K a b = K b a)
    (ψ : ParticleSet B p → ℝ) (A : ParticleSet B p) :
    spinAct K ψ A = ∑ a, ∑ b, orientedAct K ψ A a b := by
  have he (a b : B) : K a b * (ψ A - ψ (permuteSet (Equiv.swap a b) A)) =
      orientedAct K ψ A a b + orientedAct K ψ A b a := by
    by_cases h : a ∈ A.val ↔ b ∈ A.val
    · simp [orientedAct, h, permuteSet_swap_eq A a b h]
    by_cases ha : a ∈ A.val
    · have hb : b ∉ A.val := fun hb => h (iff_of_true ha hb)
      simp [orientedAct, ha, hb]
    · have hb : b ∈ A.val := by tauto
      simp [orientedAct, ha, hb, hs a b, Equiv.swap_comm b a]
  simp only [spinAct, he, sum_add_distrib]
  rw [sum_comm (f := fun a b => orientedAct K ψ A b a)]
  ring

lemma spinAct_label (K : B → B → ℝ) (hs : ∀ a b, K a b = K b a)
    (ψ : ParticleSet B p → ℝ) (v : (Fin p → B) → ℝ)
    (hv : ∀ x : Distinct B p, labelled ψ x.val = v x.val) (x : Distinct B p) :
    labelled (spinAct K ψ) x.val =
      ∑ i, ∑ y, if y ∉ (occupied x).val then
        K (x.val i) y * (v x.val - v (Function.update x.val i y)) else 0 := by
  rw [labelled_apply, spinAct_split K hs]
  have ha : ∑ a, ∑ b, orientedAct K ψ (occupied x) a b =
      ∑ i, ∑ b, orientedAct K ψ (occupied x) (x.val i) b := by
    rw [← sum_subset (subset_univ (occupied x).val) (f := fun a =>
      ∑ b, orientedAct K ψ (occupied x) a b)]
    · exact sum_image x.property.injOn
    · intro a _ h
      simp [orientedAct, h]
  rw [ha, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun b _ => ?_
  have hi := (mem_occupied x _).mpr ⟨i, rfl⟩
  by_cases hb : b ∈ (occupied x).val
  · simp [orientedAct, hb]
  let σ := Equiv.swap (x.val i) b
  let y : Distinct B p := ⟨σ ∘ x.val, σ.injective.comp x.property⟩
  have he : occupied y = permuteSet σ (occupied x) := occupied_perm σ x
  rw [orientedAct, ite_eq_left ⟨hi, hb⟩, ite_eq_left hb,
    show Function.update x.val i b = y.val from update_eq_swap x i rfl hb,
    ← hv y, ← hv x, labelled_apply, labelled_apply, he, ← sub_div, mul_div_assoc]

def blockedAct (K : B → B → ℝ) (v : (Fin p → B) → ℝ) (x : Fin p → B) : ℝ :=
  ∑ i, ∑ j, K (x i) (x j) * (v x - v (Function.update x i (x j)))

lemma act_residual (K : B → B → ℝ) (hs : ∀ a b, K a b = K b a)
    (ψ : ParticleSet B p → ℝ) (v : (Fin p → B) → ℝ)
    (hv : ∀ x : Distinct B p, labelled ψ x.val = v x.val) (x : Distinct B p) :
    tLap (X := fun _ : Fin p => B) (fun _ => kernelLap K) v x.val =
      labelled (spinAct K ψ) x.val + blockedAct K v x.val := by
  rw [spinAct_label K hs ψ v hv x, tLap, blockedAct, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [kernelLap_act K (fun y => v (Function.update x.val i y)) (x.val i), Function.update_eq_self]
  let g := fun y => K (x.val i) y * (v x.val - v (Function.update x.val i y))
  have he : (∑ y, if y ∈ (occupied x).val then g y else 0) = ∑ j, g (x.val j) := by
    rw [← sum_filter, show univ.filter (fun y => y ∈ (occupied x).val) =
      (occupied x).val by ext; simp]
    exact sum_image x.property.injOn
  change (∑ y, g y) = (∑ y, if y ∉ (occupied x).val then g y else 0) + ∑ j, g (x.val j)
  rw [← he, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by by_cases hy : y ∈ (occupied x).val <;> simp [hy]

def permuteSwap (a b : B) : Equiv.Perm (ParticleSet B p) :=
  let f := permuteSet (p := p) (Equiv.swap a b)
  have hf : Function.Involutive f := by
    intro A
    apply Subtype.ext
    ext z
    simp [f, permuteSet, mem_image]
  ⟨f, f, hf, hf⟩

lemma spinAct_pair (K : B → B → ℝ) (ψ χ : ParticleSet B p → ℝ) :
    ∑ A, spinAct K ψ A * χ A = ∑ A, ψ A * spinAct K χ A := by
  have he (a b : B) : ∑ A, (ψ A - ψ (permuteSet (Equiv.swap a b) A)) * χ A =
      ∑ A, ψ A * (χ A - χ (permuteSet (Equiv.swap a b) A)) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib]
    congr 1
    refine Fintype.sum_equiv (permuteSwap a b) _ _ fun A => ?_
    have h := (permuteSwap (p := p) a b).left_inv A
    change permuteSet (Equiv.swap a b) (permuteSet (Equiv.swap a b) A) = A at h
    change _ = ψ (permuteSet (Equiv.swap a b) A) *
      χ (permuteSet (Equiv.swap a b) (permuteSet (Equiv.swap a b) A))
    rw [h]
  simp only [spinAct, div_mul_eq_mul_div, ← mul_div_assoc, ← sum_div, sum_mul, mul_sum]
  congr 1
  rw [sum_comm, sum_comm (f := fun A a =>
    ∑ b, ψ A * (K a b * (χ A - χ (permuteSet (Equiv.swap a b) A))))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, sum_comm (f := fun A b =>
    ψ A * (K a b * (χ A - χ (permuteSet (Equiv.swap a b) A))))]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [mul_assoc (K a b), mul_left_comm (ψ _) (K a b), ← mul_sum, he]


lemma restrict_pair (v : (Fin p → B) → ℝ)
    (hv : ∀ x (τ : Equiv.Perm (Fin p)), v (x ∘ τ) = v x) (ψ : ParticleSet B p → ℝ) :
    ∑ x, v x * labelled ψ x = ∑ A, restrictSym v A * ψ A := by
  rw [← labelled_orth]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : Function.Injective x
  · rw [labelled_restrictSym v hv ⟨x, hx⟩]
  · simp [labelled, hx]

/-- The defect of an independent symmetric eigenfunction tested against a spin
eigenstate is supported only on moves to already occupied sites. -/
lemma eigen_residual (K : B → B → ℝ) (hs : ∀ a b, K a b = K b a)
    (v : (Fin p → B) → ℝ) (hv : ∀ x (τ : Equiv.Perm (Fin p)), v (x ∘ τ) = v x)
    (ψ : ParticleSet B p → ℝ) (E e : ℝ)
    (hE : ∀ A, spinAct K ψ A = E * ψ A)
    (he : ∀ x, tLap (X := fun _ : Fin p => B) (fun _ => kernelLap K) v x = e * v x) :
    (e - E) * (∑ x, v x * labelled ψ x) = ∑ x, blockedAct K v x * labelled ψ x := by
  have h₁ : ∑ x, labelled (spinAct K (restrictSym v)) x * labelled ψ x =
      E * (∑ x, v x * labelled ψ x) := by
    rw [labelled_orth, spinAct_pair, restrict_pair v hv, mul_sum]
    exact sum_congr rfl fun A _ => by rw [hE]; ring
  rw [sub_mul, sub_eq_iff_eq_add, ← h₁, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : Function.Injective x
  · have hr := act_residual K hs _ v (labelled_restrictSym v hv) ⟨x,hx⟩
    rw [← mul_assoc, ← he, hr, add_mul, add_comm]
  · simp [labelled, hx]

omit [DecidableEq B] in
lemma pair_move_mass (K : B → B → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hrow : ∀ a, ∑ b, K a b ≤ d) (hdiag : ∀ a, K a a = 0) (i j : Fin p) :
    (Fintype.card B : ℝ) * (∑ x : Fin p → B, K (x i) (x j)) ≤
      (Fintype.card B : ℝ) ^ p * d := by
  by_cases hij : i = j
  · simp [hij, hdiag]
    positivity
  rw [← update_sum j (fun x => K (x i) (x j))]
  simp only [Function.update_of_ne hij, Function.update_self]
  exact (sum_le_sum fun x _ => hrow (x i)).trans (by simp)

omit [Fintype B] [DecidableEq B] in
lemma blockedAct_sq (K : B → B → ℝ) (v : (Fin p → B) → ℝ)
    (D : ℝ) (hk : ∀ a b, 0 ≤ K a b) (hk' : ∀ a b, K a b ≤ 1)
    (hgrad : ∀ x : Fin p → B, ∀ i y, K (x i) y ≠ 0 →
      |v x - v (Function.update x i y)| ≤ D) (x : Fin p → B) :
    blockedAct K v x ^ 2 ≤ (p : ℝ) ^ 2 * ((∑ i, ∑ j, K (x i) (x j)) * D ^ 2) := by
  let f := fun z : Fin p × Fin p =>
    K (x z.1) (x z.2) * (v x - v (Function.update x z.1 (x z.2)))
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, ← sq] at cs
  have he : blockedAct K v x = ∑ z, f z := by rw [Fintype.sum_prod_type]; rfl
  rw [he]
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  change (K (x i) (x j) * (v x - v (Function.update x i (x j)))) ^ 2 ≤ _
  by_cases h : K (x i) (x j) = 0
  · simp [h]
  rw [mul_pow]
  exact mul_le_mul (by rw [sq]; exact mul_le_of_le_one_right (hk _ _) (hk' _ _)) (sq_le_sq.mpr
    ((hgrad x i (x j) h).trans (le_abs_self _))) (sq_nonneg _) (hk _ _)

omit [DecidableEq B] in
lemma blocked_mass_bound (K : B → B → ℝ) (v : (Fin p → B) → ℝ)
    (D d : ℝ) (hd : 0 ≤ d) (hk : ∀ a b, 0 ≤ K a b) (hk' : ∀ a b, K a b ≤ 1)
    (hrow : ∀ a, ∑ b, K a b ≤ d) (hdiag : ∀ a, K a a = 0)
    (hgrad : ∀ x : Fin p → B, ∀ i y, K (x i) y ≠ 0 →
      |v x - v (Function.update x i y)| ≤ D) :
    (Fintype.card B : ℝ) * ∑ x, blockedAct K v x ^ 2 ≤
      (p : ℝ) ^ 4 * d * D ^ 2 * (Fintype.card B : ℝ) ^ p := by
  let m := (Fintype.card B : ℝ)
  have h₁ : m * (∑ x : Fin p → B, ∑ i, ∑ j, K (x i) (x j)) ≤
      (p : ℝ) ^ 2 * (m ^ p * d) := by
    rw [sum_comm, mul_sum]
    refine (sum_le_sum (g := fun _ : Fin p => (p : ℝ) * (m ^ p * d)) ?_).trans ?_
    · intro i _
      rw [sum_comm, mul_sum]
      exact (sum_le_sum fun j _ => pair_move_mass K d hd hrow hdiag i j).trans (by simp [m])
    · simp [sq, mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum fun x _ => blockedAct_sq K v D hk hk' hgrad x) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_sum, ← sum_mul]
  change m * _ ≤ (p : ℝ) ^ 4 * d * D ^ 2 * m ^ p
  calc
    _ = ((p : ℝ) ^ 2 * D ^ 2) * (m * (∑ x : Fin p → B, ∑ i, ∑ j, K (x i) (x j))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (p : ℝ) ^ 2 * D ^ 2)).trans
      (le_of_eq (by ring))

lemma mode_residual_sq (K : B → B → ℝ) (hs : ∀ a b, K a b = K b a)
    (v : (Fin p → B) → ℝ) (hv : ∀ x (τ : Equiv.Perm (Fin p)), v (x ∘ τ) = v x)
    (ψ : ParticleSet B p → ℝ) (E e : ℝ)
    (hE : ∀ A, spinAct K ψ A = E * ψ A)
    (he : ∀ x, tLap (X := fun _ : Fin p => B) (fun _ => kernelLap K) v x = e * v x)
    (hψ : ∑ A, ψ A * ψ A = 1)
    (D d : ℝ) (hd : 0 ≤ d) (hk : ∀ a b, 0 ≤ K a b) (hk' : ∀ a b, K a b ≤ 1)
    (hrow : ∀ a, ∑ b, K a b ≤ d) (hdiag : ∀ a, K a a = 0)
    (hgrad : ∀ x : Fin p → B, ∀ i y, K (x i) y ≠ 0 →
      |v x - v (Function.update x i y)| ≤ D) :
    (Fintype.card B : ℝ) * ((e - E) * (∑ x, v x * labelled ψ x)) ^ 2 ≤
      (p : ℝ) ^ 4 * d * D ^ 2 * (Fintype.card B : ℝ) ^ p := by
  rw [eigen_residual K hs v hv ψ E e hE he]
  have cs := sum_mul_sq_le_sq_mul_sq univ (blockedAct K v) (labelled ψ)
  have hu : ∑ x, labelled ψ x ^ 2 = 1 := by simp_rw [sq, labelled_orth, hψ]
  rw [hu, mul_one] at cs
  exact (mul_le_mul_of_nonneg_left cs (Nat.cast_nonneg _)).trans
    (blocked_mass_bound K v D d hd hk hk' hrow hdiag hgrad)

end Residual


section Averaging
variable {B : Type*} {p : ℕ}

def tensorWord (φ : B → B → ℝ) (k x : Fin p → B) : ℝ :=
  tMode (X := fun _ : Fin p => B) (fun _ => φ) k x

def avgWord (φ : B → B → ℝ) (k x : Fin p → B) : ℝ :=
  (∑ τ : Equiv.Perm (Fin p), tensorWord φ (k ∘ τ) x) / p.factorial

lemma avgWord_gradient (φ : B → B → ℝ) (k x : Fin p → B) (i : Fin p) (y : B)
    (C δ : ℝ) (hC : ∀ j z, |φ j z| ≤ C)
    (hδ : ∀ j, |φ (k j) (x i) - φ (k j) y| ≤ δ * C) :
    |avgWord φ k x - avgWord φ k (Function.update x i y)| ≤ δ * C ^ p := by
  have hp : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  rw [avgWord, avgWord, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm (τ : Equiv.Perm (Fin p)) :
      |tensorWord φ (k ∘ τ) x - tensorWord φ (k ∘ τ) (Function.update x i y)| ≤ δ * C ^ p := by
    refine (tMode_diff_le (X := fun _ : Fin p => B) (fun _ => φ) (fun _ => C)
      (fun _ => hC) (k ∘ τ) x i y (δ * C) (hδ (τ i))).trans ?_
    rw [mul_assoc, mul_prod_erase _ (fun _ => C) (mem_univ i),
      prod_const, card_univ, Fintype.card_fin]
  exact (sum_le_sum fun τ _ => hterm τ).trans (by simp [Fintype.card_perm, mul_comm])

variable [Fintype B] [DecidableEq B]

lemma scaled_residual (K : B → B → ℝ) (hs : ∀ a b, K a b = K b a)
    (φ : B → B → ℝ) (k : Fin p → B) (ψ : ParticleSet B p → ℝ) (E e : ℝ)
    (hE : ∀ A, spinAct K ψ A = E * ψ A)
    (he : ∀ x, tLap (X := fun _ : Fin p => B) (fun _ => kernelLap K) (avgWord φ k) x =
      e * avgWord φ k x)
    (hv : ∀ x (τ : Equiv.Perm (Fin p)), avgWord φ k (x ∘ τ) = avgWord φ k x)
    (hpair : (∑ x, avgWord φ k x * labelled ψ x) = coeff (tensorWord φ) (labelled ψ) k)
    (hψ : ∑ A, ψ A * ψ A = 1)
    (d : ℝ) (hd : 0 ≤ d) (hk : ∀ a b, 0 ≤ K a b) (hk' : ∀ a b, K a b ≤ 1)
    (hrow : ∀ a, ∑ b, K a b ≤ d) (hdiag : ∀ a, K a a = 0)
    (hm : (0 : ℝ) < Fintype.card B)
    (hC : ∀ j z, |φ j z| ≤ Real.sqrt (8 / (Fintype.card B : ℝ)))
    (δ : ℝ) (hgrad : ∀ j x y, K x y ≠ 0 →
      |φ (k j) x - φ (k j) y| ≤ δ * Real.sqrt (8 / (Fintype.card B : ℝ)))
    (t R : ℝ) (hr : 0 ≤ R)
    (hsize : t ^ 2 * (p : ℝ) ^ 4 * d * δ ^ 2 * 8 ^ p ≤ (Fintype.card B : ℝ) * R ^ 2) :
    |(t * e - t * E) * coeff (tensorWord φ) (labelled ψ) k| ≤ R := by
  let m := (Fintype.card B : ℝ)
  have hg (x : Fin p → B) (i : Fin p) (y : B) (hy : K (x i) y ≠ 0) :
      |avgWord φ k x - avgWord φ k (Function.update x i y)| ≤
        δ * Real.sqrt (8 / m) ^ p :=
    avgWord_gradient φ k x i y _ _ hC (fun j => hgrad j _ _ hy)
  have h := mode_residual_sq K hs _ hv ψ E e hE he hψ _ d hd hk hk' hrow hdiag hg
  rw [hpair] at h
  have hsq : (δ * Real.sqrt (8 / m) ^ p) ^ 2 * m ^ p = δ ^ 2 * 8 ^ p := by
    rw [mul_pow, pow_right_comm, Real.sq_sqrt (by positivity), mul_assoc, ← mul_pow,
      div_mul_cancel₀ _ hm.ne']
  suffices hh : |(t * e - t * E) * coeff (tensorWord φ) (labelled ψ) k| ≤ |R| by
    simpa [abs_of_nonneg hr] using hh
  rw [← sq_le_sq]
  apply le_of_mul_le_mul_left _ hm
  calc
    _ = t ^ 2 * (m * ((e - E) * coeff (tensorWord φ) (labelled ψ) k) ^ 2) := by
      dsimp [m]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (sq_nonneg t)).trans (by
      rw [mul_assoc ((p : ℝ) ^ 4 * d), hsq]
      exact (le_of_eq (by ring : t ^ 2 * ((p : ℝ) ^ 4 * d * (δ ^ 2 * 8 ^ p)) =
        t ^ 2 * (p : ℝ) ^ 4 * d * δ ^ 2 * 8 ^ p)).trans hsize)

end Averaging


section WordCutoff
variable {L : Fin 3 → ℕ} {s p M : ℕ}

def lowWords (L : Fin 3 → ℕ) (M p : ℕ) : Finset (Fin p → Lattice L) :=
  univ.filter fun k => ∀ r, (∃ i, (k r i).val ≠ 0) ∧ ∀ i, (k r i).val < M

lemma lowWords_card (L : Fin 3 → ℕ) (M p : ℕ) :
    (lowWords L M p).card ≤ (M ^ 3) ^ p := by
  let f : ↥(lowWords L M p) → Fin p → Fin 3 → Fin M :=
    fun k r i => ⟨(k.val r i).val, ((mem_filter.mp k.property).2 r).2 i⟩
  have hf : Function.Injective f := by
    intro a b e
    exact Subtype.ext (funext fun r => funext fun i => Fin.ext
      (congrArg (@Fin.val M) (congrFun (congrFun e r) i)))
  simpa using Fintype.card_le_of_injective f hf

lemma cutoff_cover (hsM : ∀ i, 2 * L i ≤ M * s) (k : Fin p → Lattice L)
    (hl : k ∉ lowWords L M p) (hh : k ∉ highWords L s p) :
    ∃ r, ∀ i, (k r i).val = 0 := by
  by_contra! h
  apply hl
  refine mem_filter.mpr ⟨mem_univ _, fun r => ⟨h r, fun i => ?_⟩⟩
  by_contra! hi
  exact hh (mem_filter.mpr ⟨mem_univ _, r, i, (hsM i).trans (Nat.mul_le_mul_right s hi)⟩)

lemma cutoff_mass (s M : ℕ) (hs : 0 < s) (hsM : ∀ i, 2 * L i ≤ M * s)
    (a : (Fin p → Lattice L) → ℝ) (t E : ℝ) (ht : 0 < t)
    (hn : ∑ k, a k ^ 2 = 1)
    (hz : ∀ k : Fin p → Lattice L, (∃ r, ∀ i, (k r i).val = 0) → a k = 0)
    (hh : 2 * (s : ℝ) * (∑ k ∈ highWords L s p, a k ^ 2) ≤
      96 * (s : ℝ) ^ 3 * E + 24 * (p : ℝ) ^ 2) :
    1 ≤ (∑ k ∈ lowWords L M p, a k ^ 2) + 12 * (p : ℝ) ^ 2 / s +
      (48 * (s : ℝ) ^ 2 / t) * (t * E) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hu : (1 : ℝ) ≤ (∑ k ∈ lowWords L M p, a k ^ 2) + ∑ k ∈ highWords L s p, a k ^ 2 := by
    rw [← hn]
    let f := fun k => a k ^ 2
    have he (T : Finset (Fin p → Lattice L)) :
        ∑ k ∈ T, f k = ∑ k, if k ∈ T then f k else 0 := by
      rw [← sum_filter]
      simp
    change (∑ k, f k) ≤ (∑ k ∈ lowWords L M p, f k) + ∑ k ∈ highWords L s p, f k
    rw [he (lowWords L M p), he (highWords L s p), ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    by_cases hl : k ∈ lowWords L M p
    · rw [ite_eq_left hl]
      exact le_add_of_nonneg_right (by split; exact sq_nonneg _; exact le_rfl)
    by_cases h : k ∈ highWords L s p
    · rw [ite_eq_right hl, ite_eq_left h, zero_add]
    simp [hl, h, f, hz k (cutoff_cover hsM k hl h)]
  refine hu.trans ?_
  rw [add_assoc]
  apply add_le_add_right
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 * s)
  exact hh.trans (le_of_eq (by field_simp; ring))

lemma norm_coeff_word {B : Type*} [Fintype B] [DecidableEq B]
    (φ : B → B → ℝ) (ho : ∀ j k, ∑ x, φ j x * φ k x = if j = k then 1 else 0)
    (ψ : ParticleSet B p → ℝ) (hn : ∑ A, ψ A * ψ A = 1) :
    ∑ k, coeff (tensorWord φ) (labelled ψ) k ^ 2 = 1 := by
  have h₁ : ∀ j k : Fin p → B, ∑ x, tensorWord φ j x * tensorWord φ k x =
      if j = k then 1 else 0 := tMode_orth (X := fun _ : Fin p => B)
        (fun _ => φ) (fun _ => ho)
  simp_rw [sq, modes_parseval _ h₁, labelled_orth, hn]

lemma norm_coeff_le_one {J : Type*} [Fintype J] (a : J → ℝ)
    (ha : ∑ j, a j ^ 2 = 1) (j : J) : |a j| ≤ 1 := by
  have h := (single_le_sum (fun k _ => sq_nonneg (a k)) (mem_univ j)).trans_eq ha
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end WordCutoff


section BoxUpper
open Real
variable {L : Fin 3 → ℕ} {p M s : ℕ}

def lossFactor (p s M : ℕ) (t R : ℝ) : ℝ :=
  12 * (p : ℝ) ^ 2 / s + 96 * (s : ℝ) ^ 2 / t + ((M : ℝ) ^ 3) ^ p * R

/-- A weighted comparison on one fixed sector. No lower bound on the dimension
of the low-frequency subspace is needed. -/
lemma fixed_upper {I : Type*} [Fintype I]
    (φ : Lattice L → Lattice L → ℝ) (ψ : I → ParticleSet (Lattice L) p → ℝ)
    (E : I → ℝ) (e w : (Fin p → Lattice L) → ℝ)
    (t R : ℝ) (ht : 0 < t) (hr : 0 ≤ R) (hs : 0 < s)
    (hsM : ∀ i, 2 * L i ≤ M * s)
    (ho : ∀ j k, ∑ x, φ j x * φ k x = if j = k then 1 else 0)
    (hn : ∀ i, ∑ A, ψ i A * ψ i A = 1)
    (hE : ∀ i, 0 ≤ E i)
    (hz : ∀ i, ∀ k : Fin p → Lattice L, (∃ r, ∀ j, (k r j).val = 0) →
      coeff (tensorWord φ) (labelled (ψ i)) k = 0)
    (hb : ∀ k, ∑ i, (coeff (tensorWord φ) (labelled (ψ i)) k) ^ 2 ≤ w k)
    (hhi : ∀ i, 2 * (s : ℝ) * (∑ k ∈ highWords L s p,
      (coeff (tensorWord φ) (labelled (ψ i)) k) ^ 2) ≤
        96 * (s : ℝ) ^ 3 * E i + 24 * (p : ℝ) ^ 2)
    (hlo : ∀ i, ∀ k ∈ lowWords L M p,
      |(t * e k - t * E i) * coeff (tensorWord φ) (labelled (ψ i)) k| ≤ R) :
    ∑ i, exp (-t * E i) ≤ (∑ k ∈ lowWords L M p, exp (-t * e k) * w k) +
      lossFactor p s M t R * ∑ i, exp (-(t / 2) * E i) := by
  let a := fun i => coeff (tensorWord φ) (labelled (ψ i))
  have hnorm (i : I) : ∑ k, a i k ^ 2 = 1 := norm_coeff_word φ ho (ψ i) (hn i)
  have h := trace_upper_modes (lowWords L M p) a (fun i => t * E i) (fun k => t * e k)
    w (12 * (p : ℝ) ^ 2 / s) (48 * (s : ℝ) ^ 2 / t) R (fun i => mul_nonneg ht.le (hE i))
    (by positivity) (by positivity) hr
    (fun i k _ => norm_coeff_le_one _ (hnorm i) k)
    (fun i => cutoff_mass s M hs hsM (a i) t (E i) ht (hnorm i) (hz i) (hhi i))
    hlo (fun k _ => hb k)
  simp only [neg_mul, show ∀ u : ℝ, -(t / 2 * u) = -(t * u) / 2 from fun _ => by ring]
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => (exp_pos _).le)))
  unfold lossFactor
  refine add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right ?_ hr)
  exact_mod_cast lowWords_card L M p

lemma zero_coefficient (φ : Lattice L → Lattice L → ℝ)
    (hφ : ∀ k : Lattice L, (∀ i, (k i).val = 0) → ∀ x, φ k x = φ k k)
    (ψ : ParticleSet (Lattice L) p → ℝ)
    (ht : ∀ q, ∀ h : p = q + 1, topSector (h ▸ ψ : ParticleSet (Lattice L) (q + 1) → ℝ))
    (k : Fin p → Lattice L) (hk : ∃ r, ∀ j, (k r j).val = 0) :
    coeff (tensorWord φ) (labelled ψ) k = 0 := by
  obtain ⟨r,hr⟩ := hk
  cases p with
  | zero => exact Fin.elim0 r
  | succ q => exact coeff_zero_mode φ ψ (ht q rfl) k r (hφ _ hr)

end BoxUpper


section Choice
open Filter Real

lemma lossFactor_le {s N M p : ℕ} {t R ε c n : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hn : 0 < n)
    (ht : c * n ^ 2 ≤ t) (hsn : (s : ℝ) * N ≤ n)
    (h₁ : 36 * (p : ℝ) ^ 2 ≤ ε * s)
    (h₂ : 288 ≤ ε * c * (N : ℝ) ^ 2)
    (h₃ : ((M : ℝ) ^ 3) ^ p * R ≤ ε / 3) :
    lossFactor p s M t R ≤ ε := by
  have h0 : (0 : ℝ) < s := by exact_mod_cast hs
  have he : 0 < ε := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hc.le)
      (sq_nonneg (N : ℝ))
    linarith
  have a : 12 * (p : ℝ) ^ 2 / s ≤ ε / 3 := by rw [div_le_iff₀ h0]; linarith
  have b : 96 * (s : ℝ) ^ 2 / t ≤ ε / 3 := by
    rw [div_le_iff₀ ((by positivity : 0 < c * n ^ 2).trans_le ht)]
    calc
      _ ≤ ε * c * (N : ℝ) ^ 2 * (s : ℝ) ^ 2 / 3 := by
        linarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (s : ℝ))]
      _ = ε / 3 * (c * ((s : ℝ) * N) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hsn 2) hc.le).trans ht) (by positivity)
  unfold lossFactor
  linarith

lemma size_bound {p M n : ℕ} {C t R m : ℝ} (hn : 0 < n) (ht : 0 < t)
    (htC : t ≤ C * (n : ℝ) ^ 2) (hm : (n : ℝ) ^ 3 ≤ m)
    (hR : C ^ 2 * (p : ℝ) ^ 4 * 3 * ((M : ℝ) * π) ^ 2 * 8 ^ p ≤ R ^ 2 * n) :
    t ^ 2 * (p : ℝ) ^ 4 * 3 * ((M : ℝ) * π / n) ^ 2 * 8 ^ p ≤ m * R ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ (C * (n : ℝ) ^ 2) ^ 2 * (p : ℝ) ^ 4 * 3 * ((M : ℝ) * π / n) ^ 2 * 8 ^ p := by
      gcongr
    _ = C ^ 2 * (p : ℝ) ^ 4 * 3 * ((M : ℝ) * π) ^ 2 * 8 ^ p * (n : ℝ) ^ 2 := by
      field_simp
    _ ≤ (R ^ 2 * n) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hR (sq_nonneg _)
    _ = (n : ℝ) ^ 3 * R ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (sq_nonneg _)

lemma lattice_volume_ge {L : Fin 3 → ℕ} {n : ℕ} (hL : ∀ i, n ≤ L i) :
    n ^ 3 ≤ Fintype.card (Lattice L) := by
  have h := prod_le_prod₀ (s := (univ : Finset (Fin 3)))
    (f := fun _ => n) (g := L) (fun _ _ => Nat.zero_le _) (fun i _ => hL i)
  simpa [Lattice, Fintype.card_pi] using h

lemma upper_parameters {ε c C : ℝ} (hε : 0 < ε) (hc : 0 < c) (P : ℕ) :
    ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, ∀ L : Fin 3 → ℕ, (∀ i, n ≤ L i) →
      (∀ i, L i ≤ 3 * n) → ∀ t : ℝ, c * n ^ 2 ≤ t → t ≤ C * n ^ 2 →
        ∀ p ≤ P, ∃ (s : ℕ) (R δ : ℝ), 0 < s ∧ (∀ i, s ≤ L i) ∧
          (∀ i, 2 * L i ≤ M * s) ∧ 0 ≤ R ∧ (∀ i, (M : ℝ) * π / L i ≤ δ) ∧
          t ^ 2 * (p : ℝ) ^ 4 * 3 * δ ^ 2 * 8 ^ p ≤ (Fintype.card (Lattice L) : ℝ) * R ^ 2 ∧
          lossFactor p s M t R ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (288 / (ε * c))
  have hN' : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNn : 0 < N := by exact_mod_cast hN'
  have h₂ : 288 ≤ ε * c * (N : ℝ) ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hN
    rw [mul_comm (N : ℝ)] at hN
    have h₀ : 1 ≤ (N : ℝ) := by exact_mod_cast hNn
    exact hN.le.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  let M := 12 * N
  have hM : (0 : ℝ) < M := by unfold M; positivity
  refine ⟨M, ?_⟩
  have hp (p : ℕ) :
      ∀ᶠ n : ℕ in atTop, ∀ L : Fin 3 → ℕ, (∀ i, n ≤ L i) →
      (∀ i, L i ≤ 3 * n) → ∀ t : ℝ, c * n ^ 2 ≤ t → t ≤ C * n ^ 2 →
        ∃ (s : ℕ) (R δ : ℝ), 0 < s ∧ (∀ i, s ≤ L i) ∧
          (∀ i, 2 * L i ≤ M * s) ∧ 0 ≤ R ∧ (∀ i, (M : ℝ) * π / L i ≤ δ) ∧
          t ^ 2 * (p : ℝ) ^ 4 * 3 * δ ^ 2 * 8 ^ p ≤ (Fintype.card (Lattice L) : ℝ) * R ^ 2 ∧
          lossFactor p s M t R ≤ ε := by
    let R := ε / 3 / ((M : ℝ) ^ 3) ^ p
    have hr : 0 < R := by unfold R; positivity
    obtain ⟨S, hS⟩ := exists_nat_gt (36 * (p : ℝ) ^ 2 / ε)
    have hS' : 0 < S := by exact_mod_cast (lt_of_le_of_lt (by positivity) hS : (0 : ℝ) < S)
    let A := C ^ 2 * (p : ℝ) ^ 4 * 3 * ((M : ℝ) * π) ^ 2 * 8 ^ p
    obtain ⟨B, hB⟩ := exists_nat_gt (A / R ^ 2)
    filter_upwards [eventually_ge_atTop (S * N), eventually_ge_atTop B]
      with n hn hnb L hL hL' t ht ht'
    let s := n / N
    have hss : S ≤ s := (Nat.le_div_iff_mul_le hNn).mpr hn
    have hs := hS'.trans_le hss
    have hn₀ := (Nat.mul_pos hS' hNn).trans_le hn
    have hsn : s * N ≤ n := Nat.div_mul_le_self n N
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    refine ⟨s, R, (M : ℝ) * π / n, hs, fun i => (Nat.div_le_self _ _).trans (hL i),
      ?_, hr.le, ?_, ?_, ?_⟩
    · intro i
      have hq : n < (s + 1) * N := (Nat.div_lt_iff_lt_mul hNn).mp (Nat.lt_succ_self s)
      have hnq : n ≤ 2 * (s * N) := by
        have := Nat.mul_le_mul_right N (show s + 1 ≤ 2 * s by omega)
        rw [mul_assoc] at this
        omega
      calc
        2 * L i ≤ 2 * (3 * n) := Nat.mul_le_mul_left _ (hL' i)
        _ ≤ 2 * (3 * (2 * (s * N))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hnq)
        _ = M * s := by unfold M; ring
    · intro i
      exact div_le_div_of_nonneg_left (by positivity) hn' (by exact_mod_cast hL i)
    · refine size_bound hn₀ ((by positivity : 0 < c * (n : ℝ) ^ 2).trans_le ht)
        ht' (by exact_mod_cast lattice_volume_ge hL) ?_
      rw [div_lt_iff₀ (by positivity)] at hB
      exact hB.le.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hnb) (sq_nonneg _))
    · refine lossFactor_le hs hc hn' ht (by exact_mod_cast hsn) ?_ h₂ ?_
      · rw [div_lt_iff₀ hε] at hS
        exact hS.le.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hss) hε.le)
      · unfold R
        rw [mul_div_cancel₀ _ (by positivity : ((M : ℝ) ^ 3) ^ p ≠ 0)]
  have hall := (eventually_all_finite (range (P + 1)).finite_toSet).mpr
    (fun p _ => hp p)
  filter_upwards [hall] with n hn L hL hL' t ht ht' p h
  exact hn p (mem_range.mpr (by omega)) L hL hL' t ht ht'

end Choice


end
end Conjectures.EdgePublic.FerroSingleDeficitEntropy
