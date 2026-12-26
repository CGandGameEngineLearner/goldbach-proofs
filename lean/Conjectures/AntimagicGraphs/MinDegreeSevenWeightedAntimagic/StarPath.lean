import Mathlib

/-!
The lattice argument follows Lemma 2.3 of Deng and Yu, arXiv:2612.08507.
We use row vectors for steps (the transpose of their matrix), and sum over
all lattice points with a finitely supported indicator of the fiber.
-/
namespace WAM.StarPath

variable {X : Type} [Fintype X] [DecidableEq X]

def stepVec (i : X) : X → ℤ := Pi.single i 1

def stepMat (d : X → ℤ → X) (g : X → ℤ) : Matrix X X ℤ :=
  Matrix.of fun j h => stepVec (d j (g j)) h

lemma cof_shift (d : X → ℤ → X) (g : X → ℤ) (i j : X) :
    (stepMat d (g + stepVec j)).adjugate i j = (stepMat d g).adjugate i j := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  congr 1
  ext k h
  by_cases hj : k = j
  · subst k
    simp [Matrix.updateRow_apply]
  · simp [Matrix.updateRow_apply, hj, stepMat, stepVec, Pi.single_apply]

lemma cof_sum (d : X → ℤ → X) (g : X → ℤ) (i : X) (v : X → ℤ) :
    (∑ j, (stepMat d g).adjugate i j * v (d j (g j))) =
      (stepMat d g).det * v i := by
  let D := stepMat d g
  calc
    _ = ∑ j, ∑ h, (D.adjugate i j * D j h) * v h := by
      apply Finset.sum_congr rfl
      intro j _
      simp [D, stepMat, stepVec, Pi.single_apply]
    _ = ∑ h, (D.adjugate * D) i h * v h := by
      rw [Finset.sum_comm]
      simp only [Matrix.mul_apply, Finset.sum_mul]
    _ = _ := by
      rw [Matrix.adjugate_mul]
      simp [Matrix.smul_apply, Matrix.one_apply, D]

noncomputable def multiplicity (F : (X → ℤ) → (X → ℤ)) (d : X → ℤ → X) (b : X → ℤ) : ℤ :=
  ∑' g, (stepMat d g).det * (if F g = b then 1 else 0)

lemma mult_shift (F : (X → ℤ) → (X → ℤ)) (d : X → ℤ → X)
    (hstep : ∀ (g : X → ℤ) (j : X), F (g + stepVec j) = F g + stepVec (d j (g j)))
    (hfin : ∀ b : X → ℤ, {g | F g = b}.Finite)
    (b : X → ℤ) (i : X) :
    multiplicity F d b = multiplicity F d (b - stepVec i) := by
  classical
  let K := fun (j : X) (g : X → ℤ) =>
    (stepMat d g).adjugate i j * (if F g = b then (1 : ℤ) else 0)
  have hs (j : X) : Summable (K j) := by
    apply summable_of_ne_finset_zero (s := (hfin b).toFinset)
    intro g hg
    have hn : F g ≠ b := by simpa using hg
    simp [K, hn]
  let E := fun j : X => Equiv.addRight (stepVec j)
  have ht (j : X) : Summable (K j ∘ E j) := (E j).summable_iff.mpr (hs j)
  calc
    _ = ∑' g, ∑ j, K j g := by
      apply tsum_congr
      intro g
      exact (cof_sum d g i (fun _ => if F g = b then 1 else 0)).symm
    _ = ∑ j, ∑' g, K j g := Summable.tsum_finsetSum (fun j _ => hs j)
    _ = ∑ j, ∑' g, K j (E j g) := by
      exact Finset.sum_congr rfl fun j _ => ((E j).tsum_eq (K j)).symm
    _ = ∑' g, ∑ j, K j (E j g) := (Summable.tsum_finsetSum
      (f := fun j => K j ∘ E j) (fun j _ => ht j)).symm
    _ = _ := by
      apply tsum_congr
      intro g
      change (∑ j, (stepMat d (g + stepVec j)).adjugate i j *
          (if F (g + stepVec j) = b then 1 else 0)) = _
      simp only [cof_shift, hstep, ← eq_sub_iff_add_eq]
      exact cof_sum d g i (fun h => if F g = b - stepVec h then 1 else 0)

lemma constant_of_unit_steps (P : (X → ℤ) → ℤ)
    (hP : ∀ b i, P b = P (b - stepVec i)) (a b : X → ℤ) :
    P a = P b := by
  have hs (x : X → ℤ) (i : X) (t : ℤ) : P (x + Pi.single i t) = P x := by
    induction t using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [Pi.single_add, ← add_assoc]
      exact (hP _ i).trans (by simpa [stepVec] using ih)
    | pred n ih =>
      rw [Pi.single_sub, ← add_sub_assoc]
      exact (hP _ i).symm.trans ih
  let t := a - b
  have h (s : Finset X) : P (b + ∑ i ∈ s, Pi.single i (t i)) = P b := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm (Pi.single i (t i) : X → ℤ), ← add_assoc, hs, ih]
  have eq : ∑ i, Pi.single i (t i) = t := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  simpa [eq, show b + t = a by simp [t]] using h Finset.univ

lemma mult_one (F : (X → ℤ) → (X → ℤ)) (d : X → ℤ → X)
    (hstep : ∀ (g : X → ℤ) (j : X), F (g + stepVec j) = F g + stepVec (d j (g j)))
    (hdisp : (Set.range fun g => F g - g).Finite)
    (T c : X → ℤ)
    (htail : ∀ g, T ≤ g → F g = g + c ∧ ∀ j, d j (g j) = j)
    (b : X → ℤ) : multiplicity F d b = 1 := by
  have hfin (y : X → ℤ) : {g | F g = y}.Finite := by
    apply (hdisp.image (fun v => y - v)).subset
    intro g hg
    refine ⟨F g - g, ⟨g, rfl⟩, ?_⟩
    dsimp only
    rw [show F g = y from hg, sub_sub_cancel]
  obtain ⟨U, hU⟩ := hdisp.bddAbove
  have hbound (g : X → ℤ) : F g - g ≤ U := hU ⟨g, rfl⟩
  have hc : c ≤ U := by simpa [(htail T le_rfl).1] using hbound T
  let b₀ := T + U
  let g₀ := b₀ - c
  have hg₀ : T ≤ g₀ := le_sub_iff_add_le.mpr (add_le_add_right hc T)
  obtain ⟨hF, hd⟩ := htail g₀ hg₀
  have heq : F g₀ = b₀ := hF.trans (sub_add_cancel _ _)
  have hD : stepMat d g₀ = 1 := by
    ext j k
    simp [stepMat, stepVec, Matrix.one_apply, hd, Pi.single_apply, eq_comm]
  have hu (g : X → ℤ) (hg : F g = b₀) : g = g₀ := by
    have hT : T ≤ g := by
      have hi := hbound g
      rw [hg] at hi
      exact (sub_le_iff_le_add'.mp hi |> le_of_add_le_add_right)
    exact eq_sub_iff_add_eq.mpr ((htail g hT).1.symm.trans hg)
  rw [constant_of_unit_steps _ (mult_shift F d hstep hfin) b b₀, multiplicity]
  rw [tsum_eq_single g₀]
  · simp [hD, heq]
  · intro g hg
    simp [show F g ≠ b₀ from fun e => hg (hu g e)]


lemma const_segment {A : Type} (f : ℤ → A) (l r : ℤ) (hlr : l ≤ r)
    (h : ∀ t, l ≤ t → t < r → f (t + 1) = f t) : f r = f l := by
  have he : r = l + ((r - l).toNat : ℤ) := by omega
  generalize (r - l).toNat = n at he
  induction n generalizing r with
  | zero => simp [he]
  | succ n ih =>
    have ht := h (r - 1) (by omega) (by omega)
    rw [sub_add_cancel] at ht
    exact ht.trans (ih (r - 1) (by omega) (fun t ht ht' => h t ht (by omega)) (by omega))

lemma path_tail (γ : ℤ → X → ℤ) (d : ℤ → X) (j : X)
    (hs : ∀ t, γ (t+1) = γ t + stepVec (d t))
    (hf : {t | d t ≠ j}.Finite) :
    (Set.range (fun t => γ t - Pi.single j t)).Finite ∧
    ∃ T, ∀ t, T ≤ t → d t = j ∧ γ t - Pi.single j t = γ T - Pi.single j T := by
  let δ := fun t => γ t - Pi.single j t
  have hδ (t : ℤ) (ht : d t = j) : δ (t+1) = δ t := by
    simp only [δ, hs, ht, stepVec, Pi.single_add]
    abel
  obtain ⟨L, hL⟩ := hf.bddBelow
  obtain ⟨U, hU⟩ := hf.bddAbove
  let T := max L (U + 1)
  have hpos (t : ℤ) (ht : T ≤ t) : d t = j := by
    by_contra hn
    have := hU (show t ∈ {s | d s ≠ j} from hn)
    unfold T at ht
    omega
  have ht (t : ℤ) (h : T ≤ t) : δ t = δ T :=
    const_segment δ T t h fun s hs _ => hδ _ (hpos s hs)
  refine ⟨?_, T, fun t h => ⟨hpos t h, ht t h⟩⟩
  have hLT : L ≤ T := le_max_left _ _
  apply ((Set.finite_Icc L T).image δ).subset
  rintro _ ⟨t, rfl⟩
  rcases le_total T t with h|h
  · exact ⟨T, ⟨hLT, le_rfl⟩, (ht t h).symm⟩
  rcases le_total L t with hl|hl
  · exact ⟨t, ⟨hl, h⟩, rfl⟩
  refine ⟨L, ⟨le_rfl, hLT⟩, const_segment δ t L hl ?_⟩
  intro s _ hs
  exact hδ s (by
    by_contra hn
    exact not_le.mpr hs (hL (show s ∈ {t | d t ≠ j} from hn)))

def pathSum (γ : X → ℤ → X → ℤ) (g : X → ℤ) : X → ℤ := ∑ i, γ i (g i)

/-- Lattice-path lemma, including its signed counting identity. -/
theorem lattice_count (γ : X → ℤ → X → ℤ) (d : X → ℤ → X)
    (hs : ∀ j t, γ j (t+1) = γ j t + stepVec (d j t))
    (hf : ∀ j, {t | d j t ≠ j}.Finite)
    (b : X → ℤ) : multiplicity (pathSum γ) d b = 1 := by
  let δ := fun (j : X) (t : ℤ) => γ j t - Pi.single j t
  have hrr (j : X) : (Set.range (δ j)).Finite :=
    (path_tail _ _ j (hs j) (hf j)).1
  choose T hT using fun j => (path_tail _ _ j (hs j) (hf j)).2
  have he (g : X → ℤ) : pathSum γ g - g = ∑ j, δ j (g j) := by
    simp only [δ, pathSum, Finset.sum_sub_distrib]
    congr 1
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  apply mult_one _ _ _ _ T (∑ j, δ j (T j))
  · intro g hg
    refine ⟨?_, fun j => (hT j (g j) (hg j)).1⟩
    rw [add_comm, ← sub_eq_iff_eq_add, he]
    exact Finset.sum_congr rfl fun j _ => (hT j (g j) (hg j)).2
  · intro g j
    rw [← sub_eq_iff_eq_add', pathSum, pathSum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · simp [stepVec, hs]
    · intro k _ hk
      simp [stepVec, Pi.single_apply, hk]
    · simp
  · apply ((Set.Finite.pi' (t := fun j => Set.range (δ j)) hrr).image
      (fun p => ∑ j, p j)).subset
    rintro _ ⟨g, rfl⟩
    exact ⟨fun j => δ j (g j), fun j => ⟨g j, rfl⟩, (he g).symm⟩

theorem lattice_exists (γ : X → ℤ → X → ℤ) (d : X → ℤ → X)
    (hs : ∀ j t, γ j (t+1) = γ j t + stepVec (d j t))
    (hf : ∀ j, {t | d j t ≠ j}.Finite)
    (b : X → ℤ) : ∃ g, pathSum γ g = b := by
  by_contra! hn
  have h := lattice_count γ d hs hf b
  simp [multiplicity, hn] at h

end WAM.StarPath
