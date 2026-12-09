import Mathlib

open MeasureTheory

theorem TfcRadiusConditionalRefutation :
  (by
    classical
    exact open MeasureTheory in
    let X := EuclideanSpace ℝ (Fin 3)
    let data : ℝ → ((X → ℝ) → Prop) × ((X → ℝ) → ℝ) × ((X → ℝ) → Prop) := fun q =>
      let N : ℕ := 3
      let α : ℝ := 1
      let p : ℝ := 6
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal q) volume ∧
          ¬ (u =ᵐ[volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      (admissible, E, ground)
    let V : (X → ℝ) → ℝ := fun u => ∫ x : X, min (1 : ℝ) ((u x)^2)
    let I : Set ℝ := Set.Icc (19/2) (21/2)
    (∀ q ∈ I, ∃ u, (data q).2.2 u) ∧
      ∀ B : Set ℝ, IsClosed B →
        IsClosed {q | q ∈ I ∧ ∃ u, (data q).2.2 u ∧ V u ∈ B}) →
  (by
    classical
    exact open MeasureTheory in
    let X := EuclideanSpace ℝ (Fin 3)
    let data : ℝ → ((X → ℝ) → Prop) × ((X → ℝ) → ℝ) × ((X → ℝ) → Prop) := fun q =>
      let N : ℕ := 3
      let α : ℝ := 1
      let p : ℝ := 6
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal q) volume ∧
          ¬ (u =ᵐ[volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      (admissible, E, ground)
    let V : (X → ℝ) → ℝ := fun u => ∫ x : X, min (1 : ℝ) ((u x)^2)
    let I : Set ℝ := Set.Icc (19/2) (21/2)
    ∀ q ∈ I, ∀ w, (data q).1 w → 2 < V w → V w < 3 →
      ∃ v, (data q).1 v ∧ (data q).2.1 v < (data q).2.1 w) →
  (by
    classical
    exact open MeasureTheory in
    let X := EuclideanSpace ℝ (Fin 3)
    let data : ℝ → ((X → ℝ) → Prop) × ((X → ℝ) → ℝ) × ((X → ℝ) → Prop) := fun q =>
      let N : ℕ := 3
      let α : ℝ := 1
      let p : ℝ := 6
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal q) volume ∧
          ¬ (u =ᵐ[volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      (admissible, E, ground)
    let V : (X → ℝ) → ℝ := fun u => ∫ x : X, min (1 : ℝ) ((u x)^2)
    let I : Set ℝ := Set.Icc (19/2) (21/2)
    (∃ w, (data (19/2)).1 w ∧
      ∀ v, (data (19/2)).1 v → 2 < V v →
        (data (19/2)).2.1 w < (data (19/2)).2.1 v) ∧
    (∃ w, (data (21/2)).1 w ∧
      ∀ v, (data (21/2)).1 v → V v < 3 →
        (data (21/2)).2.1 w < (data (21/2)).2.1 v)) →
  (by
    classical
    exact (
    open MeasureTheory in
    ∀ (N : ℕ) (α p q : ℝ),
      0 < N → 0 < α → α < (N : ℝ) → 1 + α / (N : ℝ) < p →
      2 * (N : ℝ) * p / ((N : ℝ) + α) < q →
    let X := EuclideanSpace ℝ (Fin N);
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
    let potential : (X → ℝ) → X → ℝ := fun u x =>
      ∫ y : X, K (x-y) * |u y|^p;
    let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
    let C : (X → ℝ) → ℝ := fun u =>
      (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
    let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
    let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
    let admissible : (X → ℝ) → Prop := fun u =>
      MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal q) volume ∧
        ¬ (u =ᵐ[volume] (fun _ => 0)) ∧ P u = 0;
    let ground : (X → ℝ) → Prop := fun u =>
      admissible u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
      (∀ w, admissible w → E u ≤ E w);
    ∀ u v : X → ℝ, ground u → ground v →
      ∃ a : X, ∀ᵐ x ∂volume, u x = v (x-a)
    ) → False) := by
  classical
  intro hC hD hE hblue
  let X := EuclideanSpace ℝ (Fin 3)
  let data : ℝ → ((X → ℝ) → Prop) × ((X → ℝ) → ℝ) × ((X → ℝ) → Prop) := fun q =>
    let N : ℕ := 3
    let α : ℝ := 1
    let p : ℝ := 6
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
    let potential : (X → ℝ) → X → ℝ := fun u x =>
      ∫ y : X, K (x-y) * |u y|^p;
    let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
    let C : (X → ℝ) → ℝ := fun u =>
      (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
    let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
    let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
    let admissible : (X → ℝ) → Prop := fun u =>
      MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal q) volume ∧
        ¬ (u =ᵐ[volume] (fun _ => 0)) ∧ P u = 0;
    let ground : (X → ℝ) → Prop := fun u =>
      admissible u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
      (∀ w, admissible w → E u ≤ E w);
    (admissible, E, ground)
  let V : (X → ℝ) → ℝ := fun u => ∫ x : X, min (1 : ℝ) ((u x)^2)
  let I : Set ℝ := Set.Icc (19/2) (21/2)
  change ((∀ q ∈ I, ∃ u, (data q).2.2 u) ∧
    ∀ B : Set ℝ, IsClosed B →
      IsClosed {q | q ∈ I ∧ ∃ u, (data q).2.2 u ∧ V u ∈ B}) at hC
  change (∀ q ∈ I, ∀ w, (data q).1 w → 2 < V w → V w < 3 →
    ∃ v, (data q).1 v ∧ (data q).2.1 v < (data q).2.1 w) at hD
  change ((∃ w, (data (19/2)).1 w ∧
    ∀ v, (data (19/2)).1 v → 2 < V v →
      (data (19/2)).2.1 w < (data (19/2)).2.1 v) ∧
  (∃ w, (data (21/2)).1 w ∧
    ∀ v, (data (21/2)).1 v → V v < 3 →
      (data (21/2)).2.1 w < (data (21/2)).2.1 v)) at hE
  let A : Set ℝ := {q | q ∈ I ∧ ∃ u, (data q).2.2 u ∧ V u ≤ 2}
  let B : Set ℝ := {q | q ∈ I ∧ ∃ u, (data q).2.2 u ∧ 3 ≤ V u}
  have hA : IsClosed A := hC.2 (Set.Iic 2) isClosed_Iic
  have hB : IsClosed B := hC.2 (Set.Ici 3) isClosed_Ici
  have hcover : I ⊆ A ∪ B := by
    intro q hq
    obtain ⟨u, hu⟩ := hC.1 q hq
    by_cases hl : V u ≤ 2
    · exact Or.inl ⟨hq, u, hu, hl⟩
    by_cases hr : 3 ≤ V u
    · exact Or.inr ⟨hq, u, hu, hr⟩
    obtain ⟨v,hv,hlt⟩ := hD q hq u hu.1 (lt_of_not_ge hl) (lt_of_not_ge hr)
    exact False.elim ((not_lt_of_ge (hu.2.2.2 v hv)) hlt)
  have hleft : (I ∩ A).Nonempty := by
    have hi : (19/2 : ℝ) ∈ I := by norm_num [I, Set.mem_Icc]
    obtain ⟨u, hu⟩ := hC.1 _ hi
    obtain ⟨w, hw, hedge⟩ := hE.1
    refine ⟨19/2, hi, hi, u, hu, le_of_not_gt ?_⟩
    intro hbad
    exact (not_lt_of_ge (hu.2.2.2 w hw)) (hedge u hu.1 hbad)
  have hright : (I ∩ B).Nonempty := by
    have hi : (21/2 : ℝ) ∈ I := by norm_num [I, Set.mem_Icc]
    obtain ⟨u, hu⟩ := hC.1 _ hi
    obtain ⟨w, hw, hedge⟩ := hE.2
    refine ⟨21/2, hi, hi, u, hu, le_of_not_gt ?_⟩
    intro hbad
    exact (not_lt_of_ge (hu.2.2.2 w hw)) (hedge u hu.1 hbad)
  have hcon : IsPreconnected I := isPreconnected_Icc
  obtain ⟨q,hq,ha,hb⟩ := (isPreconnected_closed_iff.mp hcon) A B hA hB hcover hleft hright
  obtain ⟨_,u,hu,hs⟩ := ha
  obtain ⟨_,v,hv,hl⟩ := hb
  have hcrit : (2*(3:ℝ)*6)/((3:ℝ)+1) < q := by
    have hmin : (19/2:ℝ) ≤ q := hq.1
    linarith
  obtain ⟨a, hshift⟩ := hblue 3 1 6 q (by decide) (by norm_num) (by norm_num)
    (by norm_num) hcrit u v hu hv
  have hVs : V u = V v := by
    calc
      V u = ∫ x : X, min (1 : ℝ) ((v (x-a))^2) := by
        apply integral_congr_ae
        filter_upwards [hshift] with x hx
        rw [hx]
      _ = V v := integral_sub_right_eq_self (μ := volume) (fun x : X => min (1 : ℝ) ((v x)^2)) a
  linarith

#print axioms TfcRadiusConditionalRefutation
