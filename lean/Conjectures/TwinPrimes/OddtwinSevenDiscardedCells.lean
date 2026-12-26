import Conjectures.TwinPrimes.OddtwinDoubleCuspCell
import Conjectures.TwinPrimes.OddtwinMinimalPrimeCell
import Conjectures.TwinPrimes.OddtwinCartierWedgeCell
import Conjectures.TwinPrimes.OddtwinSevenDiscardedCells.Subdivide

/- SPDX-License-Identifier: Apache-2.0
   Zero-remainder 4-way partition of the discarded p=7 cells into
   double-cusp, minimal-prime, Cartier-wedge, and fourth-moment regions. -/

namespace OddtwinSevenCut

private lemma classify_cut (i j : ℕ) (hx : 2400 ≤ j) (_ : j ≤ i) (hz : i < 3420)
    (hn : ¬ (i + 7200 ≤ 4 * (j + 1) ∧ 5 * i + 2 * j ≤ 3 * 7200 ∧ 7200 + 5 * j ≤ 7 * (i + 1) ∧ (14 * j + 8 * i ≤ 9 * 7200 ∨ j + 6 * i ≤ 3 * 7200))) :
    (5 * i + 2 * j > 3 * 7200) ∨
    (4 * (7200 - 2 * (j + 1)) > 7200 ∧ i + 2 * (7200 - 2 * (j + 1)) > 7200) ∨
    (7200 + (7 - 2) * j > 7 * (i + 1)) ∨
    (5 * i + 2 * j ≤ 3 * 7200 ∧ i + 7200 ≤ 4 * (j + 1) ∧ 8 * j ≥ 3 * 7200 ∧
      14 * j + 8 * i > 9 * 7200 ∧ j + 6 * i > 3 * 7200) := by
  by_cases h1 : 5 * i + 2 * j > 3 * 7200
  · exact Or.inl h1
  by_cases h2 : 4 * (7200 - 2 * (j + 1)) > 7200 ∧ i + 2 * (7200 - 2 * (j + 1)) > 7200
  · exact Or.inr (Or.inl h2)
  by_cases h3 : 7200 + (7 - 2) * j > 7 * (i + 1)
  · exact Or.inr (Or.inr (Or.inl h3))
  refine Or.inr (Or.inr (Or.inr ?_))
  by_contra h4
  exact hn (by omega)

private lemma vanish_sum {α : Type*} {β : Type*} {γ : Type*} {δ : Type*}
    (P : (α → β → γ → δ → ℝ) → Prop)
    (hzero : P (fun _ _ _ _ => 0))
    (hadd : ∀ {x y}, P x → P y → P (fun a b c d => x a b c d + y a b c d))
    {ι : Type*} (T : Finset ι) (f : ι → α → β → γ → δ → ℝ)
    (ht : ∀ x ∈ T, P (f x)) :
    P (fun a b c d => ∑ x ∈ T, f x a b c d) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using hzero
  | @insert x T hx ih =>
    have heq : (fun a b c d => ∑ y ∈ insert x T, f y a b c d) =
        (fun a b c d => f x a b c d + ∑ y ∈ T, f y a b c d) := by
      funext a b c d
      exact Finset.sum_insert hx
    rw [heq]
    exact hadd (ht x (Finset.mem_insert_self x T))
      (ih (fun y hy => ht y (Finset.mem_insert_of_mem hy)))

private lemma vanish_discarded_grid {α : Type*} {β : Type*} {γ : Type*} {δ : Type*}
    (P : (α → β → γ → δ → ℝ) → Prop)
    (hzero : P (fun _ _ _ _ => 0))
    (hadd : ∀ {x y}, P x → P y → P (fun a b c d => x a b c d + y a b c d))
    (lo hi : ℕ) (keep : ℕ → ℕ → Prop)
    [d1 : DecidablePred (fun x : ℕ × ℕ => x.2 ≤ x.1)]
    [d2 : DecidablePred (fun x : ℕ × ℕ => keep x.1 x.2)]
    (f : ℕ → ℕ → α → β → γ → δ → ℝ)
    (ht : ∀ i j : ℕ, lo ≤ j → j ≤ i → i < hi → ¬ keep i j → P (f i j)) :
    P (fun a b c d =>
      (∑ x ∈ (Finset.Ico lo hi ×ˢ Finset.Ico lo hi).filter (fun x : ℕ × ℕ => x.2 ≤ x.1),
        f x.1 x.2 a b c d) -
      (∑ x ∈ ((Finset.Ico lo hi ×ˢ Finset.Ico lo hi).filter (fun x : ℕ × ℕ => x.2 ≤ x.1)).filter
        (fun x : ℕ × ℕ => keep x.1 x.2), f x.1 x.2 a b c d)) := by
  let grid := (Finset.Ico lo hi ×ˢ Finset.Ico lo hi).filter (fun x : ℕ × ℕ => x.2 ≤ x.1)
  have heq : (fun a b c d =>
      (∑ x ∈ grid, f x.1 x.2 a b c d) -
      (∑ x ∈ grid.filter (fun x : ℕ × ℕ => keep x.1 x.2), f x.1 x.2 a b c d)) =
      (fun a b c d =>
      ∑ x ∈ grid.filter (fun x : ℕ × ℕ => ¬ keep x.1 x.2), f x.1 x.2 a b c d) := by
    funext a b c d
    exact sub_eq_iff_eq_add'.mpr
      (Finset.sum_filter_add_sum_filter_not grid (fun x : ℕ × ℕ => keep x.1 x.2)
        (fun x => f x.1 x.2 a b c d)).symm
  rw [heq]
  apply vanish_sum P hzero hadd
  rintro ⟨i, j⟩ hp
  have h1 := Finset.mem_filter.mp hp
  have h2 := Finset.mem_filter.mp h1.1
  have h3 := Finset.mem_product.mp h2.1
  exact ht i j (Finset.mem_Ico.mp h3.2).1 h2.2 (Finset.mem_Ico.mp h3.1).2 h1.2

private lemma vanish_add {α : Type*} {β : Type*} (good : ℕ → α → β → Prop)
    (H1 H2 : ℝ → ℕ → α → β → ℝ)
    (hx : ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H1 κ n s h| ≤ ε)
    (hy : ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H2 κ n s h| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H1 κ n s h + H2 κ n s h| ≤ ε := by
  intro ε hε
  obtain ⟨u, hu, hf⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨v, hv, hg⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨min u v, lt_min hu hv, fun κ hκ hκ' => ?_⟩
  filter_upwards [hf κ hκ (le_min_iff.mp hκ').1, hg κ hκ (le_min_iff.mp hκ').2] with n ha hb
  intro s h hh
  exact (abs_add_le _ _).trans ((add_le_add (ha s h hh) (hb s h hh)).trans_eq (add_halves ε))

private lemma vanish_zero {α : Type*} {β : Type*} (good : ℕ → α → β → Prop) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |(0 : ℝ)| ≤ ε := by
  intro ε hε
  exact ⟨1, one_pos, fun _ _ _ => Filter.Eventually.of_forall fun _ _ _ _ => by simpa using hε.le⟩

end OddtwinSevenCut

theorem Conjectures.TwinPrimes.OddtwinSevenDiscardedCells : (
by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] [CharP F 7],
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let grid := ((Finset.Ico 2400 3420) ×ˢ (Finset.Ico 2400 3420)).filter (fun p : ℕ × ℕ => p.2 ≤ p.1)
    let c : ℝ := 3781749/10000000
    let k : ℝ := c^2-1426217/10000000
    let step := fun i : ℕ =>
      if 8*(i+1) ≥ 3*7200 then (0:ℝ) else
      let t : ℝ := (i + 1/2 : ℝ)/7200
      let top := min (min (4*t-1) ((3-2*t)/5)) (max ((9-14*t)/8) ((3-t)/6))
      let m := max (365/1000) ((top+t+(1-2*t)/7)/2)
      (⌊(10:ℝ)^7 * ((t-c)*(m-c)-k)/(m-1/3)⌋ : ℝ) / 10^7
    let keep := fun i j : ℕ =>
      i+7200 ≤ 4*(j+1) ∧ 5*i+2*j ≤ 3*7200 ∧ 7200+5*j ≤ 7*(i+1) ∧
      (14*j+8*i ≤ 9*7200 ∨ j+6*i ≤ 3*7200)
    let live := grid.filter (fun p => keep p.1 p.2)
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    let S := fun (T : Finset (ℕ × ℕ)) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      ∑ x ∈ T,
        let i := x.1
        let j := x.2
        let pair := fun (f g : ℝ → ℝ) => D κ n s h (Z n (box i) f) (Z n (box j) g)
        let t := fun x : ℝ => x-c
        let b := fun x : ℝ => x-1/3
        let o := fun _ : ℝ => (1:ℝ)
        (if i=j then (1:ℝ) else 2) *
          (pair t t - step i * pair o b - step j * pair b o - k * pair o o)
    vanish (fun κ n s h => S grid κ n s h - S live κ n s h)
) := by
  classical
  intro F _ _ _ q sing enc good labels wt Z y typ emp vanish model dir D grid c k step keep live box S
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hd : 7 ∣ 2 := (CharP.cast_eq_zero_iff F 7 2).mp (by exact_mod_cast h)
    omega
  apply OddtwinSevenCut.vanish_discarded_grid vanish
    (OddtwinSevenCut.vanish_zero (fun n s h => good n s h))
    (fun {x y} hx hy => OddtwinSevenCut.vanish_add (fun n s h => good n s h) x y hx hy)
    2400 3420 keep
    (fun i j κ n s h =>
      let pair := fun (a b : ℝ → ℝ) => D κ n s h (Z n (box i) a) (Z n (box j) b)
      let t := fun z : ℝ => z - c
      let b := fun z : ℝ => z - 1 / 3
      let o := fun _ : ℝ => (1 : ℝ)
      (if i = j then (1 : ℝ) else 2) *
        (pair t t - step i * pair o b - step j * pair b o - k * pair o o))
  intro i j hj0 hji hi1 hn
  rcases OddtwinSevenCut.classify_cut i j hj0 hji hi1 hn with h1 | h2' | h3 | h4
  · exact Conjectures.TwinPrimes.OddtwinDoubleCuspCell F h2 i j hj0 hji hi1 h1 c k (step i) (step j)
  · exact Conjectures.TwinPrimes.OddtwinMinimalPrimeCell F h2 i j hj0 hji hi1 h2' c k (step i) (step j)
  · exact Conjectures.TwinPrimes.OddtwinCartierWedgeCell 7 F (Or.inr rfl) i j hj0 hji hi1 h3 c k (step i) (step j)
  · exact (OddtwinSevenDiscardedCellsCore.fourth_moment_cell_proof) F h2 i j hj0 hji hi1 h4 c k (step i) (step j)
