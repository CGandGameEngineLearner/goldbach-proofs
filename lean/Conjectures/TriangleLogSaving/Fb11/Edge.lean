import Conjectures.TriangleLogSaving.Fb11.Physical

noncomputable section
namespace FB11
open scoped Classical
open Filter

private def edgeWindow (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun x => n ≤ 4*x ∧ 2*x < n

private theorem edge_obs_iff (b : ℝ) (n q : ℕ) :
    q ∈ obs b n ↔ q < n ∧ n < 2*q ∧ 4*q ≤ 3*n ∧ Nat.Prime q ∧ actual b n (n-q) := by
  by_cases h : b = 1/2
  · simp only [obs, actual, ite_eq_left h, D, R, win, Finset.mem_filter, Finset.mem_range, and_assoc]
  · simp only [obs, actual, ite_eq_right h, A, R, hit, win, Finset.mem_filter, Finset.mem_range,
      and_assoc]

private theorem edge_card (b : ℝ) (n : ℕ) :
    (obs b n).card =
      ((edgeWindow n).filter fun x => Nat.Prime (n-x) ∧ actual b n x).card := by
  refine Finset.card_bij (fun q _ => n-q) ?_ ?_ ?_
  · intro q hq
    obtain ⟨hlt, hlo, hhi, hp, ha⟩ := (edge_obs_iff b n q).mp hq
    simp only [edgeWindow, Finset.mem_filter, Finset.mem_range]
    rw [Nat.sub_sub_self hlt.le]
    exact ⟨⟨by omega, by omega, by omega⟩, hp, ha⟩
  · intro q hq r hr h
    have hq' := ((edge_obs_iff b n q).mp hq).1
    have hr' := ((edge_obs_iff b n r).mp hr).1
    omega
  · intro x hx
    simp only [edgeWindow, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨⟨hlt, hlo, hhi⟩, hp, ha⟩ := hx
    refine ⟨n-x, (edge_obs_iff b n (n-x)).mpr ?_, Nat.sub_sub_self hlt.le⟩
    rw [Nat.sub_sub_self hlt.le]
    exact ⟨by omega, by omega, by omega, hp, ha⟩

private theorem edge_compare (s t B : Finset ℕ)
    (h : ∀ x ∉ B, x ∈ s → x ∈ t) : s.card ≤ B.card + t.card := by
  have hsub : s ⊆ B ∪ t := by
    intro x hx
    by_cases hb : x ∈ B
    · exact Finset.mem_union.mpr (Or.inl hb)
    · exact Finset.mem_union.mpr (Or.inr (h x hb hx))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem edge_shift (n Y h : ℕ) (hn : Y ≤ n) (hn' : n < Y+h)
    (P : ℕ → Prop) [DecidablePred P] :
    |(((edgeWindow n).filter P).card : ℝ) - (((box Y).filter P).card : ℝ)| ≤ 8 * h := by
  let B := Finset.Icc (Y/4) (Y/4+h) ∪ Finset.Icc (Y/2) (Y/2+h)
  have hB : B.card ≤ 8 * h := by
    apply (Finset.card_union_le _ _).trans
    rw [Nat.card_Icc, Nat.card_Icc]
    omega
  let s := (edgeWindow n).filter P
  let t := (box Y).filter P
  have hsame : ∀ x ∉ B, x ∈ s ↔ x ∈ t := by
    intro x hx
    simp only [B, Finset.mem_union, Finset.mem_Icc] at hx
    simp only [s, t, edgeWindow, box, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    exact and_congr (by omega) Iff.rfl
  have hst : s.card ≤ 8 * h + t.card :=
    (edge_compare s t B (fun x hx => (hsame x hx).mp)).trans (Nat.add_le_add_right hB _)
  have hts : t.card ≤ 8 * h + s.card :=
    (edge_compare t s B (fun x hx => (hsame x hx).mpr)).trans (Nat.add_le_add_right hB _)
  change |(s.card : ℝ) - t.card| ≤ 8 * h
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  constructor
  · exact_mod_cast hst
  · exact_mod_cast hts

theorem edge_bound (b : ℝ) (_hb : exponent b) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y → ∀ n ∈ J X Y,
    |((obs b n).card:ℝ) -
      (∑ x ∈ box Y, if Nat.Prime (n-x) ∧ actual b n x then (1:ℝ) else 0)| ≤ 8 * H X := by
  refine Eventually.of_forall ?_
  intro X Y _ n hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
  rw [edge_card b n, Finset.sum_boole]
  exact edge_shift n Y (H X) hlo hhi (fun x => Nat.Prime (n-x) ∧ actual b n x)

end FB11
end
