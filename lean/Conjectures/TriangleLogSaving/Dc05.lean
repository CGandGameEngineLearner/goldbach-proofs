import Conjectures.TriangleLogSaving.Dc05.Geo
import Conjectures.TriangleLogSaving.Dc05.Final

theorem Conjectures.TriangleLogSaving.Dc05 : (open scoped Classical in
let Sg := fun N : ℕ => 2 * ∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
 (1 - 1/((p:ℝ)-1)^2) * (if p ∣ N then ((p:ℝ)-1)/((p:ℝ)-2) else 1)
∀ H : ℕ, 1 ≤ H → ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ K : ℕ, k₀ ≤ K → 4 ≤ K →
let Y : ℕ := 8^K
let L := Real.log Y
let δ := fun N : ℕ => Real.log ((N:ℝ)/Y)/6
let J := (Finset.Ico Y (2*Y)).filter fun (N : ℕ) => Even N ∧ (Y:ℝ)*(1+1/L^2) ≤ (N:ℝ)
let good := fun N : ℕ =>
 let X := N/2
 let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
 let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
 let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
 let D := (2^(K-1)*X-1).sqrt + 1
 let d := Real.sqrt ((2:ℝ)^(K-1)*X)
 let V : ℝ := (X:ℝ)/d
 let E := F.filter fun x => ¬x.Prime ∧ D < x/x.minFac
 let α := fun p : ℕ => Real.log (V/p)
 ∀ u : ℝ, 0 ≤ u → u ≤ δ N →
 let n := (E.filter fun x => α x.minFac ≤ u).card
 |(n:ℝ)*Real.log V*Real.log d*Real.log X-Sg N*X*(u+Real.exp (-u)-1)| ≤ ε*Sg N*X*(δ N)^2
((@Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J).card:ℝ) ≤ Y/L^H) := by
  classical
  intro Sg H hH ε he
  obtain ⟨ρ,hr,hc⟩ := Wdg.cost ε he
  obtain ⟨k₀,h₀⟩ := Filter.eventually_atTop.mp (Wdg.enough ρ hr H hH)
  refine ⟨k₀,?_⟩
  intro K hK hk Y L δ J good
  obtain ⟨ha,hb⟩ := h₀ K hK
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hb
  intro N hN
  obtain ⟨hj,hbad⟩ := (@Finset.mem_filter ℕ (fun n => ¬good n)
    (fun _ => Classical.propDecidable _) J N).mp hN
  obtain ⟨hi,he,hlo⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨hi,he,?_⟩
  rintro ⟨Z,hy,hz,hu,hn⟩
  have g := Wdg.geometry hk (rfl : Y = 8^K) hy (Finset.mem_Ico.mp hi).2 hz hu
    (ha Y le_rfl).1 he hlo
  exact hbad (hc g ((ha Z hy).2 g hn))
