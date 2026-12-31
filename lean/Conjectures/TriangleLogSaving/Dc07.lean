import Conjectures.TriangleLogSaving.Dc07.Point
import Conjectures.TriangleLogSaving.Dc07.Many
import Conjectures.TriangleLogSaving.Dc07.Setup

theorem Conjectures.TriangleLogSaving.Dc07 : (open scoped Classical in
let Sg := fun N : ℕ => 2 * ∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
 (1 - 1/((p:ℝ)-1)^2) * (if p ∣ N then ((p:ℝ)-1)/((p:ℝ)-2) else 1)
∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ H : ℕ, 1 ≤ H → ∃ k₀ : ℕ, ∀ K : ℕ, k₀ ≤ K → 4 ≤ K →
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
 let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
 let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
  (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
 let hit := fun t : ℕ => ∃ S T : Finset ℕ, S ⊆ F ∧ T ⊆ F ∧ Disjoint S T ∧
  same S T ∧ 0 < t ∧ G S = t ∧ G T = 0 ∧ S.card = (K+1)*t ∧ T.card = S.card
 let tmax := (Finset.range (N+1)).sup (fun t => if hit t then t else 0)
 let M := Sg N*X*min ((δ N)^2) (1/(K:ℝ))/L^3
 c*M ≤ (tmax:ℝ) ∧ (tmax:ℝ) ≤ C*M
((@Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J).card:ℝ) ≤ Y/L^H) := by
  classical
  intro Sg
  refine ⟨1/10^14,10000,by norm_num,by norm_num,?_⟩
  intro H hH
  obtain ⟨ρ,hr,hc⟩ := Wdg.cost 1 (by norm_num)
  obtain ⟨a,ha⟩ := Filter.eventually_atTop.mp (Wdg.enough ρ hr (H+1) (by omega))
  obtain ⟨b,hb⟩ := Filter.eventually_atTop.mp Lanes.setup
  obtain ⟨c,hc'⟩ := Filter.eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt
    (by decide : 1 < (8:ℕ))).eventually (Lanes.many (H+1) (by omega)))
  refine ⟨a+b+c,?_⟩
  intro K hK hk Y L δ J good
  obtain ⟨ha1,ha2⟩ := ha K (by omega)
  have hP := hc' K (by omega)
  let A := (Finset.Ico Y (2*Y)).filter fun (N : ℕ) => Even N ∧
    ¬∃ Z : ℕ, Y ≤ Z ∧ Z ≤ N ∧ 8*N ≤ 9*Z ∧ Wdg.Nice Z N
  let B := (Finset.Ico Y (2*Y)).filter fun (N : ℕ) => Even N ∧
    ¬(N:ℝ) ≤ 10^9*(Lanes.gold N).card*L^2
  have hl : 100 ≤ L := (ha1 Y le_rfl).1
  have hs : @Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J ⊆ A ∪ B := by
    intro N hN
    obtain ⟨hj,hbad⟩ := (@Finset.mem_filter ℕ (fun N => ¬good N)
      (fun _ => Classical.propDecidable _) J N).mp hN
    obtain ⟨hi,he,hlo⟩ := Finset.mem_filter.mp hj
    apply Finset.mem_union.mpr
    by_cases hp : (N:ℝ) ≤ 10^9*(Lanes.gold N).card*L^2
    · left
      refine Finset.mem_filter.mpr ⟨hi,he,?_⟩
      rintro ⟨Z,hy,hz,hu,hn⟩
      obtain ⟨g,hu'⟩ := hb K (by omega) Z N hy (Finset.mem_Ico.mp hi).2 hz hu he hlo hn
      have he' := hc g.toGeo ((ha1 Z hy).2 g.toGeo hn) (δ N) g.pos le_rfl
      rw [one_mul] at he'
      exact hbad (Lanes.point g (by linarith : 0 < L)
        (Real.log_le_log (by unfold Y; positivity) (by exact_mod_cast hy))
        hu' hp (le_trans (le_abs_self _) he'))
    · exact Or.inr (Finset.mem_filter.mpr ⟨hi,he,hp⟩)
  change (A.card:ℝ) ≤ Y/L^(H+1) at ha2
  change (B.card:ℝ) ≤ Y/L^(H+1) at hP
  refine le_trans (Nat.cast_le.mpr ((Finset.card_le_card hs).trans (Finset.card_union_le A B))) ?_
  rw [Nat.cast_add]
  apply le_trans (add_le_add ha2 hP)
  have hl' : 0 < L := by linarith
  rw [pow_succ]
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) Y]
