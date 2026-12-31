import Conjectures.TriangleLogSaving.Dc04.Assemble
import Conjectures.TriangleLogSaving.Dc04.Settled
import Conjectures.TriangleLogSaving.Dc04.ScaleChoice

theorem Conjectures.TriangleLogSaving.Dc04 : (open scoped Classical in
let Sg := fun N : ℕ => 2 * ∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
 (1 - 1/((p:ℝ)-1)^2) * (if p ∣ N then ((p:ℝ)-1)/((p:ℝ)-2) else 1)
∀ H : ℕ, 1 ≤ H → ∃ y₀ : ℕ, ∀ Y : ℕ, y₀ ≤ Y → 1024 ≤ Y →
let L := Real.log Y
let J := (Finset.Ico Y (2*Y)).filter Even
let box := fun u v : ℝ => (Finset.Icc 2 Y).filter fun (p : ℕ) => p.Prime ∧ u ≤ (p:ℝ) ∧ (p:ℝ) < v
let good := fun N : ℕ => ∀ U V u v : ℝ, 0 < U → 0 < V → (Y:ℝ) ≤ U^4 → (Y:ℝ) ≤ V^4 →
 U ≤ u → u ≤ 2*U → V ≤ v → v ≤ 2*V → (Y:ℝ)/8 ≤ U*V → u*v ≤ 2*(Y:ℝ)/3 →
 let W := fun p : ℕ => ∑ q ∈ (box V v).filter (fun q => (N-p*q).Prime),
  Real.log q * Real.log (N-p*q : ℕ)
 (∑ p ∈ box U u, |W p - Sg N*(v-V)|) ≤ U*V/L^H
((@Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J).card:ℝ) ≤ Y/L^H) := by
  classical
  intro Sg H hH
  obtain ⟨A,hA⟩ := Filter.eventually_atTop.mp (DR.settled.and DR.uniformAP)
  obtain ⟨Y₀,hY₀⟩ := Filter.eventually_atTop.mp (DR.choiceT H hH A)
  refine ⟨Y₀, ?_⟩
  intro Y hY hx L J box good
  obtain ⟨T,ht,hw,hL,_⟩ := hY₀ Y hY
  have hl : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have h1 : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by have := hw.big; omega)
  have h4 := le_self_pow₀ h1 (by decide : 4 ≠ 0)
  have h6 := le_self_pow₀ h1 (by decide : 6 ≠ 0)
  have hp : 0 < L^H := by positivity
  change L^H * 1024 ≤ T at hL
  have hi : ∀ n ∈ J, DR.calm T Y n → good n := by
    intro n hn hc U V u v hU hV hYU hYV hu hu' hv hv' hlow hhigh W
    have hr := DR.rectangle hw (hA T ht).2 hn hc U V u v hU hV hYU hYV hu hu' hv hv' hlow hhigh
    let z := ∑ p ∈ DR.rect Y U u, |DR.amount Y n p V v - DR.full n*(v-V)|
    change z ≤ U*V/L^H
    change z*(T:ℝ)^6 ≤ 256*(U*V) at hr
    have hz : 0 ≤ z := Finset.sum_nonneg fun _ _ => abs_nonneg _
    apply (le_div_iff₀ hp).mpr
    have hq : L^H * 256 ≤ (T:ℝ)^6 := by linarith only [hL,hp,h6]
    linarith only [hr,mul_le_mul_of_nonneg_left hq hz]
  have hs : (@Finset.filter ℕ (fun n => ¬ good n) (fun _ => Classical.propDecidable _) J) ⊆ (DR.pop Y).filter (fun n => ¬ DR.calm T Y n) := by
    intro n hn
    obtain ⟨hn,hh⟩ := (@Finset.mem_filter ℕ (fun n => ¬good n)
      (fun _ => Classical.propDecidable _) J n).mp hn
    exact Finset.mem_filter.mpr ⟨hn, fun h => hh (hi n hn h)⟩
  have hh := (hA T ht).1 Y hw
  apply (le_div_iff₀ hp).mpr
  refine le_trans ?_ hh
  exact mul_le_mul (Nat.cast_le.mpr (Finset.card_le_card hs)) (by linarith only [h4,hL,hp])
    hp.le (Nat.cast_nonneg _)
