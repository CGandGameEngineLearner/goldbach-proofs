import Conjectures.TriangleLogSaving.Db09.Window

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace NrP

open scoped Topology

theorem fromRect (hh : (open scoped Classical in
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
((@Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J).card:ℝ) ≤ Y/L^H)) :
    (open scoped Classical in
let σ := fun N : ℕ => ∏ p ∈ (Finset.Icc 3 N).filter (fun p => p.Prime ∧ p ∣ N), ((p:ℝ)-1)/((p:ℝ)-2)
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ A B : ℕ, 2 ≤ A → 1 ≤ B →
∃ y₀ : ℕ, ∀ Y : ℕ, y₀ ≤ Y → 1024 ≤ Y →
let L := Real.log Y
∀ U V h : ℝ, 0 < U → 0 < V → (Y:ℝ) ≤ U^4 → (Y:ℝ) ≤ V^4 →
 (Y:ℝ)/8 ≤ U*V → U*V ≤ 3*Y/5 → 1/L^A ≤ h → h ≤ 1/L →
let box := fun t : ℝ => (Finset.Icc (2:ℕ) ⌊(1+h)*t⌋₊).filter fun (p : ℕ) => p.Prime ∧ t ≤ (p:ℝ)
let w := fun N p : ℕ => ∑ q ∈ (box V).filter (fun q => (N-p*q).Prime),
 Real.log q * Real.log (N-p*q : ℕ)
let good := fun N : ℕ => ∃ z : ℝ, c*σ N*h*V ≤ z ∧ z ≤ C*σ N*h*V ∧
 (∑ p ∈ box U, |w N p-z|) ≤ U*V/L^B
((((Finset.Ico Y (2*Y)).filter fun (N : ℕ) => Even N ∧ ¬good N).card):ℝ) ≤ Y/L^B) := by
  classical
  intro _σ
  refine ⟨1,4,one_pos,by norm_num,?_⟩
  intro A B _ hB
  dsimp only at hh
  obtain ⟨y₀,h0⟩ := hh B hB
  obtain ⟨y₁,h1⟩ := eventually_atTop.mp (scales A)
  refine ⟨max y₀ y₁,?_⟩
  intro Y hY hY' L U V h hU hV hYU hYV hUV hhigh ha hb box w good
  have hr := h0 Y (max_le_iff.mp hY).1 hY'
  obtain ⟨hl,hl'⟩ := h1 Y (max_le_iff.mp hY).2
  obtain ⟨hu,hp,u1,u2,u3⟩ := ends hl hl' ha hb hU hYU
  obtain ⟨hv,_,v1,v2,v3⟩ := ends hl hl' ha hb hV hYV
  have hu1 : U ≤ topE h U := by nlinarith
  have hv1 : V ≤ topE h V := by nlinarith
  have hu2 : topE h U ≤ 2*U := by linarith
  have hv2 : topE h V ≤ 2*V := by linarith
  have hu3 : topE h U ≤ Y := by nlinarith
  have hv3 : topE h V ≤ Y := by nlinarith
  have hprod : topE h U * topE h V ≤ 2*(Y:ℝ)/3 := by
    have hh := mul_le_mul u3 v3 (hV.le.trans hv1) (by positivity)
    linarith only [hh,hhigh,Nat.cast_nonneg (α := ℝ) Y]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hr
  intro n hn
  obtain ⟨hn,he,hg⟩ := mem_filter.mp hn
  refine (@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _).mpr
    ⟨mem_filter.mpr ⟨hn,he⟩,?_⟩
  intro hok
  have hw := hok U V (topE h U) (topE h V) hU hV hYU hYV hu1 hu2 hv1 hv2 hUV hprod
  obtain ⟨hs,hlo,hhi⟩ := singular n (by have := (mem_Ico.mp hn).1; omega)
  apply hg
  refine ⟨sg n * (topE h V - V),?_,?_,?_⟩
  · change 1*σ n*h*V ≤ _
    rw [one_mul,mul_assoc]
    exact mul_le_mul hlo v1 (by positivity) (hs.trans hlo)
  · change _ ≤ 4*σ n*h*V
    have hm := mul_le_mul hhi v2 (sub_nonneg.mpr hv1) (by positivity)
    linarith only [hm]
  · change (∑ p ∈ cells h U, |(∑ q ∈ (cells h V).filter (fun q => (n-p*q).Prime),
        log q * log (n-p*q : ℕ)) - sg n * (topE h V - V)|) ≤ U*V/L^B
    rw [equal hu3,equal hv3]
    exact hw
end NrP
