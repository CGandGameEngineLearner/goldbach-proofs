module

public import EHP.LargeLineScalarBounds
public import EHP.ComplexSlice
public import EHP.IntervalRolle
public import EHP.PolynomialSliceAbsorption

@[expose] public section

noncomputable section

open Polynomial Complex Set

namespace EHP

theorem large_slice_absorption (F Q T : ℂ[X]) (hsum : F=Q+T)
    (n k : ℕ) (hn : 256≤n) (hk : 256*k≤33*n) (hQ : Q.natDegree≤k)
    (u : ℂ) (hu : ‖u‖=1) (h : ℝ) (hh : |h|≤1/16)
    (hcount : 9*n≤25*realRootCountIn (realSlice F u h) (Icc (-(1/6:ℝ)) (1/6)))
    (hT : ∀ z : ℂ, ‖z‖≤23/48 → ‖T.eval z‖≤500*(23/48:ℝ)^n) :
    ∀ z : ℂ, ‖z‖≤1/6 → ‖(complexSlice Q u h).eval z‖≤1000*(23/48:ℝ)^n := by
  classical
  let A := (realSlice F u h).roots.toFinset.filter (fun x => x ∈ Icc (-(1/6:ℝ)) (1/6))
  let emb : ℝ ↪ ℂ := ⟨(fun x => (x:ℂ)),Complex.ofReal_injective⟩
  have hzero : ∀ a ∈ A.map emb, (complexSlice Q u h + complexSlice T u h).eval a=0 := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨hxr,_⟩ := Finset.mem_filter.mp hx
    change (complexSlice Q u h + complexSlice T u h).eval (x:ℂ)=0
    rw [← complexSlice_add,← hsum,complexSlice_eval_real]
    exact_mod_cast isRoot_of_mem_roots (Multiset.mem_toFinset.mp hxr)
  have hsmall : ∀ a ∈ A.map emb, ‖a‖≤(1/6:ℝ) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    have hseg := (Finset.mem_filter.mp hx).2
    change ‖(x:ℂ)‖≤1/6
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    exact ⟨hseg.1,hseg.2⟩
  have hcard : A.card=realRootCountIn (realSlice F u h) (Icc (-(1/6:ℝ)) (1/6)) := by
    unfold A realRootCountIn
    congr 1
    ext x; simp only [Finset.mem_filter]
  have hc := large_slice_contraction n k (A.map emb).card hn hk (by
    rwa [Finset.card_map,hcard])
  have hq : 2*(1/6:ℝ)*(5/12)/((1/6:ℝ)^2+(5/12:ℝ)^2)=20/29 := by norm_num
  have hb : (5/12:ℝ)/(1/6)=5/2 := by norm_num
  have hp : (20/29:ℝ)^(A.map emb).card ≤
      (20/29:ℝ)^(A.map emb).card*(5/2:ℝ)^k :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hratio : (1+(20/29:ℝ)^(A.map emb).card)/
      (1-(20/29:ℝ)^(A.map emb).card*(5/2:ℝ)^k)≤2 := by
    apply (div_le_iff₀ (by linarith only [hc])).mpr
    linarith only [hc,hp]
  have hout := complexSlice_disk_bound T u hu h (1/16) (5/12) hh (500*(23/48:ℝ)^n)
    (by norm_num at hT ⊢; exact hT)
  intro z hz
  have H := polynomial_slice_absorption (complexSlice Q u h) (complexSlice T u h) k
    ((complexSlice_natDegree_le Q u h).trans hQ) (A.map emb) hzero (1/6) (5/12)
    (by norm_num) (by norm_num) hsmall (500*(23/48:ℝ)^n) (by positivity) hout
    (by rw [hq,hb]; linarith only [hc]) z hz
  rw [hq,hb] at H
  calc
    _ ≤ _ := H
    _ ≤ 2*(500*(23/48:ℝ)^n) := mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = _ := by ring

end EHP
