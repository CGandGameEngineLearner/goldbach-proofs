import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Kernel

/-!
Apply the truncated matrix product estimate of SurfaceCore.lact_bnd to each of the three basis
columns. The resulting coefficient arrays take only polynomially many values at fixed word
length.
-/

namespace SDR
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceDigitLength SurfaceGrowthGap SFB
variable {D : Data} {M : ℕ} {F : E} {u w v : Word} {L : LiftHyp D}

open Polynomial Matrix
lemma reps (L : LiftHyp D) :
    ∃ (d C : ℕ) (ρ : Word → I → I → Polynomial ℤ), ∀ w i j,
      Bnd d ((C:ℤ)*(1+w.length)^L.m) (ρ w i j) ∧ mat L w i j = quot L (ρ w i j) := by
  choose d C hC h using fun j : I => lact_bnd L.F sS (nS L.y) (Pi.single j 1) sS_abs L.m
  choose ρ hρ using fun j w => h j w
  refine ⟨univ.sup d, univ.sup (fun j => (C j).toNat), fun w i j => ρ j w i,?_⟩
  intro w i j
  obtain ⟨h1,h2⟩ := hρ j w i
  refine ⟨h1.mono (le_sup (f:=d) (mem_univ j)) ?_,?_⟩
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ht := le_sup (f:=fun j => (C j).toNat) (mem_univ j)
    omega
  · rw [← wmat_lact L.F L.φ L.y L.φX,mulVec_single_one] at h2
    exact quot_eq.mpr h2

lemma tags (M : ℕ) [NeZero M] (L : LiftHyp D) (F : E) :
    ∃ A r : ℕ, ∀ n : ℕ, 0 < n → ∃ (α : Type) (_inst : Fintype α) (f : Word → α),
      Fintype.card α ≤ A * n^r ∧
      ∀ u v : Word, u.length = 4*n+2 → v.length = 4*n+2 → f u = f v → Same L F M u v := by
  classical
  obtain ⟨d,C,ρ,hρ⟩ := reps L
  let J := I × I × Fin (d+1)
  let B := 2*C*7^L.m+1
  let k := Fintype.card J
  refine ⟨Fintype.card (State M → State M) * B^k, L.m*k,?_⟩
  intro n hn
  let T : ℤ := (C:ℤ)*(1+((4*n+2:ℕ):ℤ))^L.m
  let s := Icc (-T) T
  have hp : 0 ≤ T := by unfold T; positivity
  let f (w : Word) (i : J) : ℤ := (ρ w i.1 i.2.1).coeff i.2.2
  have hf (w : Word) (hw : w.length = 4*n+2) (i : J) : f w i ∈ s := by
    rw [mem_Icc,← abs_le]
    simpa only [T,hw,f] using (hρ w i.1 i.2.1).1.2 i.2.2
  let g (w : Word) (i : J) : ↥s :=
    if h : w.length = 4*n+2 then ⟨f w i,hf w h i⟩ else ⟨0,mem_Icc.mpr ⟨by linarith,hp⟩⟩
  refine ⟨(State M → State M) × (J → ↥s),inferInstance,fun w => (F.mv w,g w),?_,?_⟩
  · have ht : s.card ≤ B * n^L.m := by
      rw [Int.card_Icc,Int.toNat_le]
      have h1 : T ≤ C * (7*(n:ℤ))^L.m := by
        unfold T;gcongr; omega
      rw [mul_pow] at h1
      unfold B;push_cast
      have h2 : 1 ≤ (n:ℤ)^L.m := one_le_pow₀ (by omega)
      linarith
    rw [Fintype.card_prod,Fintype.card_fun (α:=J),Fintype.card_coe,pow_mul, mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht k)
  intro u v hu hv he
  have he' : g u = g v := congrArg Prod.snd he
  refine ⟨?_,congrArg Prod.fst he⟩
  ext i j
  rw [(hρ u i j).2,(hρ v i j).2]
  apply congrArg (quot L)
  ext l
  by_cases hl : l ≤ d
  · have h := congrArg Subtype.val (congrFun he' (i,j,⟨l,by omega⟩))
    simpa [g,hu,hv,f] using h
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hρ u i j).1.1 (by omega)),
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hρ v i j).1.1 (by omega))]

end
end SDR
