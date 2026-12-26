import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Max

namespace E4
open AddSubgroup
noncomputable section

private lemma coords (α : ℂ) (hα : 0 < α.im)
    (Λ : AddSubgroup ℂ) (hΛ : Λ = AddSubgroup.closure ({(1 : ℂ),α} : Set ℂ)) :
    ∃ e : (ℤ × ℤ) ≃+ Λ, ∀ u v : ℤ, (e (u,v)).val = (u:ℂ) + (v:ℂ)*α := by
  have h1 : (1:ℂ) ∈ Λ := by rw [hΛ];exact subset_closure (by simp)
  have h2 : α ∈ Λ := by rw [hΛ];exact subset_closure (by simp)
  have h (u v : ℤ) : (u:ℂ) + (v:ℂ)*α ∈ Λ := by
    simpa [zsmul_eq_mul] using Λ.add_mem (Λ.zsmul_mem h1 u) (Λ.zsmul_mem h2 v)
  let f : ℤ × ℤ →+ Λ :=
    { toFun := fun t => ⟨_,h t.1 t.2⟩
      map_zero' := by apply Subtype.ext;simp
      map_add' := by intro a b;apply Subtype.ext;simp;ring }
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u,v⟩ hz
    have H : (u:ℂ)+(v:ℂ)*α = 0 := congrArg Subtype.val hz
    have E := congrArg Complex.im H
    simp [Complex.mul_im] at E
    have hv : v = 0 := by
      have h' : (v:ℝ) * α.im = 0 := by simpa [Complex.mul_im,mul_eq_zero,hα.ne'] using E
      exact_mod_cast (mul_eq_zero.mp h').resolve_right hα.ne'
    subst v
    simp at H
    subst u
    rfl
  have hs : Function.Surjective f := by
    intro w
    have hle : Λ ≤ (Λ.subtype.comp f).range := by
      apply le_trans hΛ.le
      rw [closure_le]
      intro u hu
      rcases (show u = 1 ∨ u = α by simpa using hu) with rfl|rfl
      · exact AddMonoidHom.mem_range.mpr ⟨(1,0),by simp [f]⟩
      · exact AddMonoidHom.mem_range.mpr ⟨(0,1),by simp [f]⟩
    obtain ⟨a,ha⟩ := AddMonoidHom.mem_range.mp (hle w.property)
    exact ⟨a,Subtype.ext ha⟩
  exact ⟨AddEquiv.ofBijective f ⟨hi,hs⟩,fun _ _ => rfl⟩

private lemma latindex (d c : ℕ) [NeZero d] (α : ℂ) (eq : α^2 - (c:ℂ)*α+d=0)
    (Λ : AddSubgroup ℂ) (e : (ℤ × ℤ) ≃+ Λ)
    (he : ∀ u v : ℤ, (e (u,v)).val = (u:ℂ) + (v:ℂ)*α) :
    (∀ z ∈ Λ, α * z ∈ Λ) ∧
    ((Λ.map (LinearMap.mulLeft ℂ α).toAddMonoidHom).comap Λ.subtype).index = d := by
  let f : Λ →+ ZMod d :=
    { toFun := fun z => ((e.symm z).1 : ZMod d)
      map_zero' := by simp
      map_add' := by intros;simp }
  have eval (u v : ℤ) : f (e (u,v)) = (u : ZMod d) := by simp [f]
  have calcα (u v : ℤ) :
      α * (e (u,v)).val = (e (-(d:ℤ)*v,u+(c:ℤ)*v)).val := by
    rw [he,he]
    push_cast
    linear_combination (v : ℂ) * eq
  constructor
  · intro z hz
    obtain ⟨⟨u,v⟩,w⟩ := e.surjective (⟨z,hz⟩ : Λ)
    have q : (e (u,v)).val = z := congrArg Subtype.val w
    rw [←q,calcα]
    exact Subtype.property _
  · have ker : (Λ.map (LinearMap.mulLeft ℂ α).toAddMonoidHom).comap Λ.subtype = f.ker := by
      ext z
      obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective z
      rw [AddMonoidHom.mem_ker,eval,ZMod.intCast_zmod_eq_zero_iff_dvd]
      change (∃ w ∈ Λ, α*w = (e (u,v)).val) ↔ _
      constructor
      · rintro ⟨w,hw,wz⟩
        obtain ⟨⟨a,b⟩,w'⟩ := e.surjective (⟨w,hw⟩ : Λ)
        have wv : (e (a,b)).val = w := congrArg Subtype.val w'
        rw [← wv,calcα] at wz
        have hu := congrArg Prod.fst (e.injective (Subtype.ext wz))
        refine ⟨-b,?_⟩
        change -(d:ℤ)*b = u at hu
        rw [← hu];ring
      · rintro ⟨k,rfl⟩
        refine ⟨_,(e (v+(c:ℤ)*k,-k)).property,?_⟩
        rw [calcα,neg_mul_neg,show v + (c:ℤ)*k + c*(-k) = v by ring]
    have surj : Function.Surjective f := by
      intro z
      obtain ⟨u,rfl⟩ := ZMod.intCast_surjective z
      exact ⟨_,eval u 0⟩
    rw [ker,AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr surj,
        AddSubgroup.card_top,Nat.card_eq_fintype_card,ZMod.card]


theorem cm : (∀ (d : ℕ), 2 ≤ d →
  let c : ℕ := if Even d then 1 else 0
  let α : ℂ := ((c : ℝ) + Complex.I * Real.sqrt (4 * (d : ℝ) - (c : ℝ) ^ 2)) / 2
  let Λ : AddSubgroup ℂ := AddSubgroup.closure ({(1 : ℂ), α} : Set ℂ)
  let Λα : AddSubgroup Λ := (Λ.map (LinearMap.mulLeft ℂ α).toAddMonoidHom).comap Λ.subtype
  let S : ℂ := (1 - (c : ℂ) + α) / 2
  α ^ 2 - (c : ℂ) * α + (d : ℂ) = 0 ∧
  0 < α.im ∧
  (∀ z ∈ Λ, α * z ∈ Λ) ∧
  Λα.index = d ∧
  (2 : ℂ) * S ∈ Λ ∧
  S ∉ Λ ∧
  α * S - S ∈ Λ) := by
  intro d hd c α Λ Λα S
  have : NeZero d := ⟨by omega⟩
  have hc : c ≤ 1 := by unfold c;split <;> omega
  have h0 : 0 < 4 * (d:ℝ) - (c:ℝ)^2 := by
    have h1 : (c:ℝ) ≤ 1 := by exact_mod_cast hc
    have h2 : 2 ≤ (d:ℝ) := by exact_mod_cast hd
    nlinarith [Nat.cast_nonneg (α:=ℝ) c]
  have hα : 0 < α.im := by
    have s : 0 < Real.sqrt (4*(d:ℝ)-(c:ℝ)^2) := Real.sqrt_pos.mpr h0
    simp [α,div_eq_mul_inv,Complex.mul_im,s]
  have he : α^2-(c:ℂ)*α+d=0 := by
    have heq : (↑(Real.sqrt (4*(d:ℝ)-(c:ℝ)^2)) : ℂ)^2 = 4*(d:ℂ)-(c:ℂ)^2 := by
      exact_mod_cast Real.sq_sqrt h0.le
    unfold α
    linear_combination (↑(Real.sqrt (4*(d:ℝ)-(c:ℝ)^2)) : ℂ)^2 / 4 * Complex.I_sq - heq/4
  obtain ⟨e,E⟩ := coords α hα Λ rfl
  obtain ⟨h1,h2⟩ := latindex d c α he Λ e E
  refine ⟨he,hα,h1,h2,?_,?_,?_⟩
  · have w : (2:ℂ) * S = (e (1-(c:ℤ),1)).val := by
      rw [E];unfold S;push_cast;ring
    rw [w];exact Subtype.property _
  · intro hs
    obtain ⟨⟨u,v⟩,q⟩ := e.surjective (⟨S,hs⟩ : Λ)
    have w : (e (u,v)).val = S := congrArg Subtype.val q
    rw [E] at w
    have hh : 2*((u:ℂ)+(v:ℂ)*α) = 1-(c:ℂ)+α := by rw [w];unfold S;ring
    have h := congrArg Complex.im hh
    simp [Complex.mul_im] at h
    have z : (2:ℝ) * v = 1 := by
      apply mul_right_cancel₀ hα.ne'
      linarith
    have : 2*v=1 := by exact_mod_cast z
    omega
  · have ev : ∃ k : ℤ, (c:ℤ)-1-(d:ℤ)=2*k := by
      refine ⟨((c:ℤ)-1-(d:ℤ))/2,?_⟩
      unfold c
      split <;> simp only [Nat.even_iff] at * <;> omega
    obtain ⟨k,hk⟩ := ev
    have hk' : (c:ℂ)-1-(d:ℂ)=2*(k:ℂ) := by exact_mod_cast hk
    have w : α*S-S = (e (k,0)).val := by
      rw [E];unfold S;push_cast
      linear_combination he/2 + hk'/2
    rw [w];exact Subtype.property _
end
end E4

namespace E4
open scoped Classical

theorem linear_part (cm : (∀ (d : ℕ), 2 ≤ d →
  let c : ℕ := if Even d then 1 else 0
  let α : ℂ := ((c : ℝ) + Complex.I * Real.sqrt (4 * (d : ℝ) - (c : ℝ) ^ 2)) / 2
  let Λ : AddSubgroup ℂ := AddSubgroup.closure ({(1 : ℂ), α} : Set ℂ)
  let Λα : AddSubgroup Λ := (Λ.map (LinearMap.mulLeft ℂ α).toAddMonoidHom).comap Λ.subtype
  let S : ℂ := (1 - (c : ℂ) + α) / 2
  α ^ 2 - (c : ℂ) * α + (d : ℂ) = 0 ∧
  0 < α.im ∧
  (∀ z ∈ Λ, α * z ∈ Λ) ∧
  Λα.index = d ∧
  (2 : ℂ) * S ∈ Λ ∧
  S ∉ Λ ∧
  α * S - S ∈ Λ)) : (∀ (d : ℕ), 2 ≤ d →
  let c : ℕ := if Even d then 1 else 0
  let α : ℂ := ((c : ℝ) + Complex.I * Real.sqrt (4 * (d : ℝ) - (c : ℝ) ^ 2)) / 2
  let Λ : AddSubgroup ℂ := AddSubgroup.closure ({(1 : ℂ), α} : Set ℂ)
  let S : ℂ := (1 - (c : ℂ) + α) / 2
  (∀ (m : ℕ), 2 ≤ m →
    1 ^ 2 + m ^ 2 + (m + 1) ^ 2 = 2 * (m ^ 2 + m + 1) ∧
    (∀ t₁ t₂ : ℂ, t₁ - t₂ ∈ Λ →
      (m : ℂ) * t₁ - (m : ℂ) * t₂ ∈ Λ ∧
      (-((m + 1 : ℕ) : ℂ) * t₁) - (-((m + 1 : ℕ) : ℂ) * t₂) ∈ Λ) ∧
    (∀ t : ℂ,
      t + (m : ℂ) * t + (-((m + 1 : ℕ) : ℂ) * t) = 0 ∧
      α * ((m : ℂ) * t) = (m : ℂ) * (α * t) ∧
      α * (-((m + 1 : ℕ) : ℂ) * t) = -((m + 1 : ℕ) : ℂ) * (α * t))) ∧
  ((1 : ℤ) ^ 2 + 1 ^ 2 + (-2 : ℤ) ^ 2 = 6 ∧
    ∀ t : ℂ,
      t + (t + S) + (-(2 : ℂ) * t - S) = 0 ∧
      (t + S) - (t + S) ∈ Λ ∧
      t - ((t + S) + S) ∈ Λ ∧
      (-(2 : ℂ) * t - S) - (-(2 : ℂ) * (t + S) - S) ∈ Λ ∧
      α * (t + S) - (α * t + S) ∈ Λ ∧
      α * (-(2 : ℂ) * t - S) - (-(2 : ℂ) * (α * t) - S) ∈ Λ)) := by
  intro d hd c α Λ S
  have hs : (2 : ℂ) * S ∈ Λ := (cm d hd).2.2.2.2.1
  have ha : α * S - S ∈ Λ := (cm d hd).2.2.2.2.2.2
  constructor
  · intro m _hm
    refine ⟨by ring, ?_, ?_⟩
    · intro x y h
      have H (r : ℕ) : (r : ℂ) * (x - y) ∈ Λ := by
        rw [← nsmul_eq_mul]
        exact Λ.nsmul_mem h r
      constructor
      · rw [← mul_sub]
        exact H m
      · rw [← mul_sub, neg_mul]
        exact Λ.neg_mem (H _)
    · intro t
      refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring
  · refine ⟨by decide, ?_⟩
    intro t
    refine ⟨by ring, by rw [sub_self]; exact Λ.zero_mem, ?_, ?_, ?_, ?_⟩
    · rw [show t - (t + S + S) = -(2*S) by ring]
      exact Λ.neg_mem hs
    · rw [show -2*t - S - (-2*(t+S) - S) = 2*S by ring]
      exact hs
    · rw [show α*(t+S) - (α*t + S) = α*S - S by ring]
      exact ha
    · rw [show α*(-2*t - S) - (-2*(α*t) - S) = -(α*S - S) by ring]
      exact Λ.neg_mem ha

private lemma choose_shift (e : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (e+n).choose n * n = (e+n) * (e+n-1).choose (n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [← Nat.add_assoc, ← Nat.add_one_mul_choose_eq, Nat.add_sub_cancel, Nat.add_sub_cancel]

private lemma choose_lower (N D : ℕ) (hN : 1 ≤ N) (hD : 2 ≤ D) :
    D^N < ((N+1)*(D-1)+N).choose N := by
  let e := (N+1)*(D-1)
  have step (n : ℕ) (hn : n ≤ N) (hp : 1 ≤ n)
      (h : D^(n-1) ≤ (e+n-1).choose (n-1)) : D^n < (e+n).choose n := by
    have hmul : n*(D-1) < e := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have hh : D*n < e+n := by
      rw [Nat.mul_sub, mul_one] at hmul
      rw [Nat.mul_comm]
      omega
    apply Nat.lt_of_mul_lt_mul_right
    rw [choose_shift e hp]
    calc
      D^n * n = D*n * D^(n-1) := by
        rw [mul_comm D n, mul_assoc, ← pow_succ', Nat.sub_add_cancel hp, mul_comm]
      _ < (e+n) * D^(n-1) := Nat.mul_lt_mul_of_pos_right hh (Nat.pow_pos (by omega))
      _ ≤ _ := Nat.mul_le_mul_left _ h
  have le (n : ℕ) (hn : n ≤ N) : D^n ≤ (e+n).choose n := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply (step (n+1) hn (by omega) ?_).le
      rw [← Nat.add_assoc, Nat.add_sub_cancel, Nat.add_sub_cancel]
      exact ih (by omega)
  apply step N le_rfl hN
  rw [Nat.add_sub_assoc hN]
  exact le _ (by omega)

theorem choose_part : (∀ (N d k : ℕ), 1 ≤ N → 2 ≤ d → 1 ≤ k →
  let e : ℕ := (N + 1) * (d ^ k - 1)
  (Finset.range k).sum (fun i => (N + 1) * (d - 1) * d ^ i) = e ∧
  d ^ (N * k) < Nat.choose (e + N) N ∧
  Nat.choose (e + N) N ≤ ((N + 1) * d ^ k) ^ N ∧
  ∀ (c : ℕ), 1 ≤ c →
    let t : ℕ := (e + N) / (2 * N * c)
    2 * c * t * Nat.choose (e + N - 1) (N - 1) ≤ Nat.choose (e + N) N) := by
  intro N d k hN hd hk e
  have hD : 2 ≤ d^k := hd.trans (Nat.le_self_pow (by omega) _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Finset.mul_sum, mul_assoc, mul_comm (d-1), geom_sum_mul_of_one_le (show 1 ≤ d by omega)]
  · rw [Nat.mul_comm N k, pow_mul]
    exact choose_lower N _ hN hD
  · apply (Nat.choose_le_pow _ _).trans
    apply Nat.pow_le_pow_left
    dsimp [e]
    rw [Nat.mul_sub, mul_one]
    have := Nat.mul_le_mul_left (N+1) (show 1 ≤ d^k by omega)
    omega
  · intro c _hc t
    have h : 2*N*c*t ≤ e+N := Nat.mul_div_le _ _
    apply Nat.le_of_mul_le_mul_right _ (show 0 < N by omega)
    rw [choose_shift e hN]
    calc
      _ = 2*N*c*t * (e+N-1).choose (N-1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h

end E4

namespace E4
open Finset
open scoped Classical
noncomputable section
def Sp : ℕ → ℕ → ℕ :=
  fun d p =>
    let a : ℕ := padicValNat p d
    let K : ℕ := p ^ (a + 1)
    let T : ℕ := 2 * (d - 1)
    let ks : Finset ℕ := (Finset.range d).filter (fun k => 1 ≤ k ∧ K ∣ k)
    if d < K then a
    else
      let B : ℕ := Nat.log p T
      let g : ℕ := T / (K - 1)
      let Q : ℝ := (T : ℝ) / ((K - 1 : ℕ) : ℝ) - 1 / (d : ℝ)
      let M : ℕ := T * ks.sup (fun k => max k (d - k) * ((d - 1) / (k - 1)))
      let E : ℕ := ks.sup (fun k =>
        let wk : ℕ := padicValNat p k - a
        Nat.floor ((wk : ℝ) * Real.log (Q * (M : ℝ)) / Real.log ((d : ℝ) / (k : ℝ))))
      B + g + E
def U : ℕ → ℕ := fun d => d.primeFactors.prod (fun p => p ^ Sp d p)
end
end E4

namespace E4
open Finset
open scoped Classical
theorem budget : (∀ (d p : ℕ), 2 ≤ d → Nat.Prime p → p ∣ d →
   let a : ℕ := padicValNat p d
   let K : ℕ := p ^ (a + 1)
   let T : ℕ := 2 * (d - 1)
   let ks : Finset ℕ := (Finset.range d).filter (fun k => 1 ≤ k ∧ K ∣ k)
   K ≤ d →
   let Q : ℝ := (T : ℝ) / ((K - 1 : ℕ) : ℝ) - 1 / (d : ℝ)
   let M : ℕ := T * ks.sup (fun k => max k (d - k) * ((d - 1) / (k - 1)))
   let E : ℕ := ks.sup (fun k =>
     let wk : ℕ := padicValNat p k - a
     Nat.floor ((wk : ℝ) * Real.log (Q * (M : ℝ)) / Real.log ((d : ℝ) / (k : ℝ))))
   ∀ (m : ℕ) (seq : Fin m → ℕ),
     (∀ i : Fin m, seq i ∈ ks) →
     1 ≤ (M : ℝ) * Q * Finset.univ.prod (fun i : Fin m => (seq i : ℝ) / (d : ℝ)) →
     Finset.univ.sum (fun i : Fin m => padicValNat p (seq i) - a) ≤ E) := by
  intro d p hd _ _ a K T ks _ Q M E m seq hs lower
  by_cases hm : m = 0
  · subst m
    simp
  let _ : NeZero m := ⟨hm⟩
  let w (i : Fin m) := padicValNat p (seq i) - a
  let v (i : Fin m) := Real.log ((d:ℝ)/(seq i:ℝ))
  let P := ∏ i, (seq i:ℝ)/(d:ℝ)
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have small (i : Fin m) : 0 < (seq i:ℝ) ∧ (seq i:ℝ) < d := by
    have h := mem_filter.mp (hs i)
    exact ⟨by exact_mod_cast (show 0 < seq i from h.2.1),by exact_mod_cast mem_range.mp h.1⟩
  have vp (i : Fin m) : 0 < v i :=
    Real.log_pos ((one_lt_div (small i).1).mpr (small i).2)
  have pos (i : Fin m) : 0 < (seq i:ℝ)/(d:ℝ) := div_pos (small i).1 dp
  have pp : 0 < P := prod_pos (fun i _ => pos i)
  have qp : 0 < Q*(M:ℝ) := by
    rw [mul_comm]
    exact pos_of_mul_pos_left (zero_lt_one.trans_le lower) pp.le
  have sums : ∑ i, v i ≤ Real.log (Q*(M:ℝ)) := by
    have l := Real.log_nonneg (show 1 ≤ (Q*(M:ℝ))*P by rw [mul_comm Q];exact lower)
    rw [Real.log_mul qp.ne' pp.ne'] at l
    have ne : Real.log P = -∑ i, v i := by
      unfold P
      rw [Real.log_prod (fun i _ => (pos i).ne'),←sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      unfold v
      rw [Real.log_div (small i).1.ne' dp.ne',Real.log_div dp.ne' (small i).1.ne']
      ring
    linarith only [l,ne]
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset (Fin m)) (fun i => (w i:ℝ)/v i) univ_nonempty
  have b : (∑ i, (w i:ℝ)) ≤ (w j:ℝ) * Real.log (Q * (M:ℝ)) / v j := by
    calc
      _ ≤ ∑ i, (w j:ℝ)/v j * v i :=
        sum_le_sum (fun i hi => (div_le_iff₀ (vp i)).mp (hj i hi))
      _ = (w j:ℝ)/v j * ∑ i, v i := (mul_sum _ _ _).symm
      _ ≤ (w j:ℝ)/v j * Real.log (Q*(M:ℝ)) :=
        mul_le_mul_of_nonneg_left sums (div_nonneg (Nat.cast_nonneg _) (vp j).le)
      _ = _ := div_mul_eq_mul_div _ _ _
  apply le_trans _ (show Nat.floor ((w j:ℝ)*Real.log (Q*(M:ℝ))/v j) ≤ E from
    Finset.le_sup (f:=fun k => Nat.floor (((padicValNat p k - a : ℕ):ℝ) *
      Real.log (Q*(M:ℝ))/Real.log ((d:ℝ)/(k:ℝ)))) (hs j))
  apply Nat.le_floor
  rw [Nat.cast_sum]
  exact b
end E4

namespace E4
lemma pf6 : Nat.primeFactors 6 = {2,3} := by
  rw [show 6 = 2*3 by decide,Nat.primeFactors_mul (by decide) (by decide),
    Nat.prime_two.primeFactors,Nat.prime_three.primeFactors]
  simp
lemma pf10 : Nat.primeFactors 10 = {2,5} := by
  rw [show 10 = 2*5 by decide,Nat.primeFactors_mul (by decide) (by decide),
    Nat.prime_two.primeFactors,(show Nat.Prime 5 by decide).primeFactors]
  simp
lemma pf12 : Nat.primeFactors 12 = {2,3} := by
  rw [show 12 = 2^2*3 by decide,Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide) Nat.prime_two,Nat.prime_three.primeFactors]
  simp
end E4

namespace E4
open Finset
open scoped Classical
private theorem fl (w n : ℕ) (x y : ℝ) (hn : n ≠ 0) (hx : 0 < x) (hy : 1 < y)
    (lo : y^n ≤ x^w) (hi : x^w < y^(n+1)) :
    ⌊(w:ℝ) * Real.log x / Real.log y⌋₊ = n := by
  have hp := Real.log_pos hy
  have hy0 : 0 < y := lt_trans zero_lt_one hy
  rw [Nat.floor_eq_iff' hn,le_div_iff₀ hp,div_lt_iff₀ hp,← Nat.cast_add_one,
    ← Real.log_pow,← Real.log_pow,← Real.log_pow]
  exact ⟨Real.log_le_log (by positivity) lo,Real.log_lt_log (by positivity) hi⟩

private theorem s62 : Sp 6 2 = 17 := by
  have a : padicValNat 2 6 = 1 := by rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have b : padicValNat 2 4 = 2 := by rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have e : ((range 6).filter (fun k => 1 ≤ k ∧ 4 ∣ k)) = {4} := by decide
  have q := fl 1 11 (380/3) (3/2) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at q
  norm_num [Sp,a,e,b,show Nat.log 2 10 = 3 by decide,q]

private theorem s102 : Sp 10 2 = 77 := by
  have a : padicValNat 2 10 = 1 := by rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have b : padicValNat 2 4 = 2 := by rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have c : padicValNat 2 8 = 3 := by rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have e : ((range 10).filter (fun k => 1 ≤ k ∧ 4 ∣ k)) = {4,8} := by decide
  have q := fl 1 8 (9558/5) (5/2) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r := fl 2 67 (9558/5) (5/4) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at q r
  norm_num [Sp,a,e,b,c,show Nat.log 2 18 = 4 by decide,q,r,sup_insert]

private theorem s122 : Sp 12 2 = 22 := by
  have a : padicValNat 2 12 = 2 := by rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have b : padicValNat 2 8 = 3 := by rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have e : ((range 12).filter (fun k => 1 ≤ k ∧ 8 ∣ k)) = {8} := by decide
  have q := fl 1 15 (11308/21) (3/2) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at q
  norm_num [Sp,a,e,b,show Nat.log 2 22 = 4 by decide,q]

private theorem s123 : Sp 12 3 = 25 := by
  have a : padicValNat 3 12 = 1 := by rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have b : padicValNat 3 9 = 2 := by rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have e : ((range 12).filter (fun k => 1 ≤ k ∧ 9 ∣ k)) = {9} := by decide
  have q := fl 1 21 528 (4/3) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at q
  norm_num [Sp,a,e,b,show Nat.log 3 22 = 2 by decide,q]

theorem numeric : (∀ (p a : ℕ), Nat.Prime p → 1 ≤ a → U (p ^ a) = p ^ a) ∧
    U 6 = 3 * 2 ^ 17 ∧ U 10 = 5 * 2 ^ 77 ∧ U 12 = 2 ^ 22 * 3 ^ 25 := by
  have a : padicValNat 3 6 = 1 := by rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have b : padicValNat 5 10 = 1 := by rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have s63 : Sp 6 3 = 1 := by norm_num [Sp,a]
  have s105 : Sp 10 5 = 1 := by norm_num [Sp,b]
  refine ⟨?_,?_,?_,?_⟩
  · intro p a hp ha
    let _ : Fact p.Prime := ⟨hp⟩
    have h : padicValNat p (p^a) = a := by rw [Nat.padicValNat_def,Nat.multiplicity_prime_pow]
    have hlt := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self a)
    rw [U,Nat.primeFactors_prime_pow (by omega) hp,prod_singleton]
    simp only [Sp,h,ite_eq_left hlt]
  · norm_num [U,pf6,s62,s63]
  · norm_num [U,pf10,s102,s105]
  · norm_num [U,pf12,s122,s123]
end E4

namespace E4
open scoped Classical
theorem finish (cm : (∀ (d : ℕ), 2 ≤ d →
  let c : ℕ := if Even d then 1 else 0
  let α : ℂ := ((c : ℝ) + Complex.I * Real.sqrt (4 * (d : ℝ) - (c : ℝ) ^ 2)) / 2
  let Λ : AddSubgroup ℂ := AddSubgroup.closure ({(1 : ℂ), α} : Set ℂ)
  let Λα : AddSubgroup Λ := (Λ.map (LinearMap.mulLeft ℂ α).toAddMonoidHom).comap Λ.subtype
  let S : ℂ := (1 - (c : ℂ) + α) / 2
  α ^ 2 - (c : ℂ) * α + (d : ℂ) = 0 ∧
  0 < α.im ∧
  (∀ z ∈ Λ, α * z ∈ Λ) ∧
  Λα.index = d ∧
  (2 : ℂ) * S ∈ Λ ∧
  S ∉ Λ ∧
  α * S - S ∈ Λ))
    (numeric : (∀ (p a : ℕ), Nat.Prime p → 1 ≤ a → U (p ^ a) = p ^ a) ∧
      U 6 = 3 * 2 ^ 17 ∧ U 10 = 5 * 2 ^ 77 ∧ U 12 = 2 ^ 22 * 3 ^ 25) :
    (letI := Classical.propDecidable;
(∀ (d : ℕ), 2 ≤ d →
  let c : ℕ := if Even d then 1 else 0
  let α : ℂ := ((c : ℝ) + Complex.I * Real.sqrt (4 * (d : ℝ) - (c : ℝ) ^ 2)) / 2
  let Λ : AddSubgroup ℂ := AddSubgroup.closure ({(1 : ℂ), α} : Set ℂ)
  let Λα : AddSubgroup Λ := (Λ.map (LinearMap.mulLeft ℂ α).toAddMonoidHom).comap Λ.subtype
  let S : ℂ := (1 - (c : ℂ) + α) / 2
  α ^ 2 - (c : ℂ) * α + (d : ℂ) = 0 ∧
  0 < α.im ∧
  (∀ z ∈ Λ, α * z ∈ Λ) ∧
  Λα.index = d ∧
  (2 : ℂ) * S ∈ Λ ∧
  S ∉ Λ ∧
  α * S - S ∈ Λ) ∧
(∀ (d : ℕ), 2 ≤ d →
  let c : ℕ := if Even d then 1 else 0
  let α : ℂ := ((c : ℝ) + Complex.I * Real.sqrt (4 * (d : ℝ) - (c : ℝ) ^ 2)) / 2
  let Λ : AddSubgroup ℂ := AddSubgroup.closure ({(1 : ℂ), α} : Set ℂ)
  let S : ℂ := (1 - (c : ℂ) + α) / 2
  (∀ (m : ℕ), 2 ≤ m →
    1 ^ 2 + m ^ 2 + (m + 1) ^ 2 = 2 * (m ^ 2 + m + 1) ∧
    (∀ t₁ t₂ : ℂ, t₁ - t₂ ∈ Λ →
      (m : ℂ) * t₁ - (m : ℂ) * t₂ ∈ Λ ∧
      (-((m + 1 : ℕ) : ℂ) * t₁) - (-((m + 1 : ℕ) : ℂ) * t₂) ∈ Λ) ∧
    (∀ t : ℂ,
      t + (m : ℂ) * t + (-((m + 1 : ℕ) : ℂ) * t) = 0 ∧
      α * ((m : ℂ) * t) = (m : ℂ) * (α * t) ∧
      α * (-((m + 1 : ℕ) : ℂ) * t) = -((m + 1 : ℕ) : ℂ) * (α * t))) ∧
  ((1 : ℤ) ^ 2 + 1 ^ 2 + (-2 : ℤ) ^ 2 = 6 ∧
    ∀ t : ℂ,
      t + (t + S) + (-(2 : ℂ) * t - S) = 0 ∧
      (t + S) - (t + S) ∈ Λ ∧
      t - ((t + S) + S) ∈ Λ ∧
      (-(2 : ℂ) * t - S) - (-(2 : ℂ) * (t + S) - S) ∈ Λ ∧
      α * (t + S) - (α * t + S) ∈ Λ ∧
      α * (-(2 : ℂ) * t - S) - (-(2 : ℂ) * (α * t) - S) ∈ Λ)) ∧
(∀ (N d k : ℕ), 1 ≤ N → 2 ≤ d → 1 ≤ k →
  let e : ℕ := (N + 1) * (d ^ k - 1)
  (Finset.range k).sum (fun i => (N + 1) * (d - 1) * d ^ i) = e ∧
  d ^ (N * k) < Nat.choose (e + N) N ∧
  Nat.choose (e + N) N ≤ ((N + 1) * d ^ k) ^ N ∧
  ∀ (c : ℕ), 1 ≤ c →
    let t : ℕ := (e + N) / (2 * N * c)
    2 * c * t * Nat.choose (e + N - 1) (N - 1) ≤ Nat.choose (e + N) N) ∧
(let Sp : ℕ → ℕ → ℕ :=
  fun d p =>
    let a : ℕ := padicValNat p d
    let K : ℕ := p ^ (a + 1)
    let T : ℕ := 2 * (d - 1)
    let ks : Finset ℕ := (Finset.range d).filter (fun k => 1 ≤ k ∧ K ∣ k)
    if d < K then a
    else
      let B : ℕ := Nat.log p T
      let g : ℕ := T / (K - 1)
      let Q : ℝ := (T : ℝ) / ((K - 1 : ℕ) : ℝ) - 1 / (d : ℝ)
      let M : ℕ := T * ks.sup (fun k => max k (d - k) * ((d - 1) / (k - 1)))
      let E : ℕ := ks.sup (fun k =>
        let wk : ℕ := padicValNat p k - a
        Nat.floor ((wk : ℝ) * Real.log (Q * (M : ℝ)) / Real.log ((d : ℝ) / (k : ℝ))))
      B + g + E
 let U : ℕ → ℕ := fun d => d.primeFactors.prod (fun p => p ^ Sp d p)
 (∀ (p a : ℕ), Nat.Prime p → 1 ≤ a → U (p ^ a) = p ^ a) ∧
 U 6 = 3 * 2 ^ 17 ∧
 U 10 = 5 * 2 ^ 77 ∧
 U 12 = 2 ^ 22 * 3 ^ 25 ∧
 (∀ (d p : ℕ), 2 ≤ d → Nat.Prime p → p ∣ d →
   let a : ℕ := padicValNat p d
   let K : ℕ := p ^ (a + 1)
   let T : ℕ := 2 * (d - 1)
   let ks : Finset ℕ := (Finset.range d).filter (fun k => 1 ≤ k ∧ K ∣ k)
   K ≤ d →
   let Q : ℝ := (T : ℝ) / ((K - 1 : ℕ) : ℝ) - 1 / (d : ℝ)
   let M : ℕ := T * ks.sup (fun k => max k (d - k) * ((d - 1) / (k - 1)))
   let E : ℕ := ks.sup (fun k =>
     let wk : ℕ := padicValNat p k - a
     Nat.floor ((wk : ℝ) * Real.log (Q * (M : ℝ)) / Real.log ((d : ℝ) / (k : ℝ))))
   ∀ (m : ℕ) (seq : Fin m → ℕ),
     (∀ i : Fin m, seq i ∈ ks) →
     1 ≤ (M : ℝ) * Q * Finset.univ.prod (fun i : Fin m => (seq i : ℝ) / (d : ℝ)) →
     Finset.univ.sum (fun i : Fin m => padicValNat p (seq i) - a) ≤ E))) := by
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only at cm ⊢
    convert cm using 1
    all_goals congr! 80
  · have h := linear_part cm
    dsimp only at h ⊢
    convert h using 1
    all_goals congr! 80
  · exact choose_part
  · obtain ⟨a,b,c,d⟩ := numeric
    have h := And.intro a (And.intro b (And.intro c (And.intro d budget)))
    unfold U Sp at h
    dsimp only at h ⊢
    convert h using 1
    all_goals congr! 85
end E4

theorem Conjectures.Erdos.Ms19HigherdimCmSymmetricCubicAndMacaulayPuiseuxBudget : (letI := Classical.propDecidable;
(∀ (d : ℕ), 2 ≤ d →
  let c : ℕ := if Even d then 1 else 0
  let α : ℂ := ((c : ℝ) + Complex.I * Real.sqrt (4 * (d : ℝ) - (c : ℝ) ^ 2)) / 2
  let Λ : AddSubgroup ℂ := AddSubgroup.closure ({(1 : ℂ), α} : Set ℂ)
  let Λα : AddSubgroup Λ := (Λ.map (LinearMap.mulLeft ℂ α).toAddMonoidHom).comap Λ.subtype
  let S : ℂ := (1 - (c : ℂ) + α) / 2
  α ^ 2 - (c : ℂ) * α + (d : ℂ) = 0 ∧
  0 < α.im ∧
  (∀ z ∈ Λ, α * z ∈ Λ) ∧
  Λα.index = d ∧
  (2 : ℂ) * S ∈ Λ ∧
  S ∉ Λ ∧
  α * S - S ∈ Λ) ∧
(∀ (d : ℕ), 2 ≤ d →
  let c : ℕ := if Even d then 1 else 0
  let α : ℂ := ((c : ℝ) + Complex.I * Real.sqrt (4 * (d : ℝ) - (c : ℝ) ^ 2)) / 2
  let Λ : AddSubgroup ℂ := AddSubgroup.closure ({(1 : ℂ), α} : Set ℂ)
  let S : ℂ := (1 - (c : ℂ) + α) / 2
  (∀ (m : ℕ), 2 ≤ m →
    1 ^ 2 + m ^ 2 + (m + 1) ^ 2 = 2 * (m ^ 2 + m + 1) ∧
    (∀ t₁ t₂ : ℂ, t₁ - t₂ ∈ Λ →
      (m : ℂ) * t₁ - (m : ℂ) * t₂ ∈ Λ ∧
      (-((m + 1 : ℕ) : ℂ) * t₁) - (-((m + 1 : ℕ) : ℂ) * t₂) ∈ Λ) ∧
    (∀ t : ℂ,
      t + (m : ℂ) * t + (-((m + 1 : ℕ) : ℂ) * t) = 0 ∧
      α * ((m : ℂ) * t) = (m : ℂ) * (α * t) ∧
      α * (-((m + 1 : ℕ) : ℂ) * t) = -((m + 1 : ℕ) : ℂ) * (α * t))) ∧
  ((1 : ℤ) ^ 2 + 1 ^ 2 + (-2 : ℤ) ^ 2 = 6 ∧
    ∀ t : ℂ,
      t + (t + S) + (-(2 : ℂ) * t - S) = 0 ∧
      (t + S) - (t + S) ∈ Λ ∧
      t - ((t + S) + S) ∈ Λ ∧
      (-(2 : ℂ) * t - S) - (-(2 : ℂ) * (t + S) - S) ∈ Λ ∧
      α * (t + S) - (α * t + S) ∈ Λ ∧
      α * (-(2 : ℂ) * t - S) - (-(2 : ℂ) * (α * t) - S) ∈ Λ)) ∧
(∀ (N d k : ℕ), 1 ≤ N → 2 ≤ d → 1 ≤ k →
  let e : ℕ := (N + 1) * (d ^ k - 1)
  (Finset.range k).sum (fun i => (N + 1) * (d - 1) * d ^ i) = e ∧
  d ^ (N * k) < Nat.choose (e + N) N ∧
  Nat.choose (e + N) N ≤ ((N + 1) * d ^ k) ^ N ∧
  ∀ (c : ℕ), 1 ≤ c →
    let t : ℕ := (e + N) / (2 * N * c)
    2 * c * t * Nat.choose (e + N - 1) (N - 1) ≤ Nat.choose (e + N) N) ∧
(let Sp : ℕ → ℕ → ℕ :=
  fun d p =>
    let a : ℕ := padicValNat p d
    let K : ℕ := p ^ (a + 1)
    let T : ℕ := 2 * (d - 1)
    let ks : Finset ℕ := (Finset.range d).filter (fun k => 1 ≤ k ∧ K ∣ k)
    if d < K then a
    else
      let B : ℕ := Nat.log p T
      let g : ℕ := T / (K - 1)
      let Q : ℝ := (T : ℝ) / ((K - 1 : ℕ) : ℝ) - 1 / (d : ℝ)
      let M : ℕ := T * ks.sup (fun k => max k (d - k) * ((d - 1) / (k - 1)))
      let E : ℕ := ks.sup (fun k =>
        let wk : ℕ := padicValNat p k - a
        Nat.floor ((wk : ℝ) * Real.log (Q * (M : ℝ)) / Real.log ((d : ℝ) / (k : ℝ))))
      B + g + E
 let U : ℕ → ℕ := fun d => d.primeFactors.prod (fun p => p ^ Sp d p)
 (∀ (p a : ℕ), Nat.Prime p → 1 ≤ a → U (p ^ a) = p ^ a) ∧
 U 6 = 3 * 2 ^ 17 ∧
 U 10 = 5 * 2 ^ 77 ∧
 U 12 = 2 ^ 22 * 3 ^ 25 ∧
 (∀ (d p : ℕ), 2 ≤ d → Nat.Prime p → p ∣ d →
   let a : ℕ := padicValNat p d
   let K : ℕ := p ^ (a + 1)
   let T : ℕ := 2 * (d - 1)
   let ks : Finset ℕ := (Finset.range d).filter (fun k => 1 ≤ k ∧ K ∣ k)
   K ≤ d →
   let Q : ℝ := (T : ℝ) / ((K - 1 : ℕ) : ℝ) - 1 / (d : ℝ)
   let M : ℕ := T * ks.sup (fun k => max k (d - k) * ((d - 1) / (k - 1)))
   let E : ℕ := ks.sup (fun k =>
     let wk : ℕ := padicValNat p k - a
     Nat.floor ((wk : ℝ) * Real.log (Q * (M : ℝ)) / Real.log ((d : ℝ) / (k : ℝ))))
   ∀ (m : ℕ) (seq : Fin m → ℕ),
     (∀ i : Fin m, seq i ∈ ks) →
     1 ≤ (M : ℝ) * Q * Finset.univ.prod (fun i : Fin m => (seq i : ℝ) / (d : ℝ)) →
     Finset.univ.sum (fun i : Fin m => padicValNat p (seq i) - a) ≤ E))) := by
  exact E4.finish E4.cm E4.numeric
