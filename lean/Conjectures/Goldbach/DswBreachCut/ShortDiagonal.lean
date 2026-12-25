import Conjectures.Goldbach.DswBreachCut.Products

namespace BreachPort
open scoped Polynomial Classical
open Polynomial Finset OddTwin
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1.Collapse FruitG1.Dispersion FruitG1.CommonEnergy
noncomputable section
namespace ShortProduct

variable {F : Type} [Field F] [Fintype F] {L d H B k : ℕ} {N h C : F[X]}
  {ψ : AddChar F ℂ}

lemma character (hn : N.Monic) (hH : 0 < H) (hd : N.natDegree = d+H) (hψ : ψ ≠ 1)
    (A : V F N.natDegree) :
    ‖kernel ψ H N A.val‖^2 ≤ 1+(Fintype.card F:ℝ)^(2*H) *
      (if A.val ∈ M F d then (1:ℝ) else 0) := by
  have hs := monic_box_orthogonality_of_nontrivial_char F ψ hψ (Q := N) (x := A.val)
    (D := N.natDegree) (d := d) ⟨hn,rfl⟩ (by omega)
  have hm : degree A.val < degree N := by
    rw [degree_eq_natDegree hn.ne_zero]; exact mem_degreeLT.mp A.property
  rw [(modByMonic_eq_self_iff hn).mpr hm,show N.natDegree-d = H by omega] at hs
  have herase : (univ : Finset (V F H)).erase 0 = frequencies F H := by
    ext t; simp only [frequencies,mem_erase,mem_univ,and_true,mem_filter,true_and]
    exact ⟨fun f hz => f (Subtype.ext hz),fun f hz => f (congrArg Subtype.val hz)⟩
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : V F H)),herase] at hs
  have hq : (Fintype.card F:ℂ)^H ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hzero : ψ (-((0 : V F H).val.coeff (H-1))) *
      residueChar F ψ N ((0 : V F H).val*A.val) = 1 := by
    change ψ (-(0:F)) * residueChar F ψ N (0*A.val) = 1
    rw [neg_zero,zero_mul,ψ.map_zero_eq_one,residueChar_zero,one_mul]
  rw [hzero] at hs
  replace hs := congrArg (fun a => (Fintype.card F:ℂ)^H * a) hs
  rw [mul_inv_cancel_left₀ hq] at hs
  change ((Fintype.card F:ℂ)^H * (if A.val ∈ M F d then (1:ℂ) else 0)) =
    1 + kernel ψ H N A.val at hs
  rw [← sub_eq_iff_eq_add'.mpr hs]
  split
  · rw [mul_one,← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_one,mul_comm 2 H,pow_mul]
    nlinarith [show 0 ≤ (Fintype.card F : ℝ)^H by positivity]
  · simp

lemma solution_total (hn : N.Monic) (h : F[X]) :
    (∑ A : V F N.natDegree, ((solutions N A.val h).card:ℝ)) ≤
      ((monicDivisors N).card:ℝ)*(Fintype.card F:ℝ)^N.natDegree := by
  rw [sum_content_real hn (fun A => ((solutions N A h).card:ℝ))]
  refine le_trans (b := ∑ _G ∈ monicDivisors N, (Fintype.card F:ℝ)^N.natDegree) ?_
    (by rw [sum_const,nsmul_eq_mul])
  refine sum_le_sum fun G hG => ?_
  have hg := ((mem_monicDivisors_iff hn.ne_zero).mp hG).1
  obtain ⟨hr,he,_⟩ := div_monic_of_mem_monicDivisors hn hG
  generalize N/G = R at hr he ⊢
  subst N
  apply (sum_le_sum (fun x hx => (fiber_bound hg hr (mem_filter.mp hx).2 h).trans
    (show (if G ∣ h then (Fintype.card F:ℝ)^G.natDegree else 0) ≤
      (Fintype.card F:ℝ)^G.natDegree by split <;> first | exact le_rfl | positivity))).trans
  rw [sum_const,nsmul_eq_mul,hg.natDegree_mul hr,add_comm,pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_pow,← card_V F R.natDegree]
  exact Nat.cast_le.mpr (card_le_univ _)

open Conjectures.Goldbach.DswProp26Analytic

lemma to_zero (N C h : F[X]) :
    (solutions N C h).card ≤ (solutions N C 0).card := by
  by_cases hne : (solutions N C h).Nonempty
  · obtain ⟨A,hA⟩ := hne
    refine card_le_card_of_injOn (fun x => x-A) ?_ (fun _ _ _ _ e => sub_left_inj.mp e)
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change N ∣ (x.val-A.val)*C-0
    rw [sub_zero,sub_mul,← sub_sub_sub_cancel_right _ _ h]
    exact dvd_sub (mem_filter.mp hx).2 (mem_filter.mp hA).2
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty]
    exact Nat.zero_le _

lemma homogeneous (hn : N.Monic) (k : ℕ) :
    (∑ C : M F k, ((solutions N C.val 0).card:ℝ)) ≤
      ((monicDivisors N).card:ℝ)*(Fintype.card F:ℝ)^k := by
  let f : F[X] → ℝ := fun A => ∑ C : M F k, if N ∣ A*C.val then (1:ℝ) else 0
  have he : (∑ C : M F k, ((solutions N C.val 0).card:ℝ)) = ∑ A : V F N.natDegree, f A.val := by
    simp only [f,solutions,sub_zero]
    rw [sum_comm (s := (univ : Finset (V F N.natDegree)))]
    simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he,sum_content_real hn f]
  refine le_trans (b := ∑ _G ∈ monicDivisors N, (Fintype.card F:ℝ)^k) ?_
    (by rw [sum_const,nsmul_eq_mul])
  refine sum_le_sum fun G hG => ?_
  have hg := ((mem_monicDivisors_iff hn.ne_zero).mp hG).1
  obtain ⟨hr,heq,_⟩ := div_monic_of_mem_monicDivisors hn hG
  unfold f
  generalize N/G = R at hr heq ⊢
  subst N
  let S := (univ : Finset (V F R.natDegree)).filter fun x => IsCoprime x.val R
  let T := (univ : Finset (M F k)).filter fun C => R ∣ C.val
  refine le_trans (b := ∑ _x ∈ S, (T.card:ℝ)) ?_ ?_
  · refine sum_le_sum fun x hx => ?_
    have hc : IsCoprime x.val R := (mem_filter.mp hx).2
    have hd (C : M F k) : G*R ∣ G*x.val*C.val ↔ R ∣ C.val := by
      rw [mul_assoc,mul_dvd_mul_iff_left hg.ne_zero]
      exact ⟨hc.symm.dvd_of_dvd_mul_left,fun hh => dvd_mul_of_dvd_right hh _⟩
    simp_rw [hd]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  · rw [sum_const,nsmul_eq_mul]
    by_cases h : R.natDegree ≤ k
    · have ht : T.card = Fintype.card F^(k-R.natDegree) := card_M_dvd_eq hr h
      have hs : S.card ≤ Fintype.card F^R.natDegree := by
        rw [← card_V F R.natDegree]
        exact card_le_univ _
      rw [ht,Nat.cast_pow]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity :
        0 ≤ (Fintype.card F:ℝ)^(k-R.natDegree))).trans_eq ?_
      rw [Nat.cast_pow,← pow_add,Nat.add_sub_cancel' h]
    · have hT : T = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun C hC => h ?_
        have := natDegree_le_of_dvd (mem_filter.mp hC).2 C.property.1.ne_zero
        rwa [C.property.2] at this
      rw [hT,card_empty,Nat.cast_zero,mul_zero]
      positivity


end ShortProduct
end
end BreachPort
