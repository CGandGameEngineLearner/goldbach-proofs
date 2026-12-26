import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GouSafeMathlibImports

/-!
# Rotating the factors in a p-fold product

For an invariant weight on p-tuples, each nonconstant orbit contributes
an explicit multiple of p. The representatives can be chosen before the
weight is evaluated. This works with polynomial coefficients.
-/

noncomputable section
open scoped Classical BigOperators
open Finset

namespace RootTransfer

variable {p : ℕ} [Fact p.Prime] {I R : Type} [CommRing R]

def turn (u : ZMod p → I) (a : ZMod p) : ZMod p → I := fun t => u (a + t)

@[simp] theorem turn_turn (u : ZMod p → I) (a b : ZMod p) :
    turn (turn u a) b = turn u (a+b) := by
  funext t
  simp [turn,add_assoc]

@[simp] theorem turn_zero (u : ZMod p → I) : turn u 0 = u := by
  funext t
  simp [turn]

def constWord (u : ZMod p → I) := ∀ a, u a = u 0

theorem turn_inj {u : ZMod p → I} (h : ¬constWord u) : Function.Injective (turn u) := by
  intro a b he
  by_contra hab
  apply h
  have h1 : turn u (a-b) = u := by
    rw [sub_eq_add_neg,← turn_turn,he,turn_turn,add_neg_cancel,turn_zero]
  have hnat (n : ℕ) : turn u (n • (a-b)) = u := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul,← turn_turn,ih,h1]
  intro t
  have ht := hnat (t / (a-b)).val
  rw [nsmul_eq_mul,ZMod.natCast_zmod_val,div_mul_cancel₀ _ (sub_ne_zero.mpr hab)] at ht
  simpa only [turn,add_zero] using congrFun ht 0

theorem split_free (S : Finset (ZMod p → I)) (hf : ∀ u ∈ S, ¬constWord u)
    (ht : ∀ u ∈ S, ∀ a, turn u a ∈ S) :
    ∃ T : Finset (ZMod p → I), T ⊆ S ∧ ∀ f : (ZMod p → I) → R,
      (∀ u a, f (turn u a) = f u) → ∑ u ∈ S, f u = (p:R) * ∑ u ∈ T, f u := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨u,hu⟩
    · exact ⟨∅,Subset.rfl,fun _ _ => by simp⟩
    let A := univ.image (turn u)
    have ha : A ⊆ S := image_subset_iff.mpr fun a _ => ht u hu a
    have huA : u ∈ A := mem_image.mpr ⟨0,mem_univ _,turn_zero u⟩
    have he (v) (hv : v ∈ S \ A) (a) : turn v a ∈ S \ A := by
      obtain ⟨hv,hva⟩ := mem_sdiff.mp hv
      refine mem_sdiff.mpr ⟨ht v hv a,fun h => hva ?_⟩
      obtain ⟨t,_,he⟩ := mem_image.mp h
      exact mem_image.mpr ⟨t + -a,mem_univ _,by rw [← turn_turn,he,turn_turn,add_neg_cancel,turn_zero]⟩
    obtain ⟨T,hsub,hT⟩ := ih _ (sdiff_ssubset ha ⟨u,huA⟩)
      (fun v hv => hf v (mem_sdiff.mp hv).1) he
    refine ⟨insert u T,insert_subset hu (hsub.trans sdiff_subset),?_⟩
    have hnu : u ∉ T := fun h => (mem_sdiff.mp (hsub h)).2 huA
    intro f h
    rw [← sum_sdiff ha,hT f h,add_comm]
    have hA : ∑ v ∈ A, f v = (p:R) * f u := by
      unfold A
      rw [sum_image (turn_inj (hf u hu)).injOn]
      simp [h,ZMod.card]
    rw [hA,← mul_add,sum_insert hnu]

theorem split_words (p : ℕ) [Fact p.Prime] (I R : Type) [Fintype I] [CommRing R] :
    ∃ T : Finset (ZMod p → I), ∀ f : (ZMod p → I) → R,
      (∀ u a, f (turn u a) = f u) →
      ∑ u, f u = (∑ i, f (fun _ => i)) + (p:R) * ∑ u ∈ T, f u := by
  let S := univ.filter fun u : ZMod p → I => ¬constWord u
  have hs (u) (hu : u ∈ S) (a) : turn u a ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hu).2 ?_⟩
    intro t
    simpa [turn] using (h (-a+t)).trans (h (-a+0)).symm
  obtain ⟨T,_,ht⟩ := split_free (R:=R) S (fun u hu => (mem_filter.mp hu).2) hs
  refine ⟨T,fun f h => ?_⟩
  rw [← sum_filter_add_sum_filter_not univ constWord f,ht _ h]
  congr 1
  refine Finset.sum_bij' (fun u _ => u 0) (fun i _ _ => i) ?_ ?_ ?_ ?_ ?_
  · intros; exact mem_univ _
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩
  · intro u hu
    exact funext fun a => ((mem_filter.mp hu).2 a).symm
  · intros; rfl
  · intro u hu
    exact congrArg f (funext (show constWord u from (mem_filter.mp hu).2))

theorem frobenius_sum (p : ℕ) [Fact p.Prime] [Fintype I] (v : I → R) :
    ∃ T : Finset (ZMod p → I), (∑ i, v i)^p =
      (∑ i, (v i)^p) + (p:R) * ∑ u ∈ T, ∏ a, v (u a) := by
  obtain ⟨T,hT⟩ := split_words p I R
  have he := hT (fun u => ∏ a, v (u a)) (fun u a => Equiv.prod_comp (Equiv.addLeft a) (v ∘ u))
  refine ⟨T,?_⟩
  have hprod := Fintype.prod_sum (fun (_ : ZMod p) (i : I) => v i)
  simp only [prod_const,card_univ,ZMod.card] at he hprod
  exact hprod.trans he

def rho (z : R) (a : ZMod p) := z ^ a.val

theorem rho_add {z : R} (hz : IsPrimitiveRoot z p) (a b : ZMod p) :
    rho z (a+b) = rho z a * rho z b := by
  have he (l : ℕ) : z ^ (l % p) = z ^ l := by rw [hz.eq_orderOf,pow_mod_orderOf]
  rw [rho,rho,rho,ZMod.val_add,he,pow_add]

@[simp] theorem rho_zero (z : R) : rho z (0:ZMod p) = 1 := by simp [rho]

omit [Fact p.Prime] in
theorem rho_pow {z : R} (hz : IsPrimitiveRoot z p) (a : ZMod p) : rho z a ^ p = 1 := by
  rw [rho,← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]

theorem rho_prod {z : R} (hz : IsPrimitiveRoot z p) (ho : p ≠ 2) :
    ∏ a : ZMod p, rho z a = 1 := by
  let t := ∏ a : ZMod p, rho z a
  have ht : t * t = 1 := by
    conv_lhs =>
      rhs
      rw [show t = ∏ a : ZMod p, rho z (-a) from
        (Equiv.prod_comp (Equiv.neg (ZMod p)) (rho z)).symm]
    change (∏ a : ZMod p, rho z a) * _ = _
    rw [← prod_mul_distrib]
    simp [← rho_add hz]
  have hp : t ^ p = 1 := by
    unfold t
    rw [← prod_pow]
    simp [rho_pow hz]
  obtain ⟨l,hl⟩ := (Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) ho)
  rw [hl,pow_succ,pow_mul,pow_two,ht,one_pow,one_mul] at hp
  exact hp

end RootTransfer
