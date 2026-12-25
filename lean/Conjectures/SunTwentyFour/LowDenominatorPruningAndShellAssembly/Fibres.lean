import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Chart
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Lift
import Conjectures.SieveParity.KloostermanPrimePowerWeil

noncomputable section
open Finset Polynomial GoldbachDesk.Hayes
open Conjectures.SieveParity.KloostermanPrimePowerWeil_aux
namespace SunLow

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {g : F[X]} {n : F}

lemma card_upper (hn : n ≠ 0) (hs : g.Separable) (hg : 0 < g.natDegree)
    (hg' : g.natDegree ≤ 4) :
    (cover g n).card ≤ Fintype.card F + overhead 4 * Nat.sqrt (Fintype.card F) := by
  refine le_trans ?_ (lifted_count (Q:=(1:F[X])) hn hs hg hg' (by simp) (by simp) (by decide))
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun z : F × F => (⟨z.1,z.2⟩ : Σ _ : F, F)) ?_ ?_
  · intro x hx
    refine mem_sigma.mpr ⟨mem_univ _,fibre.mpr ?_⟩
    simp only [lifted_eval,eval_one,mul_one,sub_eq_zero]
    exact (mem_filter.mp hx).2.2
  · intro x hx y hy he
    exact Prod.ext (congrArg Sigma.fst he) (congrArg (fun z : Σ _ : F, F => z.2) he)

lemma scale_card (g : F[X]) (n u : F) (hu : u ≠ 0) :
    (cover g (n*u^4)).card = (cover g n).card := by
  refine card_nbij' (fun z => (z.1,u*z.2)) (fun z => (z.1,z.2/u)) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨_,hy,he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _,mul_ne_zero hu hy,by rw [he,mul_pow,mul_assoc]⟩
  · intro z hz
    obtain ⟨_,hy,he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _,div_ne_zero hy hu,by rw [he,div_pow];field_simp⟩
  · intro z _
    exact Prod.ext rfl (by dsimp;field_simp)
  · intro z _
    exact Prod.ext rfl (by dsimp;field_simp)

def unitsF (F : Type) [Field F] [Fintype F] [DecidableEq F] := univ.erase (0:F)

lemma all_covers (g : F[X]) :
    ∑ n ∈ unitsF F, (cover g n).card =
      (univ.filter fun i => g.eval i ≠ 0).card * (unitsF F).card := by
  let T := (univ.filter fun i => g.eval i ≠ 0) ×ˢ unitsF F
  let f := fun z : F × F => g.eval z.1 / z.2^4
  have he (b : F) (hb : b ∈ unitsF F) : cover g b = T.filter (fun z => f z = b) := by
    have hb' := (mem_erase.mp hb).1
    ext z
    simp only [cover,T,f,unitsF,mem_product,mem_filter,mem_univ,mem_erase,true_and,and_true]
    constructor
    · rintro ⟨hy,hx⟩
      exact ⟨⟨by rw [hx];exact mul_ne_zero hb' (pow_ne_zero _ hy),hy⟩,
        (div_eq_iff (pow_ne_zero 4 hy)).mpr hx⟩
    · rintro ⟨⟨_,hy⟩,hx⟩
      exact ⟨hy,(div_eq_iff (pow_ne_zero 4 hy)).mp hx⟩
  have ht : T.filter (fun z => f z ∈ unitsF F) = T := by
    refine filter_true_of_mem fun z hz => ?_
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact mem_erase.mpr ⟨div_ne_zero (mem_filter.mp hx).2
      (pow_ne_zero 4 (mem_erase.mp hy).1),mem_univ _⟩
  rw [sum_congr rfl (fun n hn => congrArg Finset.card (he n hn)),
    sum_card_fiberwise_eq_card_filter,ht,card_product]

lemma scale_many (hn : n ≠ 0) :
    (unitsF F).card ≤ 4 * ((unitsF F).image (fun u => n*u^4)).card := by
  refine card_le_mul_card_image_of_maps_to (f:=fun u => n*u^4)
    (fun x hx => mem_image_of_mem (fun u : F => n*u^4) hx) _ ?_
  intro x _
  let f : F[X] := X^4 - C (x/n)
  have he : f.natDegree = 4 := by simp [f]
  have hf : f ≠ 0 := by intro h;rw [h,natDegree_zero] at he;omega
  refine le_trans (b:=f.roots.toFinset.card) ?_
    (f.roots.toFinset_card_le.trans ((card_roots' f).trans he.le))
  exact card_le_card fun z hz => by
    have hm := (mem_filter.mp hz).2
    rw [Multiset.mem_toFinset,mem_roots hf,IsRoot.def]
    simp only [f,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
    exact (eq_div_iff hn).mpr ((mul_comm _ _).trans hm)

lemma deficit {A : Type} [DecidableEq A] {U V : Finset A} (hs : V ⊆ U)
    (hU : 0 < U.card) (hv : U.card ≤ 4*V.card)
    (f : A → ℕ) (q E b : ℕ) (hb : ∀ x ∈ V, f x = b)
    (hu : ∀ x ∈ U, f x ≤ q+E)
    (hl : q*U.card ≤ (∑ x ∈ U, f x) + 4*U.card) :
    q ≤ b + 4*(E+4) := by
  have h1 : (∑ x ∈ U, f x) ≤ (U.card - V.card)*(q+E) + V.card*b := by
    rw [← sum_sdiff hs, sum_const_nat (s:=V) hb]
    refine Nat.add_le_add_right ?_ _
    have h := sum_le_sum (s:=U \ V) (fun x hx => hu x (mem_sdiff.mp hx).1)
    simpa [card_sdiff_of_subset hs] using h
  have h2 : V.card*q ≤ V.card*b + U.card*(E+4) := by
    have h3 : (U.card - V.card)*(q+E) + V.card*(q+E) = U.card*(q+E) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (card_le_card hs)]
    nlinarith only [h3,h1,hl, Nat.zero_le (V.card * E)]
  have h4 := h2.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_right (E+4) hv))
  exact Nat.le_of_mul_le_mul_left (h4.trans_eq (by ring)) (by omega : 0 < V.card)

lemma card_lower (hn : n ≠ 0) (hs : g.Separable) (hg : 0 < g.natDegree)
    (hg' : g.natDegree ≤ 4) :
    Fintype.card F ≤ (cover g n).card + 4*(overhead 4 * Nat.sqrt (Fintype.card F)+4) := by
  let U := unitsF F
  let V := U.image (fun u => n*u^4)
  have hsub : V ⊆ U := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨mul_ne_zero hn (pow_ne_zero _ (mem_erase.mp hu).1),mem_univ _⟩
  have hu : 0 < U.card := card_pos.mpr ⟨1,mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩⟩
  refine deficit hsub hu (scale_many hn) (fun b => (cover g b).card) _ _ _ ?_ ?_ ?_
  · intro x hx
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hx
    exact scale_card g n u (mem_erase.mp hu').1
  · exact fun x hx => card_upper (mem_erase.mp hx).1 hs hg hg'
  · unfold U
    rw [all_covers,← Nat.add_mul]
    apply Nat.mul_le_mul_right
    have hh : (univ.filter (fun x => g.eval x = 0)).card ≤ 4 := by
      have hg0 : g ≠ 0 := by intro he;rw [he,natDegree_zero] at hg;omega
      refine le_trans (b:=g.roots.toFinset.card) ?_
        (g.roots.toFinset_card_le.trans ((card_roots' g).trans hg'))
      exact card_le_card fun x hx => Multiset.mem_toFinset.mpr
        ((mem_roots hg0).mpr (mem_filter.mp hx).2)
    have he := card_filter_add_card_filter_not (s:=(univ:Finset F)) (fun i => g.eval i = 0)
    rw [card_univ] at he
    rw [← he,add_comm]
    exact Nat.add_le_add le_rfl hh

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]

def trval (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] (z : F × F) :=
  Algebra.trace (ZMod p) F z.2⁻¹

lemma trace_fibre (hn : n ≠ 0) (hs : g.Separable) (hg : 0 < g.natDegree)
    (hg' : g.natDegree ≤ 4) (b : ZMod p) :
    p * ((cover g n).filter (fun z => trval p z = b)).card ≤
      Fintype.card F + (overhead (4*p) * Nat.sqrt (Fintype.card F) + 4) := by
  obtain ⟨c,hc⟩ := Algebra.trace_surjective (ZMod p) F b
  let S := (cover g n).filter (fun z => trval p z = b)
  let V := fun z : F × F => univ.filter (fun t : F => t^p - t = z.2⁻¹ - c)
  have he (z : F × F) (hz : z ∈ S) : (V z).card = p := by
    have ht : Algebra.trace (ZMod p) F (z.2⁻¹-c) = 0 := by
      rw [map_sub,hc,show Algebra.trace (ZMod p) F z.2⁻¹ = b from (mem_filter.mp hz).2,sub_self]
    simpa only [V, ZMod.card, ht,ite_true] using
      harcos_artinSchreier_fiber_card (ZMod p) F (z.2⁻¹-c)
  have hh : (S.sigma V).card = p*S.card := by
    rw [card_sigma,sum_const_nat (s:=S) he,Nat.mul_comm]
  refine le_trans (hh.symm.le.trans ?_) (as_plane_count hn hs hg hg' (Fact.out : p.Prime).one_lt c)
  let f := fun z : Σ _ : F × F, F => (z.1.1,z.2)
  have eq (z : Σ _ : F × F, F) (hz : z ∈ S.sigma V) : z.2^p-z.2+c = z.1.2⁻¹ := by
    have h : z.2^p-z.2 = z.1.2⁻¹-c := (mem_filter.mp (mem_sigma.mp hz).2).2
    rw [h,sub_add_cancel]
  refine card_le_card_of_injOn f ?_ ?_
  · intro z hz
    obtain ⟨_,h0,h1⟩ := mem_filter.mp (mem_filter.mp (mem_sigma.mp hz).1).1
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    dsimp only [f]
    rw [eq z hz,h1]
    field_simp
  · intro x hx y hy he'
    have ht : x.2 = y.2 := congrArg Prod.snd he'
    have hm : x.1.2 = y.1.2 := inv_injective (by rw [← eq _ hx,← eq _ hy,ht])
    change (x.1.1,x.2) = (y.1.1,y.2) at he'
    have hfst := (Prod.mk.inj he').1
    exact Sigma.ext (Prod.ext hfst hm) (heq_of_eq ht)

end SunLow
