import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Branches

noncomputable section
open Finset Polynomial GoldbachDesk.Hayes
open scoped Classical

namespace SunLow
variable {k : Type} [Field k]

def model (g : k[X]) : Polynomial k[X] := X^4 - C g

lemma model_monic (g : k[X]) : (model g).Monic :=
  monic_X_pow_sub_C _ (by decide : (4:ℕ) ≠ 0)

lemma model_degree (g : k[X]) : (model g).natDegree = 4 := by
  simp [model]

lemma model_irred {g : k[X]} (hs : g.Separable) (hd : 0 < g.natDegree) :
    Irreducible (model g) := by
  obtain ⟨p,_,hp,hpg⟩ := exists_monic_irreducible_factor g
    (fun hu => hd.ne' (natDegree_eq_zero_of_isUnit hu))
  refine irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime) ?_ ?_ ?_ ?_ (model_monic g).isPrimitive
  · rw [(model_monic g).leadingCoeff,Ideal.mem_span_singleton]
    exact fun h => hp.not_isUnit (isUnit_of_dvd_one h)
  · intro i hi
    rw [degree_eq_natDegree (model_monic g).ne_zero,model_degree] at hi
    have h : i < 4 := by exact_mod_cast hi
    rw [Ideal.mem_span_singleton,model,coeff_sub,coeff_X_pow,ite_eq_right h.ne,zero_sub,
      dvd_neg,coeff_C]
    split <;> simp [hpg]
  · rw [degree_eq_natDegree (model_monic g).ne_zero,model_degree]
    norm_num
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,model,coeff_sub,coeff_X_pow,
      ite_eq_right (by decide : (0:ℕ) ≠ 4),coeff_C_zero,zero_sub,dvd_neg,sq]
    exact fun h => hp.not_isUnit (hs.squarefree p h)

def fibreRoots (g : k[X]) (a : k) :=
  (X^4 - C (g.eval a) : k[X]).roots.toFinset

lemma mem_fibreRoots {g : k[X]} {a b : k} :
    b ∈ fibreRoots g a ↔ b^4 = g.eval a := by
  have hn : (X^4-C (g.eval a) : k[X]) ≠ 0 :=
    (monic_X_pow_sub_C _ (by decide : (4:ℕ) ≠ 0)).ne_zero
  simp only [fibreRoots,Multiset.mem_toFinset,mem_roots hn,IsRoot.def,eval_sub,
    eval_pow,eval_X,eval_C,sub_eq_zero]

lemma roots_four [IsAlgClosed k] {g : k[X]} {a : k} (h4 : (4:k) ≠ 0)
    (ha : g.eval a ≠ 0) : (fibreRoots g a).card = 4 := by
  have hs := (X_pow_sub_C_separable_iff (by decide : 0 < 4) ha).mpr (by simpa using h4)
  unfold fibreRoots
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hs),(IsAlgClosed.splits _).natDegree_eq_card_roots.symm]
  simp

lemma model_lift {g : k[X]} {a b : k} (h4 : (4:k) ≠ 0) (ha : g.eval a ≠ 0)
    (hb : b ∈ fibreRoots g a) : ∃ y : PowerSeries k,
      PowerSeries.constantCoeff y = b ∧ ((model g).map (branchTranslate a)).eval y = 0 := by
  have he := mem_fibreRoots.mp hb
  have h0 : b ≠ 0 := by intro h;rw [h] at he;simpa [ha] using he.symm
  refine simpleFormalBranch _ (model_monic g) a b ?_ ?_
  · simp [model,he]
  · simp [model,h0]
    norm_num
    exact h4

theorem quartic_orders [IsAlgClosed k] {g : k[X]} {a : k} (h4 : (4:k) ≠ 0)
    (ha : g.eval a ≠ 0) (H : Polynomial k[X]) (hr : (model g).resultant H ≠ 0) :
    ∃ y : k → PowerSeries k,
      (∀ b ∈ fibreRoots g a, PowerSeries.constantCoeff (y b) = b ∧
        ((model g).map (branchTranslate a)).eval (y b) = 0) ∧
      ∑ b ∈ fibreRoots g a, ((H.map (branchTranslate a)).eval (y b)).order =
        (((model g).resultant H).rootMultiplicity a : ℕ∞) := by
  choose! y hy he using fun b hb => model_lift (g:=g) (a:=a) (b:=b) h4 ha hb
  refine ⟨y,fun b hb => ⟨hy b hb,he b hb⟩,branch_equality _ _ (model_monic g) hr a
    (fibreRoots g a) y (by rw [roots_four h4 ha,model_degree]) ?_ he⟩
  intro b hb c hc h
  exact (hy b hb).symm.trans (h.trans (hy c hc))

end SunLow
