import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.LeadingForm

/-!
# Homogeneous substitution traces

Identify each total-degree block with the symmetric power construction
in TgfqtShort. The identification has no factorial denominators.
-/

noncomputable section
open scoped Classical BigOperators Kronecker
open MvPolynomial Finset TgfqtShortProof

namespace RootTransfer

variable {σ R : Type} {k p : ℕ} [Fact p.Prime]

def wordIdx (x : Fin k → σ) : Idx σ := ∑ i, Finsupp.single (x i) 1

theorem degree_wordIdx (x : Fin k → σ) : (wordIdx x).degree = k := by
  simp [wordIdx,map_sum,Finsupp.degree_single]

variable [DecidableEq σ]

theorem wordIdx_apply (x : Fin k → σ) (a : σ) :
    wordIdx x a = (frequency x a).val := by
  simp [wordIdx,Finsupp.finsetSum_apply,Finsupp.single_apply,frequency,Fintype.card_subtype,
    Finset.sum_boole,eq_comm]

def occIdx (v : Occupied σ k) : Idx σ := wordIdx (word v)

theorem occIdx_apply (v : Occupied σ k) (a : σ) : occIdx v a = (v.val a).val := by
  rw [occIdx,wordIdx_apply]
  exact congrArg (fun w : Occupied σ k => (w.val a).val) (occupy_word v)

theorem occIdx_inj : Function.Injective (occIdx (σ:=σ) (k:=k)) := by
  intro u v h
  apply Subtype.ext
  funext i
  apply Fin.ext
  rw [← occIdx_apply,← occIdx_apply,h]

theorem occIdx_occupy (x : Fin k → σ) : occIdx (occupy x) = wordIdx x := by
  ext a
  rw [occIdx_apply,wordIdx_apply]
  rfl

variable [Fintype σ]

omit [DecidableEq σ] in
theorem wordIdx_exists {d : Idx σ} (h : d.degree = k) : ∃ x : Fin k → σ, wordIdx x = d := by
  have hs : (∑ i, d i) = d.degree :=
    (Finsupp.sum_fintype d (fun _ n => n) (by simp)).symm
  let e : Fin k ≃ Σ i, Fin (d i) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma,hs,h])
  refine ⟨fun j => (e j).1,?_⟩
  rw [wordIdx,e.sum_comp (fun i => Finsupp.single i.1 (1:ℕ)),Fintype.sum_sigma]
  simp_rw [← Finsupp.single_finsetSum]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  rw [← Finsupp.sum_fintype d Finsupp.single (by simp),Finsupp.sum_single]

theorem mono_word [CommRing R] (F : σ → R) (x : Fin k → σ) :
    mono F (wordIdx x) = ∏ i, F (x i) := by
  rw [prod_frequency,mono_all]
  simp only [wordIdx_apply]

theorem symColumn_false (v : Occupied σ k) (x : Fin k → σ) :
    symColumn p false v x = if wordIdx x = occIdx v then 1 else 0 := by
  simp only [← occIdx_occupy,occIdx_inj.eq_iff]
  by_cases h : occupy x = v
  · rw [← h,ite_eq_left rfl]
    have ht : transforms false (fun _ : Fin k → σ => (1:ℂ_[p])) := by
      intro y e
      simp [orient]
    simpa using symColumn_rebuild ht x
  · simp [symColumn,h]

theorem packed_linear (M : Matrix σ σ ℂ_[p]) (v w : Occupied σ k) :
    packed false k M v w = (mono (linear M) (occIdx v)).coeff (occIdx w) := by
  rw [packed,symEval_apply,Matrix.mul_apply,occIdx,mono_word]
  unfold linear
  rw [Fintype.prod_sum,coeff_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib,← map_prod,← mono_word,mono_X,coeff_C_mul,coeff_monomial]
  simp only [tensorWord,symLift,Matrix.of_apply,symColumn_false]

theorem trace_linear (M : Matrix σ σ ℂ_[p]) (N : ℕ) :
    (subst N (linear M)).trace = ∑ k ∈ range (N+1), symTrace false k M := by
  rw [Matrix.trace,← Finset.sum_fiberwise_of_maps_to
    (g:=fun d : Cut σ N => d.val.degree) (t:=range (N+1))
      (fun d _ => mem_range.mpr (Nat.lt_succ_of_le d.prop))]
  refine sum_congr rfl fun k hk => ?_
  rw [← packed_trace,Matrix.trace]
  symm
  have hdeg (v : Occupied σ k) : (occIdx v).degree ≤ N := by
    rw [occIdx,degree_wordIdx]
    exact Nat.le_of_lt_succ (mem_range.mp hk)
  refine sum_bij (fun v _ => Cut.mk (occIdx v) (hdeg v)) ?_ ?_ ?_ ?_
  · intro v _
    exact mem_filter.mpr ⟨mem_univ _,degree_wordIdx (word v)⟩
  · intro v _ w _ h
    exact occIdx_inj (congrArg Cut.val h)
  · intro d hd
    obtain ⟨x,hx⟩ := wordIdx_exists (show d.val.degree = k from (mem_filter.mp hd).2)
    exact ⟨occupy x,mem_univ _,Cut.inj ((occIdx_occupy x).trans hx)⟩
  · exact fun v _ => packed_linear M v v

end RootTransfer
