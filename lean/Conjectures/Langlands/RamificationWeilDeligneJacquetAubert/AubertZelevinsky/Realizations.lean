
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.AubertZelevinsky.ClassFunctions

/-! Integral permutation modules on conjugacy classes. All the Mackey
relations, including transport and Weyl invariance, follow from finite
group identities. No character table or Mackey matrix is supplied. -/

noncomputable section

namespace LFInfra.AubertZelevinsky

namespace Characters
open Finset
open scoped Classical
variable {S W : Type*} [Group W] (A : Weyl S W)
variable {H I J L : Finset S} {x y : W}

lemma sends_id (I : Finset S) : A.Sends 1 I I :=
  ⟨fun i hi => ⟨i,hi,by simp⟩,fun i hi => ⟨i,hi,by simp⟩⟩

lemma sends_mul (h : A.Sends y I J) (k : A.Sends x J L) : A.Sends (x*y) I L := by
  constructor
  · intro i hi
    obtain ⟨j,hj,e⟩ := h.1 i hi
    obtain ⟨l,hl,g⟩ := k.1 j hj
    exact ⟨l,hl,by rw [← mul_assoc,g,mul_assoc,e,mul_assoc]⟩
  intro l hl
  obtain ⟨j,hj,e⟩ := k.2 l hl
  obtain ⟨i,hi,g⟩ := h.2 j hj
  exact ⟨i,hi,by rw [← mul_assoc,e,mul_assoc,g,mul_assoc]⟩

lemma restrict_twice (h : I ⊆ J) (k : J ⊆ L) (f : K A L) :
    res A I J (res A J L f) = res A I L f := by
  apply ext A
  intro t ht
  rw [ev_res A h ht,ev_res A k (A.par_mono h ht),ev_res A (Subset.trans h k) ht]

lemma transport_twice (h : A.Sends y I J) (k : A.Sends x J L) (f : K A I) :
    tr A x J L (tr A y I J f) = tr A (x*y) I L f := by
  apply ext A
  intro t _
  rw [ev_tr A k,ev_tr A h,chain,ev_tr A (sends_mul A h k)]

lemma id_tr (I : Finset S) (f : K A I) : tr A 1 I I f = f := by
  apply ext A
  intro t _
  rw [ev_tr A (sends_id A I),pull_one]

variable [Fintype W]

lemma conjugate_sum (h : A.Sends x I J) (f : W → ℤ) :
    (∑ y ∈ A.carrier J, f (pull x y)) = ∑ z ∈ A.carrier I, f z := by
  refine sum_bij' (fun y _ => pull x y) (fun z _ => pull x⁻¹ z) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ hy => A.mem_carrier.mpr ((pull_mem A h).mpr (A.mem_carrier.mp hy))
  · exact fun _ hz => A.mem_carrier.mpr
      ((pull_mem A (A.sends_symm h)).mpr (A.mem_carrier.mp hz))
  · intro y _; simp [chain]
  · intro z _; simp [chain]

lemma conjugate_card (h : A.Sends x I J) : (A.carrier I).card = (A.carrier J).card := by
  simpa using (conjugate_sum A h (fun _ => 1)).symm

lemma induce_twice (h : I ⊆ J) (k : J ⊆ L) (f : K A I) :
    ind A J L (ind A I J f) = ind A I L f := by
  apply ext A
  intro t _
  simp_rw [ev_ind A k,ev_ind A h,chain,ev_ind A (Subset.trans h k)]
  exact A.nested_sum h k (fun z => ev A I (pull z t) f)

lemma transport_ind (h : A.Sends x I L) (k : H ⊆ I) (f : K A H) :
    tr A x I L (ind A H I f) =
      ind A (A.cut x L H) L (tr A x H (A.cut x L H) f) := by
  apply ext A
  intro t _
  have h' := A.sends_sub h k
  have sub := A.cut_sub x L H
  rw [ev_tr A h,ev_ind A k,ev_ind A sub]
  apply mul_left_cancel₀ (A.nonzero H)
  rw [scale A k,conjugate_card A h',scale A sub]
  rw [← conjugate_sum A h (fun z => ev A H (pull z (pull x t)) f)]
  refine sum_congr rfl fun y _ => ?_
  rw [ev_tr A h',chain,chain,show x * pull x y = y*x by simp [pull,mul_assoc]]

variable [Fintype S]

theorem mackey (J I : Finset S) (f : K A I) :
    res A J univ (ind A I univ f) =
      ∑ x ∈ A.reps J I, ind A (A.cut x J I) J
        (tr A x (A.cut x⁻¹ I J) (A.cut x J I) (res A (A.cut x⁻¹ I J) I f)) := by
  apply ext A
  intro t ht
  rw [ev_res A (subset_univ _) ht, ev_ind A (subset_univ _), map_sum,
    ← A.cells J I (fun y => ev A I (pull y t) f)]
  refine sum_congr rfl fun x hx => ?_
  rw [ev_ind A (A.cut_sub _ _ _)]
  refine sum_congr rfl fun a ha => ?_
  have hm := A.sends_cut x I J
  have h := (closed A (A.mem_transv.mp ha).1).mpr ht
  rw [ev_tr A hm, ← chain]
  by_cases hp : pull x (pull a t) ∈ A.par I
  · have hc := (A.intersection_iff (A.mem_reps.mp hx)).mpr ⟨h,hp⟩
    exact (ev_res A (A.cut_sub _ _ _) ((pull_mem A hm).mpr hc) f).symm
  · rw [outside A hp, outside A (fun he => hp (A.par_mono (A.cut_sub _ _ _) he))]

def model : DualitySystem A (K A) where
  ind := ind A
  res := res A
  tr := tr A
  ind_id I f := by
    apply ext A
    intro t _
    rw [ev_ind A (Subset.rfl),A.same_transv,sum_singleton,pull_one]
  res_id := id_tr A
  ind_trans := induce_twice A
  res_trans := restrict_twice A
  tr_id := id_tr A
  tr_mul := transport_twice A
  tr_ind := transport_ind A
  geometric := mackey A

theorem weyl_invariant : (model A).Invariant := by
  intro x I J h f
  change ind A J univ (tr A x I J f) = ind A I univ f
  apply ext A
  intro t _
  rw [ev_ind A (subset_univ _),ev_ind A (subset_univ _)]
  apply mul_left_cancel₀ (A.nonzero J)
  rw [scale A (subset_univ _),← conjugate_card A h,scale A (subset_univ _)]
  refine sum_bij' (fun y _ => y*x) (fun z _ => z*x⁻¹) ?_ ?_
    (fun _ _ => mul_inv_cancel_right _ _) (fun _ _ => inv_mul_cancel_right _ _) ?_
  · exact fun _ _ => A.mem_carrier.mpr (A.all_mem _)
  · exact fun _ _ => A.mem_carrier.mpr (A.all_mem _)
  intro y _
  rw [ev_tr A h,chain]

def trivial (I : Finset S) : K A I := fun _ => 1

lemma res_trivial (I : Finset S) : (model A).res I univ (trivial A univ) = trivial A I := by
  apply ext A
  intro t ht
  change ev A I t (res A I univ _) = _
  rw [ev_res A (subset_univ _) ht,inside A ht,inside A (A.all_mem t)]
  rfl

theorem basis_square (c : ConjClasses (A.par univ)) :
    (model A).D univ ((model A).D univ (basis A univ c)) = basis A univ c :=
  (model A).square_apply (weyl_invariant A) _

end Characters
end LFInfra.AubertZelevinsky
