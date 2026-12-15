import Conjectures.Goldbach.PoleLong.ScanBudget

/-! A single set covers all exceptional endpoints in a dyadic block.
Within one residue class the leftmost point of a left subset, or the
rightmost point of a right subset, witnesses the obstruction. -/
noncomputable section
namespace HeckeShadow.Scan
open Finset HeckeVolume Partial
open scoped Classical

theorem degree_mono {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : deg m ≤ deg n := by
  have hl := Real.log_le_log (by positivity : 0 < (m:ℝ)) (Nat.cast_le.mpr h)
  exact Nat.mul_le_mul_left _ (Nat.floor_mono
    (Real.rpow_le_rpow (Real.log_natCast_nonneg m) hl (by norm_num : (0:ℝ) ≤ 1/8)))

theorem cert_mono {d D p : ℕ} {S F : Finset ℕ} (hd : d ≤ D) (hs : S ⊆ F)
    (h : certified D S p) : certified d F p := by
  have ht : threshold d ≤ threshold D := by unfold threshold; gcongr
  rcases h with ha|⟨T,hT,hp,k,hk,hv,hw⟩
  · exact .inl (ht.trans (ha.trans (card_le_card (filter_subset_filter _ hs))))
  · right
    refine ⟨T,hT.trans hs,hp,k,by omega,hv,?_⟩
    have hm : vol (powers k value) (T.erase p) ≤ vol (powers k value) T :=
      sum_le_sum_of_subset_of_nonneg
        (fun u hu => Fintype.mem_piFinset.mpr fun i => mem_of_mem_erase (Fintype.mem_piFinset.mp hu i))
        (fun _ _ _ => abs_nonneg _)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (sub_nonneg.mpr hm)).trans hw

def pool (X : ℕ) := (Icc X (2*X)).biUnion exceptions
def fibre (X : ℕ) (a : Fin 30) := (pool X).filter fun p => tag p = a
def left (X : ℕ) (a : Fin 30) := (fibre X a).filter fun p => 3*p ≤ 2*X
def right (X : ℕ) (a : Fin 30) := (fibre X a).filter fun p => ¬ 3*p ≤ 2*X

variable {X p : ℕ} {a : Fin 30}

theorem witness (hp : p ∈ pool X) :
    ∃ n : ℕ, X ≤ n ∧ n ≤ 2*X ∧ p ∈ central n ∧
      ¬ certified (deg n) (cls (central n) (tag p)) p := by
  obtain ⟨n,hn,he⟩ := mem_biUnion.mp hp
  exact ⟨n,(mem_Icc.mp hn).1,(mem_Icc.mp hn).2,mem_filter.mp he⟩

theorem pool_info (hp : p ∈ pool X) : p.Prime ∧ X ≤ 3*p ∧ 3*p ≤ 4*X := by
  obtain ⟨n,h₁,h₂,h,_⟩ := witness hp
  obtain ⟨hi,pr⟩ := mem_filter.mp h
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  exact ⟨pr,by omega,by omega⟩

theorem pool_bounded (X : ℕ) : Bounded (2*X) (pool X) := by
  intro p hp
  obtain ⟨h,_,h'⟩ := pool_info hp
  exact ⟨h,by omega⟩

theorem left_bad (hx : 1 ≤ X) (a : Fin 30) : Obstructed (deg (2*X)) (left X a) := by
  intro S hs hne
  obtain ⟨p,hp,hmin⟩ := S.exists_min_image id hne
  obtain ⟨hpa,_⟩ := mem_filter.mp (hs hp)
  obtain ⟨hu,ht⟩ := mem_filter.mp hpa
  obtain ⟨n,hl,hr,hn,he⟩ := witness hu
  refine ⟨p,hp,fun h => he (cert_mono (degree_mono (hx.trans hl) hr) ?_ h)⟩
  intro q hq
  have hpq : p ≤ q := hmin q hq
  obtain ⟨hqa,h₁⟩ := mem_filter.mp (hs hq)
  obtain ⟨hv,ht'⟩ := mem_filter.mp hqa
  have hb := (mem_Icc.mp (mem_filter.mp hn).1).1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(pool_info hv).1⟩,?_⟩
  exact congrArg Fin.val (ht'.trans ht.symm)

theorem right_bad (hx : 1 ≤ X) (a : Fin 30) : Obstructed (deg (2*X)) (right X a) := by
  intro S hs hne
  obtain ⟨p,hp,hmax⟩ := S.exists_max_image id hne
  obtain ⟨hpa,_⟩ := mem_filter.mp (hs hp)
  obtain ⟨hu,ht⟩ := mem_filter.mp hpa
  obtain ⟨n,hl,hr,hn,he⟩ := witness hu
  refine ⟨p,hp,fun h => he (cert_mono (degree_mono (hx.trans hl) hr) ?_ h)⟩
  intro q hq
  have hqp : q ≤ p := hmax q hq
  obtain ⟨hqa,h₁⟩ := mem_filter.mp (hs hq)
  obtain ⟨hv,ht'⟩ := mem_filter.mp hqa
  have hb := (mem_Icc.mp (mem_filter.mp hn).1).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(pool_info hv).1⟩,?_⟩
  exact congrArg Fin.val (ht'.trans ht.symm)

theorem pool_card (hx : 1 ≤ X) :
    ((pool X).card:ℝ) ≤ 60 * cost (2*X) (deg (2*X)) := by
  have hn : 1 ≤ 2*X := by omega
  have he (a : Fin 30) : ((fibre X a).card:ℝ) ≤ 2*cost (2*X) (deg (2*X)) := by
    have hs : Bounded (2*X) (fibre X a) := (pool_bounded X).subset (filter_subset _ _)
    have h₁ := (left_bad hx a).bound hn (hs.subset (filter_subset _ _))
    have h₂ := (right_bad hx a).bound hn (hs.subset (filter_subset _ _))
    have hh : (left X a).card + (right X a).card = (fibre X a).card :=
      card_filter_add_card_filter_not (s:=fibre X a) (fun p => 3*p ≤ 2*X)
    rw [← hh, Nat.cast_add]
    linarith
  have ht : (pool X).card = ∑ a : Fin 30, (fibre X a).card :=
    card_eq_sum_card_fiberwise (f := tag) (fun _ _ => mem_univ _)
  rw [ht,Nat.cast_sum]
  refine (sum_le_sum (fun a _ => he a)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

def failures (X : ℕ) := (Icc X (2*X)).filter fun n => ¬ GoalAt n

theorem failures_card (hx : 93 ≤ X) :
    ((failures X).card:ℝ) ≤ (60 * cost (2*X) (deg (2*X)))^2 := by
  have h : (failures X).card ≤ (pool X).card^2 := failures_in_block _ _
    (fun _ hn => hx.trans (mem_Icc.mp hn).1)
    (fun n hn _ hp => mem_biUnion.mpr ⟨n,hn,hp⟩)
  exact (show ((failures X).card:ℝ) ≤ ((pool X).card:ℝ)^2 by exact_mod_cast h).trans
    (pow_le_pow_left₀ (by positivity) (pool_card (by omega)) _)

end HeckeShadow.Scan
