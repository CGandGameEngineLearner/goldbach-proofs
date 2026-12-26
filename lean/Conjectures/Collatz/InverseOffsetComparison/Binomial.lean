import Conjectures.Collatz.InverseOffsetComparison.Central

/-! Condition on the quotients on division by two. Once they are
fixed, the cost determines the cardinality of the set of odd entries.
A band of width w uses at most w slices of the Boolean lattice. -/
namespace IOC
open Finset

private def block {k : ℕ} (v : Fin k → Fin 54) (i : Fin k) : Fin 27 :=
  ⟨(v i).val / 2, by omega⟩

private def marks {k : ℕ} (v : Fin k → Fin 54) :=
  univ.filter (fun i => (v i).val % 2 = 1)

private def baseCost {k : ℕ} (u : Fin k → Fin 27) := ∑ i, (2 * (u i).val + 1)

private theorem split_cost {k : ℕ} (v : Fin k → Fin 54) :
    cost v = baseCost (block v) + (marks v).card := by
  have h : (marks v).card = ∑ i, if (v i).val % 2 = 1 then 1 else 0 := by
    rw [←sum_filter];simp [marks]
  rw [h,baseCost,←sum_add_distrib,cost]
  refine sum_congr rfl fun i _ => ?_
  simp only [block]
  split <;> omega

private def slice {k : ℕ} (n : ℕ) (u : Fin k → Fin 27) : Finset (Fin k → Fin 54) :=
  univ.filter fun v => cost v = n ∧ block v = u

private theorem slice_bound {k : ℕ} (n : ℕ) (u : Fin k → Fin 27) :
    (slice n u).card ≤ k.choose (k/2) := by
  let r := n - baseCost u
  have hb : ∀ v ∈ slice n u, marks v ∈ (univ : Finset (Fin k)).powersetCard r := by
    intro v hv
    obtain ⟨_,hc,he⟩ := mem_filter.mp hv
    rw [split_cost,he] at hc
    exact mem_powersetCard.mpr ⟨subset_univ _,by dsimp [r];omega⟩
  have hi : Set.InjOn marks (↑(slice n u) : Set (Fin k → Fin 54)) := by
    intro v hv w hw hm
    have he : block v = block w :=
      (mem_filter.mp hv).2.2.trans (mem_filter.mp hw).2.2.symm
    funext i
    apply Fin.ext
    have hh := congrArg Fin.val (congrFun he i)
    have h' := Finset.ext_iff.mp hm i
    simp only [marks,mem_filter,mem_univ,true_and] at h'
    simp only [block] at hh
    omega
  have hc := card_le_card_of_injOn marks (fun v hv => hb v hv) hi
  rw [card_powersetCard,card_univ,Fintype.card_fin] at hc
  exact hc.trans (Nat.choose_le_middle _ _)

private theorem point_bound (k n : ℕ) :
    ((univ : Finset (Fin k → Fin 54)).filter (fun v => cost v = n)).card ≤
      27^k * k.choose (k/2) := by
  let V := (univ : Finset (Fin k → Fin 27))
  have hc : V.card = 27^k := by simp [V]
  rw [←hc]
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul V (slice n) _ (fun u _ => slice_bound n u))
  intro v hv
  exact mem_biUnion.mpr ⟨block v,mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2,rfl⟩⟩

theorem band (k m w : ℕ) :
    (((univ : Finset (Fin k → Fin 54)).filter (fun v => m ≤ cost v ∧ cost v < m+w)).card : ℝ) /
      ((univ : Finset (Fin k → Fin 54)).card : ℝ) ≤ 2 * (w:ℝ) / Real.sqrt ((k:ℝ)+1) := by
  let V := (univ : Finset (Fin k → Fin 54))
  let A := V.filter (fun v => m ≤ cost v ∧ cost v < m+w)
  have hc : V.card = 54^k := by simp [V]
  have h : A.card ≤ w * (27^k * k.choose (k/2)) := by
    have e : (Ico m (m+w)).card = w := by simp
    apply le_trans _ (congrArg (fun x => x * (27^k * k.choose (k/2))) e).le
    refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul (Ico m (m+w))
      (fun n => V.filter (fun v => cost v = n)) _ (fun n _ => point_bound k n))
    intro v hv
    exact mem_biUnion.mpr ⟨cost v,mem_Ico.mpr (mem_filter.mp hv).2,
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have h' : (A.card:ℝ) ≤ w * ((27:ℝ)^k * k.choose (k/2)) := by exact_mod_cast h
  change (A.card:ℝ) / (V.card:ℝ) ≤ _
  rw [hc,Nat.cast_pow,Nat.cast_ofNat]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ ((w:ℝ) * (27^k * k.choose (k/2))) * Real.sqrt ((k:ℝ)+1) := by gcongr
    _ = (w:ℝ) * 27^k * ((k.choose (k/2) : ℝ) * Real.sqrt ((k:ℝ)+1)) := by ring
    _ ≤ (w:ℝ) * 27^k * (2 * 2^k) := mul_le_mul_of_nonneg_left (choose_mass k (k/2)) (by positivity)
    _ = _ := by rw [show (54:ℝ) = 27*2 by norm_num,mul_pow];ring
end IOC
