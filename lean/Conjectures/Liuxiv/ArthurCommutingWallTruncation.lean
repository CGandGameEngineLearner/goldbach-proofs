import Mathlib

theorem Conjectures.Liuxiv.ArthurCommutingWallTruncation : (∀ (I V : Type) [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (P : I → Module.End ℂ V)
    (hc : ∀ i j, Commute (P i) (P j)),
  (∀ i, P i * P i = P i) → (∀ i, LinearMap.adjoint (P i) = P i) →
  let block := fun J : Finset I => J.noncommProd P (fun i _ j _ _ => hc i j)
  let L := ∑ J ∈ (Finset.univ : Finset I).powerset, (-1 : ℂ) ^ J.card • block J
  L * L = L ∧ LinearMap.adjoint L = L ∧
  (∀ v, L v = v ↔ ∀ i, P i v = 0) ∧
  LinearMap.range L = (⨅ i, LinearMap.ker (P i)) ∧
  LinearMap.ker L = ⨆ i, LinearMap.range (P i)) := by
  classical
  intro I V _ _ _ _ P hc hp hs block L
  let R (s : Finset I) := ∑ J ∈ s.powerset, (-1 : ℂ) ^ J.card • block J
  have h0 : R ∅ = 1 := by simp [R, block]; rfl
  have hi (i : I) (s : Finset I) (h : i ∉ s) :
      R (insert i s) = R s - P i * R s := by
    unfold R
    rw [Finset.sum_powerset_insert h, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro J hJ
    have hn : i ∉ J := fun hmem => h (Finset.mem_powerset.mp hJ hmem)
    have hb : block (insert i J) = P i * block J := Finset.noncommProd_insert_of_notMem J i P (fun i _ j _ _ => hc i j) hn
    rw [Finset.card_insert_of_notMem hn, pow_succ, hb]
    simp [mul_smul_comm]
  have comm (i : I) (s : Finset I) : P i * R s = R s * P i := by
    induction s using Finset.induction_on with
    | empty => rw [h0, one_mul, mul_one]
    | @insert j s hj ih =>
      rw [hi j s hj, mul_sub, sub_mul, ih, ← mul_assoc, (hc i j).eq, mul_assoc, ih, mul_assoc]
  have adj (s : Finset I) : LinearMap.adjoint (R s) = R s := by
    induction s using Finset.induction_on with
    | empty => rw [h0, LinearMap.adjoint_one]
    | @insert i s h ih =>
      rw [hi i s h, map_sub, Module.End.mul_eq_comp, LinearMap.adjoint_comp, ih, hs]
      exact congrArg (R s - ·) (comm i s).symm
  have annih (i : I) : P i * L = 0 := by
    let s := (Finset.univ : Finset I).erase i
    have e : L = R (insert i s) := by rw [show insert i s = Finset.univ from Finset.insert_erase (Finset.mem_univ i)]
    rw [e, hi _ _ (Finset.notMem_erase _ _), mul_sub, ← mul_assoc, hp, sub_self]
  have kill (v : V) (i : I) : P i (L v) = 0 := DFunLike.congr_fun (annih i) v
  have fix (v : V) : L v = v ↔ ∀ i, P i v = 0 := by
    constructor
    · intro h i
      exact h ▸ kill v i
    · intro h
      suffices ∀ s, R s v = v from this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => rw [h0]; rfl
      | @insert i s h' ih =>
        rw [hi i s h', LinearMap.sub_apply, mul_apply_eq_comp, ih, h, sub_zero]
  refine ⟨?_, adj Finset.univ, fix, ?_, ?_⟩
  · ext v
    exact (fix (L v)).mpr (kill v)
  · ext v
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    constructor
    · rintro ⟨u, rfl⟩
      exact kill u
    · intro hv
      exact ⟨v, (fix v).mpr hv⟩
  · apply le_antisymm
    · intro v hv
      have diff (s : Finset I) : v - R s v ∈ ⨆ i, LinearMap.range (P i) := by
        induction s using Finset.induction_on with
        | empty => simp [h0]
        | @insert i s h ih =>
          rw [hi i s h, LinearMap.sub_apply, mul_apply_eq_comp, sub_sub_eq_add_sub, add_sub_right_comm]
          exact Submodule.add_mem _ ih ((le_iSup (fun j => LinearMap.range (P j)) i : LinearMap.range (P i) ≤ _) ⟨R s v,rfl⟩)
      have he : v - L v ∈ ⨆ i, LinearMap.range (P i) := diff Finset.univ
      rwa [LinearMap.mem_ker.mp hv, sub_zero] at he
    · apply iSup_le
      intro i v hv
      obtain ⟨u, rfl⟩ := hv
      exact DFunLike.congr_fun ((comm i Finset.univ).symm.trans (annih i)) u


