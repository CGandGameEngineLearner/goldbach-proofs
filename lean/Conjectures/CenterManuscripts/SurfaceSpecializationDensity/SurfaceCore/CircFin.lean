import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.CircDprm

/-!
The circuit for an r.e. predicate on wires `Fin n`, with size `≤ A + m s` for chain length `s`.
-/

namespace SurfaceCore

open MvPolynomial

namespace CircData

variable (C : CircData)

theorem chainG_length {β : Type} (acc : ℕ → β) :
    ∀ (l : List (β × Quad)) (t : ℕ), (chainG acc l t).length = l.length
  | [], _ => rfl
  | _ :: rest, t => by simp [chainG, chainG_length acc rest (t + 1)]

theorem sumGates_length {β : Type} (l : List (β × Quad)) (acc : ℕ → β) (d1 d2 : β) :
    (sumGates l acc d1 d2).length ≤ l.length + 1 := by
  rcases l with _ | ⟨p, rest⟩
  · simp [sumGates]
  · simp [sumGates, chainG_length]

theorem gates_distinct (s : ℕ) : ∀ g ∈ C.gates s, g.distinct := by
  intro g hg
  simp only [gates, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, List.mem_flatMap, List.mem_finRange] at hg
  rcases hg with (⟨⟨a, b⟩, hab, rfl⟩ | ⟨⟨j, l⟩, -, rfl⟩) | ⟨k, hk⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp [cBase, cPr] <;> exact hab
  · refine ⟨?_, ?_, ?_⟩
    · unfold prev
      split_ifs with hl
      · simp [cBase, cCh]
      · simp only [cCh, ne_eq, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and]
        intro h
        have h2 : l.val - 1 = l.val := congrArg Fin.val h
        dsimp only at hl
        omega
    · unfold prev; split_ifs <;> simp [cBase, cCh, cDm]
    · simp [cCh, cDm]
  · have hL := C.T_length_lt s k
    refine sumGates_distinct _ _ _ _ (fun t u ht hu e => ?_) (by simp [cDm]) (fun t ht => ?_)
      (fun p hp => ?_) g hk
    · simp only [acc, dif_pos (show t < C.L by omega), dif_pos (show u < C.L by omega), cAc,
        Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at e
      exact congrArg Fin.val e
    · simp only [acc, dif_pos (show t < C.L by omega)]; simp [cAc, cDm]
    · rcases polyTerms_wire _ _ _ _ p hp with ⟨a, ha⟩ | ⟨a, b, ha⟩
      · refine ⟨by rw [ha]; simp [cBase, cDm], fun t ht => ?_⟩
        rw [ha]; simp only [acc, dif_pos (show t < C.L by omega)]; simp [cBase, cAc]
      · refine ⟨by rw [ha]; simp [cPr, cDm], fun t ht => ?_⟩
        rw [ha]; simp only [acc, dif_pos (show t < C.L by omega)]; simp [cPr, cAc]

theorem card_CW (s : ℕ) : Fintype.card (CW C.m s C.Qs.length C.L) =
    (1 + C.m) + (1 + C.m) * (1 + C.m) + C.m * s + (C.Qs.length * C.L + 2) := by
  simp [CW, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem gates_length (s : ℕ) : (C.gates s).length ≤
    (1 + C.m) * (1 + C.m) + C.m * s + C.Qs.length * (C.L + 1) := by
  have h1 : ((Finset.univ.filter (fun p : (Fin 1 ⊕ Fin C.m) × (Fin 1 ⊕ Fin C.m) =>
      p.1 ≠ p.2)).toList).length ≤ (1 + C.m) * (1 + C.m) := by
    rw [Finset.length_toList]
    calc _ ≤ (Finset.univ : Finset ((Fin 1 ⊕ Fin C.m) × (Fin 1 ⊕ Fin C.m))).card :=
          Finset.card_filter_le _ _
      _ = (1 + C.m) * (1 + C.m) := by simp [Fintype.card_sum, Fintype.card_prod]
  have h2 : ((Finset.univ : Finset (Fin C.m × Fin s)).toList).length = C.m * s := by
    simp
  have h3 : ((List.finRange C.Qs.length).flatMap
      (fun k => sumGates (C.T s C.L k) (C.acc s k) (cDm 0) (cDm 1))).length ≤
        C.Qs.length * (C.L + 1) := by
    rw [List.length_flatMap]
    calc _ ≤ ((List.finRange C.Qs.length).map (fun _ => C.L + 1)).sum := by
          refine List.sum_le_sum (fun k _ => ?_)
          have := sumGates_length (C.T s C.L k) (C.acc s k) (cDm 0) (cDm 1)
          have := C.T_length_lt s k
          omega
      _ = C.Qs.length * (C.L + 1) := by simp
  simp only [gates, List.length_append, List.length_map]
  omega

end CircData

/-- The circuit of Lemma lines24 on wires `Fin n`. -/
theorem circuit_re (W : ℕ → Prop) (hW : REPred W) :
    ∃ m A : ℕ, ∀ s : ℕ, ∃ (n : ℕ) (gs : List (Gate (Fin n))) (pin : Fin n),
      n ≤ A + m * s ∧ gs.length ≤ A + m * s ∧ (∀ g ∈ gs, g.distinct) ∧
      (∀ e, W e → ∃ xZ : Fin n → ℤ, (∀ g ∈ gs, g.holds (fun i => (xZ i : ℚ))) ∧ xZ pin = e) ∧
      (∀ (e : ℕ) (x : Fin n → ℚ) (M : ℕ), 0 < M → M < 2 ^ 2 ^ s →
        (∀ i, ∃ z : ℤ, (M : ℚ) * x i = z) → (∀ g ∈ gs, g.holds x) → x pin = e → W e) := by
  obtain ⟨m, Qs, hdeg, hiff⟩ := DprmCore.dprm_quad' 1 _ (DprmCore.rePred_fin1 hW)
  let C : CircData := ⟨m, Qs, hdeg⟩
  refine ⟨m, (1 + m) + (1 + m) * (1 + m) + Qs.length * (C.L + 1) + 2, fun s => ?_⟩
  let eqv := Fintype.equivFin (CW C.m s C.Qs.length C.L)
  refine ⟨Fintype.card (CW C.m s C.Qs.length C.L), (C.gates s).map (Gate.map eqv),
    eqv (cBase (Sum.inl 0)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [C.card_CW s]
    have : C.Qs.length * C.L ≤ Qs.length * (C.L + 1) := by
      simp only [C]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    simp only [C] at this ⊢
    omega
  · rw [List.length_map]
    have := C.gates_length s
    simp only [C] at this ⊢
    omega
  · intro g hg
    rw [List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    exact Gate.distinct_map eqv.injective g' (C.gates_distinct s g' hg')
  · intro e he
    have h1 := (hiff (fun _ => e)).mp he
    obtain ⟨t, ht⟩ := h1
    have hS := C.complete (s := s) (e := e) t (fun q hq => ht q hq)
    refine ⟨fun i => C.xZ s e t (eqv.symm i), fun g hg => ?_, ?_⟩
    · rw [List.mem_map] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      rw [Gate.holds_map]
      have := hS.1 g' hg'
      convert this using 2
      simp
    · simp [CircData.xZ, CircData.x0, CircData.yv, cBase]
  · intro e x M hM hMs hint hg hpin
    have hS : C.Sat s e (x ∘ eqv) := by
      refine ⟨fun g hg' => ?_, by simpa using hpin⟩
      have := hg (g.map eqv) (List.mem_map.mpr ⟨g, hg', rfl⟩)
      rwa [Gate.holds_map] at this
    obtain ⟨t, ht⟩ := C.sound hS M hM hMs (fun w => hint (eqv w))
    exact (hiff (fun _ => e)).mpr ⟨t, ht⟩

end SurfaceCore
