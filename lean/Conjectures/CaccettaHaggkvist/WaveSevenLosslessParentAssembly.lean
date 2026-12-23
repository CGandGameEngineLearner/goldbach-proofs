import Mathlib
import Conjectures.CaccettaHaggkvist.SinkSccAndBaseCases
import Conjectures.CaccettaHaggkvist.FullBipartiteGirthAndSeymourSpirkl
import Conjectures.CaccettaHaggkvist.NonbipartiteGeneralGirthParentAssembly
import Conjectures.CaccettaHaggkvist.TargetSeymourSecondNeighborhoodTriangleFree
import Conjectures.CaccettaHaggkvist.SsncRegularTriangleConditional

theorem Conjectures.CaccettaHaggkvist.WaveSevenLosslessParentAssembly : (by
  classical
  let T : ℕ → ℝ := fun m => match m with
    | 4 => 2618 / 1000 | 5 => 3414 / 1000 | 6 => 434 / 100 | 7 => 5324 / 1000
    | 8 => 621 / 100 | 9 => 716 / 100 | 10 => 8 | 11 => 88 / 10
    | 12 => 96 / 10 | 13 => 1044 / 100 | 14 => 113 / 10 | 15 => 1215 / 100
    | 16 => 13 | 17 => 1374 / 100 | 18 => 1464 / 100 | 19 => 1555 / 100
    | 20 => 165 / 10 | 21 => 174 / 10 | 22 => 183 / 10 | 23 => 192 / 10
    | 24 => 201 / 10 | 25 => 21 | 26 => 22 | 27 => 2295 / 100
    | 28 => 238 / 10 | 29 => 2465 / 100 | 30 => 255 / 10 | 31 => 2635 / 100
    | _ => 17 / 20 * (m : ℝ)
  let Out {V : Type} [Fintype V] (A : V → V → Prop) (v : V) : Finset V :=
    Finset.univ.filter (A v)
  let Rev {V : Type} (A : V → V → Prop) : V → V → Prop := fun v w => A w v
  let Walk {V : Type} (A : V → V → Prop) (m : ℕ) (u v : V) : Prop :=
    ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
  let Frontier {V : Type} [Fintype V] (A : V → V → Prop) (X : Finset V) : Finset V :=
    Finset.univ.filter (fun y => y ∉ X ∧ ∃ x ∈ X, A x y)
  let Cycle {V : Type} (A : V → V → Prop) (m : ℕ) : Prop :=
    ∃ f : Fin m → V, Function.Injective f ∧
      ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
  let Prem {V : Type} [Fintype V] (A : V → V → Prop) (r : ℕ) : Prop :=
    0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
  let Target {V : Type} [Fintype V] (A : V → V → Prop) (r : ℕ) : Prop :=
    ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
  let StrongConn {V : Type} (A : V → V → Prop) : Prop :=
    ∀ u v : V, u = v ∨ ∃ m, 0 < m ∧ Walk A m u v
  let Oriented {V : Type} (A : V → V → Prop) : Prop := ∀ u v : V, A u v → ¬ A v u
  let VertexTrans {V : Type} (A : V → V → Prop) : Prop :=
    ∀ u v : V, ∃ σ : Equiv.Perm V, σ u = v ∧ ∀ x y : V, (A (σ x) (σ y) ↔ A x y)
  let IndepSet {V : Type} (A : V → V → Prop) (S : Finset V) : Prop :=
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ A x y
  let UniversalCH : Prop :=
    ∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) (r : ℕ), Prem A r → Target A r
  let OutdegFive : Prop :=
    ∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop), Prem A 5 → Target A 5
  let ShenAddGirth : Prop :=
    ∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) (r : ℕ),
      Prem A r → ∃ m, 2 ≤ m ∧ m * r ≤ Fintype.card V + 73 * r ∧ Cycle A m
  let HknTriangle : Prop :=
    ∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) (r : ℕ),
      Prem A r → 3465 * Fintype.card V ≤ 10000 * r → Cycle A 2 ∨ Cycle A 3
  let WindowSix : Prop :=
    ∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop),
      Prem A 6 → 18 ≤ Fintype.card V → Fintype.card V ≤ 54 → Target A 6
  let W7Core (rMin : ℕ) : Prop :=
    ∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) (r : ℕ),
      Prem A r → rMin ≤ r → r ≠ 7 → StrongConn A → Oriented A → ¬ VertexTrans A →
      (¬ ∃ f : V → Bool, ∀ u v : V, A u v → f u ≠ f v) →
      (∃ S : Finset V, IndepSet A S ∧ (Fintype.card V + r - 1) / r + 2 ≤ 2 * S.card) →
      (∃ X : Finset V, X.Nonempty ∧ X ∪ Frontier A X ≠ Finset.univ ∧ (Frontier A X).card < r) →
      2 * r < Fintype.card V → Fintype.card V + 3 * r ≤ 2 * r * r →
      (3 * r < Fintype.card V → Fintype.card V ≤ 4 * r → 100000 * r < 28866 * Fintype.card V) →
      ¬ Cycle A 3 →
      (∃ m, 4 ≤ m ∧ Cycle A m ∧ T m * (r : ℝ) ≤ (Fintype.card V : ℝ)) →
      (∃ m, 2 ≤ m ∧ m * r ≤ Fintype.card V + 73 * r ∧ Cycle A m) →
      (Fintype.card V ≤ 3 * r → 10000 * r < 3465 * Fintype.card V ∧ ∃ i : V, (Out (Rev A) i).card < r) →
      Target A r
  exact
    (∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) (r : ℕ),
      Prem A r → (∀ i : V, r ≤ (Out (Rev A) i).card) → Fintype.card V ≤ 3 * r →
        Cycle A 2 ∨ Cycle A 3) ∧
    (OutdegFive → ShenAddGirth → HknTriangle → W7Core 6 → UniversalCH) ∧
    (HknTriangle →
      (∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) (r : ℕ),
        Prem A r → Fintype.card V ≤ 3 * r →
        10000 * r < 3465 * Fintype.card V →
        (∃ i : V, (Out (Rev A) i).card < r) →
        (¬ ∃ f : V → Bool, ∀ u v : V, A u v → f u ≠ f v) →
        Cycle A 2 ∨ Cycle A 3) →
      (∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) (r : ℕ),
        Prem A r → Fintype.card V ≤ 3 * r → Cycle A 2 ∨ Cycle A 3)) ∧
    (HknTriangle → WindowSix →
      (∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop), Prem A 6 → Target A 6) ∧
      (OutdegFive → ShenAddGirth → W7Core 8 → UniversalCH))) := by
  classical
  have hPart1 : ∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) (r : ℕ),
      (0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Finset.univ.filter (A i)).card) →
      (∀ i : V, r ≤ (Finset.univ.filter (fun w => A w i)).card) →
      Fintype.card V ≤ 3 * r →
      (∃ f : Fin 2 → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % 2, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) ∨
      (∃ f : Fin 3 → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % 3, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) := by
    have hssnc := Conjectures.CaccettaHaggkvist.TargetSeymourSecondNeighborhoodTriangleFree
    have hcond := Conjectures.CaccettaHaggkvist.SsncRegularTriangleConditional
    have hres := hcond (by
      intro V _ _
      dsimp only
      intro A hirr hc2 hc3
      simpa using hssnc V A hirr hc2 hc3)
    intro V _ _ A r hprem hin hcard
    exact hres V A r hprem hin hcard
  have hPart2 : ∀
      (hFive : ∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop),
        (0 < 5 ∧ (∀ i, ¬ A i i) ∧ ∀ i, 5 ≤ (Finset.univ.filter (A i)).card) →
        ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + 5 - 1) / 5 ∧
          ∃ f : Fin m → V, Function.Injective f ∧
            ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩))
      (hShen : ∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) (r : ℕ),
        (0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Finset.univ.filter (A i)).card) →
        ∃ m, 2 ≤ m ∧ m * r ≤ Fintype.card V + 73 * r ∧
          ∃ f : Fin m → V, Function.Injective f ∧
            ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩))
      (hHkn : ∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) (r : ℕ),
        (0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Finset.univ.filter (A i)).card) →
        3465 * Fintype.card V ≤ 10000 * r →
        (∃ f : Fin 2 → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % 2, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) ∨
        (∃ f : Fin 3 → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % 3, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)))
      (hCore : ∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) (r : ℕ),
        (0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Finset.univ.filter (A i)).card) →
        6 ≤ r → r ≠ 7 →
        (∀ u v : V, u = v ∨ ∃ m, 0 < m ∧ ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))) →
        (∀ u v : V, A u v → ¬ A v u) →
        (¬ ∀ u v : V, ∃ σ : Equiv.Perm V, σ u = v ∧ ∀ x y : V, (A (σ x) (σ y) ↔ A x y)) →
        (¬ ∃ f : V → Bool, ∀ u v : V, A u v → f u ≠ f v) →
        (∃ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ A x y) ∧ (Fintype.card V + r - 1) / r + 2 ≤ 2 * S.card) →
        (∃ X : Finset V, X.Nonempty ∧
          X ∪ Finset.univ.filter (fun y => y ∉ X ∧ ∃ x ∈ X, A x y) ≠ Finset.univ ∧
          (Finset.univ.filter (fun y => y ∉ X ∧ ∃ x ∈ X, A x y)).card < r) →
        2 * r < Fintype.card V → Fintype.card V + 3 * r ≤ 2 * r * r →
        (3 * r < Fintype.card V → Fintype.card V ≤ 4 * r → 100000 * r < 28866 * Fintype.card V) →
        ¬ (∃ f : Fin 3 → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % 3, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) →
        (∃ m, 4 ≤ m ∧
          (∃ f : Fin m → V, Function.Injective f ∧
            ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) ∧
          (match m with
            | 4 => (2618 / 1000 : ℝ) | 5 => 3414 / 1000 | 6 => 434 / 100 | 7 => 5324 / 1000
            | 8 => 621 / 100 | 9 => 716 / 100 | 10 => 8 | 11 => 88 / 10
            | 12 => 96 / 10 | 13 => 1044 / 100 | 14 => 113 / 10 | 15 => 1215 / 100
            | 16 => 13 | 17 => 1374 / 100 | 18 => 1464 / 100 | 19 => 1555 / 100
            | 20 => 165 / 10 | 21 => 174 / 10 | 22 => 183 / 10 | 23 => 192 / 10
            | 24 => 201 / 10 | 25 => 21 | 26 => 22 | 27 => 2295 / 100
            | 28 => 238 / 10 | 29 => 2465 / 100 | 30 => 255 / 10 | 31 => 2635 / 100
            | _ => 17 / 20 * (m : ℝ)) * (r : ℝ) ≤ (Fintype.card V : ℝ)) →
        (∃ m, 2 ≤ m ∧ m * r ≤ Fintype.card V + 73 * r ∧
          ∃ f : Fin m → V, Function.Injective f ∧
            ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) →
        (Fintype.card V ≤ 3 * r → 10000 * r < 3465 * Fintype.card V ∧
          ∃ i : V, (Finset.univ.filter (fun w => A w i)).card < r) →
        ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧
          ∃ f : Fin m → V, Function.Injective f ∧
            ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)),
      ∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) (r : ℕ),
        (0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Finset.univ.filter (A i)).card) →
        ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧
          ∃ f : Fin m → V, Function.Injective f ∧
            ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
    intro hFive hShen hHkn hCore
    have hNB := Conjectures.CaccettaHaggkvist.NonbipartiteGeneralGirthParentAssembly
    have hUniv := hNB (by
      intro V _ _
      dsimp only
      intro A r hprem hr5 hr7 hsc hori hnv hnb hind hfr h2r h2rr h4r hnc3 hTm
      by_cases hreq5 : r = 5
      · subst hreq5
        exact hFive V A hprem
      · have hr6 : 6 ≤ r := by omega
        have hnc2 : ¬ (∃ f : Fin 2 → V, Function.Injective f ∧
            ∀ i, A (f i) (f ⟨(i.val + 1) % 2, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) := by
          rintro ⟨f, _, hf⟩
          have h01 : A (f 0) (f 1) := hf 0
          have h10 : A (f 1) (f 0) := hf 1
          exact hori (f 0) (f 1) h01 h10
        exact hCore V A r hprem hr6 hr7 hsc hori hnv hnb hind hfr h2r h2rr h4r hnc3 hTm
          (hShen V A r hprem) (fun hle3r => by
            constructor
            · by_contra hle
              push_neg at hle
              rcases hHkn V A r hprem hle with hc2 | hc3
              · exact hnc2 hc2
              · exact hnc3 hc3
            · by_contra hall
              push_neg at hall
              rcases hPart1 V A r hprem hall hle3r with hc2 | hc3
              · exact hnc2 hc2
              · exact hnc3 hc3))
    intro V _ _ A r hprem
    exact hUniv V A r hprem
  refine ⟨hPart1, hPart2, ?_, ?_⟩
  · intro hHkn hCore3 V _ _ A r hprem hcard
    by_cases hdens : 3465 * Fintype.card V ≤ 10000 * r
    · exact hHkn V A r hprem hdens
    · have hdens' : 10000 * r < 3465 * Fintype.card V := by omega
      by_cases hall : ∀ i : V, r ≤ (Finset.univ.filter (fun w => A w i)).card
      · exact hPart1 V A r hprem hall hcard
      · have hex : ∃ i : V, (Finset.univ.filter (fun w => A w i)).card < r := by
          push_neg at hall; exact hall
        by_cases hbip : ∃ f : V → Bool, ∀ u v : V, A u v → f u ≠ f v
        · rcases hbip with ⟨f, hf⟩
          have hfb := Conjectures.CaccettaHaggkvist.FullBipartiteGirthAndSeymourSpirkl.2.1
          obtain ⟨⟨m, hm2, hmeven, hmr, hcm⟩, _⟩ := hfb V A f r hprem.2.1 hf hprem.1 hprem.2.2
          have hmle3 : m ≤ 3 := by nlinarith [hprem.1]
          have hm2eq : m = 2 := by
            rcases hmeven with ⟨k, hk⟩
            omega
          subst hm2eq
          exact Or.inl hcm
        · exact hCore3 V A r hprem hcard hdens' hex hbip
  · intro hHkn hWin
    have hR6 : ∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop),
        (0 < 6 ∧ (∀ i, ¬ A i i) ∧ ∀ i, 6 ≤ (Finset.univ.filter (A i)).card) →
        ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + 6 - 1) / 6 ∧
          ∃ f : Fin m → V, Function.Injective f ∧
            ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
      intro V _ _ A hprem
      have hcard_ge7 : 7 ≤ Fintype.card V := by
        obtain ⟨v⟩ := ‹Nonempty V›
        have hsub : Finset.univ.filter (A v) ⊆ Finset.univ.erase v := by
          intro w hw
          rw [Finset.mem_filter] at hw
          rw [Finset.mem_erase]
          refine ⟨fun h => hprem.2.1 v (h ▸ hw.2), Finset.mem_univ w⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hle
        have hv6 := hprem.2.2 v
        omega
      by_cases h12 : Fintype.card V ≤ 12
      · have hsink := Conjectures.CaccettaHaggkvist.SinkSccAndBaseCases V A 6 hprem
        have hc2 := hsink.2.2 (by omega)
        exact ⟨2, le_rfl, by omega, hc2⟩
      · by_cases h17 : Fintype.card V ≤ 17
        · have htri := hHkn V A 6 hprem (by omega)
          rcases htri with hc2 | hc3
          · exact ⟨2, le_rfl, by omega, hc2⟩
          · exact ⟨3, by omega, by omega, hc3⟩
        · by_cases h54 : Fintype.card V ≤ 54
          · exact hWin V A hprem (by omega) h54
          · let R := fun v => Finset.univ.filter (A v)
            obtain ⟨hr, nl, od⟩ := hprem
            obtain ⟨l, u⟩ := Shen.quotient (n := Fintype.card V) (r := 6) hr (by omega)
            have b := Shen.shortWalk Finset.univ R Finset.univ_nonempty
              (fun _ _ => Finset.subset_univ _) (k := 6) (fun v _ => od v) hr l
              (by rw [Finset.card_univ]; exact u)
            obtain ⟨m, hm, ml, f, hf, hw⟩ := Shen.shorten R b
              (fun x hx => nl x (Finset.mem_filter.mp hx).2)
            exact ⟨m, hm, ml, f, hf, fun i => (Finset.mem_filter.mp (hw i)).2⟩
    refine ⟨hR6, fun hFive hShen hCore8 => ?_⟩
    exact hPart2 hFive hShen hHkn (fun V _ _ A r hprem hr6 hr7 hsc hori hnv hnb hind hfr
        h2r h2rr h4r hnc3 hTm hsh hle3r => by
      by_cases hr6eq : r = 6
      · subst hr6eq
        exact hR6 V A hprem
      · have hr8 : 8 ≤ r := by omega
        exact hCore8 V A r hprem hr8 hr7 hsc hori hnv hnb hind hfr h2r h2rr h4r hnc3 hTm hsh hle3r)
