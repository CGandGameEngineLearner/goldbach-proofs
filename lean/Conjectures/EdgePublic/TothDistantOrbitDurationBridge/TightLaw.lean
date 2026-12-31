import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Heat

open MeasureTheory ProbabilityTheory TothFarBridge TothHeatLine
open scoped NNReal ENNReal Real

namespace DistantBridge.RW
noncomputable section

variable {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}
  {N : Dir d → ℝ → Ξ → ℕ}

def tab (N : Dir d → ℝ → Ξ → ℕ) (a b : ℝ) (ξ : Ξ) (j : Dir d) := N j b ξ - N j a ξ

def delta (N : Dir d → ℝ → Ξ → ℕ) (a b : ℝ) (ξ : Ξ) (i : Fin d) :=
  disp N ξ b i - disp N ξ a i

def signed (N : Dir d → ℝ → Ξ → ℕ) (a b : ℝ) (ξ : Ξ) (j : Dir d) : ℝ :=
  if j.2 then (delta N a b ξ j.1 : ℝ) else -(delta N a b ξ j.1 : ℝ)

lemma signed_meas (hN : ∀ i t, Measurable (N i t)) (a b : ℝ) (j : Dir d) :
    Measurable (fun ξ => signed N a b ξ j) := by
  unfold signed delta disp
  split <;> fun_prop

lemma tab_meas (hN : ∀ i t, Measurable (N i t)) (a b : ℝ) :
    Measurable (tab N a b) := by
  unfold tab
  fun_prop

omit [MeasurableSpace Ξ] in
lemma delta_tab (hm : ∀ i ξ, Monotone (fun t => N i t ξ)) {a b : ℝ} (hab : a ≤ b)
    (ξ : Ξ) (i : Fin d) :
    delta N a b ξ i = (tab N a b ξ (i,true) : ℤ) - tab N a b ξ (i,false) := by
  unfold delta disp tab
  rw [Int.ofNat_sub (hm _ ξ hab), Int.ofNat_sub (hm _ ξ hab)]
  ring

omit [MeasurableSpace Ξ] in
lemma signed_add (N : Dir d → ℝ → Ξ → ℕ) (a b c : ℝ) (ξ : Ξ) (j : Dir d) :
    signed N a c ξ j = signed N a b ξ j + signed N b c ξ j := by
  unfold signed delta
  split <;> push_cast <;> ring

variable [IsProbabilityMeasure ν]

lemma tables_indep (hN : ∀ i t, Measurable (N i t)) (hL : JointLaw ν N)
    {ι : Type} [Fintype ι] (e : ι → Dir d) (u v : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i < v i)
    (hv : ∀ i j, i ≠ j → e i = e j → v i ≤ u j ∨ v j ≤ u i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) (hdis : ∀ i, v i ≤ a ∨ b ≤ u i) :
    IndepFun (fun ξ i => N (e i) (v i) ξ - N (e i) (u i) ξ) (tab N a b) ν := by
  let X := fun ξ i => N (e i) (v i) ξ - N (e i) (u i) ξ
  have hx : Measurable X := by unfold X; fun_prop
  have hy := tab_meas hN a b
  rw [indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable]
  apply Measure.ext_of_singleton
  rintro ⟨x,y⟩
  rw [Measure.map_apply (hx.prodMk hy) (measurableSet_singleton _),
      ← show ({x} : Set (ι → ℕ)) ×ˢ {y} = {(x,y)} by simp, Measure.prod_prod,
      Measure.map_apply hx (measurableSet_singleton _), Measure.map_apply hy (measurableSet_singleton _)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top
    (measure_ne_top _ _) (measure_ne_top _ _))).mp
  have hxy := hL.finite (Sum.elim e id) (Sum.elim u (fun _ : Dir d => a))
    (Sum.elim v (fun _ : Dir d => b)) (Sum.elim x y)
    (by rintro (i|i); exact hu i; exact ⟨ha,hb⟩)
    (by
      rintro (i|i) (j|j) hij he
      · exact hv _ _ (fun hh => hij (congrArg _ hh)) he
      · exact hdis i
      · exact (hdis j).symm
      · exact (hij (congrArg Sum.inr he)).elim)
  have h1 := hL.finite e u v x hu hv
  have h2 := hL.finite (id : Dir d → Dir d) (fun _ => a) (fun _ => b) y
    (fun _ => ⟨ha,hb⟩) (fun _ _ hne he => (hne he).elim)
  rw [Fintype.prod_sum_type] at hxy
  rw [ENNReal.toReal_mul]
  simp only [Set.preimage, Set.mem_prod, Set.mem_singleton_iff, X, tab, funext_iff]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, id_eq] at hxy h1 h2
  rw [h1,h2]
  exact hxy

lemma factor (hN : ∀ i t, Measurable (N i t)) (hm : ∀ i ξ, Monotone (fun t => N i t ξ))
    (hL : JointLaw ν N) {a b r t : ℝ} (ha : 0 ≤ a)
    (hr : 0 ≤ r) (hrt : r < t) (hdis : b ≤ r ∨ t ≤ a)
    (U : Finset ℝ) (hu : ∀ u ∈ U, a ≤ u ∧ u ≤ b)
    (A : Set Ξ) (hs : ∀ ξ ζ, (∀ u ∈ U, tab N a u ξ = tab N a u ζ) → ξ ∈ A → ζ ∈ A)
    (B : Set (Dir d → ℕ)) :
    ν.real (A ∩ (tab N r t ⁻¹' B)) = ν.real A * ν.real (tab N r t ⁻¹' B) := by
  classical
  let T := U.filter (fun x => a < x)
  let H := insert a T
  let L (x : T) := H.filter (fun y => y < x.val)
  have hpos (x : T) : a < x.val := (Finset.mem_filter.mp x.property).2
  have hne (x : T) : a ∈ L x := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,hpos x⟩
  let prev := fun x : T => (L x).max' ⟨a,hne x⟩
  have hp (x : T) : prev x ∈ H ∧ prev x < x.val :=
    Finset.mem_filter.mp (Finset.max'_mem (L x) _)
  have hpa (x : T) : a ≤ prev x := Finset.le_max' (L x) _ (hne x)
  have hpb (x : T) : x.val ≤ b := (hu _ (Finset.mem_filter.mp x.property).1).2
  have horder (x y : T) (hxy : x.val < y.val) : x.val ≤ prev y :=
    Finset.le_max' (L y) _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem x.property,hxy⟩)
  let e := fun i : T × Dir d => i.2
  let l := fun i : T × Dir d => prev i.1
  let z := fun i : T × Dir d => i.1.val
  let f := fun ξ i => N (e i) (z i) ξ - N (e i) (l i) ξ
  have hi : IndepFun f (tab N r t) ν :=
    tables_indep hN hL e l z (fun i => ⟨ha.trans (hpa i.1),(hp i.1).2⟩)
      (by
        intro i j ij eq
        rcases lt_trichotomy i.1.val j.1.val with hh|hh|hh
        · exact Or.inl (horder _ _ hh)
        · exact (ij (Prod.ext (Subtype.ext hh) eq)).elim
        · exact Or.inr (horder _ _ hh))
      hr hrt (fun i => hdis.imp (fun h => (hpb i.1).trans h) (fun h => h.trans (hpa i.1)))
  have suff (ξ ζ : Ξ) (he : f ξ = f ζ) (u : ℝ) (hU : u ∈ U) :
      tab N a u ξ = tab N a u ζ := by
    have step (v : ℝ) (hv : v ∈ H) : tab N a v ξ = tab N a v ζ := by
      by_contra hh
      let bad := H.filter (fun y => tab N a y ξ ≠ tab N a y ζ)
      have hn : bad.Nonempty := ⟨v,Finset.mem_filter.mpr ⟨hv,hh⟩⟩
      let y := bad.min' hn
      obtain ⟨hy,hyne⟩ := Finset.mem_filter.mp (show y ∈ bad from bad.min'_mem hn)
      rcases Finset.mem_insert.mp hy with hya|hyt
      · exact hyne (by funext j; simp [hya,tab])
      let x : T := ⟨y,hyt⟩
      have hpr : tab N a (prev x) ξ = tab N a (prev x) ζ := by
        by_contra hneq
        have hle : y ≤ prev x := Finset.min'_le bad _
          (Finset.mem_filter.mpr ⟨(hp x).1,hneq⟩)
        exact (hp x).2.not_ge hle
      apply hyne
      funext j
      have h₁ := congrFun hpr j
      have h₂ := congrFun he (x,j)
      change N j y ξ - N j (prev x) ξ = N j y ζ - N j (prev x) ζ at h₂
      have h₃ : N j (prev x) ξ ≤ N j y ξ := hm _ _ (hp x).2.le
      have h₄ : N j (prev x) ζ ≤ N j y ζ := hm _ _ (hp x).2.le
      have h₅ : N j a ξ ≤ N j (prev x) ξ := hm j ξ (hpa x)
      have h₆ : N j a ζ ≤ N j (prev x) ζ := hm j ζ (hpa x)
      unfold tab at h₁ ⊢
      rw [← Nat.sub_add_sub_cancel h₃ h₅, ← Nat.sub_add_sub_cancel h₄ h₆, h₁, h₂]
    exact step u (by
      rcases (hu u hU).1.eq_or_lt with h|h
      · rw [← h]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hU,h⟩))
  have hA : A = f ⁻¹' (f '' A) := by
    ext ξ
    constructor
    · exact fun h => ⟨ξ,h,rfl⟩
    · rintro ⟨ζ,hζ,he⟩
      exact hs _ _ (suff _ _ he) hζ
  rw [hA, measureReal_def, hi.measure_inter_preimage_eq_mul _ _
    (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet, ENNReal.toReal_mul]
  rfl

end
end DistantBridge.RW
