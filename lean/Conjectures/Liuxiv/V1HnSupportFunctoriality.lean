import Mathlib


theorem HnO.ex {X : Type} [Lattice X] [Finite X] [Nonempty X] (f : X → ℚ)
    (hs : ∀ U V, f U + f V ≤ f (U ⊓ V) + f (U ⊔ V)) :
    ∃ A B : X, (∀ Z, f Z ≤ f A) ∧ (∀ Z, f Z ≤ f B) ∧
      ∀ U, (∀ Z, f Z ≤ f U) → A ≤ U ∧ U ≤ B := by
  classical
  letI := Fintype.ofFinite X
  let P := fun U => ∀ Z, f Z ≤ f U
  have hex : ∃ U, P U := by
    obtain ⟨U,-,hu⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    exact ⟨U,fun Z => hu Z (Finset.mem_univ _)⟩
  obtain ⟨A,hA,ha⟩ := exists_minimal_of_wellFoundedLT P hex
  obtain ⟨B,hB,hb⟩ := exists_maximal_of_wellFoundedGT P hex
  refine ⟨A,B,hA,hB,fun U hU => ⟨?_,?_⟩⟩
  · have hi : P (A ⊓ U) := by
      intro Z
      linarith [hs A U, hA Z, hU (A ⊔ U)]
    exact (ha hi inf_le_left).trans inf_le_right
  · have hj : P (B ⊔ U) := by
      intro Z
      linarith [hs B U, hB Z, hU (B ⊓ U)]
    exact le_sup_right.trans (hb hj le_sup_left)


theorem HnS.slope {X : Type} [Finite X] (r d : X → ℚ) (P : ℚ → X × X)
    (opt : ∀ t Z, d Z-t*r Z ≤ d (P t).1-t*r (P t).1)
    (bound : ∀ t Z, d (P t).1-t*r (P t).1 ≤ d Z-t*r Z → r (P t).1 ≤ r Z ∧ r Z ≤ r (P t).2)
    (a : ℚ) (lo : ∃ Z, r Z ≤ a) (hi : ∃ Z, a ≤ r Z) :
    ∃ t, r (P t).1 ≤ a ∧ a ≤ r (P t).2 := by
  classical
  let := Fintype.ofFinite X
  let L := Finset.univ.filter fun x => r x < a
  let H := Finset.univ.filter fun x => a ≤ r x
  have hn : H.Nonempty := by simpa [H,Finset.Nonempty] using hi
  let s := fun x y => (d y - d x) / (r y - r x)
  have gap (x) (hx : x ∈ L) (y) (hy : y ∈ H) : 0 < r y - r x :=
    sub_pos.mpr ((Finset.mem_filter.mp hx).2.trans_le (Finset.mem_filter.mp hy).2)
  have upper (x) (hx : x ∈ L) (y) (hy : y ∈ H) (t) (h : s x y ≤ t) :
      d y - t*r y ≤ d x - t*r x := by
    have hh := (div_le_iff₀ (gap x hx y hy)).mp h
    linarith
  have lower (x) (hx : x ∈ L) (y) (hy : y ∈ H) (t) (h : t ≤ s x y) :
      d x - t*r x ≤ d y - t*r y := by
    have hh := (le_div_iff₀ (gap x hx y hy)).mp h
    linarith
  by_cases ln : L.Nonempty
  · choose f fh fm using fun x => Finset.exists_max_image H (s x) hn
    obtain ⟨x,hx,mx⟩ := Finset.exists_min_image L (fun z => s z (f z)) ln
    let t := s x (f x)
    let z := (P t).1
    have best : d z - t*r z ≤ d x - t*r x := by
      by_cases zz : r z < a
      · have hz : z ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,zz⟩
        exact (lower z hz (f z) (fh z) t (mx z hz)).trans
          (upper x hx (f z) (fh z) t (fm x _ (fh z)))
      · have hz : z ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_not_gt zz⟩
        exact upper x hx z hz t (fm x z hz)
    exact ⟨t,(bound t x best).1.trans (Finset.mem_filter.mp hx).2.le,
      (Finset.mem_filter.mp (fh x)).2.trans
        (bound t (f x) (best.trans (lower x hx _ (fh x) t le_rfl))).2⟩
  obtain ⟨x,hx⟩ := lo
  let G := Finset.univ.filter fun z => a < r z
  by_cases gn : G.Nonempty
  · obtain ⟨y,_,my⟩ := Finset.exists_max_image G (s x) gn
    let t := s x y
    refine ⟨t,?_,?_⟩
    · by_contra! hh
      have ht := (div_le_iff₀ (sub_pos.mpr (hx.trans_lt hh))).mp
        (show s x (P t).1 ≤ t from my _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
      have hb := (bound t x (by linarith)).1
      exact (hx.trans_lt hh).not_ge hb
    · exact (le_of_not_gt (fun bad => ln ⟨(P t).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩⟩)).trans (bound t _ (opt t (P t).1)).2
  exact ⟨0,le_of_not_gt (fun bad => gn ⟨(P 0).1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩⟩),
    le_of_not_gt (fun bad => ln ⟨(P 0).2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩⟩)⟩

namespace HnM
open Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

private theorem rn (P : Submodule K V) (f : V →ₗ[K] W) :
    finrank K (P.map f) + finrank K (P ⊓ LinearMap.ker f : Submodule K V) = finrank K P := by
  have h := (f.comp P.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    ← P.finrank_map_subtype_eq] at h
  have e : ((LinearMap.ker f).comap P.subtype).map P.subtype = P ⊓ LinearMap.ker f := by
    rw [← top_inf_eq ((LinearMap.ker f).comap P.subtype),
        ← Submodule.map_inf_eq_map_inf_comap,Submodule.map_top,Submodule.range_subtype]
  rw [e] at h
  exact h

private theorem gap (P : Submodule K V) (f : V →ₗ[K] W) (Y : Submodule K W) :
    (finrank K P : ℚ) + finrank K Y =
    finrank K (P ⊓ Y.comap f : Submodule K V) + (finrank K (Y ⊔ P.map f : Submodule K W) : ℚ) := by
  have h₁ := rn P f
  have h₂ := rn (P ⊓ Y.comap f) f
  have hk : LinearMap.ker f ≤ Y.comap f := by
    intro x hx
    exact Submodule.mem_comap.mpr (by rw [LinearMap.mem_ker.mp hx]; exact Y.zero_mem)
  rw [inf_assoc,inf_eq_right.mpr hk,← Submodule.map_inf_eq_map_inf_comap] at h₂
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq (P.map f) Y
  rw [sup_comm] at h₃
  exact_mod_cast (show finrank K P + finrank K Y =
      finrank K (P ⊓ Y.comap f : Submodule K V) + finrank K (Y ⊔ P.map f : Submodule K W) by omega)

private theorem gap_le (P : Submodule K V) (f : V →ₗ[K] W) (Y : Submodule K W)
    (F : Submodule K V) (G : Submodule K W) (h : F.map f ≤ G) :
    (finrank K ↥(P ⊓ F) : ℚ) + finrank K ↥(Y ⊓ G) ≤
    (finrank K ↥(P ⊓ Y.comap f ⊓ F) : ℚ) + finrank K ↥((Y ⊔ P.map f) ⊓ G) := by
  rw [gap (P ⊓ F) f (Y ⊓ G)]
  apply add_le_add
  · exact_mod_cast Submodule.finrank_mono (show (P ⊓ F) ⊓ (Y ⊓ G).comap f ≤
        (P ⊓ Y.comap f) ⊓ F from le_inf
          (le_inf (inf_le_left.trans inf_le_left)
            (inf_le_right.trans (Submodule.comap_mono inf_le_left)))
          (inf_le_left.trans inf_le_right))
  · exact_mod_cast Submodule.finrank_mono (show Y ⊓ G ⊔ (P ⊓ F).map f ≤ (Y ⊔ P.map f) ⊓ G from
      sup_le (le_inf (inf_le_left.trans le_sup_left) inf_le_right)
        (le_inf ((Submodule.map_mono inf_le_left).trans le_sup_right)
          ((Submodule.map_mono inf_le_right).trans h)))

theorem natural (K V I : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype I] (w : I → ℕ) (F : I → Submodule K V)
    (t : ℚ) (P : Submodule K V)
    (opt : ∀ Z : Submodule K V, ((∑ i, (w i : ℚ) * (Module.finrank K ↥(Z ⊓ F i) : ℚ)) - t * (Module.finrank K ↥(Z) : ℚ)) ≤ ((∑ i, (w i : ℚ) * (Module.finrank K ↥(P ⊓ F i) : ℚ)) - t * (Module.finrank K ↥(P) : ℚ)))
    (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (G : I → Submodule K W) (f : V →ₗ[K] W) (hf : ∀ i, (F i).map f ≤ G i)
    (Y : Submodule K W)
    (hy : ∀ Z : Submodule K W, ((∑ i, (w i : ℚ) * (Module.finrank K ↥(Z ⊓ G i) : ℚ)) - t * (Module.finrank K ↥(Z) : ℚ)) ≤ ((∑ i, (w i : ℚ) * (Module.finrank K ↥(Y ⊓ G i) : ℚ)) - t * (Module.finrank K ↥(Y) : ℚ))) :
    ((∑ i, (w i : ℚ) * (Module.finrank K ↥(P ⊓ F i) : ℚ)) - t * (Module.finrank K ↥(P) : ℚ)) ≤ ((∑ i, (w i : ℚ) * (Module.finrank K ↥(P ⊓ Y.comap f ⊓ F i) : ℚ)) - t * (Module.finrank K ↥(P ⊓ Y.comap f) : ℚ)) ∧
    ((∑ i, (w i : ℚ) * (Module.finrank K ↥((Y ⊔ P.map f) ⊓ G i) : ℚ)) - t * (Module.finrank K ↥((Y ⊔ P.map f)) : ℚ)) = ((∑ i, (w i : ℚ) * (Module.finrank K ↥(Y ⊓ G i) : ℚ)) - t * (Module.finrank K ↥(Y) : ℚ)) := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (gap_le P f Y (F i) (G i) (hf i)) (Nat.cast_nonneg (w i)))
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  have ht := congrArg (fun x : ℚ => t * x) (gap P f Y)
  simp only [mul_add] at ht
  have h₁ := opt (P ⊓ Y.comap f)
  have h₂ := hy (Y ⊔ P.map f)
  constructor
  · linarith only [hsum,ht,h₂]
  exact le_antisymm h₂ (by linarith only [hsum,ht,h₁])

end HnM

theorem Conjectures.Liuxiv.V1HnSupportFunctoriality : (∀ (K V I : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype I] (w : I → ℕ) (F : I → Submodule K V),
  let r := fun U : Submodule K V => (Module.finrank K U : ℚ)
  let d := fun U : Submodule K V => ∑ i, (w i : ℚ) * r (U ⊓ F i)
  let h := fun (t : ℚ) (U : Submodule K V) => d U - t * r U
  let opt := fun t U => ∀ Z, h t Z ≤ h t U
  ∃! P : ℚ → Submodule K V × Submodule K V,
    (∀ t, opt t (P t).1 ∧ opt t (P t).2 ∧
      ∀ U, opt t U → (P t).1 ≤ U ∧ U ≤ (P t).2) ∧
    (∀ s t, s < t → (P t).2 ≤ (P s).1) ∧
    (∀ a : ℚ, 0 ≤ a → a ≤ r ⊤ → ∃ t, r (P t).1 ≤ a ∧ a ≤ r (P t).2) ∧
    ∀ (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (G : I → Submodule K W) (f : V →ₗ[K] W),
      (∀ i, (F i).map f ≤ G i) →
      ∀ (t : ℚ) (Y : Submodule K W),
        let k := fun Z : Submodule K W =>
          (∑ i, (w i : ℚ) * (Module.finrank K ↥(Z ⊓ G i) : ℚ)) -
            t * (Module.finrank K Z : ℚ)
        (∀ Z, k Z ≤ k Y) →
          (P t).1.map f ≤ Y ∧ k (Y ⊔ (P t).2.map f) = k Y) := by
  classical
  intro K V I _ _ _ _ _ _ w F r d h opt
  have : Finite V := Module.finite_of_finite K
  have rm : ∀ {X Y : Submodule K V}, X ≤ Y → r X ≤ r Y := by
    intro X Y hxy
    dsimp [r]
    exact_mod_cast (show Module.finrank K X ≤ Module.finrank K Y from Submodule.finrank_mono hxy)
  have eqr (X Y : Submodule K V) : r (X ⊔ Y) + r (X ⊓ Y) = r X + r Y := by
    dsimp [r]
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq X Y
  have sm (s : ℚ) (X Y : Submodule K V) :
      h s X + h s Y ≤ h s (X ⊓ Y) + h s (X ⊔ Y) := by
    have a : d X + d Y ≤ d (X ⊓ Y) + d (X ⊔ Y) := by
      dsimp only [d]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_add, ← mul_add, ← eqr, add_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (rm (le_inf
        (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
        (inf_le_left.trans inf_le_right))) (rm (sup_le
          (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)))
    dsimp [h]
    linarith only [a, congrArg (s * ·) (eqr X Y)]
  have mono (s t : ℚ) (hst : s < t) (X Y : Submodule K V) (hx : opt s X) (hy : opt t Y) :
      Y ≤ X := by
    have hm : r Y ≤ r (X ⊓ Y) := by
      have e := sm s X Y
      have a := hx (X ⊔ Y)
      have b := hy (X ⊓ Y)
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hst)
      dsimp only [h] at e a b
      linarith only [e,a,b]
    exact (Submodule.eq_of_le_of_finrank_le (show X ⊓ Y ≤ Y from inf_le_right)
      (by dsimp [r] at hm; exact_mod_cast hm)).ge.trans inf_le_left
  choose A B hab using fun t => HnO.ex (h t) (sm t)
  let P := fun t => (A t, B t)
  refine ⟨P, ⟨hab, fun s t hst => mono s t hst _ _ (hab s).1 (hab t).2.1, ?_, ?_⟩, ?_⟩
  · intro a ha hb
    refine HnS.slope r d P (fun t => (hab t).1) ?_ a ⟨⊥, ?_⟩ ⟨⊤, hb⟩
    · intro t Z hz
      have e := (hab t).2.2 Z (fun U => ((hab t).1 U).trans hz)
      exact ⟨rm e.1, rm e.2⟩
    · simpa [r] using ha
  · intro W _ _ _ G f hf t Y k hy
    have e := HnM.natural K V I w F t (A t) (hab t).1 W G f hf Y hy
    have e' := HnM.natural K V I w F t (B t) (hab t).2.1 W G f hf Y hy
    refine ⟨Submodule.map_le_iff_le_comap.mpr ?_, e'.2⟩
    exact ((hab t).2.2 _ (fun U => ((hab t).1 U).trans e.1)).1.trans inf_le_right
  · intro Q hQ
    funext t
    have a := hab t
    have b := hQ.1 t
    exact Prod.ext (le_antisymm (b.2.2 _ a.1).1 (a.2.2 _ b.1).1)
      (le_antisymm (a.2.2 _ b.2.1).2 (b.2.2 _ a.2.1).2)
