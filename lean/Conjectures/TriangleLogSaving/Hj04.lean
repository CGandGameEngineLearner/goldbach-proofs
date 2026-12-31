import Mathlib

namespace HJ

def bits (t : ℕ) (v : Finset ℕ) (i : Fin t) : ZMod 2 :=
  if i.val ∈ v then 1 else 0

noncomputable def row (t : ℕ) (v : Finset ℕ) :
    (Fin t → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  dotProductEquiv (ZMod 2) (Fin t) (bits t v)

def candidates (t : ℕ) (H : ℕ → Finset (Finset ℕ)) (i : ℕ) :
    Set ((Fin t → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
  {a | (∃ v ∈ H i, a = row t (v ∩ Finset.range 2)) ∨
    (∃ v ∈ H i, ∃ w ∈ H i, v ≠ w ∧ a = row t v + row t w)}

end HJ

namespace HJ

section Rado

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- The vectors on which every candidate at the positions of J vanishes. -/
def common (A : ℕ → Set (V →ₗ[ZMod 2] ZMod 2)) (J : Finset ℕ) :
    Submodule (ZMod 2) V :=
  ⨅ i ∈ J, ⨅ a ∈ A i, LinearMap.ker a

lemma mem_common {A : ℕ → Set (V →ₗ[ZMod 2] ZMod 2)} {J : Finset ℕ} {x : V} :
    x ∈ common A J ↔ ∀ i ∈ J, ∀ a ∈ A i, a x = 0 := by
  simp only [common, Submodule.mem_iInf, LinearMap.mem_ker]

private theorem common_antitone (A : ℕ → Set (V →ₗ[ZMod 2] ZMod 2))
    {S T : Finset ℕ} (hst : S ⊆ T) : common A T ≤ common A S :=
  fun _ hx => mem_common.mpr fun i hi => mem_common.mp hx i (hst hi)

private theorem common_union (A : ℕ → Set (V →ₗ[ZMod 2] ZMod 2))
    (S T : Finset ℕ) : common A (S ∪ T) = common A S ⊓ common A T := by
  ext x
  simp only [Submodule.mem_inf, mem_common, Finset.forall_mem_union]

private theorem common_empty (A : ℕ → Set (V →ₗ[ZMod 2] ZMod 2)) :
    common A ∅ = ⊤ := by
  ext x
  simp [mem_common]

private def rankCondition (I : Finset ℕ) (A : ℕ → Set (V →ₗ[ZMod 2] ZMod 2)) : Prop :=
  ∀ J ⊆ I, Module.finrank (ZMod 2) (common A J) + J.card ≤ I.card

variable [FiniteDimensional (ZMod 2) V]

private theorem tight_union {I S T : Finset ℕ} {A : ℕ → Set (V →ₗ[ZMod 2] ZMod 2)}
    (hA : rankCondition I A) (hs : S ⊆ I) (ht : T ⊆ I)
    (hs' : Module.finrank (ZMod 2) (common A S) + S.card = I.card)
    (ht' : Module.finrank (ZMod 2) (common A T) + T.card = I.card) :
    Module.finrank (ZMod 2) (common A (S ∪ T)) + (S ∪ T).card = I.card := by
  have hsubl : common A S ⊔ common A T ≤ common A (S ∩ T) :=
    sup_le (common_antitone A Finset.inter_subset_left)
      (common_antitone A Finset.inter_subset_right)
  have hmono := Submodule.finrank_mono hsubl
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (common A S) (common A T)
  rw [← common_union] at hr
  have hu := hA _ (Finset.union_subset hs ht)
  have hi := hA _ (Finset.inter_subset_left.trans hs : S ∩ T ⊆ I)
  have hc := Finset.card_union_add_card_inter S T
  omega

/-- A tight set of largest cardinality avoiding i contains all tight sets avoiding i. -/
private theorem maximal_tight {I : Finset ℕ} {A : ℕ → Set (V →ₗ[ZMod 2] ZMod 2)}
    (hd : Module.finrank (ZMod 2) V = I.card) (hA : rankCondition I A) (i : ℕ) :
    ∃ T ⊆ I, i ∉ T ∧ Module.finrank (ZMod 2) (common A T) + T.card = I.card ∧
      ∀ S ⊆ I, i ∉ S → Module.finrank (ZMod 2) (common A S) + S.card = I.card → S ⊆ T := by
  classical
  let D := I.powerset.filter fun S =>
    i ∉ S ∧ Module.finrank (ZMod 2) (common A S) + S.card = I.card
  have he (S) : S ∈ D ↔
      S ⊆ I ∧ i ∉ S ∧ Module.finrank (ZMod 2) (common A S) + S.card = I.card := by
    simp only [D, Finset.mem_filter, Finset.mem_powerset]
  have h0 : ∅ ∈ D := by
    refine (he ∅).mpr ⟨Finset.empty_subset _, Finset.notMem_empty _, ?_⟩
    rw [common_empty, finrank_top, hd, Finset.card_empty, Nat.add_zero]
  obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image D Finset.card ⟨_, h0⟩
  obtain ⟨ht, hit, ht'⟩ := (he T).mp hT
  refine ⟨T, ht, hit, ht', ?_⟩
  intro S hs his hs'
  have hu : T ∪ S ∈ D := (he _).mpr
    ⟨Finset.union_subset ht hs, by simp [hit, his], tight_union hA ht hs ht' hs'⟩
  have eq : T = T ∪ S := Finset.eq_of_subset_of_card_le Finset.subset_union_left (hmax _ hu)
  exact (show S ⊆ T ∪ S from Finset.subset_union_right).trans eq.ge

/-- Choose a form that does not vanish on the kernel of the largest tight set avoiding i. -/
private theorem choose_row {I : Finset ℕ} {A : ℕ → Set (V →ₗ[ZMod 2] ZMod 2)}
    (hd : Module.finrank (ZMod 2) V = I.card) (hA : rankCondition I A)
    {i : ℕ} (hi : i ∈ I) :
    ∃ a ∈ A i, rankCondition I (Function.update A i {a}) := by
  obtain ⟨T, ht, hit, ht', hmax⟩ := maximal_tight hd hA i
  have hex : ∃ a ∈ A i, ∃ x ∈ common A T, a x ≠ 0 := by
    by_contra! hn
    have hle : common A T ≤ common A (insert i T) := by
      intro x hx
      apply mem_common.mpr
      intro j hj b hb
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hn b hb x hx
      · exact mem_common.mp hx j hj b hb
    have hm := Submodule.finrank_mono hle
    have hs := hA _ (Finset.insert_subset hi ht)
    rw [Finset.card_insert_of_notMem hit] at hs
    omega
  obtain ⟨a,ha,x,hx,hax⟩ := hex
  refine ⟨a,ha,?_⟩
  let B := Function.update A i ({a} : Set (V →ₗ[ZMod 2] ZMod 2))
  have hoff (S : Finset ℕ) (his : i ∉ S) : common B S = common A S := by
    ext y
    rw [mem_common, mem_common]
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    have hji : j ≠ i := fun eq => his (eq ▸ hj)
    rw [show B j = A j from Function.update_of_ne hji _ _]
  intro J hJ
  change Module.finrank (ZMod 2) (common B J) + J.card ≤ I.card
  by_cases hij : i ∈ J
  · have hj' := (Finset.erase_subset i J).trans hJ
    have hle : common B J ≤ common A (J.erase i) := by
      rw [← hoff _ (Finset.notMem_erase i J)]
      exact common_antitone B (Finset.erase_subset i J)
    have hcard := Finset.card_erase_add_one hij
    rcases (hA _ hj').eq_or_lt with heq | hlt
    · have hs := hmax _ hj' (Finset.notMem_erase i J) heq
      have hy : x ∈ common A (J.erase i) := common_antitone A hs hx
      have hn : x ∉ common B J :=
        fun h => hax (mem_common.mp h i hij a (by simp [B]))
      have hm := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge hle fun hb => hn (hb hy))
      omega
    · have hm := Submodule.finrank_mono hle
      omega
  · rw [hoff _ hij]
    exact hA _ hJ

private theorem thin_rows {I : Finset ℕ} {A : ℕ → Set (V →ₗ[ZMod 2] ZMod 2)}
    (hd : Module.finrank (ZMod 2) V = I.card) (hA : rankCondition I A)
    (S : Finset ℕ) (hs : S ⊆ I) :
    ∃ B : ℕ → Set (V →ₗ[ZMod 2] ZMod 2), rankCondition I B ∧
      (∀ i, B i ⊆ A i) ∧ ∀ i ∈ S, ∃ a, B i = {a} := by
  induction S using Finset.induction_on with
  | empty => exact ⟨A,hA,fun _ => Set.Subset.rfl, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨B,hB,hBA,hBS⟩ := ih ((Finset.subset_insert i S).trans hs)
    obtain ⟨a,ha,hC⟩ := choose_row hd hB (hs (Finset.mem_insert_self i S))
    refine ⟨_,hC,?_,?_⟩
    · intro j
      by_cases hji : j = i
      · subst j
        rw [Function.update_self]
        exact Set.singleton_subset_iff.mpr (hBA _ ha)
      · rw [Function.update_of_ne hji]
        exact hBA _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨a, Function.update_self _ _ _⟩
      · have hji : j ≠ i := fun eq => hi (eq ▸ hj)
        rw [Function.update_of_ne hji]
        exact hBS _ hj

/-- A dual form of the independent transversal theorem for binary linear forms. -/
theorem rado (I : Finset ℕ) (A : ℕ → Set (V →ₗ[ZMod 2] ZMod 2))
    (hd : Module.finrank (ZMod 2) V = I.card) :
    (∀ J ∈ I.powerset, Nat.card (common A J) ≤ 2 ^ (I.card - J.card)) ↔
    ∃ f : ℕ → V →ₗ[ZMod 2] ZMod 2,
      (∀ i ∈ I, f i ∈ A i) ∧ ∀ x, (∀ i ∈ I, f i x = 0) → x = 0 := by
  classical
  have hc : Nat.card (ZMod 2) = 2 := by simp [Nat.card_eq_fintype_card, ZMod.card]
  constructor
  · intro h
    have hA : rankCondition I A := by
      intro J hJ
      have he := h J (Finset.mem_powerset.mpr hJ)
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hc,
        Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at he
      have := Finset.card_le_card hJ
      omega
    obtain ⟨B,hB,hBA,hBI⟩ := thin_rows hd hA I (Finset.Subset.refl _)
    choose! f hf using hBI
    refine ⟨f, ?_, ?_⟩
    · intro i hi
      apply hBA i
      rw [hf i hi]
      exact Set.mem_singleton _
    · intro x hx
      have he : common B I = ⊥ := by
        apply Submodule.finrank_eq_zero.mp
        have := hB I (Finset.Subset.refl _)
        omega
      have hm : x ∈ common B I := by
        apply mem_common.mpr
        intro i hi a ha
        rw [hf i hi, Set.mem_singleton_iff] at ha
        rw [ha, hx i hi]
      rwa [he, Submodule.mem_bot] at hm
  · rintro ⟨f,hf,hx⟩ J hJ
    let e : common A J → (↥(I \ J) → ZMod 2) := fun x i => f i.val x.val
    have hinj : Function.Injective e := by
      intro x y he
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply hx
      intro i hi
      rw [map_sub, sub_eq_zero]
      by_cases hj : i ∈ J
      · rw [mem_common.mp x.property i hj _ (hf i hi), mem_common.mp y.property i hj _ (hf i hi)]
      · exact congrFun he ⟨i, Finset.mem_sdiff.mpr ⟨hi, hj⟩⟩
    have h := Nat.card_le_card_of_injective e hinj
    rw [Nat.card_fun, hc, Nat.card_eq_fintype_card (α := ↥(I \ J)),
      Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hJ)] at h
    exact h

end Rado
end HJ

namespace HJ

private def prefixSupport {t : ℕ} (x : Fin t → ZMod 2) : Finset ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).image Fin.val

private lemma prefixSupport_subset {t : ℕ} (x : Fin t → ZMod 2) :
    prefixSupport x ⊆ Finset.range t := by
  intro j hj
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_range.mpr i.isLt

private lemma prefixSupport_mem {t : ℕ} (x : Fin t → ZMod 2) (i : Fin t) :
    i.val ∈ prefixSupport x ↔ x i ≠ 0 := by
  simp [prefixSupport, Fin.val_inj]

private lemma prefixBits_support {t : ℕ} (x : Fin t → ZMod 2) :
    bits t (prefixSupport x) = x := by
  funext i
  simp only [bits, prefixSupport_mem]
  have hc : ∀ c : ZMod 2, (if c ≠ 0 then (1 : ZMod 2) else 0) = c := by decide
  exact hc _

private lemma prefixSupport_bits {t : ℕ} {U : Finset ℕ} (hu : U ⊆ Finset.range t) :
    prefixSupport (bits t U) = U := by
  ext j
  by_cases hj : j < t
  · rw [prefixSupport_mem _ (⟨j, hj⟩ : Fin t)]
    simp [bits]
  · exact iff_of_false (fun h => hj (Finset.mem_range.mp (prefixSupport_subset _ h)))
      (fun h => hj (Finset.mem_range.mp (hu h)))

private lemma prefix_row_bits {t : ℕ} (v : Finset ℕ) {U : Finset ℕ}
    (hu : U ⊆ Finset.range t) :
    row t v (bits t U) = ((v ∩ U).card : ZMod 2) := by
  change (∑ i : Fin t, bits t v i * bits t U i) = _
  let e : Finset (Fin t) := (v ∩ U).attachFin
    (fun _ hi => Finset.mem_range.mp (hu (Finset.mem_inter.mp hi).2))
  calc
    _ = ∑ i : Fin t, if i ∈ e then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      simp only [e, Finset.mem_attachFin, Finset.mem_inter, bits]
      by_cases hv : i.val ∈ v <;> simp [hv]
    _ = (e.card : ZMod 2) := by simp
    _ = _ := by rw [show e.card = (v ∩ U).card from Finset.card_attachFin _ _]

theorem full_iff (t : ℕ) (f : ℕ → Finset ℕ) :
    (∀ U ∈ (Finset.range t).powerset, U.Nonempty →
      ∃ i ∈ Finset.range t, (f i ∩ U).card % 2 = 1) ↔
    ∀ x : Fin t → ZMod 2, (∀ i ∈ Finset.range t, row t (f i) x = 0) → x = 0 := by
  constructor
  · intro h x hx
    by_contra hn
    have hne : (prefixSupport x).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro he
      apply hn
      rw [← prefixBits_support x, he]
      funext i
      simp [bits]
    obtain ⟨i,hi,h1⟩ := h _ (Finset.mem_powerset.mpr (prefixSupport_subset x)) hne
    have hz := hx i hi
    rw [← prefixBits_support x, prefix_row_bits _ (prefixSupport_subset x),
      ZMod.natCast_eq_zero_iff_even, Nat.even_iff] at hz
    omega
  · intro h U hu hne
    by_contra! hn
    have hs := Finset.mem_powerset.mp hu
    have hz : bits t U = 0 := by
      apply h
      intro i hi
      rw [prefix_row_bits _ hs, ZMod.natCast_eq_zero_iff_even, Nat.even_iff]
      exact (Nat.mod_two_eq_zero_or_one _).resolve_right (hn i hi)
    obtain ⟨j,hj⟩ := hne
    have := congrFun hz ⟨j,Finset.mem_range.mp (hs hj)⟩
    simp [bits, hj] at this
private lemma prefix_parts {t : ℕ} (ht : 3 ≤ t) {R S : Finset ℕ}
    (hr : R ⊆ Finset.range 2) (hs : S ⊆ Finset.Ico 2 t) :
    (R ∪ S) ⊆ Finset.range t ∧
    (R ∪ S) ∩ Finset.range 2 = R ∧
    (R ∪ S) ∩ Finset.Ico 2 t = S ∧
    bits t (R ∪ S) = bits t R + bits t S := by
  have hr' {j} (hj : j ∈ R) : j < 2 := Finset.mem_range.mp (hr hj)
  have hs' {j} (hj : j ∈ S) : 2 ≤ j ∧ j < t := Finset.mem_Ico.mp (hs hj)
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp hj with hj | hj
    · exact (hr' hj).trans_le (by omega)
    · exact (hs' hj).2
  · ext j
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_range]
    constructor
    · rintro ⟨h | h,hj⟩
      · exact h
      · exact False.elim (hj.not_ge (hs' h).1)
    · exact fun h => ⟨Or.inl h, hr' h⟩
  · ext j
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_Ico]
    constructor
    · rintro ⟨h | h,hj⟩
      · exact False.elim ((hr' h).not_ge hj.1)
      · exact h
    · exact fun h => ⟨Or.inr h, hs' h⟩
  · funext i
    by_cases h : i.val ∈ R
    · have hn : i.val ∉ S := fun a => (hr' h).not_ge (hs' a).1
      simp [bits, h, hn]
    · simp [bits, h]

private lemma prefix_common (t : ℕ) (ht : 3 ≤ t) (H : ℕ → Finset (Finset ℕ))
    (J : Finset ℕ)
    (hH : ∀ i ∈ J, ∀ v ∈ H i, ∀ w ∈ H i, v ∩ Finset.range 2 = w ∩ Finset.range 2)
    {R S : Finset ℕ} (hr : R ⊆ Finset.range 2) (hs : S ⊆ Finset.Ico 2 t) :
    bits t (R ∪ S) ∈ common (candidates t H) J ↔
    (∀ i ∈ J, ∀ v ∈ H i, (v ∩ R).card % 2 = 0) ∧
    (∀ i ∈ J, ∀ v ∈ H i, ∀ w ∈ H i, (v ∩ S).card % 2 = (w ∩ S).card % 2) := by
  obtain ⟨hu,hx,_,hadd⟩ := prefix_parts ht hr hs
  have hr' : R ⊆ Finset.range t := Finset.subset_union_left.trans hu
  have hs' : S ⊆ Finset.range t := Finset.subset_union_right.trans hu
  have hp (v : Finset ℕ) :
      row t (v ∩ Finset.range 2) (bits t (R ∪ S)) = row t v (bits t R) := by
    rw [prefix_row_bits _ hu, prefix_row_bits _ hr', Finset.inter_assoc,
      Finset.inter_comm (Finset.range 2), hx]
  have hzero (v : Finset ℕ) :
      row t (v ∩ Finset.range 2) (bits t (R ∪ S)) = 0 ↔ (v ∩ R).card % 2 = 0 := by
    rw [hp, prefix_row_bits _ hr', ZMod.natCast_eq_zero_iff_even, Nat.even_iff]
  have hdiff (i : ℕ) (hi : i ∈ J) (v : Finset ℕ) (hv : v ∈ H i)
      (w : Finset ℕ) (hw : w ∈ H i) :
      (row t v + row t w) (bits t (R ∪ S)) = 0 ↔
        (v ∩ S).card % 2 = (w ∩ S).card % 2 := by
    have hsame : row t v (bits t R) = row t w (bits t R) := by
      rw [← hp, ← hp w, hH i hi v hv w hw]
    rw [LinearMap.add_apply, CharTwo.add_eq_zero, hadd, map_add, map_add, hsame,
      (show ∀ a b c : ZMod 2, a + b = a + c ↔ b = c by decide), prefix_row_bits _ hs', prefix_row_bits _ hs', ZMod.natCast_eq_natCast_iff']
  rw [mem_common]
  constructor
  · intro h
    refine ⟨fun i hi v hv => (hzero v).mp (h i hi _ (Or.inl ⟨v,hv,rfl⟩)), ?_⟩
    intro i hi v hv w hw
    by_cases heq : v = w
    · rw [heq]
    exact (hdiff i hi v hv w hw).mp (h i hi _ (Or.inr ⟨v,hv,w,hw,heq,rfl⟩))
  · rintro ⟨h1,h2⟩ i hi a (⟨v,hv,rfl⟩ | ⟨v,hv,w,hw,_,rfl⟩)
    · exact (hzero v).mpr (h1 i hi v hv)
    · exact (hdiff i hi v hv w hw).mpr (h2 i hi v hv w hw)
theorem countKernel (t : ℕ) (ht : 3 ≤ t) (H : ℕ → Finset (Finset ℕ))
    (hH : ∀ i ∈ Finset.range t, (H i).Nonempty ∧ (∀ v ∈ H i, v ⊆ Finset.range t) ∧
      ∀ v ∈ H i, ∀ w ∈ H i, v ∩ Finset.range 2 = w ∩ Finset.range 2)
    (J : Finset ℕ) (hJ : J ∈ (Finset.range t).powerset) :
    let dot := fun (a b : Finset ℕ) => (a ∩ b).card % 2
    let pre := fun (K : Finset ℕ) => (Finset.range 2).powerset.filter fun U =>
      ∀ i ∈ K, ∀ v ∈ H i, dot v U = 0
    let tail := fun (K : Finset ℕ) => (Finset.Ico 2 t).powerset.filter fun U =>
      ∀ i ∈ K, ∀ v ∈ H i, ∀ w ∈ H i, dot v U = dot w U
    (pre J).card * (tail J).card = Nat.card (common (candidates t H) J) := by
  classical
  intro dot pre tail
  let D := pre J ×ˢ tail J
  have hrow (i : ℕ) (hi : i ∈ J) := (hH i (Finset.mem_powerset.mp hJ hi)).2.2
  have hm (R S : Finset ℕ) : (R,S) ∈ D ↔
      R ⊆ Finset.range 2 ∧ S ⊆ Finset.Ico 2 t ∧
      bits t (R ∪ S) ∈ common (candidates t H) J := by
    simp only [D, Finset.mem_product, pre, tail, dot, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hr,h1⟩,⟨hs,h2⟩⟩
      exact ⟨hr,hs,(prefix_common t ht H J hrow hr hs).mpr ⟨h1,h2⟩⟩
    · rintro ⟨hr,hs,h⟩
      obtain ⟨h1,h2⟩ := (prefix_common t ht H J hrow hr hs).mp h
      exact ⟨⟨hr,h1⟩,⟨hs,h2⟩⟩
  rw [← Finset.card_product, Nat.card_eq_fintype_card,
    Fintype.card_subtype (fun x => x ∈ common (candidates t H) J)]
  refine Finset.card_bij (fun p _ => bits t (p.1 ∪ p.2)) ?_ ?_ ?_
  · rintro ⟨R,S⟩ hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hm R S).mp hp).2.2⟩
  · rintro ⟨R,S⟩ hp ⟨R',S'⟩ hq he
    obtain ⟨hr,hs,_⟩ := (hm R S).mp hp
    obtain ⟨hr',hs',_⟩ := (hm R' S').mp hq
    obtain ⟨hu,hx,hy,_⟩ := prefix_parts ht hr hs
    obtain ⟨hu',hx',hy',_⟩ := prefix_parts ht hr' hs'
    have heq : R ∪ S = R' ∪ S' := by
      rw [← prefixSupport_bits hu, ← prefixSupport_bits hu', he]
    rw [heq] at hx hy
    exact Prod.ext (hx.symm.trans hx') (hy.symm.trans hy')
  · intro x hx
    let R := prefixSupport x ∩ Finset.range 2
    let S := prefixSupport x ∩ Finset.Ico 2 t
    have hu : R ∪ S = prefixSupport x := by
      ext i
      simp only [R, S, Finset.mem_union, Finset.mem_inter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
      · intro h
        rcases lt_or_ge i 2 with hi | hi
        · exact Or.inl ⟨h,hi⟩
        · exact Or.inr ⟨h,hi,Finset.mem_range.mp (prefixSupport_subset _ h)⟩
    have he : bits t (R ∪ S) = x := by rw [hu, prefixBits_support]
    refine ⟨(R,S), (hm R S).mpr ⟨Finset.inter_subset_right, Finset.inter_subset_right, ?_⟩, he⟩
    rw [he]
    exact (Finset.mem_filter.mp hx).2

end HJ

namespace HJ

private def thin (t : ℕ) (D : Finset ℕ) : Finset (Fin t → ZMod 2) :=
  Finset.univ.filter (fun x => ∀ i : Fin t, i.val ∉ D → x i = 0)

private theorem mem_thin {t : ℕ} {D : Finset ℕ} {x : Fin t → ZMod 2} :
    x ∈ thin t D ↔ ∀ i : Fin t, i.val ∉ D → x i = 0 :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

private theorem thin_card (t : ℕ) (D : Finset ℕ) (hd : D ⊆ Finset.range t) :
    (thin t D).card = 2^D.card := by
  classical
  let res : (Fin t → ZMod 2) → (D → ZMod 2) :=
    fun x j => x ⟨j.val, Finset.mem_range.mp (hd j.property)⟩
  let extn : (D → ZMod 2) → (Fin t → ZMod 2) :=
    fun y i => if h : i.val ∈ D then y ⟨i.val,h⟩ else 0
  have hc : (Finset.univ : Finset (D → ZMod 2)).card = 2^D.card := by
    simp [ZMod.card]
  rw [← hc]
  refine Finset.card_nbij' res extn (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro y _
    refine mem_thin.mpr ?_
    intro i hi
    simp [extn,hi]
  · intro x hx
    funext i
    by_cases h : i.val ∈ D
    · simp [extn,res,h]
    · simp [extn,h,mem_thin.mp hx i h]
  · intro y _
    funext j
    simp [res,extn,j.property]

private def headPart {t : ℕ} (x : Fin t → ZMod 2) (i : Fin t) : ZMod 2 :=
  if i.val ∈ Finset.range 2 then x i else 0

private theorem head_thin {t : ℕ} (x : Fin t → ZMod 2) :
    headPart x ∈ thin t (Finset.range 2) := by
  apply mem_thin.mpr
  intro i hi
  exact ite_eq_right hi

private theorem head_id {t : ℕ} {x : Fin t → ZMod 2}
    (hx : x ∈ thin t (Finset.range 2)) : headPart x = x := by
  funext i
  by_cases h : i.val ∈ Finset.range 2
  · exact ite_eq_left h
  · exact (ite_eq_right h).trans (mem_thin.mp hx i h).symm

private theorem row_head (t : ℕ) (v : Finset ℕ) (x : Fin t → ZMod 2) :
    row t v (headPart x) = row t (v ∩ Finset.range 2) x := by
  change (∑ i, bits t v i * headPart x i) =
    ∑ i, bits t (v ∩ Finset.range 2) i * x i
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val ∈ Finset.range 2 <;> simp [bits,headPart,h]

private def rowMap {t : ℕ} (U : ℕ → (Fin t → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (x : Fin t → ZMod 2) (i : Fin t) : ZMod 2 := U i.val x

private theorem rowTest {t : ℕ} (U : ℕ → (Fin t → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    (∀ x : Fin t → ZMod 2, (∀ i ∈ Finset.range t, U i x = 0) → x = 0) ↔
      Function.Injective (rowMap U) := by
  constructor
  · intro h x y heq
    apply sub_eq_zero.mp
    apply h
    intro i hi
    rw [map_sub,sub_eq_zero]
    exact congrFun heq ⟨i,Finset.mem_range.mp hi⟩
  · intro h x hx
    apply h
    funext i
    exact (hx i.val (Finset.mem_range.mpr i.isLt)).trans (map_zero (U i.val)).symm

theorem splitKernel (t : ℕ) (ht : 3 ≤ t) (F : Finset ℕ) (hF : F ⊆ Finset.range t)
    (f g : ℕ → Finset ℕ)
    (hfg : ∀ i ∈ Finset.range t, f i ∩ Finset.range 2 = g i ∩ Finset.range 2) :
    (∀ x : Fin t → ZMod 2, (∀ i ∈ Finset.range t,
      (if i ∈ F then row t (f i ∩ Finset.range 2) else row t (f i) + row t (g i)) x = 0) →
      x = 0) ↔
    F.card = 2 ∧ (∀ x : Fin t → ZMod 2, (∀ i ∈ Finset.range t,
      (if i ∈ F then row t (f i) else row t (f i) + row t (g i)) x = 0) → x = 0) := by
  classical
  let R := fun i => if i ∈ F then row t (f i ∩ Finset.range 2)
    else row t (f i) + row t (g i)
  let S := fun i => if i ∈ F then row t (f i) else row t (f i) + row t (g i)
  let X := thin t (Finset.range 2)
  let Y := thin t F
  let A := rowMap R
  let B := rowMap S
  have hX : X.card = 2^2 := by
    rw [show X = thin t (Finset.range 2) from rfl,
      thin_card t _ (Finset.range_mono (show 2 ≤ t by omega)), Finset.card_range]
  have hY : Y.card = 2^F.card := thin_card t F hF
  have eval (x : Fin t → ZMod 2) (i : Fin t) :
      A x i = if i.val ∈ F then B (headPart x) i else B x i := by
    by_cases h : i.val ∈ F
    · simp only [A,B,rowMap,R,S,ite_eq_left h,row_head]
    · simp only [A,B,rowMap,R,S,ite_eq_right h]
  have off (x : Fin t → ZMod 2) (i : Fin t) (h : i.val ∉ F) :
      B (headPart x) i = 0 := by
    simp only [B,rowMap,S,ite_eq_right h,LinearMap.add_apply,row_head,
      hfg i.val (Finset.mem_range.mpr i.isLt), ZModModule.add_self]
  have eqOn (x : Fin t → ZMod 2) (hx : x ∈ X) : A x = B x := by
    funext i
    rw [eval,head_id hx,ite_self]
  have sub : X.image B ⊆ Y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    apply mem_thin.mpr
    intro i hi
    exact head_id hx ▸ off x i hi
  change (∀ x : Fin t → ZMod 2, (∀ i ∈ Finset.range t, R i x = 0) → x = 0) ↔
    F.card = 2 ∧ (∀ x : Fin t → ZMod 2, (∀ i ∈ Finset.range t, S i x = 0) → x = 0)
  rw [rowTest R,rowTest S]
  change Function.Injective A ↔ F.card = 2 ∧ Function.Injective B
  constructor
  · intro ha
    have hb : Function.Injective B := by
      apply (rowTest S).mp
      intro x hx
      have hz (i : Fin t) : B x i = 0 := hx i.val (Finset.mem_range.mpr i.isLt)
      have he : headPart x = x := by
        apply ha
        rw [eqOn _ (head_thin x)]
        funext i
        rw [eval]
        split
        · rfl
        · rename_i hi
          exact (off x i hi).trans (hz i).symm
      apply ha
      rw [eqOn x (he ▸ head_thin x : x ∈ X)]
      funext i
      exact (hz i).trans (map_zero (R i.val)).symm
    have him : X.image B = Y := by
      refine Finset.Subset.antisymm sub ?_
      intro y hy
      obtain ⟨x,hx⟩ := Finite.surjective_of_injective ha y
      refine Finset.mem_image.mpr ⟨headPart x,head_thin x,?_⟩
      funext i
      by_cases hi : i.val ∈ F
      · have h := congrFun hx i
        rw [eval,ite_eq_left hi] at h
        exact h
      · exact (off x i hi).trans (mem_thin.mp hy i hi).symm
    refine ⟨Nat.pow_right_injective (show 2 ≤ (2:ℕ) by decide) ?_,hb⟩
    change (2:ℕ)^F.card = 2^2
    rw [← hY, ← him, Finset.card_image_of_injective _ hb, hX]
  · rintro ⟨hf,hb⟩
    have him : X.image B = Y := by
      apply Finset.eq_of_subset_of_card_le sub
      rw [Finset.card_image_of_injective _ hb,hY,hf,hX]
    apply (rowTest R).mp
    intro x hx
    have hz (i : Fin t) : A x i = 0 := hx i.val (Finset.mem_range.mpr i.isLt)
    have hy : B x ∈ Y := by
      apply mem_thin.mpr
      intro i hi
      have h := hz i
      rw [eval,ite_eq_right hi] at h
      exact h
    rw [← him] at hy
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hy
    have hxy := hb he
    subst y
    apply hb
    rw [← eqOn x hy]
    funext i
    exact (hz i).trans (map_zero (S i.val)).symm

end HJ

namespace HJ
open Finset

private def sq {t : ℕ} (f : ℕ → Fin t → ZMod 2) :
    Matrix (Fin t) (Fin t) (ZMod 2) := Matrix.of (fun i => f i.val)

private theorem det_iff {t : ℕ} (f : ℕ → Fin t → ZMod 2) :
    (sq f).det = 1 ↔ ∀ x : Fin t → ZMod 2,
      (∀ i ∈ range t, dotProduct (f i) x = 0) → x = 0 := by
  have u : ∀ a : ZMod 2, a = 1 ↔ IsUnit a := by decide
  rw [u, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro h x hx
    apply h
    rw [Matrix.mulVec_zero]
    exact funext (fun i => hx i.val (mem_range.mpr i.isLt))
  · intro h x y hxy
    apply sub_eq_zero.mp
    apply h
    intro i hi
    let j : Fin t := ⟨i, mem_range.mp hi⟩
    change (sq f).mulVec (x-y) j = 0
    rw [Matrix.mulVec_sub, hxy, sub_self, Pi.zero_apply]

private theorem detSum {t : ℕ} (S : Finset ℕ) (hs : S ⊆ range t)
    (f g : ℕ → Fin t → ZMod 2) :
    (sq fun j => if j ∈ S then f j + g j else f j).det =
      ∑ U ∈ S.powerset, (sq fun j => if j ∈ U then g j else f j).det := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨hat, hS⟩ := insert_subset_iff.mp hs
    let i : Fin t := ⟨a, mem_range.mp hat⟩
    let M := sq fun j => if j ∈ S then f j + g j else f j
    let k (j : ℕ) := if j = a then g j else f j
    have eq0 : (sq fun j => if j ∈ insert a S then f j + g j else f j) =
        M.updateRow i (f a + g a) := by
      ext j l
      have e : j = i ↔ j.val = a := Fin.ext_iff
      by_cases h : j.val = a
      · simp [Matrix.updateRow_apply, e, h, sq]
      · simp [Matrix.updateRow_apply, e, h, M, sq]
    have eq1 : M.updateRow i (f a) = M := by
      have e : M i = f a := ite_eq_right ha
      exact e ▸ M.updateRow_eq_self i
    have eq2 : M.updateRow i (g a) = sq (fun j => if j ∈ S then k j + g j else k j) := by
      ext j l
      have e : j = i ↔ j.val = a := Fin.ext_iff
      by_cases h : j.val = a
      · simp [Matrix.updateRow_apply, e, h, ha, sq, k]
      · simp [Matrix.updateRow_apply, e, h, M, sq, k]
    rw [eq0, Matrix.det_updateRow_add, eq1, eq2, sum_powerset_insert ha, ih hS k]
    refine congrArg₂ (· + ·) (ih hS f) ?_
    apply sum_congr rfl
    intro U _
    have e : (fun j => if j ∈ U then g j else k j) =
        (fun j => if j ∈ insert a U then g j else f j) := by
      funext j
      by_cases hj : j = a <;> simp [k,hj]
    rw [e]

theorem toggle {t : ℕ} (S : Finset ℕ) (hs : S ⊆ range t) (hne : S.Nonempty)
    (f g : ℕ → Finset ℕ) (ok : Finset ℕ → Prop) [DecidablePred ok]
    (hok : ∀ U, ok U ↔ ∀ x : Fin t → ZMod 2,
      (∀ i ∈ range t, row t (if i ∈ U then g i else f i) x = 0) → x = 0) :
    (∀ i ∈ S, Odd (((S.erase i).powerset.filter fun U =>
         ¬ (ok U ↔ ok (insert i U))).card)) ↔
    (∀ x : Fin t → ZMod 2, (∀ i ∈ range t,
      (if i ∈ S then row t (f i) + row t (g i) else row t (f i)) x = 0) → x = 0) := by
  let a := fun i => bits t (f i)
  let b := fun i => bits t (g i)
  let d (U : Finset ℕ) := (sq fun j => if j ∈ U then b j else a j).det
  have hdo (U : Finset ℕ) : ok U ↔ d U = 1 := by
    rw [hok, show d U = _ from rfl, det_iff]
    refine forall_congr' (fun x => ?_)
    refine imp_congr_left (forall_congr' (fun j => forall_congr' (fun _ => ?_)))
    by_cases h : j ∈ U
    · rw [ite_eq_left h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, ite_eq_right h]
      rfl
  have flip : ∀ x y : ZMod 2, (if ¬ (x=1 ↔ y=1) then (1 : ZMod 2) else 0) = x+y :=
    by decide
  have hpar (i : ℕ) (hi : i ∈ S) :
      Odd (((S.erase i).powerset.filter fun U => ¬ (ok U ↔ ok (insert i U))).card) ↔
        ∑ U ∈ S.powerset, d U = 1 := by
    have oddEq (n : ℕ) : Odd n ↔ (n : ZMod 2) = 1 := by
      rw [Nat.odd_iff, ← ZMod.val_natCast 2, ← ZMod.val_one 2,
        (ZMod.val_injective 2).eq_iff]
    rw [oddEq, ← Finset.sum_boole]
    have eq : ∑ U ∈ S.powerset, d U =
        ∑ U ∈ (S.erase i).powerset, (d U + d (insert i U)) := by
      rw [sum_add_distrib, ← sum_powerset_insert (notMem_erase i S) d, insert_erase hi]
    rw [eq]
    refine iff_of_eq (congrArg (· = (1 : ZMod 2)) (sum_congr rfl ?_))
    intro U _
    simp only [hdo, flip]
  have hall : (∀ i ∈ S, Odd (((S.erase i).powerset.filter fun U =>
      ¬ (ok U ↔ ok (insert i U))).card)) ↔ ∑ U ∈ S.powerset, d U = 1 := by
    obtain ⟨i,hi⟩ := hne
    exact ⟨fun h => (hpar i hi).mp (h i hi), fun h j hj => (hpar j hj).mpr h⟩
  rw [hall, show ∑ U ∈ S.powerset, d U = _ from (detSum S hs a b).symm, det_iff]
  refine forall_congr' (fun x => imp_congr_left (
    forall_congr' (fun i => forall_congr' (fun _ => ?_))))
  by_cases h : i ∈ S
  · rw [ite_eq_left h, ite_eq_left h, add_dotProduct]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

end HJ

namespace HJ

theorem picks (t : ℕ) (ht : 3 ≤ t) (H : ℕ → Finset (Finset ℕ))
    (hH : ∀ i ∈ Finset.range t, (H i).Nonempty ∧ (∀ v ∈ H i, v ⊆ Finset.range t) ∧
      ∀ v ∈ H i, ∀ w ∈ H i, v ∩ Finset.range 2 = w ∩ Finset.range 2) :
    (∃ a : ℕ → (Fin t → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      (∀ i ∈ Finset.range t, a i ∈ candidates t H i) ∧
      ∀ x, (∀ i ∈ Finset.range t, a i x = 0) → x = 0) ↔
    ∃ F ∈ (Finset.range t).powerset, F.card = 2 ∧ ∃ f g : ℕ → Finset ℕ,
      (∀ i ∈ Finset.range t, f i ∈ H i ∧ g i ∈ H i ∧ (f i = g i ↔ i ∈ F)) ∧
      ∀ x : Fin t → ZMod 2, (∀ i ∈ Finset.range t,
        (if i ∈ F then row t (f i) else row t (f i) + row t (g i)) x = 0) → x = 0 := by
  classical
  constructor
  · rintro ⟨a,ha,hinj⟩
    have hpair (i : ℕ) (hi : i ∈ Finset.range t) :
        ∃ v w : Finset ℕ, v ∈ H i ∧ w ∈ H i ∧
          a i = if v = w then row t (v ∩ Finset.range 2) else row t v + row t w := by
      rcases ha i hi with ⟨v,hv,he⟩ | ⟨v,hv,w,hw,hne,he⟩
      · exact ⟨v,v,hv,hv,by simpa using he⟩
      · exact ⟨v,w,hv,hw,by simpa [hne] using he⟩
    choose! f g h using hpair
    let F := (Finset.range t).filter fun i => f i = g i
    have hF : F ⊆ Finset.range t := Finset.filter_subset _ _
    have hmem (i) (hi : i ∈ Finset.range t) : f i = g i ↔ i ∈ F := by
      simp [F,hi]
    have hfg (i) (hi : i ∈ Finset.range t) :=
      (hH i hi).2.2 _ (h i hi).1 _ (h i hi).2.1
    have hpure : ∀ x : Fin t → ZMod 2, (∀ i ∈ Finset.range t,
      (if i ∈ F then row t (f i ∩ Finset.range 2) else row t (f i) + row t (g i)) x = 0) →
      x = 0 := by
      intro x hx
      apply hinj
      intro i hi
      simp only [(h i hi).2.2, hmem i hi]
      exact hx i hi
    obtain ⟨hc,hh⟩ := (splitKernel t ht F hF f g hfg).mp hpure
    exact ⟨F,Finset.mem_powerset.mpr hF,hc,f,g,
      fun i hi => ⟨(h i hi).1,(h i hi).2.1,hmem i hi⟩,hh⟩
  · rintro ⟨F,hF,hc,f,g,h,hh⟩
    have hfg (i) (hi : i ∈ Finset.range t) :=
      (hH i hi).2.2 _ (h i hi).1 _ (h i hi).2.1
    refine ⟨fun i => if i ∈ F then row t (f i ∩ Finset.range 2) else row t (f i) + row t (g i),
      ?_, (splitKernel t ht F (Finset.mem_powerset.mp hF) f g hfg).mpr ⟨hc,hh⟩⟩
    intro i hi
    obtain ⟨hf,hg,he⟩ := h i hi
    by_cases hm : i ∈ F
    · simp only [ite_eq_left hm]
      exact Or.inl ⟨f i,hf,rfl⟩
    · simp only [ite_eq_right hm]
      exact Or.inr ⟨f i,hf,g i,hg,fun heq => hm (he.mp heq),rfl⟩

end HJ

theorem Conjectures.TriangleLogSaving.Hj04 : (open scoped Classical in
∀ t : ℕ, 3 ≤ t →
  let I := Finset.range t
  let X := Finset.range 2
  let Y := Finset.Ico 2 t
  ∀ H : ℕ → Finset (Finset ℕ),
  (∀ i ∈ I, (H i).Nonempty ∧ (∀ v ∈ H i, v ⊆ I) ∧
    ∀ v ∈ H i, ∀ w ∈ H i, v ∩ X = w ∩ X) →
  let dot := fun (a b : Finset ℕ) => (a ∩ b).card % 2
  let pre := fun (J : Finset ℕ) => X.powerset.filter fun U =>
    ∀ i ∈ J, ∀ v ∈ H i, dot v U = 0
  let tail := fun (J : Finset ℕ) => Y.powerset.filter fun U =>
    ∀ i ∈ J, ∀ v ∈ H i, ∀ w ∈ H i, dot v U = dot w U
  let full := fun (f : ℕ → Finset ℕ) =>
    ∀ U ∈ I.powerset, U.Nonempty → ∃ i ∈ I, dot (f i) U = 1
  (∀ J ∈ I.powerset, (pre J).card * (tail J).card ≤ 2 ^ (t - J.card)) ↔
  ∃ F ∈ I.powerset, F.card = 2 ∧ ∃ f g : ℕ → Finset ℕ,
    (∀ i ∈ I, f i ∈ H i ∧ g i ∈ H i ∧ (f i = g i ↔ i ∈ F)) ∧
    (let ok := fun (U : Finset ℕ) => full (fun i => if i ∈ U then g i else f i)
     ∀ i ∈ I \ F, Odd ((((I \ F).erase i).powerset.filter fun U =>
       ¬ (ok U ↔ ok (insert i U))).card))) := by
  classical
  intro t ht I X Y H hH dot pre tail full
  have hn : I.card = t := Finset.card_range t
  have hd : Module.finrank (ZMod 2) (Fin t → ZMod 2) = I.card := by
    rw [hn]
    simp
  have hc : (∀ J ∈ I.powerset, (pre J).card * (tail J).card ≤ 2 ^ (t - J.card)) ↔
      ∀ J ∈ I.powerset, Nat.card (HJ.common (HJ.candidates t H) J) ≤
        2 ^ (I.card - J.card) := by
    refine forall_congr' fun J => forall_congr' fun hJ => ?_
    have h : (pre J).card * (tail J).card = Nat.card (HJ.common (HJ.candidates t H) J) :=
      HJ.countKernel t ht H hH J hJ
    rw [h, hn]
  refine hc.trans ((HJ.rado I (HJ.candidates t H) hd).trans
    ((HJ.picks t ht H hH).trans ?_))
  refine exists_congr fun F => and_congr_right fun hF => and_congr_right fun h2 =>
    exists_congr fun f => exists_congr fun g => and_congr_right fun _ => ?_
  let ok := fun (U : Finset ℕ) => full (fun i => if i ∈ U then g i else f i)
  have hne : (I \ F).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hF), hn, h2]
    omega
  have hk := HJ.toggle (I \ F) Finset.sdiff_subset hne f g ok
    (fun U => HJ.full_iff t (fun i => if i ∈ U then g i else f i))
  refine Iff.trans ?_ hk.symm
  refine forall_congr' fun x => imp_congr_left (forall_congr' fun i =>
    forall_congr' fun hi => ?_)
  change i ∈ I at hi
  simp only [Finset.mem_sdiff, hi, true_and, ite_not]
