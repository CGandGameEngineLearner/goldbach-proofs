import Conjectures.SierksmaTverberg.SignedWeightTransportEngine

/- The convex-hull, rank and pivot argument generalizes the dimension-six
colorful theorem in @wswaq's verified FoundationsClosureAndExtremals,
commit 7f8c7f77f5e6236a1276c47682b41f42a229f963 (CI job_156612a86eee56b864a4dde3).
We use the tensor common-amount and intersection results in their verified
SignedWeightTransportEngine, commit 8ad802fd256a230635d0dba2ecdfbb0a6b12585d
(CI job_c848906c3cfbadabb527bdb0). The extension counting argument keeps the
old blocks by restriction and assigns each remaining label to one ordered block. -/

namespace SarkariaAux
open Finset
open scoped Classical InnerProductSpace
noncomputable section

section Colorful
variable {I C E : Type} [Fintype I] [Fintype C] [Nonempty I] [Nonempty C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def success (v : I → E) : Prop :=
  ∃ w : I → ℝ, 0 ≤ w ∧ w ≠ 0 ∧ Tver.lin v w = 0

private lemma inHull (v : I → E) (p : E) :
    p ∈ convexHull ℝ (Set.range v) ↔
      ∃ w : I → ℝ, 0 ≤ w ∧ ∑ i, w i = 1 ∧ Tver.lin v w = p := by
  let u : I → I → ℝ := fun i j => if i = j then 1 else 0
  have h : Set.range v = Tver.lin v '' Set.range u := by
    rw [← Set.range_comp]
    congr 1
    funext i
    simp [Function.comp,Tver.lin_apply,u,ite_smul]
  rw [h,← (Tver.lin v).image_convexHull,show convexHull ℝ (Set.range u) = stdSimplex ℝ I from
    convexHull_basis_eq_stdSimplex ℝ I]
  exact ⟨fun ⟨w,⟨hw,h⟩,he⟩ => ⟨w,hw,h,he⟩,fun ⟨w,hw,h,he⟩ => ⟨w,⟨hw,h⟩,he⟩⟩

private lemma sparsify (hd : Module.finrank ℝ E < Fintype.card I) (v : I → E) (p : E)
    (hn : ¬ success v) (hp : p ∈ convexHull ℝ (Set.range v)) :
    ∃ w : I → ℝ, 0 ≤ w ∧ ∑ i, w i = 1 ∧ ‖Tver.lin v w‖ ≤ ‖p‖ ∧ ∃ i, w i = 0 := by
  obtain ⟨w,hw,he,rfl⟩ := (inHull _ _).mp hp
  by_cases h : ∃ i, w i = 0
  · exact ⟨w,hw,he,le_rfl,h⟩
  have hd' : Module.finrank ℝ E < Module.finrank ℝ (I → ℝ) := by
    simpa only [Module.finrank_pi] using hd
  obtain ⟨a,ha,ha'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Tver.lin v) hd')
  change Tver.lin v a = 0 at ha
  have hex : ∃ a : I → ℝ, Tver.lin v a = 0 ∧ a ≠ 0 ∧ 0 ≤ ∑ i, a i := by
    rcases le_total 0 (∑ i, a i) with h|h
    · exact ⟨a,ha,ha',h⟩
    exact ⟨-a,by simp [ha],neg_ne_zero.mpr ha',by simpa using h⟩
  obtain ⟨a,ha,ha',ha₀⟩ := hex
  have hneg : ∃ i, a i < 0 := by
    by_contra! hall
    exact hn ⟨a,hall,ha',ha⟩
  obtain ⟨t,ht,hb,i,_,hi⟩ := Tver.pivot w a hw
    (fun i _ => (show 0 ≤ w i from hw i).lt_of_ne (fun hh => h ⟨i,hh.symm⟩)) hneg
  let b := w + t • a
  let s := ∑ j, b j
  have hs : 1 ≤ s := by
    simp only [s,b,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← Finset.mul_sum,he]
    exact le_add_of_nonneg_right (mul_nonneg ht.le ha₀)
  have hs' : 0 < s := by linarith
  refine ⟨s⁻¹ • b,fun j => mul_nonneg (inv_nonneg.mpr hs'.le) (hb j),?_,?_,i,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ hs'.ne'
  · rw [map_smul,norm_smul,show Tver.lin v b = Tver.lin v w from by simp [b,ha],
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs')]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hs)
  · change s⁻¹ * (w + t • a) i = 0
    rw [hi,mul_zero]

private lemma colorfulInner (hd : Module.finrank ℝ E < Fintype.card I) (V : I → C → E)
    (hz : ∀ i, ∑ c, V i c = 0) :
    ∃ q : I → C, success (fun i => V i (q i)) := by
  by_contra! hn
  let S (q : I → C) := convexHull ℝ (Set.range (fun i => V i (q i)))
  have hc (q : I → C) : IsCompact (S q) := (Set.finite_range _).isCompact_convexHull ℝ
  let i₀ : I := Classical.choice inferInstance
  let c₀ : C := Classical.choice inferInstance
  have hs : (⋃ q, S q).Nonempty :=
    ⟨_,Set.mem_iUnion.mpr ⟨fun _ => c₀,subset_convexHull ℝ _ (Set.mem_range_self i₀)⟩⟩
  obtain ⟨p,hp,hm⟩ := (isCompact_iUnion hc).exists_isMinOn hs (continuous_norm.continuousOn)
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hp
  obtain ⟨w,hw,hsum,hmin,i,hi⟩ := sparsify hd _ p (hn q) hq
  let x := Tver.lin (fun j => V j (q j)) w
  have hh (c : C) : ‖x‖ ^ 2 ≤ ⟪x,V i c⟫_ℝ := by
    let r := Function.update q i c
    have hx : x ∈ S r := by
      refine (inHull _ _).mpr ⟨w,hw,hsum,?_⟩
      unfold x
      rw [Tver.lin_apply,Tver.lin_apply]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : j = i
      · simp [h,hi]
      simp [r,h]
    apply Tver.at_minimum (convex_convexHull ℝ _) x hx
      (fun y hy => hmin.trans (hm (Set.mem_iUnion.mpr ⟨r,hy⟩)))
    exact subset_convexHull ℝ _ ⟨i,by simp [r]⟩
  have he : (∑ c : C, ⟪x,V i c⟫_ℝ) = 0 := by
    rw [← inner_sum,hz,inner_zero_right]
  have hsumInner := sum_le_sum (s := (univ : Finset C)) (fun c _ => hh c)
  rw [sum_const,card_univ,nsmul_eq_mul,he] at hsumInner
  have hcard : 0 < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos
  have hzero : x = 0 := by
    by_contra h
    have hn' : 0 < ‖x‖ := norm_pos_iff.mpr h
    have hp : 0 < (Fintype.card C : ℝ) * ‖x‖ ^ 2 := mul_pos hcard (pow_pos hn' 2)
    linarith
  exact hn q ⟨w,hw,fun hw' => by simp [hw'] at hsum,hzero⟩

end Colorful

private lemma colorful {I C W : Type} [Fintype I] [Fintype C] [Nonempty I] [Nonempty C]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (hd : Module.finrank ℝ W < Fintype.card I) (V : I → C → W)
    (hz : ∀ i, ∑ c, V i c = 0) :
    ∃ (q : I → C) (w : I → ℝ), 0 ≤ w ∧ ∑ i, w i = 1 ∧ Tver.lin (fun i => V i (q i)) w = 0 := by
  let n := Module.finrank ℝ W
  have he : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  let e : W ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := LinearEquiv.ofFinrankEq _ _ he.symm
  obtain ⟨q,w,hw,hn,hl⟩ := colorfulInner (E := EuclideanSpace ℝ (Fin n)) (by rw [he]; exact hd)
    (fun i c => e (V i c))
    (fun i => by rw [← map_sum,hz,map_zero])
  have hlin : Tver.lin (fun i => V i (q i)) w = 0 := by
    apply e.injective
    simpa only [Tver.lin_apply,map_sum,map_smul,map_zero] using hl
  have hpos : ∃ i, 0 < w i := by
    by_contra! h
    apply hn
    funext i
    exact le_antisymm (h i) (hw i)
  obtain ⟨i,hi⟩ := hpos
  let s := ∑ i, w i
  have hs : 0 < s := sum_pos' (fun j _ => hw j) ⟨i,mem_univ i,hi⟩
  refine ⟨q,s⁻¹ • w,fun j => mul_nonneg (inv_nonneg.mpr hs.le) (hw j),?_,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  · simp [hlin]

open Tver SignedTV

private lemma sarkaria (d r : ℕ) (hr : 2 ≤ r) (P : Tver.Labels d r → Tver.Pt d) :
    1 ≤ Tver.countT r P := by
  cases r with
  | zero => omega
  | succ k =>
    let e : SignedTV.Free d k ≃ Tver.Labels d (k+1) :=
      Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])
    let Q : SignedTV.Config d k := P ∘ e
    have hd : Module.finrank ℝ (SignedTV.Index d k → ℝ) < Fintype.card (SignedTV.Free d k) := by
      simp
    have hz (i : SignedTV.Free d k) :
        (∑ c : SignedTV.Col k, SignedTV.tensor (Q i) c) = 0 := by
      funext p
      simp only [SignedTV.tensor,Finset.sum_apply,Pi.zero_apply,← Finset.mul_sum,SignedTV.vec_sum,mul_zero]
    obtain ⟨q,w,hw,hs,hv⟩ := colorful hd (fun i c => SignedTV.tensor (Q i) c) hz
    have hf : SignedTV.feasible (SignedTV.cloud Q q) := ⟨w,(SignedTV.solves_iff _ _).mpr ⟨hw,hs,hv⟩⟩
    obtain ⟨y,hy⟩ := SignedTV.meets_parts hf
    let B : Fin (k+1) → Finset (Tver.Labels d (k+1)) :=
      fun c => (SignedTV.part q c).map e.toEmbedding
    have hB (i : SignedTV.Free d k) (c : Fin (k+1)) : e i ∈ B c ↔ q i = c := by
      simp [B]
    have himage (c : Fin (k+1)) : P '' (B c : Set _) = Q '' (SignedTV.part q c : Set _) := by
      ext p
      constructor
      · rintro ⟨i,hi,rfl⟩
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
        exact ⟨j,hj,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨e i,Finset.mem_map.mpr ⟨i,hi,rfl⟩,rfl⟩
    have hordered : Tver.ordered P B := by
      refine ⟨?_,?_,?_,y,fun c => by rw [himage]; exact hy c⟩
      · intro c
        by_contra! h
        have he : SignedTV.part q c = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro i hi
          have hm : e i ∈ B c := Finset.mem_map.mpr ⟨i,hi,rfl⟩
          simp [h] at hm
        have hmem := hy c
        simp [he] at hmem
      · intro a b hab
        apply Finset.disjoint_left.mpr
        intro i ha hb
        obtain ⟨j,rfl⟩ := e.surjective i
        exact hab ((hB j a).mp ha |>.symm.trans ((hB j b).mp hb))
      · intro i
        obtain ⟨j,rfl⟩ := e.surjective i
        exact ⟨q j,(hB j (q j)).mpr rfl⟩
    have hg := ((Tver.ordered_iff P B).mp hordered).2
    haveI : Nonempty {F : Tver.Family (Tver.Labels d (k+1)) // Tver.good (k+1) P F} :=
      ⟨⟨univ.image B,hg⟩⟩
    exact Nat.card_pos


section Extension
variable {I J V W : Type} [Fintype I] [Fintype J] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {r : ℕ}

private abbrev Extra (e : I ↪ J) := {j : J // j ∉ Set.range e}

private def extended (e : I ↪ J) (Q : Fin r → Finset I) (f : Extra e → Fin r) (c : Fin r) : Finset J :=
  (Q c).map e ∪ (univ.filter fun j : Extra e => f j = c).map (Function.Embedding.subtype _)

private lemma memOld (e : I ↪ J) (Q : Fin r → Finset I) (f : Extra e → Fin r)
    (i : I) (c : Fin r) : e i ∈ extended e Q f c ↔ i ∈ Q c := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨a,ha,he⟩ := mem_map.mp h
      exact e.injective he ▸ ha
    · obtain ⟨a,_,he⟩ := mem_map.mp h
      have he' : a.val = e i := he
      exact (a.property ⟨i,he'.symm⟩).elim
  · intro h
    exact mem_union_left _ (mem_map.mpr ⟨i,h,rfl⟩)

private lemma memExtra (e : I ↪ J) (Q : Fin r → Finset I) (f : Extra e → Fin r)
    (i : Extra e) (c : Fin r) : i.val ∈ extended e Q f c ↔ f i = c := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨a,_,he⟩ := mem_map.mp h
      exact (i.property ⟨a,he⟩).elim
    · obtain ⟨a,ha,he⟩ := mem_map.mp h
      have ae : a = i := Subtype.ext he
      subst a
      exact (mem_filter.mp ha).2
  · intro h
    exact mem_union_right _ (mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)

private lemma extOrdered (P : J → W) (P0 : I → V) (e : I ↪ J) (φ : V →ᵃ[ℝ] W)
    (he : ∀ i, P (e i) = φ (P0 i)) {Q : Fin r → Finset I} (hQ : Tver.ordered P0 Q)
    (f : Extra e → Fin r) : Tver.ordered P (extended e Q f) := by
  obtain ⟨hne,hd,hcover,z,hz⟩ := hQ
  refine ⟨?_,?_,?_,φ z,?_⟩
  · intro c
    obtain ⟨i,hi⟩ := hne c
    exact ⟨e i,(memOld e Q f i c).mpr hi⟩
  · intro a b hab
    apply Finset.disjoint_left.mpr
    intro j ha hb
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      exact Finset.disjoint_left.mp (hd a b hab) ((memOld e Q f i a).mp ha) ((memOld e Q f i b).mp hb)
    · let i : Extra e := ⟨j,hj⟩
      exact hab (((memExtra e Q f i a).mp ha).symm.trans ((memExtra e Q f i b).mp hb))
  · intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      obtain ⟨c,hc⟩ := hcover i
      exact ⟨c,(memOld e Q f i c).mpr hc⟩
    · let i : Extra e := ⟨j,hj⟩
      exact ⟨f i,(memExtra e Q f i (f i)).mpr rfl⟩
  · intro c
    have hs : φ '' (P0 '' (Q c : Set I)) ⊆ P '' (extended e Q f c : Set J) := by
      rintro w ⟨v,⟨i,hi,rfl⟩,rfl⟩
      exact ⟨e i,(memOld e Q f i c).mpr hi,he i⟩
    apply convexHull_mono hs
    rw [← φ.image_convexHull]
    exact Set.mem_image_of_mem φ (hz c)

private lemma extInj (e : I ↪ J) :
    Function.Injective (fun u : (Fin r → Finset I) × (Extra e → Fin r) => extended e u.1 u.2) := by
  intro a b h
  apply Prod.ext
  · funext c
    ext i
    have hc : extended e a.1 a.2 c = extended e b.1 b.2 c := congrFun h c
    exact (memOld e a.1 a.2 i c).symm.trans
      ((show e i ∈ extended e a.1 a.2 c ↔ e i ∈ extended e b.1 b.2 c by rw [hc]).trans
        (memOld e b.1 b.2 i c))
  · funext i
    have hc : extended e a.1 a.2 (a.2 i) = extended e b.1 b.2 (a.2 i) := congrFun h (a.2 i)
    have ha : i.val ∈ extended e a.1 a.2 (a.2 i) := (memExtra e a.1 a.2 i _).mpr rfl
    rw [hc] at ha
    exact ((memExtra e b.1 b.2 i _).mp ha).symm

private lemma extensionCount (P : J → W) (P0 : I → V) (e : I ↪ J) (φ : V →ᵃ[ℝ] W)
    (he : ∀ i, P (e i) = φ (P0 i)) :
    r ^ Nat.card (Extra e) * Tver.countT r P0 ≤ Tver.countT r P := by
  let S0 := {Q : Fin r → Finset I // Tver.ordered P0 Q}
  let S := {Q : Fin r → Finset J // Tver.ordered P Q}
  let F : S0 × (Extra e → Fin r) → S := fun a =>
    ⟨extended e a.1.val a.2,extOrdered P P0 e φ he a.1.property a.2⟩
  have hi : Function.Injective F := by
    intro a b hab
    have hval : extended e a.1.val a.2 = extended e b.1.val b.2 := congrArg Subtype.val hab
    have h : (a.1.val,a.2) = (b.1.val,b.2) := by
      apply extInj e
      exact hval
    have h₁ : a.1.val = b.1.val := congrArg Prod.fst h
    have h₂ : a.2 = b.2 := congrArg (fun p : (Fin r → Finset I) × (Extra e → Fin r) => p.2) h
    exact Prod.ext (Subtype.ext h₁) h₂
  have hcard := Nat.card_le_card_of_injective F hi
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin] at hcard
  change Set.ncard {Q : Fin r → Finset I | Tver.ordered P0 Q} * r ^ Nat.card (Extra e) ≤
    Set.ncard {Q : Fin r → Finset J | Tver.ordered P Q} at hcard
  rw [Tver.count_ordered,Tver.count_ordered] at hcard
  apply Nat.le_of_mul_le_mul_left (c := r.factorial) _ (Nat.factorial_pos r)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hcard

end Extension

private lemma extraCard {d r k : ℕ} (hk : k ≤ d)
    (e : Tver.Labels k r ↪ Tver.Labels d r) : Nat.card (Extra e) = (r-1)*(d-k) := by
  unfold Extra
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_range e,
    Fintype.card_fin,Fintype.card_fin]
  have heq : (r-1)*(d+1) = (r-1)*(k+1) + (r-1)*(d-k) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega

private lemma kflatCount {d r k : ℕ} (hk : k ≤ d) (P : Tver.Labels d r → Tver.Pt d)
    (e : Tver.Labels k r ↪ Tver.Labels d r) (φ : Tver.Pt k →ᵃ[ℝ] Tver.Pt d)
    (P0 : Tver.Labels k r → Tver.Pt k) (he : ∀ i, P (e i) = φ (P0 i)) :
    r ^ ((r-1)*(d-k)) * Tver.countT r P0 ≤ Tver.countT r P := by
  have h := extensionCount (r := r) P P0 e φ he
  rw [extraCard hk e] at h
  exact h

private lemma minimumLe {k r : ℕ} (P : Tver.Labels k r → Tver.Pt k) :
    Tver.minimum k r ≤ Tver.countT r P := by
  apply csInf_le
  · exact ⟨0,fun _ _ => Nat.zero_le _⟩
  · exact ⟨P,rfl⟩

private lemma factorialPower (r : ℕ) : (r-1).factorial ≤ r^(r-1) :=
  (Nat.factorial_le_pow (r-1)).trans (Nat.pow_le_pow_left (Nat.sub_le r 1) _)

end
end SarkariaAux

theorem Conjectures.SierksmaTverberg.SarkariaTverbergAndKflatExtension :
(by
  let TverbergValid :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) →
        Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) → Prop) :=
    fun d r P F =>
      F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))
  let TverbergCount :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → ℕ) :=
    fun d r P =>
      Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) // TverbergValid d r P F}
  let TverbergMin : (ℕ → ℕ → ℕ) :=
    fun d r =>
      sInf {m : ℕ | ∃ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), TverbergCount d r P = m}
  let HasKFlatSubset :
      (∀ (d r k : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → Prop) :=
    fun d r k P =>
      ∃ (e : Fin ((r - 1) * (k + 1) + 1) ↪ Fin ((r - 1) * (d + 1) + 1))
        (φ : (Fin k → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
        (P0 : Fin ((r - 1) * (k + 1) + 1) → (Fin k → ℝ)),
        ∀ i : Fin ((r - 1) * (k + 1) + 1), P (e i) = φ (P0 i)
  exact
    (∀ (d r : ℕ), 1 ≤ d → 2 ≤ r →
      ∀ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
        1 ≤ TverbergCount d r P) ∧
    (∀ (d r k : ℕ), 1 ≤ d → 2 ≤ r → k ≤ d →
      ∀ (P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ))
        (e : Fin ((r - 1) * (k + 1) + 1) ↪ Fin ((r - 1) * (d + 1) + 1))
        (φ : (Fin k → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
        (P0 : Fin ((r - 1) * (k + 1) + 1) → (Fin k → ℝ)),
        (∀ i : Fin ((r - 1) * (k + 1) + 1), P (e i) = φ (P0 i)) →
        r ^ ((r - 1) * (d - k)) * TverbergCount k r P0 ≤ TverbergCount d r P) ∧
    (∀ (d r k : ℕ), 1 ≤ d → 2 ≤ r → k ≤ d →
      ∀ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
        HasKFlatSubset d r k P →
        r ^ ((r - 1) * (d - k)) * TverbergMin k r ≤ TverbergCount d r P) ∧
    (∀ (d r : ℕ), 1 ≤ d → 2 ≤ r →
      ∀ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
        (HasKFlatSubset d r 0 P ∨ HasKFlatSubset d r 1 P) →
        (r - 1).factorial ^ d ≤ TverbergCount d r P) ∧
    (∀ (d : ℕ), 2 ≤ d →
      ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ),
        HasKFlatSubset d 3 2 P →
        2 ^ d ≤ TverbergCount d 3 P)) := by
  classical
  intro TverbergValid TverbergCount TverbergMin HasKFlatSubset
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro d r _ hr P
    exact SarkariaAux.sarkaria d r hr P
  · intro d r k _ _ hk P e φ P0 he
    exact SarkariaAux.kflatCount hk P e φ P0 he
  · intro d r k _ _ hk P h
    obtain ⟨e,φ,P0,he⟩ := h
    exact (Nat.mul_le_mul_left _ (SarkariaAux.minimumLe P0)).trans
      (SarkariaAux.kflatCount hk P e φ P0 he)
  · intro d r hd hr P h
    change (r-1).factorial ^ d ≤ Tver.countT r P
    rcases h with h|h
    · obtain ⟨e,φ,P0,he⟩ := h
      have H := SarkariaAux.kflatCount (Nat.zero_le d) P e φ P0 he
      rw [(Tver.no_dimension r (by omega)).1 P0,Nat.mul_one,Nat.sub_zero] at H
      calc
        _ ≤ (r^(r-1))^d := Nat.pow_le_pow_left (SarkariaAux.factorialPower r) _
        _ = r^((r-1)*d) := (pow_mul _ _ _).symm
        _ ≤ _ := H
    · obtain ⟨e,φ,P0,he⟩ := h
      have H := SarkariaAux.kflatCount hd P e φ P0 he
      calc
        _ = (r-1).factorial ^ (d-1) * (r-1).factorial := by rw [← pow_succ,Nat.sub_add_cancel hd]
        _ ≤ (r^(r-1))^(d-1) * Tver.countT r P0 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (SarkariaAux.factorialPower r) _) (Tver.on_line r P0 hr)
        _ = r^((r-1)*(d-1)) * Tver.countT r P0 := by rw [pow_mul]
        _ ≤ _ := H
  · intro d hd P h
    obtain ⟨e,φ,P0,he⟩ := h
    change 2^d ≤ Tver.countT 3 P
    have H := SarkariaAux.kflatCount hd P e φ P0 he
    calc
      _ = 2^(d-2)*4 := by rw [show (4:ℕ) = 2^2 by decide,← pow_add,Nat.sub_add_cancel hd]
      _ ≤ (3^2)^(d-2)*Tver.countT 3 P0 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2 ≤ 3^2) _) (Tver.seven P0)
      _ = 3^(2*(d-2))*Tver.countT 3 P0 := by rw [pow_mul]
      _ ≤ _ := H
