import Mathlib

theorem Conjectures.EdgePublic.HcBorelMeasurableAnnulusCut : (by
  classical
  exact ((∀ (X G:Type) [TopologicalSpace X] [Group G]
      (A N:Set X) (g:G → X → X) (s:X ≃ₜ X)
      (T:Submodule ℂ (LocallyConstant X ℂ)) (δ:T ≃ₗ[ℂ] T)
      (D:T →ₗ[ℂ] ℂ) (n:ℕ) (roots: X → Finset (Fin n)),
      IsOpen A → IsClosed A → Disjoint A N →
      (∀ f, f∈T ↔ HasCompactSupport (f:X → ℂ)) →
      (∀ f x, (δ f).val x=f.val (s x)) →
      (∀ h x, s (g h x)=g h (s x)) → Set.MapsTo s N N →
      (∀ h (f u:T), (∀ x, f.val (g h x)=u.val x) → D u=D f) →
      (∀ f:T, (∀ x∈N, f.val x=0) → D f=0) →
      (∀ x, roots x=Finset.univ → x∈N) →
      (∀ f:T, ∃ a:T, (∀ x, a.val x=A.indicator (f.val:X → ℂ) x) ∧
        IsCompact (tsupport (a.val:X → ℂ)) ∧
        tsupport (a.val:X → ℂ)⊆A ∩ tsupport (f.val:X → ℂ) ∧
        ∀ x∈tsupport (a.val:X → ℂ), (roots x).card<n) ∧
      let E:=D.comp δ.toLinearMap
      (∀ f:T, (∀ x∈N, f.val x=0) → E f=0) ∧
      ∀ h (f u:T), (∀ x, f.val (g h x)=u.val x) → E u=E f) ∧
    ∀ (R I X U:Type) [CommRing R] [Algebra ℂ R] [Fintype I]
      [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
      (B:Subalgebra ℂ R) (T:R) (q:ℝ) (k b h:ℕ) (r N:I → ℕ)
      (coeff:R → ℤ → ℂ) (Z:U → R)
      (Φ:U → Finset (Fin h)) (M:U → X → Finset (Fin h))
      (A Null:U → Set X) (μ:U → MeasureTheory.Measure X) (v:U → X → ℤ)
      (θ:U → Fin k → ℕ → X → ℂ) (f:U → LocallyConstant X ℂ),
      let J:=Σ i:I, Fin (N i+1) × (Fin k → Fin (N i+1))
      let L:=fun a:J => (r a.1:ℤ)+2*(N a.1:ℤ)-a.2.1.val-↑(∑ j,(a.2.2 j).val)
      let F:=fun a:J => 1-algebraMap ℂ R ((q:ℂ)^(-((b:ℤ)*L a)))*T^(2*N a.1*b)
      let Q:=∏ a:J,F a
      let shell:=fun (t:U) (a:LocallyConstant X ℂ) (e:ℕ) (n:ℤ) =>
        ∫ x in {x | v t x=n}, a x*(∏ i,θ t i e x) ∂μ t
      T∈B → 1<q → 0<b → (∀ i, 0<N i ∧ 2*N i≤h) →
      Function.Injective coeff → (∀ t, HasCompactSupport (f t:X → ℂ) ∧
        coeff (Z t)=shell t (f t) 0) →
      (∀ t, Φ t=∅ → Z t∈B) →
      (∀ t, IsOpen (A t) ∧ IsClosed (A t) ∧ Disjoint (A t) (Null t)) →
      (∀ t x, M t x⊆Φ t ∧ (M t x=Φ t → x∈Null t)) →
      (∀ t, (Φ t).Nonempty →
        ∃ (d:ℕ) (p y a:Fin d → R) (e:Fin d → ℕ) (g:Fin d → LocallyConstant X ℂ),
          Z t=∑ j,p j*y j ∧ ∀ j, p j∈B ∧ (a j=1 ∨ ∃ i:J, F i=a j) ∧
          e j<b ∧ HasCompactSupport (g j:X → ℂ) ∧
          coeff (a j*y j)=fun n => ∫ x in A t ∩ {x | v t x=n},
            g j x*(∏ i,θ t i (e j) x) ∂μ t) →
      (∀ t e, e<b → ∀ g:LocallyConstant X ℂ, HasCompactSupport (g:X → ℂ) →
        tsupport (g:X → ℂ)⊆A t →
        ∃ (d:ℕ) (z:Fin d → X) (u:Fin d → U) (c:Fin d → R),
          (∀ j, z j∈tsupport (g:X → ℂ) ∧ Φ (u j)=M t (z j) ∧ c j∈B) ∧
          shell t g e=coeff (∑ j,c j*Z (u j))) →
      (∀ (w:List ℕ), w.Pairwise (· > ·) → (∀ i∈w, 0 < i ∧ i≤h) → w.length≤h) ∧
      (∀ t, ∀ x∈A t, (M t x).card<(Φ t).card) ∧
      (∀ t, Q^(Φ t).card*Z t∈B) ∧
      ∀ t, (∏ a:J,(F a)^h)*Z t∈B)) := by
  classical
  have hcut : ∀ (X : Type) [TopologicalSpace X] (A : Set X) (_ : IsClopen A)
      (f : LocallyConstant X ℂ), HasCompactSupport (f : X → ℂ) →
      ∃ a : LocallyConstant X ℂ, (a : X → ℂ) = A.indicator (f : X → ℂ) ∧
        HasCompactSupport (a : X → ℂ) ∧
        tsupport (a : X → ℂ) ⊆ A ∩ tsupport (f : X → ℂ) := by
    intro X _ A hA f hf
    let a := f.indicator hA
    have hs : tsupport (a : X → ℂ) ⊆ A ∩ tsupport (f : X → ℂ) := by
      apply closure_minimal _ (hA.1.inter (isClosed_tsupport _))
      intro x hx
      change A.indicator (f : X → ℂ) x ≠ 0 at hx
      have h : x ∈ A := by
        by_contra hh
        exact hx (Set.indicator_of_notMem hh _)
      rw [Set.indicator_of_mem h] at hx
      exact ⟨h,subset_tsupport _ hx⟩
    exact ⟨a,rfl,hf.isCompact.of_isClosed_subset (isClosed_tsupport _) (fun _ h => (hs h).2),hs⟩
  constructor
  · intro X G _ _ A N g s T δ D n roots ho hc hdis hT hδ hcomm hN hinv hD hroot
    constructor
    · intro f
      obtain ⟨a,ha,hcpt,hs⟩ := hcut X A ⟨hc,ho⟩ f.val ((hT f.val).mp f.property)
      refine ⟨⟨a,(hT a).mpr hcpt⟩,congrFun ha,hcpt,hs,?_⟩
      intro x hx
      have hne : roots x ≠ Finset.univ :=
        fun he => Set.disjoint_left.mp hdis (hs hx).1 (hroot x he)
      simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ (roots x),hne⟩)
    · intro E
      constructor
      · intro f hf
        change D (δ f) = 0
        apply hD
        intro x hx
        rw [hδ]
        exact hf _ (hN hx)
      · intro h f u hu
        change D (δ u) = D (δ f)
        apply hinv h
        intro x
        rw [hδ,hδ,hcomm,hu]
  · intro R I X U _ _ _ _ _ _ _ B T q k b h r N coeff Z Φ M A Null μ v θ f J L F Q shell
    intro hT hq hb hn hcoeff hf hbase hA hM hsum hlocal
    have hlt : ∀ t, ∀ x ∈ A t, (M t x).card < (Φ t).card := by
      intro t x hx
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨(hM t x).1,fun he => Set.disjoint_left.mp (hA t).2.2 hx ((hM t x).2 he)⟩)
    have hF : ∀ i, F i ∈ B := fun i => B.sub_mem B.one_mem
      (B.mul_mem (B.algebraMap_mem _) (B.pow_mem hT _))
    have hQ : Q ∈ B := B.prod_mem fun i _ => hF i
    have hpow : ∀ l : ℕ, ∀ t, (Φ t).card ≤ l → Q^l * Z t ∈ B := by
      intro l
      induction l with
      | zero =>
        intro t ht
        exact B.mul_mem (B.pow_mem hQ _) (hbase t (Finset.card_eq_zero.mp (by omega)))
      | succ l ih =>
        intro t ht
        by_cases h0 : Φ t = ∅
        · exact B.mul_mem (B.pow_mem hQ _) (hbase t h0)
        obtain ⟨d,p,y,a,e,g,hs,hj⟩ := hsum t (Finset.nonempty_iff_ne_empty.mpr h0)
        rw [hs,Finset.mul_sum]
        apply B.sum_mem
        intro j _
        obtain ⟨hp,ha,he,hg,hco⟩ := hj j
        obtain ⟨w,hw,hcpt,hsupp⟩ := hcut X (A t) ⟨(hA t).2.1,(hA t).1⟩ (g j) hg
        obtain ⟨d',z,u,c,hz,heq⟩ := hlocal t (e j) he w hcpt (fun _ h => (hsupp h).1)
        have hy : a j * y j = ∑ i, c i * Z (u i) := by
          apply hcoeff
          rw [hco,← heq]
          funext n
          dsimp only [shell]
          have hw' : (fun x => w x * (∏ i, θ t i (e j) x)) =
              (A t).indicator (fun x => g j x * (∏ i, θ t i (e j) x)) := by
            funext x
            rw [congrFun hw x]
            exact (Set.indicator_mul_left (A t) (g j : X → ℂ) (fun x => ∏ i, θ t i (e j) x)).symm
          rw [hw']
          rw [MeasureTheory.setIntegral_indicator (hA t).1.measurableSet,Set.inter_comm]
        have hd : ∃ W ∈ B, Q = W * a j := by
          rcases ha with ha|⟨i,hi⟩
          · exact ⟨Q,hQ,by rw [ha,mul_one]⟩
          · refine ⟨∏ k ∈ Finset.univ.erase i, F k,B.prod_mem fun i _ => hF i,?_⟩
            rw [← hi,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
        obtain ⟨W,hW,hwa⟩ := hd
        have hrw : Q^(l+1) * (p j * y j) = (p j * W) * (Q^l * (a j * y j)) := by
          rw [pow_succ]
          calc
            _ = p j * Q^l * y j * Q := by ring
            _ = _ := by rw [hwa]; ring
        rw [hrw,hy,Finset.mul_sum]
        apply B.mul_mem (B.mul_mem hp hW)
        apply B.sum_mem
        intro i _
        rw [mul_left_comm]
        apply B.mul_mem (hz i).2.2
        apply ih
        rw [(hz i).2.1]
        have hsmall := hlt t (z i) (hsupp (hz i).1).1
        omega
    refine ⟨?_,hlt,fun t => hpow _ t le_rfl,?_⟩
    · intro w hw hmem
      have hd : w.Nodup := hw.imp fun h => ne_of_gt h
      have hsub : w.toFinset ⊆ Finset.Icc 1 h := by
        intro i hi
        exact Finset.mem_Icc.mpr (hmem i (List.mem_toFinset.mp hi))
      have hs := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hd,Nat.card_Icc] at hs
      omega
    · intro t
      rw [Finset.prod_pow]
      apply hpow
      simpa using Finset.card_le_univ (Φ t)
