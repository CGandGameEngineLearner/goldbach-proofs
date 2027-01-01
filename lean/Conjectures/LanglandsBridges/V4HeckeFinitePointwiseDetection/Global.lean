import Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection.Cyclic
import Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection.Recovery
import Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection.Rank
import Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection.Average

namespace HFD.Cyclic
variable {A B Ω : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

set_option maxHeartbeats 400000 in
theorem everySpan (F : A → ℂ) (J : ℕ → Subgroup A) (pt : ℕ → Ω → A)
    (hbase : ∀ L : Subgroup A, IsOpen (L : Set A) → ∃ t, J t ≤ L)
    (hpt : ∀ t x, ∃ i, (pt t i)⁻¹*x∈J t)
    (v : ℕ → A → A → ℂ)
    (hsm : ∀ h∈Z F, IsLocallyConstant (fun a => T a h))
    (hmem : ∀ t, ∀ h∈Z F, (∀ a∈J t, T a h=h) → h∈Submodule.span ℂ (Set.range (v t)))
    (m : ℕ → Ω → ℕ) (b : ∀ t i, Fin (m t i) → A) (z : ∀ t i, Fin (m t i) → ℂ)
    (hrec : ∀ t i x g, (∑ j, z t i j * v t g (x*b t i j)) = v t g (pt t i) * F x)
    (h : A → ℂ) (hh : h∈Z F) (hnz : h ≠ 0) : Z h = Z F := by
  obtain ⟨t,ht⟩ := HFD.Cyclic.level h (hsm h hh) J hbase
  obtain ⟨x,hx⟩ : ∃ x, h x ≠ 0 := Function.ne_iff.mp hnz
  obtain ⟨i,hi⟩ := hpt t x
  have hp : h (pt t i) ≠ 0 := by
    have heq := congrFun (ht _ hi) (pt t i)
    change h (pt t i * ((pt t i)⁻¹ * x)) = h (pt t i) at heq
    rw [mul_inv_cancel_left] at heq
    exact heq ▸ hx
  have hs' : (∑ j, z t i j • T (b t i j) h) = h (pt t i) • F := by
    funext a
    rw [Finset.sum_apply]
    exact HFD.collect (v t) (pt t i) F (z t i) (b t i) (hrec t i) h (hmem t h hh ht) a
  have hf' : F∈Z h := by
    have sm : h (pt t i) • F ∈ Z h := by
      rw [← hs']
      refine (Z h).sum_mem (fun j hj => (Z h).smul_mem _ ?_)
      exact Submodule.subset_span ⟨b t i j,rfl⟩
    simpa only [smul_smul,inv_mul_cancel₀ hp,one_smul] using
      (Z h).smul_mem (h (pt t i))⁻¹ sm
  exact le_antisymm (Zle (f:=F) (h:=h) hh) (Zle (f:=h) (h:=F) hf')

theorem splitSpace (F : A → ℂ) (irr : ∀ h ∈ Z F, h ≠ 0 → Z h = Z F)
    (Y : Submodule ℂ (A → ℂ)) (hY : Y ≤ Z F) (hy : ∀ h∈Y, ∀ a, T a h∈Y) :
    ∃ V : Submodule ℂ (A → ℂ), (∀ h∈V, ∀ a, T a h∈V) ∧ Disjoint Y V ∧ Y ⊔ V = Z F := by
  classical
  by_cases h : Y = ⊥
  · subst Y
    exact ⟨Z F,HFD.Cyclic.stable F,disjoint_bot_left,by simp⟩
  obtain ⟨y,hy',hyn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have heq : Y = Z F := by
    refine le_antisymm hY ?_
    rw [← irr y (hY hy') hyn]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,rfl⟩
    exact hy y hy' a
  refine ⟨⊥,?_,disjoint_bot_right,?_⟩
  · intro y hy0 a
    rw [Submodule.mem_bot] at hy0 ⊢
    rw [hy0]
    rfl
  · simp [heq]
end HFD.Cyclic

set_option maxHeartbeats 400000 in
theorem HFD.globalize : (by
  classical
  exact
    ∀ (A I B Ω : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
      [Countable Ω] (rat good : A → Prop) (rad : B → A → Prop) (elliptic : Prop)
      (D : Subgroup A) (J : ℕ → Subgroup A) (lab : A → Ω) (x₀ : A)
      (pt : ℕ → Ω → A) (R : I → Finset A) (C : Subring ℂ) (c : I → C)
      (d : ℕ → ℕ) (reps : ℕ → A → Finset A)
      (S : B → Finset A → Finset A) (m : ℕ → Ω → ℕ)
      (b : ∀ t i, Fin (m t i) → A),
    let tr := fun (a : A) (f : A → ℂ) (x : A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    let op := fun i f => ∑ a∈R i, tr a f
    let avg := fun {k : Type} [Field k] (f : Ω → k) (t : ℕ) (x g : A) =>
      ∑ a∈reps t g, f (lab (x*a*g))
    IsOpen (D : Set A) → (∀ a, good a → a∈D) →
    (∀ x, ∀ a∈D, lab (x*a) = lab x) →
    (∀ t, IsOpen (J t : Set A) ∧ IsCompact (J t : Set A)) →
    (∀ L : Subgroup A, IsOpen (L : Set A) → ∃ t, J t ≤ L) →
    (∀ t x, ∃ i, (pt t i)⁻¹*x∈J t) →
    (∀ t g, (∀ a∈reps t g, a∈J t) ∧
      ∀ h∈J t, ∃! a : ↥(reps t g), (a.val*g)⁻¹*(h*g)∈D) →
    (elliptic → ∀ p W, (S p W).Nonempty ∧ ∀ a∈S p W, rad p a) →
    ∀ (f : Ω → ℂ) (z : ∀ t i, Fin (m t i) → ℂ),
    f (lab x₀) = 1 →
    (∀ a, rat a → ∀ x, f (lab (a*x)) = f (lab x)) →
    (∀ i, ∀ x, (∑ a∈R i, f (lab (x*a))) = (c i : ℂ) * f (lab x)) →
    (∀ t, ∀ x g : Fin (d t + 1) → A, (Matrix.of fun i j => avg f t (x i) (g j)).det = 0) →
    (elliptic → (∀ p, ∀ W : Finset A, ∀ x∈W, ∀ y, rad p y → (∑ a∈S p W, f (lab (a*y*x))) = 0) ∧
      ∀ t i x g, (∑ j, z t i j * avg f t (x*b t i j) g) = avg f t (pt t i) g * f (lab x)) →
    ∃ f : A → ℂ,
      let Z := span f
      let Q := Submodule.span ℂ ({f} : Set (A → ℂ))
      f x₀ = 1 ∧ (∀ a∈D, tr a f = f) ∧ (∀ i, op i f = (c i : ℂ) • f) ∧
      Q ≤ Z ∧ Module.finrank ℂ Q = 1 ∧ FiniteDimensional ℂ Q ∧
      (∀ h∈Z, ∀ a, tr a h∈Z) ∧
      (∀ h∈Z, (∀ a, rat a → ∀ x, h (a*x) = h x) ∧ IsLocallyConstant (fun a => tr a h)) ∧
      (∀ L : Subgroup A, IsOpen (L : Set A) → ∃ V : Submodule ℂ (A → ℂ),
        FiniteDimensional ℂ V ∧ ∀ h∈Z, (∀ a∈L, tr a h=h) → h∈V) ∧
      (∀ t, ∃ V : Submodule ℂ (A → ℂ), FiniteDimensional ℂ V ∧
        Module.finrank ℂ V ≤ d t ∧ ∀ h∈Z, (∀ a∈J t, tr a h=h) → h∈V) ∧
      (∀ h∈Q, ∀ a, good a → tr a h=h) ∧
      (∀ i, ∀ h∈Q, op i h∈Q ∧ ∀ j, op i (op j h) = op j (op i h)) ∧
      (elliptic →
        (∀ h∈Z, h ≠ 0 → span h = Z) ∧
        (∀ Y : Submodule ℂ (A → ℂ), Y ≤ Z → (∀ h∈Y, ∀ a, tr a h∈Y) →
          ∃ V : Submodule ℂ (A → ℂ), (∀ h∈V, ∀ a, tr a h∈V) ∧ Disjoint Y V ∧ Y ⊔ V = Z) ∧
        ∀ h∈Z, ∀ p : B, ∀ x : A, ∃ W : Finset A, W.Nonempty ∧
          (∀ a∈W, rad p a) ∧ ∀ y, rad p y → (∑ a∈W, h (a*y*x)) = 0)) := by
  classical
  intro A I B Ω _ _ _ _ rat good rad ell D J lab x₀ pt R C c d reps S m b tr span op avg
    ho hg hl hJ hbase hpt hr hs f z hx hrat he hd hell
  let F : A → ℂ := fun x => f (lab x)
  have hF : ∀ a∈D, tr a F = F := by
    intro a ha
    funext x
    exact congrArg f (hl x a ha)
  have hn : F ≠ 0 := by
    intro hh
    apply one_ne_zero (α:=ℂ)
    exact hx.symm.trans (congrFun hh x₀)
  have hEV (i : I) : op i F = (c i : ℂ) • F := by
    funext x
    unfold op
    rw [Finset.sum_apply]
    exact he i x
  have hsm := HFD.Cyclic.smooth D ho F hF
  let v := fun (t : ℕ) (g x : A) => avg f t x g
  let V := fun t => Submodule.span ℂ (Set.range (v t))
  have hdim (t) : FiniteDimensional ℂ (V t) ∧ Module.finrank ℂ (V t) ≤ d t :=
    HFD.rank (d t) (v t) (hd t)
  have hmem (t) (h) (hh : h∈span F) (hf : ∀ a∈J t, tr a h=h) : h∈V t :=
    HFD.avgSpan D (J t) F (reps t) ho (hJ t).2 (fun a ha x => congrFun (hF a ha) x)
      (hr t) h hh (fun a ha x => congrFun (hf a ha) x)
  refine ⟨F,?_⟩
  intro Z Q
  have hline (i : I) (h) (hh : h∈Q) : op i h = (c i : ℂ) • h := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hh
    calc
      op i (a • F) = a • (op i F) := by
        unfold op
        rw [Finset.smul_sum]
        rfl
      _ = _ := by rw [hEV,smul_comm]
  refine ⟨hx,hF,hEV,?_,finrank_span_singleton hn,?_,HFD.Cyclic.stable F,?_,?_,?_,?_,?_,?_⟩
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (HFD.Cyclic.memZ F))
  · dsimp only [Q]
    infer_instance
  · exact fun h hh => ⟨HFD.Cyclic.rational rat F hrat h hh, hsm h hh⟩
  · intro L hL
    obtain ⟨t,ht⟩ := hbase L hL
    exact ⟨V t,(hdim t).1,fun h hh hf => hmem t h hh (fun a ha => hf a (ht ha))⟩
  · exact fun t => ⟨V t,(hdim t).1,(hdim t).2,hmem t⟩
  · intro h hh a ha
    obtain ⟨c',rfl⟩ := Submodule.mem_span_singleton.mp hh
    exact congrArg (c' • ·) (hF a (hg a ha))
  · intro i h hh
    have ho' (j : I) : op j h∈Q := by rw [hline j h hh]; exact Q.smul_mem _ hh
    refine ⟨ho' i,?_⟩
    intro j
    rw [hline i _ (ho' j),hline j _ (ho' i),hline i h hh,hline j h hh,smul_comm]
  · intro he'
    obtain ⟨hvan,hrec⟩ := hell he'
    have irr := HFD.Cyclic.everySpan F J pt hbase hpt v hsm hmem m b z hrec
    refine ⟨irr,HFD.Cyclic.splitSpace F irr,?_⟩
    exact fun h hh p x => HFD.vanish F (rad p) (S p) (hs he' p) (hvan p) h hh x
