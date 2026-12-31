import Conjectures.LanglandsBridges.Assembly.Core.Average
open LiuSynthesis Conjectures.LanglandsBridges

namespace LiuAssembly

/-- Change representatives or even the indexing of a double coset. -/
lemma sum_unique {H V : Type} [Group H] [AddCommMonoid V]
    (L : Subgroup H) (f : H → V) (hf : ∀ g k, k ∈ L → f (g * k) = f g)
    {h : H} {n m : ℕ} {p : Fin n → H} {q : Fin m → H}
    (hp : Reps L h n p) (hq : Reps L h m q) :
    ∑ i, f (p i) = ∑ j, f (q j) := by
  classical
  have rel (i : Fin n) : ∃ j, (q j)⁻¹ * p i ∈ L :=
    (hq.1 (p i)).mp ((hp.1 (p i)).mpr ⟨i, by simp⟩)
  choose σ hσ using rel
  have rel' (j : Fin m) : ∃ i, (p i)⁻¹ * q j ∈ L :=
    (hp.1 (q j)).mp ((hq.1 (q j)).mpr ⟨j, by simp⟩)
  choose τ hτ using rel'
  refine Finset.sum_nbij' σ τ (by simp) (by simp) ?_ ?_ ?_
  · intro i _
    apply hp.2
    simpa [mul_assoc] using L.mul_mem (hτ (σ i)) (hσ i)
  · intro j _
    apply hq.2
    simpa [mul_assoc] using L.mul_mem (hσ (τ j)) (hτ j)
  · intro i _
    simpa using hf (q (σ i)) _ (hσ i)

section Adelic
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [DecidableEq I]

lemma splitAt (v : I) (g : Adeles G K) :
    ∃ (h : G v) (c : Adeles G K), g = RestrictedProduct.mulSingle K v h * c ∧
      ∀ k, Commute c (RestrictedProduct.mulSingle K v k) := by
  let c := (RestrictedProduct.mulSingle K v (g v))⁻¹ * g
  refine ⟨g v, c, by simp [c], ?_⟩
  intro k
  show c * _ = _ * c
  ext i
  by_cases hi : i = v
  · subst i; simp [c]
  · simp [hi]

variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]

omit [∀ i, IsTopologicalGroup (G i)] in
lemma continuousOnLevel (v : I) :
    Continuous (fun k : K v => RestrictedProduct.mulSingle K v k.val) := by
  let f : K v → RestrictedProduct G (fun i => (K i : Set (G i))) ⊤ :=
    fun k => ⟨RestrictedProduct.mulSingle K v k.val, fun i => by
      by_cases hi : i = v
      · subst i; simp
      · simp [hi]⟩
  have cf : Continuous f := by
    apply RestrictedProduct.continuous_rng_of_top.mpr
    apply continuous_pi
    intro i
    change Continuous fun k : K v => RestrictedProduct.mulSingle K v k.val i
    by_cases hi : i = v
    · subst i; simpa using (continuous_subtype_val : Continuous (fun x : K v => x.val))
    · simp [hi, continuous_const]
  exact (RestrictedProduct.continuous_inclusion (𝓕 := Filter.cofinite) le_top).comp cf

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- On the restricted product, a cyclic eigenvector for a set of double
cosets covering the entire local group gives the spherical action on
the full local fixed space. -/
theorem localAction (v : I) [T2Space (G v)] (hc : IsCompact (K v : Set (G v)))
    (π : Representation ℂ (Adeles G K) V)
    (hs : ∀ z : V, IsLocallyConstant fun g => π g z)
    (x : V) (fix : ∀ k ∈ K v, π (RestrictedProduct.mulSingle K v k) x = x)
    (cyc : Submodule.span ℂ (Set.range fun g => π g x) = ⊤)
    (J X : Type) [CommGroup X] (a : J → G v)
    (cover : ∀ h, ∃ j, h ∈ DoubleCoset.doubleCoset (a j) (K v) (K v))
    (n : J → ℕ) (b : ∀ j, Fin (n j) → G v)
    (hb : ∀ j, Reps (K v) (a j) (n j) (b j))
    (ev : J → (X →* ℂˣ) → ℂ) (t : X →* ℂˣ)
    (he : ∀ j, ∑ i, π (RestrictedProduct.mulSingle K v (b j i)) x = ev j t • x) :
    Spherical (K v) a ev (fun h => π (RestrictedProduct.mulSingle K v h)) t := by
  let ι := RestrictedProduct.mulSingleMonoidHom K v
  have allH (h : G v) : ∃ (d : ℕ) (p : Fin d → G v) (c : ℂ), Reps (K v) h d p ∧
        ∑ i, π (ι (p i)) x = c • x := by
    obtain ⟨j,hj⟩ := cover h
    refine ⟨n j,b j,ev j t,?_,he j⟩
    have same : DoubleCoset.doubleCoset h (K v) (K v) =
        DoubleCoset.doubleCoset (a j) (K v) (K v) := by
      obtain ⟨u,hu,w,hw,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hj
      ext z
      rw [DoubleCoset.mem_doubleCoset, DoubleCoset.mem_doubleCoset]
      constructor
      · rintro ⟨r,hr,s,hss,rfl⟩
        exact ⟨r*u, (K v).mul_mem hr hu, w*s, (K v).mul_mem hw hss, by group⟩
      · rintro ⟨r,hr,s,hss,rfl⟩
        exact ⟨r*u⁻¹, (K v).mul_mem hr ((K v).inv_mem hu),
          w⁻¹*s, (K v).mul_mem ((K v).inv_mem hw) hss, by group⟩
    exact ⟨fun z => same ▸ (hb j).1 z, (hb j).2⟩
  intro y hy j d p hp
  have lem := propagate ι π (K v) hc
    (fun z => (hs z).comp_continuous (continuousOnLevel G K v)) x fix cyc (splitAt G K v)
    allH (n j) (b j) (ev j t) (he j) y hy
  refine Eq.trans (sum_unique (K v) (fun g => π (ι g) y) ?_ hp (hb j)) lem
  intro g k hk
  have hk' : π (ι k) y = y := hy k hk
  rw [map_mul ι, rep_mul, hk']
end Adelic
end LiuAssembly

#print axioms LiuAssembly.localAction
