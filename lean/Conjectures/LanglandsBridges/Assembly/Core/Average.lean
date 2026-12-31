import Conjectures.LanglandsBridges.Assembly.Synthesis

open MeasureTheory LiuSynthesis

namespace LiuAssembly

section Average
variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [AddCommGroup V] [Module ℂ V]

/-- Average in the algebraic dual. The representation space needs no topology. -/
theorem invariant_extension (ρ : Representation ℂ K V)
    (hl : ∀ v, IsLocallyConstant fun k => ρ k v)
    (ℓ : V →ₗ[ℂ] ℂ) :
    ∃ av : V →ₗ[ℂ] ℂ, (∀ k z, av (ρ k z) = av z) ∧
      ∀ z, (∀ k, ρ k z = z) → av z = ℓ z := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haar
  let f (z : V) (k : K) := ℓ (ρ k⁻¹ z)
  have hi (z : V) : Integrable (f z) μ := by
    have hc : Continuous (f z) := (((hl z).comp_continuous continuous_inv).comp ℓ).continuous
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : V →ₗ[ℂ] ℂ := {
    toFun := fun z => ∫ k, f z k ∂μ
    map_add' := fun a b => by
      have h : f (a+b) = fun k => f a k + f b k := by ext k; simp [f]
      rw [h, integral_add (hi a) (hi b)]
    map_smul' := fun a z => by
      have h : f (a • z) = fun k => a • f z k := by ext k; simp [f]
      rw [h, integral_smul]; rfl }
  have hpos : 0 < μ.real Set.univ := measureReal_univ_pos
  refine ⟨(μ.real Set.univ)⁻¹ • L, ?_, ?_⟩
  · intro k z
    simp only [LinearMap.smul_apply]
    congr 1
    change (∫ u, f (ρ k z) u ∂μ) = ∫ u, f z u ∂μ
    have h : f (ρ k z) = fun u => f z (k⁻¹ * u) := by
      funext u
      simp only [f, mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]
    rw [h, integral_mul_left_eq_self]
  · intro z hz
    have h : f z = fun _ => ℓ z := by funext k; simp [f, hz]
    change (μ.real Set.univ)⁻¹ • (∫ u, f z u ∂μ) = ℓ z
    rw [h, integral_const, inv_smul_smul₀ hpos.ne']

end Average

section Local
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  (ι : H →* G) (π : Representation ℂ G V) (L : Subgroup H)

lemma rep_mul (g h : G) (x : V) : π (g*h) x = π g (π h x) := by
  rw [map_mul]; rfl

/-- A cyclic vector satisfying the double coset eigenvalue equations detects
the restriction of a compact-invariant linear functional to the whole module. -/
theorem detect (x : V) (fix : ∀ k ∈ L, π (ι k) x = x)
    (cyc : Submodule.span ℂ (Set.range fun g => π g x) = ⊤)
    (split : ∀ g, ∃ (h : H) (c : G), g = ι h * c ∧ ∀ k, Commute c (ι k))
    (eig : ∀ h : H, ∃ (n : ℕ) (p : Fin n → H) (a : ℂ), Reps L h n p ∧
      ∑ i, π (ι (p i)) x = a • x)
    (ℓ : V →ₗ[ℂ] ℂ) (inv : ∀ k ∈ L, ∀ z, ℓ (π (ι k) z) = ℓ z)
    (hz : ∀ c : G, (∀ k, Commute c (ι k)) → ℓ (π c x) = 0) :
    ℓ = 0 := by
  have top : ⊤ ≤ LinearMap.ker ℓ := by
    rw [← cyc, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    obtain ⟨h,c,rfl,hc⟩ := split g
    obtain ⟨n,p,a,hp,he⟩ := eig h
    have hD : h ∈ DoubleCoset.doubleCoset h L L := by
      exact DoubleCoset.mem_doubleCoset.mpr ⟨1,L.one_mem,1,L.one_mem,by simp⟩
    obtain ⟨j,_⟩ := (hp.1 h).mp hD
    have hne : (n : ℂ) ≠ 0 := by exact_mod_cast ((Nat.zero_le j.val).trans_lt j.isLt).ne'
    have same (i : Fin n) : ℓ (π c (π (ι (p i)) x)) = ℓ (π (ι h * c) x) := by
      have hmem := (hp.1 (p i)).mpr ⟨i, by simp⟩
      obtain ⟨u,hu,v,hv,e⟩ := DoubleCoset.mem_doubleCoset.mp hmem
      rw [e, map_mul ι, map_mul ι,
        rep_mul, rep_mul, fix v hv, ← rep_mul, (hc _).eq, rep_mul,
        inv u hu, ← rep_mul, (hc _).eq]
    apply LinearMap.mem_ker.mpr
    apply (mul_eq_zero.mp ?_).resolve_left hne
    calc
      (n : ℂ) * ℓ (π (ι h * c) x) = ∑ _i : Fin n, ℓ (π (ι h * c) x) := by simp
      _ = ℓ (π c (∑ i, π (ι (p i)) x)) := by simp only [map_sum, same]
      _ = 0 := by rw [he, map_smul, map_smul, hz c hc, smul_zero]
  exact LinearMap.ker_eq_top.mp (top_unique top)

/-- Propagation from one cyclic eigenvector to all local fixed vectors for the
same double cosets. No local classification of representations is used. -/
theorem propagate [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (hc : IsCompact (L : Set H)) (smooth : ∀ z, IsLocallyConstant fun k : L => π (ι k) z)
    (x : V) (fix : ∀ k ∈ L, π (ι k) x = x)
    (cyc : Submodule.span ℂ (Set.range fun g => π g x) = ⊤)
    (split : ∀ g, ∃ (h : H) (c : G), g = ι h * c ∧ ∀ k, Commute c (ι k))
    (eig : ∀ h : H, ∃ (n : ℕ) (p : Fin n → H) (a : ℂ), Reps L h n p ∧
      ∑ i, π (ι (p i)) x = a • x)
    (n : ℕ) (p : Fin n → H) (a : ℂ)
    (hx : ∑ i, π (ι (p i)) x = a • x)
    (y : V) (hy : ∀ k ∈ L, π (ι k) y = y) :
    ∑ i, π (ι (p i)) y = a • y := by
  let : CompactSpace L := isCompact_iff_compactSpace.mp hc
  let ρ : Representation ℂ L V := MonoidHom.comp π (ι.comp L.subtype)
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  let D : V →ₗ[ℂ] ℂ := {
    toFun := fun z => φ ((∑ i, π (ι (p i)) z) - a • z)
    map_add' := fun u v => by simp [Finset.sum_add_distrib, add_sub_add_comm]
    map_smul' := fun b z => by
      simp only [map_smul, ← Finset.smul_sum, RingHom.id_apply]
      rw [smul_comm a b, ← smul_sub, map_smul] }
  obtain ⟨av, hinv, hkeep⟩ := invariant_extension ρ smooth D
  have hz (c : G) (hcomm : ∀ k, Commute c (ι k)) : av (π c x) = 0 := by
    have e (h : H) : π (ι h) (π c x) = π c (π (ι h) x) := by
      rw [← rep_mul, ← rep_mul, (hcomm h).eq]
    rw [hkeep _ (fun k => (e k).trans (by rw [fix k k.property]))]
    change φ ((∑ i, π (ι (p i)) (π c x)) - a • π c x) = 0
    simp only [e, ← map_sum, hx, map_smul, sub_self, map_zero]
  have hav : av = 0 := detect ι π L x fix cyc split eig av
    (fun k hk => hinv ⟨k,hk⟩) hz
  change D y = 0
  rw [← hkeep y (fun k => hy k k.property), hav, LinearMap.zero_apply]

end Local
end LiuAssembly
#print axioms LiuAssembly.propagate
