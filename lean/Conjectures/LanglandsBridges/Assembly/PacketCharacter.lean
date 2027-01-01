import Conjectures.LanglandsBridges.Assembly.Core.TupleParameter
namespace V1Assembly
open ExcLabel
variable {Γ B Δ k R W I : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Group B] [TopologicalSpace B] [Group Δ] [Field k] [IsAlgClosed k]
    [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    [CommRing R] [Algebra k R] [AddCommGroup W] [Module k W] [FiniteDimensional k W]

theorem packetCharacter {n : ℕ} {r : B →* Matrix (Fin n) (Fin n) k}
    {p : B →* Δ} {δ : Γ →* Δ} (D : ExcursionSystem r p δ R)
    (emb : Topology.IsEmbedding r) (L : R →ₐ[k] Module.End k W)
    (cts : ∀ (x : W) (l : Module.Dual k W), Continuous (fun g => l (L (D.τ g) x)))
    (Iv : Subgroup Γ) (inert : ∀ g ∈ Iv, ∀ h, L (D.τ (g*h)) = L (D.τ h))
    (a : I → Γ) (b : I → B → k)
    (inv : ∀ i, (fun y : Fin 1 → B => b i (y 0)) ∈ D.inv 1)
    (c : I → k) (x : W) (nx : x ≠ 0)
    (eig : ∀ i, L (D.ev 1 (fun _ => a i) (fun y => b i (y 0))) x = c i • x) :
    ∃ t : Γ →* B, Continuous t ∧ red n (alg B n r (Set.range t)) ∧
      (∀ g, p (t g) = δ g) ∧ Iv ≤ t.ker ∧ ∀ i, b i (t (a i)) = c i := by
  classical
  let A := fun i => L (D.ev 1 (fun _ => a i) (fun y => b i (y 0)))
  let C := ⨅ i, (A i).eigenspace (c i)
  have mem : ∀ y, y ∈ C ↔ ∀ i, A i y = c i • y := by
    intro y
    simp only [C, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  have hn : C ≠ ⊥ := by
    intro e
    have h := (mem x).mpr eig
    rw [e] at h
    exact nx h
  have stable : ∀ z y, y ∈ C → L z y ∈ C := by
    intro z y hy
    apply (mem _).mpr
    intro i
    have com : Commute (A i) (L z) := (Commute.all _ _).map L
    rw [show A i (L z y) = L z (A i y) from DFunLike.congr_fun com.eq y,
      (mem _).mp hy i, map_smul]
  obtain ⟨χ,y,ny,hy,sc⟩ := common L C hn stable
  obtain ⟨t,proj,rd,tr,ev⟩ := D.parameter emb.injective χ
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one k ny
  have ct := cts y l
  simp only [sc,map_smul,hl,smul_eq_mul,mul_one] at ct
  have cont := (realize n r {⊤} ⊤ (fun g => χ (D.τ g)) t emb ct (by simp)
    (by simp) (by simp) (by simp) rd tr).1
  refine ⟨t,cont,rd,proj,?_,?_⟩
  · intro g hg
    change t g = 1
    apply emb.injective
    rw [map_one]
    apply sub_eq_zero.mp
    have hm : r (t g) ∈ alg B n r (Set.range t) :=
      Submodule.subset_span ⟨_,⟨g,rfl⟩,rfl⟩
    apply rd.2.2 _ (Submodule.sub_mem _ hm rd.1)
    intro u hu
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨_,⟨h,rfl⟩,rfl⟩ := hz
      have eq := DFunLike.congr_fun (inert g hg h) y
      rw [sc,sc] at eq
      have eq' := congrArg l eq
      simp only [map_smul,hl,smul_eq_mul,mul_one] at eq'
      have one := tr 1 h
      rw [map_one,map_one,one_mul,one_mul] at one
      rw [sub_mul,Matrix.trace_sub,tr,one_mul,one,eq',sub_self]
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add,Matrix.trace_add,ha,hb,add_zero]
    | smul z a _ ha => rw [mul_smul_comm,Matrix.trace_smul,ha,smul_zero]
  intro i
  have eq := (mem _).mp hy i
  unfold A at eq
  rw [sc] at eq
  have eq' := congrArg l eq
  simp only [map_smul,hl,smul_eq_mul,mul_one] at eq'
  exact (ev 1 (fun _ => a i) _ (inv i)).trans eq'
#print axioms packetCharacter
end V1Assembly
