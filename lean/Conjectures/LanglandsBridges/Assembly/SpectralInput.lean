import Conjectures.LanglandsBridges.Assembly.PacketCharacter
import Conjectures.LanglandsBridges.BridgeV2SphericalJointProjectors
namespace V1Assembly
open ExcLabel Conjectures.LanglandsBridges
variable {Γ B k P I V : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Group B] [TopologicalSpace B] [Field k] [IsAlgClosed k] [TopologicalSpace k]
    [T2Space k] [IsTopologicalRing k] [AddCommGroup V] [Module k V]

def SpectralInput (fr : P → Γ) (v : P) (Iv : Subgroup Γ) (s : Γ →* B)
    (reg : I → B → k) (T : P → I → Module.End k V) (f : V) (S : Finset P) : Prop :=
  ∃ (Δ : Type) (_ : Group Δ) (p : B →* Δ)
    (n : ℕ) (r : B →* Matrix (Fin n) (Fin n) k)
    (R : Type) (_ : CommRing R) (_ : Algebra k R)
    (D : ExcursionSystem r p (p.comp s) R)
    (W : Type) (_ : AddCommGroup W) (_ : Module k W) (_ : FiniteDimensional k W)
    (e : W →ₗ[k] V) (L : R →ₐ[k] Module.End k W),
    let U := {w : P // w = v ∨ w ∉ S}
    let A := fun j : U × I =>
      L (D.ev 1 (fun _ => fr j.1.val) (fun y => reg j.2 (y 0)))
    Topology.IsEmbedding r ∧ Continuous s ∧ red n (alg B n r (Set.range s)) ∧
    Dense {x : Γ | ∃ w, w ∉ S ∧ ∃ g : Γ, x = g * fr w * g⁻¹} ∧
    (∀ i, Continuous (reg i)) ∧
    (∀ a b, p a = p b → (∀ i, reg i a = reg i b) →
      (r a).trace = (r b).trace ∧ ∀ g h, p g = p h → ∀ i,
        reg i (g*a*g⁻¹) = reg i (h*b*h⁻¹)) ∧
    (∀ (x : W) (l : Module.Dual k W), Continuous (fun g => l (L (D.τ g) x))) ∧
    (∀ g ∈ Iv, ∀ h, L (D.τ (g*h)) = L (D.τ h)) ∧
    (∀ i, (fun y : Fin 1 → B => reg i (y 0)) ∈ D.inv 1) ∧
    Function.Injective e ∧ f ∈ LinearMap.range e ∧
    (∀ j : U × I, ∀ x, T j.1.val j.2 (e x) = e (A j x)) ∧
    (∀ j, (A j).IsSemisimple)

set_option maxHeartbeats 2500000
theorem SpectralInput.recover {fr : P → Γ} {v : P} {Iv : Subgroup Γ} {s : Γ →* B}
    {reg : I → B → k} {T : P → I → Module.End k V} {f : V} {S : Finset P}
    (H : SpectralInput fr v Iv s reg T f S) (ne : f ≠ 0)
    (far : ∀ w, w ∉ S → ∀ i, T w i f = reg i (s (fr w)) • f) :
    Iv ≤ s.ker ∧ ∀ i, T v i f = reg i (s (fr v)) • f := by
  classical
  obtain ⟨Δ,_,p,n,r,R,_,_,D,W,_,_,_,e,L,emb,cs,rd,dense,cr,sep,cts,inert,inv,inj,⟨x,rfl⟩,inter,semi⟩ := H
  let U := {w : P // w = v ∨ w ∉ S}
  let A := fun j : U × I =>
    L (D.ev 1 (fun _ => fr j.1.val) (fun y => reg j.2 (y 0)))
  let T' := fun j : U × I => T j.1.val j.2
  obtain ⟨m,c,π,_,nz,sum,_,_,com,sc,_⟩ :=
    BridgeV2SphericalJointProjectors k W V (U × I) e A T' inj inter semi
      (fun i j => (Commute.all _ _).map L)
  have block (j : Fin m) (hj : π j (e x) ≠ 0) :
      Iv ≤ s.ker ∧ ∀ i, T v i (π j (e x)) = reg i (s (fr v)) • π j (e x) := by
    obtain ⟨y,ny,ey⟩ := nz j
    obtain ⟨t,ct,_,proj,ur,val⟩ := packetCharacter D emb L cts Iv inert
      (fun a : U × I => fr a.1.val) (fun a => reg a.2) (fun a => inv a.2) (c j) y ny ey
    have hf (w : P) (hw : w ∉ S) (i : I) : reg i (s (fr w)) = reg i (t (fr w)) := by
      let a : U × I := (⟨w,Or.inr hw⟩,i)
      have eq := com j a x
      rw [sc] at eq
      change π j (T w i (e x)) = _ at eq
      rw [far w hw i,map_smul] at eq
      exact (smul_left_injective k hj eq).trans (val a).symm
    have hall (g : Γ) (i : I) : reg i (s g) = reg i (t g) := by
      refine congrFun (Continuous.ext_on dense ((cr i).comp cs) ((cr i).comp ct) ?_) g
      rintro _ ⟨w,hw,u,rfl⟩
      simp only [Function.comp_apply,map_mul,map_inv]
      exact (sep _ _ (proj (fr w)).symm (hf w hw)).2 _ _ (proj u).symm i
    have tr (g : Γ) := (sep _ _ (proj g).symm (hall g)).1
    constructor
    · intro g hg
      change s g = 1
      apply emb.injective
      rw [map_one]
      apply sub_eq_zero.mp
      have hm : r (s g) ∈ alg B n r (Set.range s) :=
        Submodule.subset_span ⟨_,⟨g,rfl⟩,rfl⟩
      apply rd.2.2 _ (Submodule.sub_mem _ hm rd.1)
      intro z hz
      induction hz using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨_,⟨h,rfl⟩,rfl⟩ := hu
        have tg : t g = 1 := ur hg
        rw [sub_mul,Matrix.trace_sub,one_mul,← map_mul,← map_mul,tr,map_mul t,tg,one_mul,tr h,sub_self]
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add,Matrix.trace_add,ha,hb,add_zero]
      | smul z a _ ha => rw [mul_smul_comm,Matrix.trace_smul,ha,smul_zero]
    intro i
    let a : U × I := (⟨v,Or.inl rfl⟩,i)
    exact (sc j a (e x)).trans (congrArg (fun z : k => z • π j (e x))
      ((val a).symm.trans (hall (fr v) i).symm))
  have hex : ∃ j, π j (e x) ≠ 0 := by
    by_contra! h
    exact ne ((sum x).symm.trans (Finset.sum_eq_zero (fun j _ => h j)))
  obtain ⟨j,hj⟩ := hex
  refine ⟨(block j hj).1,?_⟩
  intro i
  rw [← sum x,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : π l (e x) = 0
  · rw [h,map_zero,smul_zero]
  exact (block l h).2 i
#print axioms SpectralInput.recover
end V1Assembly
